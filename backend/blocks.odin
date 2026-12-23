package backend

import "../host"
import "../vendored/odin-son/bac"
import "../vendored/odin-son/bac/ssa"

lbBlock :: struct {
	name:                         string,
	head, memory:                 bac.Node_ID,
	ctrl, mem:                    bac.Node_ID,
	incoming, outgoing:           [dynamic]^lbEdge,
	phis:                         [dynamic]^lbPhi,
	started, terminated, is_loop: bool,
	trapped:                      bool,
	unsupported:                  Maybe(lbUnsupportedDiagnostic),
	visited, active:              bool,
	using metadata:               lbBlockMetadata,
}

lbEdge :: struct {
	from, to:      ^lbBlock,
	ctrl, mem:     bac.Node_ID,
	enabled, back: bool,
}

lbBranch :: struct {
	then_edge, else_edge: ^lbEdge,
	original_ctrl:        bac.Node_ID,
}

lbPhi :: struct {
	block:    ^lbBlock,
	value:    lbValue,
	incoming: map[^lbEdge]lbValue,
}

lb_create_block :: proc(
	p: ^lbProcedure,
	name: string,
	is_loop := false,
) -> ^lbBlock {
	assert(!p.finished)
	b := new(lbBlock, p.allocator)
	b.name = name
	b.is_loop = is_loop
	b.scope = p.curr_scope
	b.scope_index = int(p.scope_index)
	b.incoming.allocator = p.allocator
	b.outgoing.allocator = p.allocator
	b.phis.allocator = p.allocator
	append(&p.blocks, b)
	return b
}

lb_start_block :: proc(p: ^lbProcedure, b: ^lbBlock) {
	assert(!p.finished && !b.terminated)
	if !b.started {
		b.started = true
		if b.is_loop {
			b.head = bac.add_loop(&p.ir, b.name, 0)
		} else {
			b.head = bac.add_region(&p.ir, b.name, {0})
		}
		lb_retain(p, b.head)
		b.memory = ssa.add_lazy_phi(&p.ir, "bmem", .Mem, b.head, 0)
		lb_retain(p, b.memory)
		b.ctrl, b.mem = b.head, b.memory
	}
	p.current = b
}

lb_has_enabled_predecessor :: proc(block: ^lbBlock) -> bool {
	for edge in block.incoming {
		if edge.enabled do return true
	}
	return false
}

lb_add_edge :: proc(
	p: ^lbProcedure,
	to: ^lbBlock,
	ctrl: bac.Node_ID,
) -> ^lbEdge {
	b := lb_current_block(p)
	e := new(lbEdge, p.allocator)
	e^ = {
		from    = b,
		to      = to,
		ctrl    = ctrl,
		mem     = b.mem,
		enabled = true,
	}
	append(&b.outgoing, e)
	append(&to.incoming, e)
	lb_retain(p, ctrl)
	lb_retain(p, b.mem)
	return e
}

lb_emit_jump :: proc(p: ^lbProcedure, to: ^lbBlock) -> ^lbEdge {
	assert(!p.finished)
	b := p.current
	if b == nil || b.terminated do return nil
	e := lb_add_edge(p, to, b.ctrl)
	b.terminated = true
	p.current = nil
	return e
}

lb_emit_trap :: proc(p: ^lbProcedure) {
	assert(!p.finished)
	b := p.current
	if b == nil || b.terminated do return
	b.terminated, b.trapped = true, true
	p.current = nil
}

lb_emit_if :: proc(
	p: ^lbProcedure,
	cond: lbValue,
	on_true, on_false: ^lbBlock,
) -> lbBranch {
	assert(!p.finished)
	b := p.current
	if b == nil || b.terminated do return {}
	dt := bac.get_node(&p.ir, cond.node).dt
	assert(!cond.is_address && dt in bac.INT_DTS)
	if immediate, ok := lb_immediate_integer(p, cond); ok {
		then_edge := lb_add_edge(p, on_true, b.ctrl)
		else_edge := lb_add_edge(p, on_false, b.ctrl)
		b.terminated = true
		branch := lbBranch{then_edge, else_edge, b.ctrl}
		lb_keep_if_arm(branch, immediate & 1 != 0)
		return branch
	}

	// LLVM's branch operand truncates to i1; bac's integer branch tests nonzero.
	one := bac.add_c_int(&p.ir, "bit", dt, 1)
	low := bac.add_bin_op(&p.ir, "lowbit", .And, dt, cond.node, one)
	ctrl := bac.add_if(&p.ir, "if", b.ctrl, low)
	then_edge := lb_add_edge(p, on_true, bac.add_then(&p.ir, "then", ctrl))
	else_edge := lb_add_edge(p, on_false, bac.add_else(&p.ir, "else", ctrl))
	b.terminated = true

	return {then_edge, else_edge, b.ctrl}
}

lb_keep_if_arm :: proc(branch: lbBranch, keep_true: bool) {
	keep := branch.then_edge if keep_true else branch.else_edge
	drop := branch.else_edge if keep_true else branch.then_edge
	assert(keep.enabled)
	drop.enabled = false
	keep.ctrl = branch.original_ctrl
}

lbSwitchCase :: struct {
	value: lbValue,
	block: ^lbBlock,
}

lb_emit_switch :: proc(
	p: ^lbProcedure,
	value: lbValue,
	cases: []lbSwitchCase,
	default_block: ^lbBlock,
) {
	lb_current_block(p)
	if len(cases) == 0 {
		lb_emit_jump(p, default_block)
		return
	}
	for c, i in cases {
		next := default_block
		if i + 1 < len(cases) do next = lb_create_block(p, "switch.next")
		eq := lb_emit_compare(p, .Eq, value, c.value)
		lb_emit_if(p, eq, c.block, next)
		if next != default_block do lb_start_block(p, next)
	}
}

lb_create_phi :: proc(p: ^lbProcedure, name: string, type: ^Type) -> ^lbPhi {
	b := lb_current_block(p)
	assert(b != p.entry)
	phi := new(lbPhi, p.allocator)
	phi.block = b
	phi.value = {
		ssa.add_lazy_phi(&p.ir, name, lb_scalar_dt(type), b.head, 0),
		type,
		false,
		nil,
	}
	phi.incoming = make(map[^lbEdge]lbValue, p.allocator)
	lb_retain(p, phi.value.node)
	append(&b.phis, phi)
	return phi
}

lb_add_phi_incoming :: proc(phi: ^lbPhi, edge: ^lbEdge, value: lbValue) {
	assert(
		edge.to == phi.block && value.type == phi.value.type && !value.is_address,
	)
	_, exists := phi.incoming[edge]
	assert(!exists)
	phi.incoming[edge] = value
}

lb_seal_blocks :: proc(p: ^lbProcedure) {
	ir := &p.ir
	context.allocator, _ = host.scratch_begin(p.allocator)
	ordered: [dynamic]^lbBlock
	stack: [dynamic]Visit
	Visit :: struct {
		block: ^lbBlock,
		next:  int,
	}

	// With reducible control flow a DFS ancestor edge always goes to a loop header.
	p.entry.visited, p.entry.active = true, true
	append(&stack, Visit{p.entry, 0})
	for len(stack) != 0 {
		top := &stack[len(stack) - 1]
		b := top.block
		if top.next == len(b.outgoing) {
			b.active = false
			append(&ordered, b)
			pop(&stack)
			continue
		}
		e := b.outgoing[top.next]
		top.next += 1
		if !e.enabled do continue

		next := e.to
		if next.active {
			assert(next.is_loop, "backedge target needs an explicit loop hint")
			e.back = true
		} else if !next.visited {
			next.visited, next.active = true, true
			append(&stack, Visit{next, 0})
		}
	}

	if p.exit.visited {
		args := [4]bac.Node_ID{p.exit.ctrl, p.exit.mem, 0, 0}
		count := 2
		if p.result != nil {
			args[count] = p.result.value.node
			count += 1
		}
		for phi in p.abi_results {
			args[count] = phi.value.node
			count += 1
		}
		ssa.merge_return(ir, args[:count])
	}

	// Delay rewrites until all edge snapshots and explicit phi inputs are wired.
	collapse: [dynamic]bac.Node_ID
	final_phis: [dynamic]bac.Node_ID
	#reverse for b in ordered {
		assert(b.started && b.terminated, b.name)
		if b.trapped {
			assert(len(b.outgoing) == 0)
			if diagnostic, ok := b.unsupported.?; ok {
				lb_record_unsupported(p.module, diagnostic)
			}
			// Keep the incoming memory effects live even when the procedure cannot return.
			trap := bac.add_trap(ir, "trap", {b.ctrl, b.mem})
			bac.connect(ir, ir.end, trap)
		}
		if b == p.entry do continue

		forward, back: [dynamic]^lbEdge
		for e in b.incoming {
			if !e.enabled || !e.from.visited do continue
			if e.back do append(&back, e)
			else do append(&forward, e)
		}
		assert(len(forward) != 0)
		forward_edges := forward[:]
		back_edges := back[:]

		if b.is_loop {
			bac.set_input(
				ir,
				b.head,
				0,
				merge_control(ir, forward_edges, "loop.entry"),
			)
			if len(back_edges) != 0 {
				bac.connect(ir, b.head, merge_control(ir, back_edges, "loop.back"))
			} else {
				append(&collapse, b.head)
			}
		} else {
			assert(len(back_edges) == 0)
			bac.set_input(ir, b.head, 0, forward_edges[0].ctrl)
			for e in forward_edges[1:] do bac.connect(ir, b.head, e.ctrl)
			if len(forward_edges) == 1 do append(&collapse, b.head)
		}

		wire_phi(
			ir,
			b.memory,
			nil,
			b,
			forward_edges,
			back_edges,
			&collapse,
			&final_phis,
		)
		for phi in b.phis {
			wire_phi(
				ir,
				phi.value.node,
				phi,
				b,
				forward_edges,
				back_edges,
				&collapse,
				&final_phis,
			)
		}
	}

	// Collapse value placeholders before their one-input control placeholders.
	for id in collapse {
		if ssa.Node_Type(bac.get_node(ir, id).rtype) != .Lazy_Phi do continue
		bac.subsume(ir, bac.get_inputs(ir, id)[1], id)
	}
	for id in collapse {
		node := bac.get_node(ir, id)
		if node.itype != .Region && node.itype != .Loop do continue
		bac.subsume(ir, bac.get_inputs(ir, id)[0], id)
	}
	for id in final_phis {
		node := bac.get_node(ir, id)
		node.itype = .Phi
		canonical := bac.intern(ir, id)
		if canonical != id do bac.subsume(ir, canonical, id)
	}

	edge_value :: proc(e: ^lbEdge, phi: ^lbPhi) -> bac.Node_ID {
		if phi == nil do return e.mem
		v, ok := phi.incoming[e]
		assert(ok, "missing incoming phi value for a live edge")
		return v.node
	}

	merge_control :: proc(
		ir: ^bac.Proc,
		edges: []^lbEdge,
		name: string,
	) -> bac.Node_ID {
		if len(edges) == 1 do return edges[0].ctrl
		ctrl := bac.add_region(ir, name, {edges[0].ctrl, edges[1].ctrl})
		for e in edges[2:] do bac.connect(ir, ctrl, e.ctrl)
		return ctrl
	}

	wire_phi :: proc(
		ir: ^bac.Proc,
		id: bac.Node_ID,
		phi: ^lbPhi,
		block: ^lbBlock,
		forward, back: []^lbEdge,
		collapse, final_phis: ^[dynamic]bac.Node_ID,
	) {
		if block.is_loop {
			ctrl := bac.get_inputs(ir, block.head)
			bac.set_input(ir, id, 1, merge_value(ir, ctrl[0], forward, phi))
			if len(back) != 0 do bac.connect(ir, id, merge_value(ir, ctrl[1], back, phi))
		} else {
			bac.set_input(ir, id, 1, edge_value(forward[0], phi))
			for e in forward[1:] do bac.connect(ir, id, edge_value(e, phi))
		}
		if bac.get_node(ir, id).input_count == 2 do append(collapse, id)
		else do append(final_phis, id)
	}

	merge_value :: proc(
		ir: ^bac.Proc,
		ctrl: bac.Node_ID,
		edges: []^lbEdge,
		phi: ^lbPhi,
	) -> bac.Node_ID {
		first := edge_value(edges[0], phi)
		if len(edges) == 1 do return first
		dt := bac.get_node(ir, first).dt
		inputs := make([]bac.Node_ID, len(edges) + 1)
		inputs[0] = ctrl
		for e, i in edges do inputs[i + 1] = edge_value(e, phi)
		return bac.add_raw(ir, "lmerge", u16(bac.Node_Type.Phi), dt, inputs)
	}
}
