package host

// Artifacts are byte streams returned by the compiler library. The integration
// chooses their destination and serialization policy; the compiler never
// knows the destination path.
Artifact_Kind :: enum u8 {
	Object,
	Semantics_JSON,
	Semantics_CBOR,
}

Artifact_Sink :: struct {
	user_data: rawptr,
	emit:      proc(user_data: rawptr, kind: Artifact_Kind, bytes: []u8) -> bool,
}

artifacts: Artifact_Sink

emit_artifact :: proc(kind: Artifact_Kind, bytes: []u8) -> bool {
	if artifacts.emit == nil {
		return false
	}
	return artifacts.emit(artifacts.user_data, kind, bytes)
}
