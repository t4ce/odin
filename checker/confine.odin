package checker

// Whether paths go through the native sandbox (confine_native.odin) or straight
// to host.api without one (confine_off.odin). Only Linux has the native one.
CONFINE :: #config(ODINC2_CONFINE, ODIN_OS == .Linux)
#assert(!CONFINE || ODIN_OS == .Linux, "ODINC2_CONFINE needs Linux")

// Scopes for confine_open and confine_probe.
CONFINE_ANY :: int(-2)
CONFINE_SANDBOX :: int(-1)
