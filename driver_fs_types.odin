package odinc2

// Private filesystem vocabulary used only by platform drivers. Compiler core
// receives only host.Package_ID / Origin_ID and source or asset bytes.
Driver_File_Error :: enum u8 {
	None,
	Not_Exists,
	Not_Dir,
	Permission,
	Invalid,
	Unknown,
}

Driver_File_Identity :: struct {
	domain: u64,
	record: u64,
}

Driver_Stat :: struct {
	size:         i64,
	is_dir:       bool,
	identity:     Driver_File_Identity,
	has_identity: bool,
}

Driver_Dir_Entry :: struct {
	name:   string,
	size:   i64,
	is_dir: bool,
}
