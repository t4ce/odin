package checker

make_token_ident_string :: proc(s: string) -> Token {
	t := Token {
		kind   = Token_Ident,
		flags  = u8(TokenFlag_Synthesized),
		string = s,
	}
	return t
}

make_token_ident_cstring :: proc(s: cstring) -> Token {
	t := Token {
		kind   = Token_Ident,
		flags  = u8(TokenFlag_Synthesized),
		string = string(s),
	}
	return t
}

make_token_ident :: proc {
	make_token_ident_string,
	make_token_ident_cstring,
}

token_is_newline :: proc(tok: Token) -> bool {
	return tok.kind == Token_Semicolon && tok.string == "\n"
}

token_is_literal :: proc(t: TokenKind) -> bool {
	return t > Token__LiteralBegin && t < Token__LiteralEnd
}

token_is_operator :: proc(t: TokenKind) -> bool {
	return t > Token__OperatorBegin && t < Token__OperatorEnd
}

token_is_keyword :: proc(t: TokenKind) -> bool {
	return t > Token__KeywordBegin && t < Token__KeywordEnd
}

token_is_comparison :: proc(t: TokenKind) -> bool {
	return t > Token__ComparisonBegin && t < Token__ComparisonEnd
}

token_is_shift :: proc(t: TokenKind) -> bool {
	return t == Token_Shl || t == Token_Shr
}

