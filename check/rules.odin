package odin_lint

Rule :: struct {
	name: string,
	run:  proc(c: ^Check), // called once for each file
}

// One rule, one file: rule_NAME.odin, with its cases in tests/rules/NAME.odin.
RULES := [?]Rule {
	{"freed", rule_freed},
	{"stale", rule_stale},
	{"shared", rule_shared},
	{"leak", rule_leak},
	{"ignored", rule_ignored},
	{"nil", rule_nil},
}
