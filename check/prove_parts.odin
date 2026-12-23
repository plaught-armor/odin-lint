package odin_lint

import "core:odin/ast"

/*
`x := &g.size[i]` keeps the address of a part of something bigger. The heaps have no pointers into the middle of an
element, so there is no value for `x`. But when `x` is never set again and only used to get to the part, it is just a
name for that place: `x.y` is `g.size[i].y`, with the `g` and `i` of the declaration. Such names are found here, before
anything is proved. Where `x` is used in another way the prover refuses the declaration.
*/

Part_Name :: struct {
	of:    ^ast.Expr, // the `g.size[i]`
	write: Write, // what a write to it is, as far as that does not depend on where it is seen from
}

@(private = "file")
Naming :: struct {
	all:      ^Prove,
	c:        ^Check,
	found:    [dynamic]Found_Name,
	followed: map[^ast.Expr]bool, // uses that only lead to the part
	kept:     map[i32]bool, // variables that are used in another way
}

@(private = "file")
Found_Name :: struct {
	index: i32,
	of:    ^ast.Expr,
}

// Needs `boxed`. In the order of the source, as one name can be made from another.
collect_parts :: proc(all: ^Prove, c: ^Check) {
	k := Naming{all = all, c = c}
	visit := ast.Visitor{visit_names, &k}
	for decl in c.file.decls {
		ast.walk(&visit, decl)
	}
	effects: Effects
	r := Region{all = all, c = c, effects = &effects}
	for name in k.found {
		type := ptype_of(&all.types, entity_type(c, name.index))
		if k.kept[name.index] || type.kind != .Pointer {
			continue
		}
		write, _ := write_to(&r, name.of)
		if write.heap != "" && write.heap != type.elem.name { // else it is an element of a heap, which a pointer can point to
			all.parts[name.index] = {name.of, write}
		}
	}
}

@(private = "file")
visit_names :: proc(v: ^ast.Visitor, node: ^ast.Node) -> ^ast.Visitor {
	k := (^Naming)(v.data)
	if node == nil || is_inactive(k.c, node) {
		return nil
	}
	#partial switch n in node.derived {
	case ^ast.Value_Decl:
		if !n.is_mutable || len(n.names) != len(n.values) {
			break
		}
		for name, i in n.names {
			ident, ok := name.derived.(^ast.Ident)
			if of := addressed(n.values[i]); ok && of != nil && ident.name != "_" {
				append(&k.found, Found_Name{entity_at(k.c, ident.pos.offset), of})
				k.followed[name] = true
			}
		}
	case ^ast.Deref_Expr:
		k.followed[ast.unparen_expr(n.expr)] = true
	case ^ast.Selector_Expr:
		k.followed[ast.unparen_expr(n.expr)] = true
	case ^ast.Index_Expr:
		k.followed[ast.unparen_expr(n.expr)] = true
	case ^ast.Slice_Expr:
		k.followed[ast.unparen_expr(n.expr)] = true
	case ^ast.Call_Expr:
		for arg in n.args {
			pair, named := arg.derived.(^ast.Field_Value)
			k.followed[ast.unparen_expr(named ? pair.value : arg)] = true
		}
	case ^ast.Ident:
		if index := entity_at(k.c, n.pos.offset); index >= 0 && !k.followed[n] {
			k.kept[index] = true
		}
	}
	return v
}

// The variable, when it is a name for a part.
@(private = "file")
part_name :: proc(all: ^Prove, c: ^Check, e: ^ast.Expr) -> (index: i32, part: Part_Name, ok: bool) {
	ident := ast.unparen_expr(e).derived.(^ast.Ident) or_return
	index = entity_at(c, ident.pos.offset)
	part, ok = all.parts[index]
	return
}

// The place that `e` is a name for.
named_place :: proc(p: ^Prover, e: ^ast.Expr) -> (place: PPlace, ok: bool) {
	if !p.spec {
		index, _ := part_name(p.all, p.c, e) or_return
		place, ok = p.places[index]
		return
	}
	ident := ast.unparen_expr(e).derived.(^ast.Ident) or_return
	#reverse for n in p.names {
		if n.name == ident.name {
			if n.entity not_in p.all.parts {
				return
			}
			place, ok = p.places[n.entity]
			return
		}
	}
	return
}

// Declares `ident` if it is a name for a part.
name_part :: proc(p: ^Prover, ident: ^ast.Ident) -> bool {
	index, part := part_name(p.all, p.c, ident) or_return
	place := pplace_of(p, part.of)
	if p.refused != "" || p.state.dead {
		return true
	}
	if !(place.kind == .Heap && len(place.path) > 0) && !(place.kind == .Row && len(place.path) == 0) {
		refuse_proof(p, part.of, "the prover cannot follow the address `&%s`", short_text(p, part.of))
		return true
	}
	p.places[index] = place
	append(&p.names, PName{name = ident.name, entity = index})
	return true
}

// What a write to all that `e` points to is, when `e` is a name for a part.
named_write :: proc(r: ^Region, e: ^ast.Expr) -> (w: Write, ok: bool) {
	index, part := part_name(r.all, r.c, e) or_return
	if index in r.declared {
		w, _ = write_to(r, part.of)
		return w, true
	}
	w = part.write
	w.root = {index, ""}
	return w, true
}
