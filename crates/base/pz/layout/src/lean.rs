//! The Lean theorems about a layout's translated Rust, written from the same
//! field list as the Rust.
//!
//! Every proof is one tactic call from
//! `crates/base/pz/verification/proofs/PzProofs.lean`, or a short fixed script.
//!
//! [`emit`](fn@emit) writes one struct's block inside `namespace <module>.<Name>`;
//! [`file`](fn@file) writes the module `cargo xtask aeneas` puts next to a crate's
//! translation, with a `#check` per struct at the top (a renamed definition
//! fails there, on a line that says so) and `#print axioms` at the end.
use crate::{Bits, Check, Cmp, Field, Kind, Layout};
use std::fmt::Write;
use syn::Path;

/// A Rust path as the Lean name Aeneas gives it, from the module `module`
/// the struct is in (`fictionet_proto_udp.udp`): `crate::` is the crate,
/// `super::` the parent module, `self::` and a bare path the module itself.
fn lean_path(path: &Path, module: &str) -> String {
    let mut base: Vec<&str> = module.split('.').collect();
    let mut segments = path.segments.iter().map(|s| s.ident.to_string()).peekable();
    match segments.peek().map(String::as_str) {
        Some("crate") => {
            base.truncate(1);
            segments.next();
        }
        Some("self") => {
            segments.next();
        }
        _ => {}
    }
    while segments.peek().map(String::as_str) == Some("super") {
        base.pop();
        segments.next();
    }
    let rest: Vec<String> = segments.collect();
    let mut out = base.join(".");
    for s in rest {
        out.push('.');
        out.push_str(&s);
    }
    out
}

/// The Lean name of a field.
fn field(f: &Field) -> String {
    format!("«{}»", f.name)
}

fn octets(from: usize, n: usize) -> String {
    let els: Vec<String> = (from..from + n).map(|i| format!("a.val[{i}]!")).collect();
    format!("Std.Array.make {n}#usize [{}]", els.join(", "))
}

/// The field's value in `ofBytes`.
fn of_bytes_field(f: &Field, module: &str) -> String {
    let o = f.offset;
    match &f.kind {
        Kind::Byte => format!("a.val[{o}]!"),
        Kind::Bytes(n) | Kind::Int(n) => octets(o, *n),
        Kind::Nested(n, p) => format!("{}.ofBytes ({})", lean_path(p, module), octets(o, *n)),
    }
}

/// The field's octets in `bytes`.
fn bytes_field(f: &Field, module: &str) -> String {
    let name = field(f);
    match &f.kind {
        Kind::Byte => format!("[v.{name}]"),
        Kind::Bytes(_) | Kind::Int(_) => format!("v.{name}.val"),
        Kind::Nested(_, p) => format!("{}.bytes v.{name}", lean_path(p, module)),
    }
}

/// The value a check compares: the byte, or the big-endian number.
fn checked_value(f: &Field) -> String {
    match f.kind {
        Kind::Int(n) => format!("(core.num.U{}.from_be_bytes v.{})", n * 8, field(f)),
        _ => format!("v.{}", field(f)),
    }
}

const fn lean_cmp(c: Cmp) -> &'static str {
    match c {
        Cmp::Ne => "≠",
        Cmp::Eq => "=",
        other => other.rust(),
    }
}

fn scalar(f: &Field) -> String {
    match f.kind {
        Kind::Int(n) => format!("u{}", n * 8),
        _ => "u8".to_owned(),
    }
}

/// The struct's `check` as nested `if`s, in field order, as `validate` tests.
fn check_def(layout: &Layout, module: &str, full: &str, error: &str) -> String {
    let mut tests: Vec<(&Field, &Check)> = Vec::new();
    for f in &layout.fields {
        for c in &f.checks {
            tests.push((f, c));
        }
    }
    let mut body = String::from(".Ok ()");
    for (f, c) in tests.iter().rev() {
        body = format!(
            "if {} {} {}#{} then .Err {} else\n    {body}",
            checked_value(f),
            lean_cmp(c.holds.negated()),
            c.bound,
            scalar(f),
            lean_path(&c.error, module)
        );
    }
    format!(
        "/-- The checks `validate` makes, in field order: the first that fails. -/\n\
         def check (v : {full}) : core.result.Result Unit {error} :=\n  {body}\n\n"
    )
}

/// `bytes_inj`: the octets of a struct give it back, field by field.
fn bytes_inj(layout: &Layout, module: &str, full: &str) -> String {
    let fs = &layout.fields;
    let v: Vec<String> = (0..fs.len()).map(|i| format!("v{i}")).collect();
    let w: Vec<String> = (0..fs.len()).map(|i| format!("w{i}")).collect();
    let mut s = format!(
        "/-- A struct's octets give it back. -/\n\
         theorem bytes_inj (v w : {full}) (h : bytes v = bytes w) : v = w := by\n  \
         obtain ⟨{}⟩ := v\n  obtain ⟨{}⟩ := w\n  simp only [bytes] at h\n",
        v.join(", "),
        w.join(", ")
    );
    for i in 0..fs.len().saturating_sub(1) {
        let next = if i + 2 == fs.len() {
            format!("h{}", i + 1)
        } else {
            "h".to_owned()
        };
        writeln!(s, "  obtain ⟨h{i}, {next}⟩ := List.append_inj h (by simp)").unwrap_or(());
    }
    if fs.len() == 1 {
        s.push_str("  have h0 := h\n");
    }
    let parts: Vec<String> = fs
        .iter()
        .enumerate()
        .map(|(i, f)| match &f.kind {
            Kind::Byte => format!("by simpa using h{i}"),
            Kind::Bytes(_) | Kind::Int(_) => format!("Std.Array.ext _ _ h{i}"),
            Kind::Nested(_, p) => format!("{}.bytes_inj _ _ h{i}", lean_path(p, module)),
        })
        .collect();
    writeln!(s, "  simp only [{full}.mk.injEq]").unwrap_or(());
    if parts.len() == 1 {
        writeln!(s, "  exact {}\n", parts[0]).unwrap_or(());
    } else {
        writeln!(s, "  exact ⟨{}⟩\n", parts.join(", ")).unwrap_or(());
    }
    s
}

/// The getter theorem of one bit field.
fn bits_theorem(s: &mut String, full: &str, word: &Field, b: &Bits) {
    let wbits = word.width() * 8;
    writeln!(
        s,
        "/-- `{g}` is bits {from}..{to} of `{w}`, counted from the most significant bit. -/\n\
         theorem {g}_eq (v : {full}) :\n    \
         {full}.{g} v ⦃ x => x.val = (core.num.U{wbits}.from_be_bytes v.{wf}).val / 2 ^ {shift} % 2 ^ {width} ⦄ := by\n  \
         unfold {full}.{g}; pz_bits {width}\n\n\
         /-- `set_{g}` writes the low {width} bits of `x` into bits {from}..{to} of `{w}`: `{g}` reads them back,\n\
         and every other bit of the word, so every other bit field, is unchanged. -/\n\
         theorem set_{g}_spec (v : {full}) (x : Std.U{xbits}) :\n    \
         {full}.set_{g} v x ⦃ v' =>\n      \
         (core.num.U{wbits}.from_be_bytes v'.{wf}).val / 2 ^ {shift} % 2 ^ {width} = x.val % 2 ^ {width} ∧\n      \
         (∀ t u, (t + u ≤ {shift} ∨ {end} ≤ t) →\n        \
         (core.num.U{wbits}.from_be_bytes v'.{wf}).val / 2 ^ t % 2 ^ u =\n          \
         (core.num.U{wbits}.from_be_bytes v.{wf}).val / 2 ^ t % 2 ^ u) ∧\n      \
         v' = {{ v with {wf} := v'.{wf} }} ⦄ := by\n  \
         unfold {full}.set_{g}; pz_set_bits {width}\n",
        g = b.name,
        from = wbits - b.shift - b.width,
        to = wbits - b.shift,
        w = word.name,
        wf = field(word),
        shift = b.shift,
        end = b.shift + b.width,
        width = b.width,
        xbits = b.width.next_power_of_two().max(8),
    )
    .unwrap_or(());
}

/// The names of every theorem [`emit`] writes, for `#print axioms`.
#[must_use]
pub fn theorem_names(layout: &Layout) -> Vec<String> {
    let mut v: Vec<String> = [
        "bytes_length",
        "pz_read_eq",
        "from_wire_eq",
        "pz_write_eq",
        "to_wire_eq",
        "read_write",
        "bytes_inj",
        "write_read",
        "read_from_prefix_eq",
        "ref_from_prefix_eq",
        "write_to_prefix_spec",
        "as_bytes_eq",
    ]
    .iter()
    .map(|s| (*s).to_owned())
    .collect();
    for f in &layout.fields {
        for b in &f.bits {
            v.push(format!("{}_eq", b.name));
            v.push(format!("set_{}_spec", b.name));
        }
    }
    if layout.checked.is_some() {
        v.push("validate_eq".to_owned());
        v.push("parse_eq".to_owned());
    }
    v
}

/// `ofBytes`, `bytes`, `toBytes` and the read and write theorems.
fn core_block(layout: &Layout, module: &str) -> String {
    let name = layout.name.to_string();
    let full = format!("{module}.{name}");
    let n = layout.size();
    let from_wire = format!("{full}.Insts.Fictionet_pzFromWire{n}");
    let into_wire = format!("{full}.Insts.Fictionet_pzIntoWire{n}");
    let mut s = String::new();

    let inits: Vec<String> = layout
        .fields
        .iter()
        .map(|f| format!("{} := {}", field(f), of_bytes_field(f, module)))
        .collect();
    let mut parts: Vec<String> = layout
        .fields
        .iter()
        .map(|f| bytes_field(f, module))
        .collect();
    let mut bytes = parts.pop().unwrap_or_default();
    while let Some(p) = parts.pop() {
        bytes = format!("{p} ++ ({bytes})");
    }
    let nested_rw: Vec<String> = layout
        .fields
        .iter()
        .filter_map(|f| match &f.kind {
            Kind::Nested(_, p) => Some(format!("{}.read_write", lean_path(p, module))),
            _ => None,
        })
        .collect();
    let nested_rw = if nested_rw.is_empty() {
        String::new()
    } else {
        format!(", {}", nested_rw.join(", "))
    };
    writeln!(
        s,
        "/-- The `{name}` that a block of {n} octets gives, field by field. -/\n\
         def ofBytes (a : Std.Array U8 {n}#usize) : {full} :=\n  {{ {inits} }}\n\n\
         /-- A `{name}`'s octets, in wire order with no gaps. -/\n\
         def bytes (v : {full}) : List U8 :=\n  {bytes}\n\n\
         @[simp] theorem bytes_length (v : {full}) : (bytes v).length = {n} := by\n  simp [bytes]\n\n\
         /-- A `{name}`'s octets as the array `pz_write` gives. -/\n\
         def toBytes (v : {full}) : Std.Array U8 {n}#usize := Std.Array.make {n}#usize (bytes v)\n\n\
         @[simp] theorem toBytes_val (v : {full}) : (toBytes v).val = bytes v := by\n  simp [toBytes]\n\n\
         theorem pz_read_eq (a : Std.Array U8 {n}#usize) : {full}.pz_read a = ok (ofBytes a) := by\n  \
         unfold {full}.pz_read ofBytes; pz_read\n\n\
         @[pz_wire] theorem from_wire_eq (b : Std.Array U8 {n}#usize) :\n    \
         {from_wire}.from_wire b = ok (ofBytes b) := by\n  \
         unfold {from_wire}.from_wire; exact pz_read_eq b\n\n\
         theorem pz_write_eq (v : {full}) : {full}.pz_write v = ok (toBytes v) := by\n  \
         unfold {full}.pz_write; pz_write toBytes_val bytes\n\n\
         @[pz_wire] theorem to_wire_eq (v : {full}) : {into_wire}.to_wire v = ok (toBytes v) := by\n  \
         unfold {into_wire}.to_wire; exact pz_write_eq v\n\n\
         /-- Every octet of the block is in the struct it gives. -/\n\
         theorem read_write (a : Std.Array U8 {n}#usize) : bytes (ofBytes a) = a.val := by\n  \
         simp only [bytes, ofBytes, Std.Array.make{nested_rw}]; pz_bytes\n",
        inits = inits.join(",\n    "),
    )
    .unwrap_or(());
    s
}

/// The theorems about the trait methods, from the core ones.
fn prefix_block(full: &str, n: usize) -> String {
    let from_bytes = format!("{full}.Insts.Fictionet_pzFromBytes");
    let into_bytes = format!("{full}.Insts.Fictionet_pzIntoBytesArrayU8{n}");
    let mut s = String::new();
    writeln!(
        s,
        "/-- Reading what `pz_write` wrote gives the struct back. -/\n\
         theorem write_read (v : {full}) : ofBytes (toBytes v) = v :=\n  \
         bytes_inj _ _ (by rw [read_write, toBytes_val])\n\n\
         theorem read_from_prefix_eq (s : Slice U8) :\n    \
         {from_bytes}.read_from_prefix s = ok (Pz.readOf {n}#usize ofBytes s) := by\n  \
         unfold {from_bytes}.read_from_prefix; pz_prefix pz_read_eq s {n}\n\n\
         theorem ref_from_prefix_eq (s : Slice U8) :\n    \
         {from_bytes}.ref_from_prefix s = ok (Pz.refOf {n}#usize ofBytes s) := by\n  \
         unfold {from_bytes}.ref_from_prefix; pz_ref read_from_prefix_eq s {n}\n\n\
         theorem write_to_prefix_spec (v : {full}) (d : Slice U8) :\n    \
         {into_bytes}.write_to_prefix v d ⦃ r d' =>\n      \
         if d.length < {n} then r = .Err () ∧ d' = d\n      \
         else r = .Ok () ∧ d'.val = bytes v ++ d.val.drop {n} ⦄ := by\n  \
         unfold {into_bytes}.write_to_prefix; pz_put pz_write_eq toBytes_val v d {n}\n\n\
         theorem as_bytes_eq (v : {full}) : {into_bytes}.as_bytes v = ok (toBytes v) := by\n  \
         unfold {into_bytes}.as_bytes; exact pz_write_eq v\n"
    )
    .unwrap_or(());
    s
}

/// The Lean block for one struct in module `module` (Lean's dotted name,
/// `fictionet_proto_udp.udp`), to go inside `namespace <module>.<Name>`.
#[must_use]
pub fn emit(layout: &Layout, module: &str) -> String {
    let full = format!("{module}.{}", layout.name);
    let n = layout.size();
    let mut s = core_block(layout, module);
    s.push_str(&bytes_inj(layout, module, &full));
    s.push_str(&prefix_block(&full, n));

    for f in &layout.fields {
        for b in &f.bits {
            bits_theorem(&mut s, &full, f, b);
        }
    }

    if let Some(c) = &layout.checked {
        let error = lean_path(&c.error, module);
        let short = lean_path(&c.short, module);
        s.push_str(&check_def(layout, module, &full, &error));
        writeln!(
            s,
            "theorem validate_eq (v : {full}) : {full}.validate v = ok (check v) := by\n  \
             unfold {full}.validate check; pz_check\n\n\
             /-- `parse`: `{short}` on fewer than {n} octets; else the struct the first {n} give,\n\
             if it passes `check`, and the rest. -/\n\
             theorem parse_eq (s : Slice U8) :\n    \
             {full}.parse s = ok (Pz.parseOf {n}#usize ofBytes check {short} s) := by\n  \
             unfold {full}.parse; pz_parse pz_read_eq validate_eq s {n}\n"
        )
        .unwrap_or(());
    }
    s
}

/// The generated module for one crate: `import_module` is the crate's
/// translation (`FictionetProtoUdp`); `blocks` pairs each layout with its
/// module's Lean name.
#[must_use]
pub fn file(import_module: &str, opened: &[String], blocks: &[(String, Layout)]) -> String {
    let mut out = String::from(
        "module\n\n-- GENERATED by `cargo xtask aeneas` from the fictionet-pz derives. Do not edit.\n\n",
    );
    writeln!(out, "public import {import_module}\npublic import PzBits").unwrap_or(());
    for file in opened {
        writeln!(out, "import all {file}").unwrap_or(());
    }
    out.push('\n');
    out.push_str(
        "@[expose] public section\n\n\
         set_option linter.unusedSimpArgs false\n\
         set_option linter.unusedTactic false\n\
         set_option maxRecDepth 16384\n\
         set_option maxHeartbeats 4000000\n\n\
         open Aeneas Aeneas.Std Result\n\n",
    );
    for (module, l) in blocks {
        writeln!(
            out,
            "#check @{module}.{}.pz_read\n#check @{module}.{}.pz_write",
            l.name, l.name
        )
        .unwrap_or(());
    }
    out.push('\n');
    for (module, l) in blocks {
        let ns = format!("{module}.{}", l.name);
        writeln!(
            out,
            "namespace {ns}\nopen Pz\n\n{}end {ns}\n",
            emit(l, module)
        )
        .unwrap_or(());
    }
    for (module, l) in blocks {
        for t in theorem_names(l) {
            writeln!(out, "#print axioms {module}.{}.{t}", l.name).unwrap_or(());
        }
    }
    out
}
