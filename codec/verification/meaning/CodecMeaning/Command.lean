module

public import CodecMeaning.Parts
public import CodecMeaning.RecordRead
public import CodecMeaning.Read
public import CodecMeaning.Emit
public meta import Lean.Elab.Command

@[expose] public section

/-! # One command per record

`layout_record` takes a struct's field list in `layout!`'s order and words
and writes the struct's proof over the Aeneas translation of what `layout!`
wrote for it:

```
layout_record header : udp.Header else udp.Error (udp.Error.Shape) reads headerReads {
  source: u16 be,
  destination: u16 be,
  length: u16 be where { length >= 8#u16, else .Length },
  checksum: u16 be,
}
```

Each field becomes a `Field` from `CodecMeaning.Parts`, whose kinds' laws
are proved there once. The command then proves, by the same tactics for
every record:

- `laws_eq`, `settle_eq`, `full_at_eq`, `byte_at_eq`, `run_at_eq`,
  `later_eq` and `first_nothing`, and with them `<name>_shape`, the
  record's `Shape`;
- `reads_eq`, that the record theorem's verdict is the struct's own spec
  (after `reads`), and `<name>_reads`, what the translated parser reads;
- `<name>_read_sound`, that `Layout::read`, straight from a slice, gives
  only what the spec reads.

A struct without `else` has `Flaw` as its error; with it, the term in
parentheses is what its `From<Flaw>` makes of a flaw. A rule is a Lean
condition on the fields, each named as in the struct, and the refusal when
it fails. The field kinds are `u8`, `u16 be`, `u32 be` and `[u8; N]`:
fixed-size fields that no length covers. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning

/-- A rule that `read` checks: when it holds, the read goes on. -/
theorem gives_ite {β : Type} {c : Prop} [Decidable c] {a : Result (Option β)} {P : β → Prop}
    (h : c → Gives a P) : Gives (if c then a else ok none) P := by
  split
  · exact h ‹c›
  · exact gives_none P

end CodecMeaning

namespace CodecMeaning.Command

open Lean Elab Command

/-- A field's wire type, in `layout!`'s words. -/
declare_syntax_cat layoutWire
syntax ident (ident)? : layoutWire
syntax "[" ident ";" num "]" : layoutWire

/-- A field's rule: the condition that holds, else the refusal. -/
declare_syntax_cat layoutRule
syntax " where " "{" term ", " "else " term "}" : layoutRule

/-- One field: its name, its wire type, its rules. -/
declare_syntax_cat layoutField
syntax ident " : " layoutWire (layoutRule)* "," : layoutField

/-- The record command: see the module comment. -/
syntax (name := layoutRecord) "layout_record " ident " : " ident
  (" else " ident " (" term ")")? " reads " ident " {" layoutField* "}" : command

/-- What the command needs of a field kind: the builder in `Parts`, its
laws, its slice read's theorem, its size lemma, its part's constructor and
start, the names its first-field facts unfold, its width, and whether it is
a number. -/
meta structure Kind where
  builder : String
  laws : String
  readSound : String
  size : String
  parser : String
  start : String
  startDef : String
  stop : String
  next : String
  width : Nat
  number : Bool

meta def uintKind (b laws rs size parser start : String) (w : Nat) : Kind :=
  { builder := b, laws := laws, readSound := rs, size := size, parser := parser,
    start := start, startDef := "CodecMeaning.Parts.uintStart",
    stop := "parse.Uint.Insts.Fictionet_codecParseParseTUintError.end",
    next := "parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next",
    width := w, number := true }

/-- The kind a wire word names. -/
meta def kindOf (stx : Syntax) : CommandElabM Kind := do
  match stx with
  | `(layoutWire| $a:ident $[$o:ident]?) =>
    match a.getId.toString, o.map (·.getId.toString) with
    | "u8", none =>
      return uintKind "u8Field" "u8_laws" "u8_read_sound" "(u8_size #).1"
        "U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser"
        "CodecMeaning.Parts.uintStart U8 1#usize" 1
    | "u16", some "be" =>
      return uintKind "u16Field" "u16_laws" "u16_be_read_sound" "(int16_size _ _)"
        "layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser"
        "CodecMeaning.Parts.uintStart U16 2#usize" 2
    | "u32", some "be" =>
      return uintKind "u32Field" "u32_laws" "u32_be_read_sound" "(int32_size _ _)"
        "layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.parser"
        "CodecMeaning.Parts.uintStart U32 4#usize" 4
    | x, y => throwErrorAt stx "layout_record: no field kind `{x} {y.getD ""}` yet"
  | `(layoutWire| [ $a:ident ; $n:num ]) =>
    unless a.getId == `u8 do throwErrorAt stx "layout_record: arrays are of u8"
    let n := n.getNat
    return { builder := s!"arrayField {n}#usize", laws := "array_laws",
             readSound := s!"(array_read_sound {n}#usize)", size := "(array_size #).1",
             parser := "ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut.parser",
             start := s!"CodecMeaning.Parts.arrayStart {n}#usize",
             startDef := "CodecMeaning.Parts.arrayStart",
             stop := "parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end",
             next := "parse.ReadArray.Insts.Fictionet_coreSourceResultFedArrayU8NCut.next",
             width := n, number := false }
  | _ => throwErrorAt stx "layout_record: unknown wire type"

/-- The text of a term the user wrote. -/
meta def textOf (stx : Syntax) : String :=
  (stx.reprint.getD (toString stx)).trimAscii.toString

/-- The one translated declaration named `ty.Insts.<prefix>…`. -/
meta def instOf (ty : Name) (pre : String) : CommandElabM Name := do
  let env ← getEnv
  let base := ty ++ `Insts
  let found := env.constants.fold (fun acc n _ =>
    match n with
    | .str p s => if p == base && s.startsWith pre then acc.push n else acc
    | _ => acc) #[]
  match found.toList with
  | [n] => return n
  | [] => throwError "layout_record: no {base}.{pre}… in the translation"
  | ns => throwError "layout_record: several {base}.{pre}…: {ns}"

/-- `pt.2.2.1`: the place of part `i` among nested pairs. -/
meta def getAt (x : String) : Nat → String
  | 0 => s!"{x}.1"
  | i + 1 => getAt s!"{x}.2" i

/-- Nested pairs `x` with part `i` replaced by `p`. -/
meta def putAt (x : String) : Nat → String
  | 0 => s!"(p, {x}.2)"
  | i + 1 => s!"({x}.1, {putAt s!"{x}.2" i})"

meta def joinSep (sep : String) (xs : List String) : String := sep.intercalate xs

/-- `(a, (b, ()))` from `[a, b]`. -/
meta def nest (xs : List String) : String := xs.foldr (fun s acc => s!"({s}, {acc})") "()"

/-- `(a + (b + 0))` from `[a, b]`. -/
meta def nest' (xs : List String) : String := xs.foldr (fun s acc => s!"({s} + {acc})") "0"

/-- `_ | _ | … | i`: `n` places, then the rest. -/
meta def places (n : Nat) (rest : String) : String :=
  joinSep " | " ((List.replicate n "_") ++ [rest])

/-- `[(0, a), (1, b), …]`. -/
meta def indexed {α : Type} (xs : List α) : List (Nat × α) := (List.range xs.length).zip xs

/-- One field as the command sees it: its name, kind, rules, and where it
starts. -/
meta structure Item where
  ident : String
  kind : Kind
  rules : List (String × String)
  offset : Nat

/-- The record names the command needs. -/
meta structure Names where
  base : String
  T : String
  E : String
  FI : String
  LI : String
  WI : String
  PI : String
  FF : String
  hc : String
  conv : String
  R : String

/-- The field definitions. -/
meta def fieldCommands (N : Names) (items : List Item) : List String :=
  let names := items.map (·.ident)
  let binds := joinSep " " (names.map fun x => s!"let {x} := s.{x};")
  let ruleOf (it : Item) : String :=
    match it.rules with
    | [] => "(fun _ => none)"
    | rs =>
      let body := rs.foldr (fun (c, e) acc => s!"(if {c} then {acc} else some ({e} : {N.E}))") "none"
      s!"(fun s => {binds} {body})"
  (indexed items).map fun (i, it) =>
    let pre := if it.kind.number then s!"{it.kind.builder} ({N.FF}) ({N.conv})" else it.kind.builder
    s!"def field.{it.ident} : Field {N.E} Seen Parts :=\n  CodecMeaning.Parts.{pre} (fun s v => \{ s with {it.ident} := v }) {ruleOf it}\n    (fun pt => {getAt "pt" i}) (fun pt p => {putAt "pt" i})"

/-- The commands the record's proof consists of. -/
meta def generate (N : Names) (items : List Item) : List String :=
  let b := N.base
  let T := N.T
  let E := N.E
  let FI := N.FI
  let LI := N.LI
  let WI := N.WI
  let PI := N.PI
  let R := N.R
  let n := items.length
  let names := items.map (·.ident)
  let fieldDefs := joinSep ", " (names.map (s!"field.{·}"))
  let builders := joinSep ", " ((items.map fun it =>
    if it.kind.number then it.kind.builder else "arrayField").eraseDups.map
    (s!"CodecMeaning.Parts.{·}"))
  let simpFields := s!"{fieldDefs}, {builders}"
  let total := items.foldl (fun a it => a + it.kind.width) 0
  let ats := joinSep ", " ((List.range n).map fun i =>
    s!"at_place a {i}#isize {i} (by simp) (by omega)")
  let lens := "⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩"
  let lawOf (it : Item) : String :=
    if it.kind.number then s!"  · exact CodecMeaning.Parts.{it.kind.laws} _ _ ({N.hc}) _ _ _ _ _ {lens}"
    else s!"  · exact CodecMeaning.Parts.array_laws _ _ _ _ _ _ {lens}"
  let cases := s!"rcases i with {places n "i"} <;> simp [fields] at hf <;> subst hf"
  let firstIdent := (items.map (·.ident)).headD ""
  let firstStart := (items.map (·.kind.startDef)).headD ""
  let firstStop := (items.map (·.kind.stop)).headD ""
  let firstNext := (items.map (·.kind.next)).headD ""
  let starts := nest (items.map (·.kind.start))
  let parsers := joinSep ", " (items.map (·.kind.parser)).eraseDups
  let empties := nest (names.map fun x => s!"({LI}.EMPTY).{x}")
  let sizes := (items.map fun it => it.kind.size.replace "#" s!"({LI}.EMPTY).{it.ident}").foldr
    (fun s acc => s!"(wires_pair_size _ _ _ _ _ _ {s} {acc})") "wires_unit_size"
  let vnames := (List.range n).map (s!"v{·}")
  let tupleV := nest vnames
  let tupleP := vnames.foldr (fun s acc => s!"⟨{s}, {acc}⟩") "⟨⟩"
  let gives := (indexed items).map fun (i, it) =>
      let at_ := if i == 0 then "0#usize" else s!"a{i}"
      s!"pair_read_gives _ _ {it.kind.readSound} (fun _ _ => rfl) bytes {at_} _ fun a{i+1} =>"
  let givesChain := joinSep "\n      " gives ++ s!"\n      tuple_read_gives bytes a{n}"
  let witness := joinSep ", " ((List.range n).map fun i => s!"n{i}, a{i+1}, h{i}, e{i}")
  let hs := joinSep " " ((List.range n).map (s!"h{·}"))
  let sums (k : Nat) : String := joinSep " + " ((List.range (k+1)).map (s!"n{·}.val"))
  let posFacts := joinSep "\n  " ((List.range n).map fun i =>
    if i == 0 then "have p1 : a1.val = n0.val := by simp at e0; omega"
    else s!"have p{i+1} : a{i+1}.val = {sums i} := by omega")
  let totalSum := nest' ((List.range n).map (s!"n{·}.val"))
  let ruleNames (i : Nat) (it : Item) : List String :=
    (List.range it.rules.length).map (s!"r{i}_{·}")
  let ruleGives := joinSep "\n  " ((indexed items).flatMap fun (i, it) =>
    (ruleNames i it).map (s!"refine gives_ite (fun {·} => ?_)"))
  let readStep (i : Nat) (it : Item) : String :=
    let hrule := if it.rules.isEmpty then "rfl"
      else s!"(by simp [{simpFields}] <;> first | rfl | scalar_tac)"
    let hp := if i == 0 then ", show (0#usize : Usize).val = 0 from rfl" else ""
    s!"refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl) v{i} n{i}.val ?_ {hrule} _ _ ?_\n  · simpa only [{simpFields}{hp}, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h{i}"
  let readSteps := joinSep "\n  " ((indexed items).map fun (i, it) => readStep i it)
  let values := joinSep ", " ((indexed names).map fun (i, x) => s!"{x} := v{i}")
  let numbers := items.filter (·.kind.number)
  let bounds := joinSep "\n  " (numbers.map fun it =>
    let o := it.offset
    let w := it.kind.width
    let m := 256 ^ w
    let x := s!"beNat ((l.drop {o}).take {w})"
    s!"have m{o} : {x} < {m} := by\n    have h := beNat_lt ((l.drop {o}).take {w})\n    have h3 := Nat.pow_le_pow_right (show 0 < 256 by omega) (show ((l.drop {o}).take {w}).length ≤ {w} by simp)\n    simp only [Nat.reducePow] at h3\n    omega\n  have k{o} : {x} ≤ {m - 1} := by omega\n  have mm{o} : {x} % {m} = {x} := Nat.mod_eq_of_lt m{o}{if o == 0 then s!"\n  simp only [List.drop_zero] at m{o} k{o} mm{o}" else ""}")
  let ms := joinSep "" (numbers.map fun it => s!", m{it.offset}, k{it.offset}, mm{it.offset}")
  let ends := items.map (fun it => it.offset + it.kind.width)
  let shifts := joinSep "" (items.map fun it =>
    s!", show ({it.kind.width} ≤ l.length - {it.offset} ↔ {it.offset + it.kind.width} ≤ l.length) by omega")
  let close (cs : List String) (short : Bool) : String :=
    let cs := joinSep "" (cs.map (s!", {·}"))
    let hlen := if short then "(have hlen : l.length ≤ Usize.max := by omega\n     " else "("
    s!"{hlen}simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered, {simpFields}, uintReads, arrayReads, after, capped, endWith, endRest, uintFlaw, value, refusals, uintOf_val, -List.drop_one, hm, he{if short then ", hlen" else ""}{cs}{ms}{shifts}] <;>\n       (try split_ifs) <;> (try simp_all [-List.drop_one]) <;> first | rfl | omega)"
  let cname (k : Nat) := s!"c{k}"
  let splits := joinSep "\n  " ((indexed ends).map fun (k, e) =>
    s!"by_cases c{k} : {e} ≤ l.length\n  swap\n  · {close ((List.range (k+1)).map cname) true}")
  -- The emitter: each field's bytes in order, once every rule holds.
  let emitterOf (it : Item) : String :=
    if !it.kind.number then "array_emitter"
    else match it.kind.width with
      | 1 => "u8_emitter" | 2 => "int16_be_emitter" | 4 => "int32_be_emitter"
      | _ => "int64_be_emitter"
  let bytesOf (it : Item) : String :=
    if it.kind.number then s!"beBytes {it.kind.width} v.{it.ident}.val" else s!"v.{it.ident}.val"
  let written := (items.map bytesOf).reverse |>.foldl (fun acc s =>
    if acc == "" then s else s!"{s} ++ ({acc})") ""
  let vbinds := joinSep " " (names.map fun x => s!"let {x} := v.{x};")
  let outcome := (items.flatMap (·.rules)).foldr
    (fun (c, e) acc => s!"(if {c} then {acc} else .Err ({e} : {E}))") s!"(.Ok ({written}))"
  let chain := (items.reverse.foldl (fun acc it =>
    let lem := s!"({emitterOf it} v.{it.ident} bytes)"
    if acc == "" then s!"(emits_last ({N.FF}) ({N.conv}) ({N.hc}) _ v.{it.ident} bytes _ {lem})"
    else s!"(emits_cons ({N.FF}) ({N.conv}) ({N.hc}) _ _ v.{it.ident} _ bytes _ _ {lem}\n      {acc})") "")
  let emitClose := if (items.flatMap (·.rules)).isEmpty then "simpa using hc"
    else "split_ifs <;> simp_all [EmitsAs]"
  let cmds :=
  [ s!"abbrev Seen := {T}.CODEC.Seen",
    s!"abbrev Parts := {T}.CODEC.Parts",
    s!"/-- The struct's own refusals, through its `From<Flaw>`. -/\ndef refusals : Refusals {E} := Refusals.of ({N.conv})" ]
  ++ fieldCommands N items ++
  [ s!"/-- The struct's fields, in order. -/\ndef fields : List (Field {E} Seen Parts) := [{fieldDefs}]",
    s!"/-- No field read: the code's `NOTHING`. -/\ndef nothing : Seen := {FI}.NOTHING",
    s!"/-- The struct the fields make. -/\ndef value (s : Seen) : {T} := \{ {joinSep ", " (names.map fun x => s!"{x} := s.{x}")} }",
    s!"theorem laws_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f) :\n    f.Laws refusals := by\n  {cases}\n{joinSep "\n" (items.map lawOf)}",
    s!"theorem settle_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f)\n    (R : layout.Record {T} {E} Seen Parts) (ending : Bool) (ha : R.at.val = i) :\n    {FI}.settle_field R ending = settleAt f refusals R ending := by\n  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R\n  simp only at ha\n  {cases} <;>\n    simp [{FI}.settle_field, settleAt, {simpFields}, Role.boundary, moved, lift, ha, {ats}] <;>\n    apply congrArg (Std.bind _) <;> funext x <;> obtain ⟨r, p⟩ := x <;>\n    rcases r with (_ | v) | e <;> simp [uintOf_self] <;> (try split) <;> simp_all",
    s!"theorem full_at_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f)\n    (pt : Parts) (a : Usize) (ha : a.val = i) :\n    ({FI}).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by\n  show {PI}.full_at pt a = _\n  unfold {PI}.full_at\n  revert a\n  {cases} <;>\n    repeat' first | exact full_at_here _ _ _ _ _ rfl | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |\n      apply full_at_there",
    s!"theorem byte_at_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f)\n    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :\n    ({FI}).PartsInst.byte_at pt a x =\n      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by\n  show {PI}.byte_at pt a x = _\n  unfold {PI}.byte_at\n  simp only [Std.bind_pure]\n  revert a\n  {cases} <;>\n    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) |\n      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply byte_at_there",
    s!"theorem run_at_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f)\n    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :\n    ({FI}).PartsInst.run_at pt a bytes used limit =\n      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)\n        (fun np => ok (np.1, f.put pt np.2)) := by\n  show {PI}.run_at pt a bytes used limit = _\n  unfold {PI}.run_at\n  rw [bind_pair_ok]\n  change _ = Std.bind _ (runOk _)\n  revert a\n  {cases} <;>\n    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) |\n      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply run_at_there",
    s!"theorem later_eq (i : Nat) (f : Field {E} Seen Parts) (j : Nat) (g : Field {E} Seen Parts)\n    (hf : fields[i]? = some f) (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :\n    g.get (f.put pt p) = g.get pt := by\n  {cases} <;>\n    rcases j with {places n "j"} <;> simp [fields] at hg <;> first | omega | (subst hg; rfl)",
    s!"theorem {b}_done : ({FI}).DONE = ok {n}#usize := by\n  simp [{FI}.DONE, lift]\n  rfl",
    s!"theorem {b}_covered : ({FI}).COVERED = ok 0#u64 := by\n  simp [{FI}.COVERED, lift, zero_shl_u32]",
    s!"theorem {b}_parts : ({FI}).parts = ok ({starts} : Parts) := by\n  simp [{FI}.parts, {parsers}, parse.Uint.new, parse.ReadArray.new, CodecMeaning.Parts.uintStart, CodecMeaning.Parts.arrayStart]",
    s!"theorem first_nothing (f : Field {E} Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)\n    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :\n    ∃ p4, f.parser.next p3 = ok (none, p4) := by\n  simp [fields] at hf\n  subst hf\n  simp [Field.parser, layoutParser, field.{firstIdent}, {builders}, {firstStart}, {firstStop}] at hs\n  obtain ⟨_, hp⟩ := Prod.mk.inj hs\n  subst hp\n  simp [Field.parser, layoutParser, field.{firstIdent}, {builders}, {firstNext}, core.option.Option.take] at hn ⊢\n  obtain ⟨_, hp⟩ := Prod.mk.inj hn\n  subst hp\n  simp",
    s!"/-- The struct's `Shape`: its field list and the code `layout!` wrote for it. -/\ntheorem {b}_shape : Shape {WI} fields value refusals nothing where\n  fields := laws_eq\n  nonempty := by simp [fields]\n  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl\n  first_nothing := first_nothing\n  done := ⟨{n}#usize, {b}_done, rfl⟩\n  covered := ⟨0#u64, {b}_covered, covered_none (fun i f hf => by\n    {cases} <;> rfl)⟩\n  nothing := rfl\n  parts := ⟨_, {b}_parts, fun i f hf => by\n    {cases} <;> rfl⟩\n  later := later_eq\n  full_at := full_at_eq\n  byte_at := byte_at_eq\n  run_at := run_at_eq\n  settle := settle_eq\n  value := fun _ => rfl\n  long := rfl",
    s!"theorem reads_eq (l : Bytes) : recordReads value refusals fields nothing l = {R} l := by\n  have hT : {total} ≤ Usize.max := by scalar_tac\n  have hm : ∀ k, k ≤ {total} → k ≤ Usize.max := fun _ _ => by omega\n  {bounds}\n  by_cases he : l = []\n  · subst he\n    simp [{R}, recordReads, fields, readFields_plain, Role.covered, {simpFields}, uintReads, arrayReads, capped, endWith, endRest, -List.drop_one]\n  unfold recordReads {R}\n  {splits}\n  {close ((List.range n).map cname) false}",
    s!"/-- From its parser's start, the struct reads `{R}`, on every input. -/\ntheorem {b}_reads (s : layout.Record {T} {E} Seen Parts)\n    (hs : ({LI}).parser = ok s) :\n    (layoutParser {LI}).ReadsFrom s {R} := by\n  have h := record_reads {WI} fields value refusals nothing {b}_shape s hs\n  rw [show recordReads value refusals fields nothing = {R} from funext reads_eq] at h\n  exact h",
    s!"/-- What `Layout::emitter` gives: every field's bytes in order once every rule\nholds, else the first rule's refusal. -/\ntheorem {b}_emits (v : {T}) (bytes : Slice U8) :\n    EmitsAs ({LI}).emitEmitInst ({LI}.emitter v bytes) ({vbinds} {outcome}) := by\n  have hc := {chain}\n  simp only [mapRefusal, thenOutcome] at hc\n  show EmitsAs _ ({LI}.emitter v bytes) _\n  unfold {LI}.emitter\n  simp only [{WI}.values, bind_ok]\n  {emitClose}",
    s!"theorem {b}_opens : {WI}.OPENS = ok 0#u64 := by\n  simp [{WI}.OPENS, lift, zero_shl_u32]",
    s!"/-- `Layout::read` for the struct gives only what its spec reads. -/\ntheorem {b}_read_sound : ReadSound ({LI}).read {R} := by\n  apply Gives.sound\n  intro bytes\n  show Gives ({LI}.read bytes) _\n  unfold {LI}.read\n  rw [{b}_opens, bind_ok]\n  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]\n  have hsz := record_size_of {WI} {LI}.EMPTY {empties} _ rfl\n    {sizes}\n  rw [show {LI}.size {LI}.EMPTY = layout.record_size {WI} {LI}.EMPTY from rfl, hsz, bind_ok]\n  split\n  · exact gives_none _\n  refine gives_bind\n    ({givesChain})\n    (gives_none _) ?_\n  rintro ⟨{tupleP}, e⟩ ⟨{witness}, he⟩\n  simp only at he {hs}\n  {ruleGives}\n  change Gives (Std.bind ({WI}.from_values {tupleV}) fun _ => _) _\n  rw [show {WI}.from_values {tupleV} = ok (\{ {values} } : {T}) from rfl, bind_ok]\n  refine ⟨some ((\{ {values} } : {T}), e), rfl, ?_⟩\n  rintro w hw\n  simp only [Option.some.injEq] at hw\n  subst hw\n  rw [← reads_eq]\n  {posFacts}\n  have total : e.val = {totalSum} := by subst he; omega\n  {joinSep "\n  " ((List.range n).drop 1 |>.map fun i => s!"rw [p{i}] at h{i}")}\n  rw [total]\n  apply recordReads_last _ _ _ _ _ _ _ (by scalar_tac)\n  unfold fields\n  {readSteps}\n  simp [readFields_nil, value, {simpFields}]" ]
  cmds.map fun c =>
    s!"open Aeneas Aeneas.Std Result fictionet_codec CodecInputProofs Wire CodecMeaning CodecMeaning.Parts in\nset_option linter.unusedSimpArgs false in\nset_option linter.unnecessarySeqFocus false in\n{c}"

@[command_elab layoutRecord]
meta def elabLayoutRecord : CommandElab := fun stx => do
  match stx with
  | `(layout_record $b:ident : $ty:ident $[else $err:ident ($conv:term)]? reads $R:ident { $fs* }) => do
    let tyName ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo ty
    let (E, FF, hc, conv) ← match err, conv with
      | some e, some c => do
        let eName ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo e
        pure (toString eName, s!"{eName}.Insts.CoreConvertFromFlaw", "fun _ => rfl", textOf c)
      | _, _ => pure ("fictionet_codec.error.Flaw", "core.convert.FromSame error.Flaw",
          "from_same _", "id")
    let FI ← instOf tyName "Fictionet_codecLayoutFields"
    let LI ← instOf tyName "Fictionet_codecLayoutLayoutA"
    let WI ← instOf tyName "Fictionet_codecLayoutWrites"
    let PI := s!"{tyName}.CODEC.Parts.Insts.Fictionet_codecLayoutParts"
    let mut items : Array Item := #[]
    let mut offset := 0
    for f in fs do
      match f with
      | `(layoutField| $nm:ident : $w:layoutWire $rs:layoutRule* ,) =>
        let kind ← kindOf w
        let rules ← rs.toList.mapM fun r => match r with
          | `(layoutRule| where { $c:term, else $e:term }) => pure (textOf c, textOf e)
          | _ => throwErrorAt r "layout_record: a rule is `where \{ condition, else refusal }`"
        items := items.push { ident := nm.getId.toString, kind := kind, rules := rules, offset := offset }
        offset := offset + kind.width
      | _ => throwErrorAt f "layout_record: a field is `name: wire,`"
    if items.isEmpty then throwError "layout_record: a record has at least one field"
    let N : Names := ⟨b.getId.toString, toString tyName, E, toString FI, toString LI,
      toString WI, PI, FF, hc, conv, R.getId.toString⟩
    -- `HeaderLayout` (from `header`) names the struct's `Layout` for the rest
    -- of the section, as the record's own theorems say it.
    let base := b.getId.toString
    let layoutNote := s!"local notation \"{base.capitalize}Layout\" => {LI}"
    for c in layoutNote :: generate N items.toList do
      match Parser.runParserCategory (← getEnv) `command c with
      | .ok cmd =>
        -- Errors point into the generated text, which is shown with them.
        let errors := fun (log : MessageLog) => (log.toList.filter (·.severity == .error)).length
        let before := errors (← get).messages
        let label := s!"<layout_record {b.getId}>"
        let trees := (← getInfoState).trees
        withReader (fun ctx => { ctx with fileName := label, fileMap := FileMap.ofString c }) <|
          elabCommand cmd
        -- The generated tactics are uniform for every record; the linters that
        -- read the info trees judge hand-written proofs, not these.
        modifyInfoState fun s => { s with trees := trees }
        if errors (← get).messages > before then
          logInfo m!"layout_record wrote:\n{c}"
      | .error e => throwError "layout_record: generated text does not parse: {e}\n{c}"
  | _ => throwUnsupportedSyntax

end CodecMeaning.Command
