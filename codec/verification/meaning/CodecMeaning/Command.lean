module

public import CodecMeaning.Kinds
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

Each field becomes a `Field` from `CodecMeaning.Parts` or
`CodecMeaning.Kinds`, whose kinds' laws are proved there once. The command
then proves, by the same tactics for every record:

- `laws_eq`, `settle_eq`, `full_at_eq`, `byte_at_eq`, `run_at_eq`,
  `later_eq` and `first_nothing`, and with them `<name>_shape`, the
  record's `Shape`;
- `<name>_reads`, what the translated parser reads: the spec after
  `reads`, through `reads_eq`, or else `<name>Reads`, the record theorem's
  verdict for the field list, for a file to join to its own spec;
- `<name>_read_sound`, that `Layout::read`, straight from a slice, gives
  only what the parser reads;
- `<name>_emits`, what `Layout::emitter` gives.

A struct without `else` has `Flaw` as its error; with it, the term in
parentheses is what its `From<Flaw>` makes of a flaw. A rule is a Lean
condition on the fields, each named as in the struct, and the refusal when
it fails. The field kinds are `u8`, `u16`, `u32` and `u64` in either byte
order, `[u8; N]`, `bytes` and `bytes(u8)` and `bytes(u16 be)`, none of them
covered by a length. A `reads` spec is proved only for a struct of
fixed-size fields; a struct with spans reads `<name>Reads`. -/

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
syntax ident "(" ident (ident)? ")" : layoutWire

/-- A field's rule: the condition that holds, else the refusal. -/
declare_syntax_cat layoutRule
syntax " where " "{" term ", " "else " term "}" : layoutRule

/-- One field: its name, its wire type, its rules. -/
declare_syntax_cat layoutField
syntax ident " : " layoutWire (layoutRule)* "," : layoutField

/-- The record command: see the module comment. `reads` is not a keyword, so
files that import the command keep it as a name. -/
syntax (name := layoutRecord) "layout_record " ident " : " ident
  (" else " ident " (" term ")")? (&"reads" ident)? " {" layoutField* "}" : command

/-- What the command needs of a field kind: its `Field` given the struct's
`From<Flaw>` and conversion, the definitions that unfold it, its laws given
the conversion's fact and the place's lens, its slice read's theorem (none
when `Layout::read` gives nothing), what its part's parser starts as and the
names that compute it, its empty value's size, the names its first-field
facts unfold, its width when fixed, its byte order, whether its value is a
number, and its emitter's theorem and outcome for a value. -/
meta structure Kind where
  field : String → String → String
  unfold : List String
  laws : String → String → String
  read : Option String
  parsers : List String
  start : String
  size : String
  first : List String
  width : Option Nat
  wire : String
  number : Bool
  emitter : String → String
  writes : String → Option String
  outcome : String → String

/-- A number field: the builder and laws in `CodecMeaning.Parts`, its slice
read, its layout's parser, its part's start, its size lemma, the names its
start unfolds, its width, byte order and emitter. -/
meta def numberKind (builder laws read parser start size startDef : String) (width : Nat)
    (wire emitter : String) : Kind :=
  { field := fun FF conv => s!"CodecMeaning.Parts.{builder} ({FF}) ({conv})",
    unfold := [s!"CodecMeaning.Parts.{builder}", "CodecMeaning.Parts.intField"],
    laws := fun hc lens => s!"CodecMeaning.Parts.{laws} _ _ ({hc}) _ _ _ _ _ {lens}",
    read := some read, parsers := [parser, "parse.Uint.new"], start := start, size := size,
    first := [startDef, "parse.Uint.Insts.Fictionet_codecParseParseTUintError.end",
      "parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next"],
    width := some width, wire := wire, number := true,
    emitter := fun v => s!"({emitter} {v} bytes)",
    writes := fun v => some s!"{if wire == "leNat" then "leBytes" else "beBytes"} {width} {v}.val",
    outcome := fun _ => "" }

/-- A span field: its builder and laws in `CodecMeaning.Parts`, what its
parser starts as and the lemma that says so, its empty size, the names its
first-field facts unfold, and its emitter's theorem and outcome. -/
meta def spanKind (builder laws parser start size : String) (first : List String)
    (emitter : String) (outcome : String → String) : Kind :=
  { field := fun FF conv => s!"CodecMeaning.Parts.{builder} ({FF}) ({conv})",
    unfold := [s!"CodecMeaning.Parts.{builder}", "CodecMeaning.Parts.prefixedField"],
    laws := fun hc lens => s!"CodecMeaning.Parts.{laws} _ _ ({hc}) _ _ _ _ _ {lens}",
    read := none, parsers := [parser], start := start, size := size, first := first,
    width := none, wire := "", number := false,
    emitter := fun v => s!"({emitter} bytes {v})", writes := fun _ => none, outcome := outcome }

meta def intLayout (w : Nat) : String :=
  s!"layout.IntU{8 * w}E.Insts.Fictionet_codecLayoutLayoutAU{8 * w}FlawUintEU{8 * w}{w}PutUintE{w}UintError.parser"

/-- The kind a wire word names. -/
meta def kindOf (stx : Syntax) : CommandElabM Kind := do
  match stx with
  | `(layoutWire| $a:ident $[$o:ident]?) =>
    match a.getId.toString, o.map (·.getId.toString) with
    | "u8", none =>
      return numberKind "u8Field" "u8_laws" "u8_read_sound"
        "U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser"
        "CodecMeaning.Parts.uintStart U8 1#usize" "(u8_size #).1" "CodecMeaning.Parts.uintStart" 1
        "beNat" "u8_emitter"
    | "u16", some "be" =>
      return numberKind "u16Field" "u16_laws" "u16_be_read_sound" (intLayout 2)
        "CodecMeaning.Parts.uintStart U16 2#usize" "(int16_size _ _)" "CodecMeaning.Parts.uintStart" 2
        "beNat" "int16_be_emitter"
    | "u32", some "be" =>
      return numberKind "u32Field" "u32_laws" "u32_be_read_sound" (intLayout 4)
        "CodecMeaning.Parts.uintStart U32 4#usize" "(int32_size _ _)" "CodecMeaning.Parts.uintStart" 4
        "beNat" "int32_be_emitter"
    | "u64", some "be" =>
      return numberKind "u64Field" "u64_laws" "u64_be_read_sound" (intLayout 8)
        "CodecMeaning.Parts.intStart parse.Be U64 8#usize" "(int64_size _ _)"
        "CodecMeaning.Parts.intStart" 8 "beNat" "int64_be_emitter"
    | "u16", some "le" =>
      return numberKind "u16LeField" "u16_le_laws" "u16_le_read_sound" (intLayout 2)
        "CodecMeaning.Parts.intStart parse.Le U16 2#usize" "(int16_size _ _)"
        "CodecMeaning.Parts.intStart" 2 "leNat" "int16_le_emitter"
    | "u32", some "le" =>
      return numberKind "u32LeField" "u32_le_laws" "u32_le_read_sound" (intLayout 4)
        "CodecMeaning.Parts.intStart parse.Le U32 4#usize" "(int32_size _ _)"
        "CodecMeaning.Parts.intStart" 4 "leNat" "int32_le_emitter"
    | "u64", some "le" =>
      return numberKind "u64LeField" "u64_le_laws" "u64_le_read_sound" (intLayout 8)
        "CodecMeaning.Parts.intStart parse.Le U64 8#usize" "(int64_size _ _)"
        "CodecMeaning.Parts.intStart" 8 "leNat" "int64_le_emitter"
    | "bytes", none =>
      return spanKind "tailField" "tail_laws"
        "layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw.parser"
        "CodecMeaning.Parts.tailStart" "(CodecMeaning.Parts.tail_size #)"
        ["CodecMeaning.Parts.tailStart", "layout.Tail.Insts.Fictionet_codecParseParseSpanFlaw.end",
          "layout.Tail.Insts.Fictionet_coreSourceResultFedSpanFlaw.next"]
        "CodecMeaning.Parts.to_end_emitter" (fun v => s!"CodecMeaning.Parts.spanWrites {v} bytes.val")
    | x, y => throwErrorAt stx "layout_record: no field kind `{x} {y.getD ""}`"
  | `(layoutWire| $a:ident ( $l:ident $[$o:ident]? )) =>
    unless a.getId == `bytes do throwErrorAt stx "layout_record: `(…)` follows only `bytes`"
    let counted := ["CodecMeaning.Parts.countedStart", "CodecMeaning.Parts.intStart",
      "layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.end",
      "layout.Counted.Insts.Fictionet_coreSourceResultFedSpanFlaw.next", "layout.Counted.settle", "core.option.Option.is_none",
      "parse.Uint.Insts.Fictionet_codecParseParseTUintError.end",
      "parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next"]
    match l.getId.toString, o.map (·.getId.toString) with
    | "u8", none =>
      return spanKind "bytesU8Field" "bytes_u8_laws" "CodecMeaning.Parts.bytes_u8_parser"
        "CodecMeaning.Parts.countedStart (CodecMeaning.Parts.intStart parse.Be U8 1#usize) 1#usize"
        "(CodecMeaning.Parts.bytes_u8_size #)" counted "prefixed_u8_emitter"
        (fun v => s!"prefixedWrites 255 (beBytes 1) {v} bytes.val")
    | "u16", some "be" =>
      return spanKind "bytesU16Field" "bytes_u16_laws" "CodecMeaning.Parts.bytes_u16_parser"
        "CodecMeaning.Parts.countedStart (CodecMeaning.Parts.intStart parse.Be U16 2#usize) 2#usize"
        "(CodecMeaning.Parts.bytes_u16_size #)" counted "prefixed_u16_be_emitter"
        (fun v => s!"prefixedWrites 65535 (beBytes 2) {v} bytes.val")
    | x, y => throwErrorAt stx "layout_record: no field kind `bytes({x} {y.getD ""})`"
  | `(layoutWire| [ $a:ident ; $n:num ]) =>
    unless a.getId == `u8 do throwErrorAt stx "layout_record: arrays are of u8"
    let n := n.getNat
    return { field := fun FF conv => s!"CodecMeaning.Parts.arrayFieldOf ({FF}) ({conv}) {n}#usize",
             unfold := ["CodecMeaning.Parts.arrayFieldOf"],
             laws := fun hc lens => s!"CodecMeaning.Parts.array_laws_of _ _ ({hc}) _ _ _ _ _ _ {lens}",
             read := some s!"(array_read_sound {n}#usize)",
             parsers := ["ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut.parser",
               "parse.ReadArray.new"],
             start := s!"CodecMeaning.Parts.arrayStart {n}#usize", size := "(array_size #).1",
             first := ["CodecMeaning.Parts.arrayStart",
               "parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end",
               "parse.ReadArray.Insts.Fictionet_coreSourceResultFedArrayU8NCut.next"],
             width := some n, wire := "", number := false,
             emitter := fun v => s!"(array_emitter {v} bytes)", writes := fun v => some s!"{v}.val",
             outcome := fun _ => "" }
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
starts when the fields before it are fixed. -/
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
  spec : Option String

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
    s!"def field.{it.ident} : Field {N.E} Seen Parts :=\n  {it.kind.field N.FF N.conv} (fun s v => \{ s with {it.ident} := v }) {ruleOf it}\n    (fun pt => {getAt "pt" i}) (fun pt p => {putAt "pt" i})"

/-- The spec's proof for a struct of fixed fields: every way the input can
stop, by the field it stops in. -/
meta def readsEq (items : List Item) (R simpFields : String) (n : Nat) : String :=
  let width (it : Item) := it.kind.width.getD 0
  let total := items.foldl (fun a it => a + width it) 0
  let numbers := items.filter (·.kind.number)
  let bounds := joinSep "\n  " (numbers.map fun it =>
    let o := it.offset
    let w := width it
    let m := 256 ^ w
    let x := s!"{it.kind.wire} ((l.drop {o}).take {w})"
    s!"have m{o} : {x} < {m} := by\n    have h := {it.kind.wire}_lt ((l.drop {o}).take {w})\n    have h3 := Nat.pow_le_pow_right (show 0 < 256 by omega) (show ((l.drop {o}).take {w}).length ≤ {w} by simp)\n    simp only [Nat.reducePow] at h3\n    omega\n  have k{o} : {x} ≤ {m - 1} := by omega\n  have mm{o} : {x} % {m} = {x} := Nat.mod_eq_of_lt m{o}{if o == 0 then s!"\n  simp only [List.drop_zero] at m{o} k{o} mm{o}" else ""}")
  let ms := joinSep "" (numbers.map fun it => s!", m{it.offset}, k{it.offset}, mm{it.offset}")
  let ends := items.map (fun it => it.offset + width it)
  let shifts := joinSep "" (items.map fun it =>
    s!", show ({width it} ≤ l.length - {it.offset} ↔ {it.offset + width it} ≤ l.length) by omega")
  let close (cs : List String) (short : Bool) : String :=
    let cs := joinSep "" (cs.map (s!", {·}"))
    let hlen := if short then "(have hlen : l.length ≤ Usize.max := by omega\n     " else "("
    s!"{hlen}simp [fields, readFields_nil, readFields_plain, Field.settle_plain, Role.covered, {simpFields}, uintReads, arrayReads, after, capped, endWith, endRest, uintFlaw, value, refusals, uintOf_val, -List.drop_one, hm, he{if short then ", hlen" else ""}{cs}{ms}{shifts}] <;>\n       (try split_ifs) <;> (try simp_all [-List.drop_one]) <;> first | rfl | omega)"
  let cname (k : Nat) := s!"c{k}"
  let splits := joinSep "\n  " ((indexed ends).map fun (k, e) =>
    s!"by_cases c{k} : {e} ≤ l.length\n  swap\n  · {close ((List.range (k+1)).map cname) true}")
  s!"theorem reads_eq (l : Bytes) : recordReads value refusals fields nothing l = {R} l := by\n  have hT : {total} ≤ Usize.max := by scalar_tac\n  have hm : ∀ k, k ≤ {total} → k ≤ Usize.max := fun _ _ => by omega\n  {bounds}\n  by_cases he : l = []\n  · subst he\n    simp [{R}, recordReads, fields, readFields_plain, Role.covered, {simpFields}, uintReads, arrayReads, capped, endWith, endRest, -List.drop_one]\n  unfold recordReads {R}\n  {splits}\n  {close ((List.range n).map cname) false}"

/-- The commands the record's proof consists of. -/
meta def generate (N : Names) (items : List Item) : List String :=
  let b := N.base
  let T := N.T
  let E := N.E
  let FI := N.FI
  let LI := N.LI
  let WI := N.WI
  let PI := N.PI
  let R := N.spec.getD s!"{b}Reads"
  let n := items.length
  let names := items.map (·.ident)
  let fixed := items.all (·.kind.read.isSome)
  let fieldDefs := joinSep ", " (names.map (s!"field.{·}"))
  let simpFields := joinSep ", " (names.map (s!"field.{·}") ++ (items.flatMap (·.kind.unfold)).eraseDups)
  let ats := joinSep ", " ((List.range n).map fun i =>
    s!"at_place a {i}#isize {i} (by simp) (by omega)")
  let lens := "⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩"
  let lawOf (it : Item) : String := s!"  · exact {it.kind.laws N.hc lens}"
  let cases := s!"rcases i with {places n "i"} <;> simp [fields] at hf <;> subst hf"
  let firstIdent := (items.map (·.ident)).headD ""
  let first := match items with
    | it :: _ => joinSep ", " it.kind.first
    | [] => ""
  let starts := nest (items.map (·.kind.start))
  let parsers := joinSep ", " (items.flatMap (·.kind.parsers)).eraseDups
  let empties := nest (names.map fun x => s!"({LI}.EMPTY).{x}")
  let sizes := (items.map fun it => it.kind.size.replace "#" s!"({LI}.EMPTY).{it.ident}").foldr
    (fun s acc => s!"(wires_pair_size _ _ _ _ _ _ {s} {acc})") "wires_unit_size"
  let vnames := (List.range n).map (s!"v{·}")
  let tupleV := nest vnames
  let tupleP := vnames.foldr (fun s acc => s!"⟨{s}, {acc}⟩") "⟨⟩"
  -- The slice read: each fixed field's read in turn; a field with no slice
  -- read ends it, giving nothing.
  let prefixLen := (items.takeWhile (·.kind.read.isSome)).length
  let gives := (indexed (items.take prefixLen)).map fun (i, it) =>
      let at_ := if i == 0 then "0#usize" else s!"a{i}"
      s!"pair_read_gives _ _ {it.kind.read.getD ""} (fun _ _ => rfl) bytes {at_} _ fun a{i+1} =>"
  let lastAt := if prefixLen == 0 then "0#usize" else s!"a{prefixLen}"
  let givesChain := joinSep "\n      " gives ++
    (if fixed then s!"\n      tuple_read_gives bytes a{n}"
     else s!"\n      CodecMeaning.Parts.pair_read_none _ _ (fun _ => rfl) bytes {lastAt} (fun _ => False)")
  let witness := joinSep ", " ((List.range n).map fun i => s!"n{i}, a{i+1}, h{i}, e{i}")
  let noneWitness := joinSep "" ((List.range prefixLen).map fun i => s!"n{i}, a{i+1}, h{i}, e{i}, ")
  let hs := joinSep " " ((List.range n).map (s!"h{·}"))
  let sums (k : Nat) : String := joinSep " + " ((List.range (k+1)).map (s!"n{·}.val"))
  let posFacts := joinSep "\n  " ((List.range n).map fun i =>
    if i == 0 then "have p1 : a1.val = n0.val := by simp at e0; omega"
    else s!"have p{i+1} : a{i+1}.val = {sums i} := by omega")
  let totalSum := nest' ((List.range n).map (s!"n{·}.val"))
  let ruleNames (i : Nat) (it : Item) : List String :=
    (List.range it.rules.length).map (s!"r{i}_{·}")
  let anyRule := items.any (fun it => !it.rules.isEmpty)
  -- A rule the slice read checks is an `if` or a `match` on the values read;
  -- each way through it ends in nothing or in the struct.
  let ruleSplit := if anyRule then
      "(try change Gives (Std.bind _ _) _)\n  (try change Gives (@ite _ _ _ _ _) _)\n  repeat' first | exact gives_none _ | split_ifs | simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]\n  all_goals\n  "
    else ""
  let ind := if anyRule then "  " else ""
  let _ := ruleNames
  let readStep (i : Nat) (it : Item) : String :=
    let hrule := if it.rules.isEmpty then "rfl"
      else s!"(by simp [{simpFields}] <;> (try simp (disch := first | omega | scalar_tac) only [ite_of, ite_of_not]) <;> first | rfl | simp_all | scalar_tac)"
    let hp := if i == 0 then ", show (0#usize : Usize).val = 0 from rfl" else ""
    s!"refine readFields_plain_last _ _ _ _ _ _ _ _ _ rfl (fun _ _ => rfl) v{i} n{i}.val ?_ {hrule} _ _ ?_\n  · simpa only [{simpFields}{hp}, List.drop_drop, Nat.zero_add, Nat.add_assoc, List.drop_zero] using h{i}"
  let readSteps := joinSep "\n  " ((indexed items).map fun (i, it) => readStep i it)
  let values := joinSep ", " ((indexed names).map fun (i, x) => s!"{x} := v{i}")
  let toSpec := if N.spec.isSome then "rw [← reads_eq]" else s!"unfold {R}"
  let readBody :=
    if fixed then
      let tail := s!"change Gives (Std.bind ({WI}.from_values {tupleV}) fun _ => _) _\n  rw [show {WI}.from_values {tupleV} = ok (\{ {values} } : {T}) from rfl, bind_ok]\n  refine ⟨some ((\{ {values} } : {T}), e), rfl, ?_⟩\n  rintro w hw\n  simp only [Option.some.injEq] at hw\n  subst hw\n  {toSpec}\n  {posFacts}\n  have total : e.val = {totalSum} := by subst he; omega\n  {joinSep "\n  " ((List.range n).drop 1 |>.map fun i => s!"rw [p{i}] at h{i}")}\n  have hn : {totalSum} ≤ Usize.max := by rw [← total]; exact usize_le_max e\n  rw [total]\n  apply recordReads_last _ _ _ _ _ _ _ hn\n  unfold fields\n  {readSteps}\n  simp [readFields_nil, value, {simpFields}]"
      s!"  refine gives_bind\n    ({givesChain})\n    (gives_none _) ?_\n  rintro ⟨{tupleP}, e⟩ ⟨{witness}, he⟩\n  simp only at he {hs}\n  {ruleSplit}{ind}" ++ tail.replace "\n  " ("\n  " ++ ind)
    else
      s!"  refine gives_bind\n    ({givesChain})\n    (gives_none _) ?_\n  rintro _ ⟨{noneWitness}⟨⟩⟩"
  -- The emitter: each field's bytes in order, once every rule holds.
  let vOf (it : Item) := s!"v.{it.ident}"
  let written := (items.map fun it => (it.kind.writes (vOf it)).getD "").reverse |>.foldl
    (fun acc s => if acc == "" then s else s!"{s} ++ ({acc})") ""
  let outcomeOf (it : Item) : String := match it.kind.writes (vOf it) with
    | some w => s!".Ok ({w})"
    | none => it.kind.outcome (vOf it)
  let chained := items.reverse.foldl (fun acc it =>
    if acc == "" then s!"mapRefusal ({N.conv}) ({outcomeOf it})"
    else s!"thenOutcome (mapRefusal ({N.conv}) ({outcomeOf it})) ({acc})") ""
  let vbinds := joinSep " " (names.map fun x => s!"let {x} := v.{x};")
  let emitted := if fixed then s!".Ok ({written})" else s!"({chained})"
  let outcome := (items.flatMap (·.rules)).foldr
    (fun (c, e) acc => s!"(if {c} then {acc} else .Err ({e} : {E}))") emitted
  let chain := (items.reverse.foldl (fun acc it =>
    let lem := it.kind.emitter (vOf it)
    if acc == "" then s!"(emits_last ({N.FF}) ({N.conv}) ({N.hc}) _ v.{it.ident} bytes _ {lem})"
    else s!"(emits_cons ({N.FF}) ({N.conv}) ({N.hc}) _ _ v.{it.ident} _ bytes _ _ {lem}\n      {acc})") "")
  let rules := !(items.flatMap (·.rules)).isEmpty
  let hcSimp := if fixed then "\n  simp only [mapRefusal, thenOutcome] at hc" else ""
  -- Each way through the rules: the code's checks and the statement's agree
  -- by the facts the split gives, up to arithmetic.
  let closeRule := "first\n        | exact hc\n        | ((simp_all [EmitsAs, CodecMeaning.uscalar_mk_val, BitVec.toNat_ofNat]) <;>\n            (simp (disch := first | omega | scalar_tac) only [ite_of, ite_of_not]) <;> exact hc)\n        | (simp_all [EmitsAs, CodecMeaning.uscalar_mk_val, BitVec.toNat_ofNat]; done)\n        | (exfalso; omega)\n        | (exfalso; scalar_tac)"
  let emitClose := if !rules then (if fixed then "simpa using hc" else "exact hc")
    else s!"try simp only [parse.Span.is_empty, bind_ok]\n  (try change EmitsAs _ (Std.bind (@ite _ _ _ _ _) _) _)\n  (try change EmitsAs _ (@ite _ _ _ _ _) _)\n  (try change EmitsAs _ (Std.bind _ _) _)\n  first\n    | (split_ifs <;> {closeRule}) <;> done\n    | ((repeat' first\n          | (split <;> (try simp only [Prod.mk.injEq] at *) <;> (try subst_vars))\n          | simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]) <;>\n        {closeRule}) <;> done"
  let specCmds :=
    match N.spec with
    | some _ => if fixed then [readsEq items R simpFields n] else []
    | none => [s!"/-- What the struct's fields read, one after another: the record theorem's verdict. -/\ndef {R} : Bytes → Verdict {T} {E} := recordReads value refusals fields nothing"]
  let readsProof := if N.spec.isSome
    then s!"  have h := record_reads {WI} fields value refusals nothing {b}_shape s hs\n  rw [show recordReads value refusals fields nothing = {R} from funext reads_eq] at h\n  exact h"
    else s!"  exact record_reads {WI} fields value refusals nothing {b}_shape s hs"
  let cmds :=
  [ s!"abbrev Seen := {T}.CODEC.Seen",
    s!"abbrev Parts := {T}.CODEC.Parts",
    s!"/-- The struct's own refusals, through its `From<Flaw>`. -/\ndef refusals : Refusals {E} := Refusals.of ({N.conv})" ]
  ++ fieldCommands N items ++
  [ s!"/-- The struct's fields, in order. -/\ndef fields : List (Field {E} Seen Parts) := [{fieldDefs}]",
    s!"/-- No field read: the code's `NOTHING`. -/\ndef nothing : Seen := {FI}.NOTHING",
    s!"/-- The struct the fields make. -/\ndef value (s : Seen) : {T} := \{ {joinSep ", " (names.map fun x => s!"{x} := s.{x}")} }",
    s!"theorem laws_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f) :\n    f.Laws refusals := by\n  {cases}\n{joinSep "\n" (items.map lawOf)}",
    s!"theorem settle_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f)\n    (R : layout.Record {T} {E} Seen Parts) (ending : Bool) (ha : R.at.val = i) :\n    {FI}.settle_field R ending = settleAt f refusals R ending := by\n  obtain ⟨a, u, b, lf, sn, pt, o⟩ := R\n  simp only at ha\n  {cases} <;>\n    simp [{FI}.settle_field, settleAt, {simpFields}, Role.boundary, moved, lift, ha, parse.Span.is_empty, {ats}] <;>\n    apply congrArg (Std.bind _) <;> funext x <;> obtain ⟨r, p⟩ := x <;>\n    rcases r with (_ | v) | e <;> simp [uintOf_self, CodecMeaning.uscalar_mk_val, BitVec.toNat_ofNat] <;> (repeat' split) <;>\n    (try simp (disch := first | omega | scalar_tac) only [ite_of, ite_of_not]) <;> (try simp_all [CodecMeaning.uscalar_mk_val, BitVec.toNat_ofNat]) <;> (try rfl) <;> (exfalso; scalar_tac)",
    s!"theorem full_at_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f)\n    (pt : Parts) (a : Usize) (ha : a.val = i) :\n    ({FI}).PartsInst.full_at pt a = f.L.parseBytewiseInst.full (f.get pt) := by\n  show {PI}.full_at pt a = _\n  unfold {PI}.full_at\n  revert a\n  {cases} <;>\n    repeat' first | exact full_at_here _ _ _ _ _ rfl | dsimp only [Pair.Insts.Fictionet_codecLayoutParts] |\n      apply full_at_there",
    s!"theorem byte_at_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f)\n    (pt : Parts) (a : Usize) (x : U8) (ha : a.val = i) :\n    ({FI}).PartsInst.byte_at pt a x =\n      Std.bind (f.L.parseBytewiseInst.byte (f.get pt) x) (fun p => ok (f.put pt p)) := by\n  show {PI}.byte_at pt a x = _\n  unfold {PI}.byte_at\n  simp only [Std.bind_pure]\n  revert a\n  {cases} <;>\n    repeat' first | exact byte_at_here _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) |\n      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply byte_at_there",
    s!"theorem run_at_eq (i : Nat) (f : Field {E} Seen Parts) (hf : fields[i]? = some f)\n    (pt : Parts) (a : Usize) (bytes : Slice U8) (used limit : Usize) (ha : a.val = i) :\n    ({FI}).PartsInst.run_at pt a bytes used limit =\n      Std.bind (layout.run_part f.L.parseBytewiseInst (f.get pt) bytes used limit)\n        (fun np => ok (np.1, f.put pt np.2)) := by\n  show {PI}.run_at pt a bytes used limit = _\n  unfold {PI}.run_at\n  rw [bind_pair_ok]\n  change _ = Std.bind _ (runOk _)\n  revert a\n  {cases} <;>\n    repeat' first | exact run_at_here _ _ _ _ _ _ _ _ (fun _ => rfl) | (intro _; rfl) |\n      dsimp only [Pair.Insts.Fictionet_codecLayoutParts] | apply run_at_there",
    s!"theorem later_eq (i : Nat) (f : Field {E} Seen Parts) (j : Nat) (g : Field {E} Seen Parts)\n    (hf : fields[i]? = some f) (hg : fields[j]? = some g) (hij : i < j) (pt : Parts) (p : f.P) :\n    g.get (f.put pt p) = g.get pt := by\n  {cases} <;>\n    rcases j with {places n "j"} <;> simp [fields] at hg <;> first | omega | (subst hg; rfl)",
    s!"theorem {b}_done : ({FI}).DONE = ok {n}#usize := by\n  simp [{FI}.DONE, lift]\n  rfl",
    s!"theorem {b}_covered : ({FI}).COVERED = ok 0#u64 := by\n  simp [{FI}.COVERED, lift, zero_shl_u32]",
    s!"theorem {b}_parts : ({FI}).parts = ok ({starts} : Parts) := by\n  simp [{FI}.parts, {parsers}, CodecMeaning.Parts.uintStart, CodecMeaning.Parts.arrayStart, CodecMeaning.Parts.intStart, CodecMeaning.Parts.countedStart, CodecMeaning.Parts.tailStart]",
    s!"theorem first_nothing (f : Field {E} Seen Parts) (hf : fields[0]? = some f) (p2 p3 : f.P)\n    (hs : f.parser.stop f.start = ok (.Ok (), p2)) (hn : f.parser.next p2 = ok (none, p3)) :\n    ∃ p4, f.parser.next p3 = ok (none, p4) := by\n  simp [fields] at hf\n  subst hf\n  simp [Field.parser, layoutParser, field.{firstIdent}, {simpFields}, {first}] at hs\n  obtain ⟨_, hp⟩ := Prod.mk.inj hs\n  subst hp\n  simp [Field.parser, layoutParser, field.{firstIdent}, {simpFields}, {first}, core.option.Option.take] at hn ⊢\n  obtain ⟨_, hp⟩ := Prod.mk.inj hn\n  subst hp\n  simp",
    s!"/-- The struct's `Shape`: its field list and the code `layout!` wrote for it. -/\ntheorem {b}_shape : Shape {WI} fields value refusals nothing where\n  fields := laws_eq\n  nonempty := by simp [fields]\n  first_plain := fun f hf => by simp [fields] at hf; subst hf; rfl\n  first_nothing := first_nothing\n  done := ⟨{n}#usize, {b}_done, rfl⟩\n  covered := ⟨0#u64, {b}_covered, covered_none (fun i f hf => by\n    {cases} <;> rfl)⟩\n  nothing := rfl\n  parts := ⟨_, {b}_parts, fun i f hf => by\n    {cases} <;> rfl⟩\n  later := later_eq\n  full_at := full_at_eq\n  byte_at := byte_at_eq\n  run_at := run_at_eq\n  settle := settle_eq\n  value := fun _ => rfl\n  long := rfl" ]
  ++ specCmds ++
  [ s!"/-- From its parser's start, the struct reads `{R}`, on every input. -/\ntheorem {b}_reads (s : layout.Record {T} {E} Seen Parts)\n    (hs : ({LI}).parser = ok s) :\n    (layoutParser {LI}).ReadsFrom s {R} := by\n{readsProof}",
    s!"/-- What `Layout::emitter` gives: every field's bytes in order once every rule\nholds, else the first rule's refusal. -/\ntheorem {b}_emits (v : {T}) (bytes : Slice U8) :\n    EmitsAs ({LI}).emitEmitInst ({LI}.emitter v bytes) ({vbinds} {outcome}) := by\n  have hc := {chain}{hcSimp}\n  show EmitsAs _ ({LI}.emitter v bytes) _\n  unfold {LI}.emitter\n  simp only [{WI}.values, bind_ok]\n  {emitClose}",
    s!"theorem {b}_opens : {WI}.OPENS = ok 0#u64 := by\n  simp [{WI}.OPENS, lift, zero_shl_u32]",
    s!"/-- `Layout::read` for the struct gives only what its parser reads. -/\ntheorem {b}_read_sound : ReadSound ({LI}).read {R} := by\n  apply Gives.sound\n  intro bytes\n  show Gives ({LI}.read bytes) _\n  unfold {LI}.read\n  rw [{b}_opens, bind_ok]\n  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]\n  have hsz := record_size_of {WI} {LI}.EMPTY {empties} _ rfl\n    {sizes}\n  rw [show {LI}.size {LI}.EMPTY = layout.record_size {WI} {LI}.EMPTY from rfl, hsz, bind_ok]\n  split\n  · exact gives_none _\n{readBody}" ]
  cmds.map fun c =>
    s!"open Aeneas Aeneas.Std Result fictionet_codec CodecInputProofs Wire CodecMeaning CodecMeaning.Parts in\nset_option linter.unusedSimpArgs false in\nset_option linter.unnecessarySeqFocus false in\nset_option linter.unusedVariables false in\nset_option maxHeartbeats 1000000 in\n{c}"

@[command_elab layoutRecord]
meta def elabLayoutRecord : CommandElab := fun stx => do
  unless stx.isOfKind ``layoutRecord do throwUnsupportedSyntax
  do
    -- The parts by place: `layout_record b : ty (else err (conv))? (reads R)? { fs }`.
    let b : Ident := ⟨stx[1]⟩
    let ty : Ident := ⟨stx[3]⟩
    let err : Option Ident := if stx[4].getNumArgs == 5 then some ⟨stx[4][1]⟩ else none
    let conv : Option Term := if stx[4].getNumArgs == 5 then some ⟨stx[4][3]⟩ else none
    let R : Option Ident := if stx[5].getNumArgs == 2 then some ⟨stx[5][1]⟩ else none
    let fs := stx[7].getArgs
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
        items := items.push { ident := "«" ++ nm.getId.toString (escape := false) ++ "»", kind := kind, rules := rules, offset := offset }
        offset := offset + kind.width.getD 0
      | _ => throwErrorAt f "layout_record: a field is `name: wire,`"
    if items.isEmpty then throwError "layout_record: a record has at least one field"
    if R.isSome && !(items.all (·.kind.read.isSome)) then
      throwError "layout_record: a `reads` spec is proved only for fixed-size fields; leave it out and join the spec to `{b.getId}Reads`"
    let N : Names := ⟨b.getId.toString, toString tyName, E, toString FI, toString LI,
      toString WI, PI, FF, hc, conv, R.map (·.getId.toString)⟩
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

end CodecMeaning.Command
