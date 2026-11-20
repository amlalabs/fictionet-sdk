module

public import HpackProtoSpec

@[expose] public section

/-! # HPACK decoding contexts and the decoder relation (RFC 7541 sections 2 to 4
and 6; RFC 9113 sections 4.3 and 4.3.1)

The dynamic table, the decoding context, processing a block, `Decodes`,
`DecoderAllowed`, `Exceeds` and `EncoderAllowed`, with the Appendix C checks.
The HTTP/2 engine spec imports them from here (`Http2EngineSpec.Hpack`).
-/

namespace Hpack

/-! ## §2.3.2, §4.3, §4.4 The dynamic table

The dynamic table is a list, newest entry first (§2.3.2: the newest entry is
at the lowest index, the oldest at the highest). Duplicate entries are allowed
and are never an error (§2.3.2). -/

/-- Drop entries from the end, at most `n` times, until the size is at most
`max`. -/
def evictLoop (max : Nat) : Nat → List Field → List Field
  | 0, t => t
  | n + 1, t => if tableSize t ≤ max then t else evictLoop max n t.dropLast

/-- §4.3, §4.4: retain the longest newest-first prefix fitting the capacity.
    The rest consists of the oldest entries. Each visited field is inspected
    once, including its name and value lengths; no remaining table is rescanned.
    The second component counts these octet visits and one entry visit, plus
    the terminal visit. Keeping the count in this operation ties the work
    measure to the result used by `step`. -/
def evictPrefix (max : Nat) : List Field → List Field × Nat
  | [] => ([], 1)
  | f :: fs =>
    let size := entrySize f
    if size ≤ max then
      let (kept, work) := evictPrefix (max - size) fs
      (f :: kept, work + size)
    else ([], size + 1)

/-- §4.3, §4.4: eviction removes only an oldest suffix. -/
def evictTo (max : Nat) (t : List Field) : List Field :=
  (evictPrefix max t).1

/-- §4.3, §4.4: the prefix pass keeps exactly what core's weighted FIFO
keeps, newest first, with the entry size as the weight. The FIFO facts
(order, fit, maximality, removal while over the limit) are core's
`Admission.keepNewest` lemmas. What an oversized insertion does stays here:
HPACK empties the table (`insertEntry`). -/
theorem evictTo_eq_keepNewest (max : Nat) (t : List Field) :
    evictTo max t = Admission.keepNewest entrySize max t := by
  induction t generalizing max with
  | nil => rfl
  | cons f fs ih =>
    rw [Admission.keepNewest_cons, ← ih]
    simp only [evictTo, evictPrefix]
    split <;> rfl

/-- §4.4: adding a new entry. First evict from the end until the table size is
at most `max - entrySize e`, or until the table is empty. Then, if the entry's
size is at most `max`, add it at the beginning; otherwise the table ends up
empty and the entry is not added, which is not an error. -/
def insertEntry (max : Nat) (e : Field) (t : List Field) : List Field :=
  if entrySize e ≤ max then e :: evictTo (max - entrySize e) t else []

/-! ## §2.3.3 The index address space -/

/-- §2.3.3: indices `1 ..= 61` name static table entries; indices above 61
name dynamic table entries, newest first (61 is subtracted to find the
dynamic index). Index 0 and indices above `61 + dynamic length` name nothing;
using them is a decoding error. -/
def lookup (dyn : List Field) (i : Nat) : Option Field :=
  if i = 0 then none else (staticTable ++ dyn)[i - 1]?

/-! ## §2.2, §4.2 Contexts -/

/-- An encoding or decoding context (§2.2). The two sides of a connection
keep matching copies; the request and response contexts are separate.

* `table`: the dynamic table, newest first (§2.3.2).
* `maxSize`: the dynamic table's current maximum size, as last set by a size
  update (§4.2, §6.3).
* `limit`: the maximum the protocol allows (§4.2); in HTTP/2 the last
  acknowledged SETTINGS_HEADER_TABLE_SIZE (§6.3).
* `pendingMin`: when the protocol has lowered `limit` below `maxSize` since
  the last header block, the smallest limit in that interval. The next header
  block must then begin with a size update no larger than it (§4.2 and
  RFC 9113 §4.3.1). -/
structure Ctx where
  table : List Field
  maxSize : Nat
  limit : Nat
  pendingMin : Option Nat
  deriving DecidableEq, Repr

/-- §2.3.2: the dynamic table is initially empty. In HTTP/2 the initial
maximum size and limit are both 4,096 (RFC 9113 §4.3.1). -/
def Ctx.initial (limit : Nat) : Ctx :=
  { table := [], maxSize := limit, limit := limit, pendingMin := none }

/-- §4.2: the protocol changes the maximum it allows (in HTTP/2, when a
SETTINGS_HEADER_TABLE_SIZE change is acknowledged). A change below the
current maximum size obliges the encoder to signal a size update at the
start of the next header block, and the smallest maximum in the interval
must be signaled. -/
def Ctx.setLimit (c : Ctx) (newLimit : Nat) : Ctx :=
  { c with
    limit := newLimit
    pendingMin :=
      if newLimit < c.maxSize then
        some (match c.pendingMin with
              | some m => min m newLimit
              | none => newLimit)
      else c.pendingMin }

/-- §3.2: processing one instruction. Returns the header field it appends to
the header list (none for a size update) and the new context, or `none` for
a decoding error.

* Indexed: the referenced entry is appended (§3.2). An index that names no
  entry is a decoding error (§2.3.3, §6.1).
* Literal: the name is resolved against the table as it is before any
  eviction this instruction causes (§4.4 last paragraph); the field is
  appended; with incremental indexing it is also inserted (§3.2, §4.4).
* Size update: a value above the protocol limit "MUST be treated as a
  decoding error" (§6.3); otherwise the maximum is set and entries are
  evicted (§4.3). -/
def step (c : Ctx) : Rep → Option (Option Decoded × Ctx)
  | .indexed i =>
    (lookup c.table i).map fun f => (some ⟨f, false⟩, c)
  | .literal k n v =>
    let name? : Option Bytes :=
      match n with
      | .index i => (lookup c.table i).map Field.name
      | .literal nm => some nm
    name?.map fun nm =>
      let f : Field := ⟨nm, v⟩
      let c' := if k = .incremental
        then { c with table := insertEntry c.maxSize f c.table } else c
      (some ⟨f, k = .neverIndexed⟩, c')
  | .sizeUpdate m =>
    if m ≤ c.limit then
      some (none, { c with maxSize := m, table := evictTo m c.table })
    else none

/-- §3.2: the instructions are processed in order; the decoded header list is
in block order (§2.1). Any failing instruction makes the block a decoding
error. -/
def run (c : Ctx) : List Rep → Option (List Decoded × Ctx)
  | [] => some ([], c)
  | r :: rs => do
    let (o, c') ← step c r
    let (hs, c'') ← run c' rs
    pure (o.toList ++ hs, c'')

/-- §4.2: size updates occur only at the beginning of a header block, before
any header field representation. -/
def UpdatesFirst (rs : List Rep) : Prop :=
  ∃ us fs, rs = us ++ fs ∧ (∀ r ∈ us, r.isSizeUpdate = true) ∧
    (∀ r ∈ fs, r.isSizeUpdate = false)

/-- §4.2 and RFC 9113 §4.3.1: when a reduction is pending, the block must start
with a size update no larger than the smallest limit since the last block. -/
def PendingMet (c : Ctx) (rs : List Rep) : Prop :=
  match c.pendingMin with
  | none => True
  | some m => ∃ v rest, rs = .sizeUpdate v :: rest ∧ v ≤ m

/-- After a header block the pending requirement is met. -/
def Ctx.endBlock (c : Ctx) : Ctx := { c with pendingMin := none }

/-! ## The decoder -/

/-- `bs` is a header block that decodes, against context `c`, to the header
list `hs`, leaving context `c'`. With `strict`, size updates must all come
first (§4.2). -/
def Decodes (L : Limits) (strict : Bool) (c : Ctx) (bs : Bytes)
    (hs : List Decoded) (c' : Ctx) : Prop :=
  ∃ rs, BlockWire L.policy rs bs ∧ PendingMet c rs ∧
    (strict = true → UpdatesFirst rs) ∧
    ∃ c₁, run c rs = some (hs, c₁) ∧ c' = c₁.endBlock

/-- A decoder may stop at the first representation whose expanded field
    cannot fit. The unexamined suffix has no parsing obligation. The budget
    includes the per-field charge even for an indexed reference. -/
inductive Exceeds (L : Limits) : Nat → Ctx → Bytes → Prop where
  | field {budget ctx bytes rest rep out next} :
      RepWire L.policy rep bytes → step ctx rep = some (some out, next) →
      budget < entrySize out.field → Exceeds L budget ctx (bytes ++ rest)
  | next {budget ctx bytes rest rep out next} :
      RepWire L.policy rep bytes → step ctx rep = some (out, next) →
      out.elim 0 (entrySize ∘ Decoded.field) ≤ budget →
      Exceeds L (budget - out.elim 0 (entrySize ∘ Decoded.field)) next rest →
      Exceeds L budget ctx (bytes ++ rest)

theorem tableSize_le_of_run {L : Limits} {budget : Nat} {ctx next : Ctx}
    {reps : List Rep} {bs : Bytes} {out : List Decoded}
    (wire : BlockWire L.policy reps bs) (ran : run ctx reps = some (out, next))
    (fits : ¬ Exceeds L budget ctx bs) : tableSize (out.map Decoded.field) ≤ budget := by
  induction reps generalizing budget ctx next bs out with
  | nil =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at ran
    simp [← ran.1, tableSize]
  | cons rep reps ih =>
    obtain ⟨bytes, rest, rfl, repWire, restWire⟩ := wire
    simp only [run, Option.bind_eq_bind] at ran
    cases stepped : step ctx rep with
    | none => simp [stepped] at ran
    | some effect =>
      obtain ⟨head, mid⟩ := effect
      cases tail : run mid reps with
      | none => simp [stepped, tail] at ran
      | some effect =>
        obtain ⟨fields, final⟩ := effect
        simp [stepped, tail, pure] at ran
        cases head with
        | none =>
          have h : ¬ Exceeds L budget mid rest := fun h =>
            fits (.next repWire stepped (Nat.zero_le _) (by simpa using h))
          exact ran.1 ▸ ih restWire tail h
        | some field =>
          have room : entrySize field.field ≤ budget := Nat.le_of_not_gt fun large =>
            fits (.field repWire stepped large)
          have h : ¬ Exceeds L (budget - entrySize field.field) mid rest := fun h =>
            fits (.next repWire stepped room h)
          have bound := ih restWire tail h
          rw [← ran.1]
          change entrySize field.field + tableSize (fields.map Decoded.field) ≤ budget
          omega

theorem Decodes.tableSize_le {L : Limits} {strict : Bool} {budget : Nat} {ctx next : Ctx}
    {bs : Bytes} {out : List Decoded} (decodes : Decodes L strict ctx bs out next)
    (fits : ¬ Exceeds L budget ctx bs) : tableSize (out.map Decoded.field) ≤ budget := by
  obtain ⟨_, wire, _, _, _, ran, _⟩ := decodes
  exact tableSize_le_of_run wire ran fits

/-- The result of decoding one header block. -/
inductive Outcome where
  | ok (hs : List Decoded) (c' : Ctx)
  /-- The decoding error (§2.3.3, §5.1, §5.2, §6.1, §6.3); in HTTP/2 a
  connection error of type COMPRESSION_ERROR (RFC 9113 §4.3). -/
  | decodingError

/-- What a decoder may return for header block `bs` in context `c`, given its
implementation limits `L`.

* It may return `ok hs c'` only if `bs` decodes to `hs` and `c'`. A size
  update after a header field breaks the encoder's §4.2 MUST, but RFC 7541
  does not say how a decoder must react, so a decoder may process it.
* It may return `decodingError` only if `bs` does not decode under the strict
  reading. So every block that follows all the rules must be accepted, and
  every block that breaks a decoder rule must be rejected: index 0 or out of
  range (§2.3.3, §6.1), an integer over a limit (§5.1, §7.4), bad Huffman
  padding or EOS (§5.2), a size update over the protocol limit (§6.3), a
  missing size update after a reduction (RFC 9113 §4.3.1), or octets that are
  not a concatenation of representations (§3.1), such as a truncated one.

A block has at most one parse, so `ok` names exactly one result: the first
octet fixes the instruction, the continuation octets of an integer end at the
first octet below 128, a literal's name index is non-zero exactly when the
name is indexed, a string's length fixes its data, and Appendix B is a prefix
code with no all-ones code of 7 bits or fewer, so padding can never be read
as a symbol. This property is stated here, not proved in this file. -/
def DecoderAllowed (L : Limits) (c : Ctx) (bs : Bytes) : Outcome → Prop
  | .ok hs c' => Decodes L false c bs hs c'
  | .decodingError => ¬ ∃ hs c', Decodes L true c bs hs c'

/-- The octets `bs` are a header block an encoder in context `c` may send for
the header list `hs`, leaving context `c'` (which the decoder will also
reach).

* §4.2: any size updates come first. When a reduction is pending, the first
  is no larger than the smallest limit in the interval (`PendingMet`). Every
  size update is at most the protocol limit (§4.2, §6.3; checked by `run`).
  "The final maximum size is always signaled, resulting in at most two
  dynamic table size updates": a block has at most two size updates, the
  smallest maximum of the interval and then the final maximum. The maximum
  the context holds after the block is the last one signaled (`step`), so
  the final maximum is the one both ends then use. A decoder is not told to
  reject a block with more (`DecoderAllowed`).
* §2.1: then one field representation per header field, in list order, each
  decoding to exactly that field.
* §6.2.3, §7.1.3: a field marked never-indexed uses the never-indexed literal.
* §5.1, §5.2: integers may use any valid encoding; strings may be raw or
  Huffman; names may be indexed or literal; any literal form may be used for
  an unmarked field. -/
def EncoderAllowed (c : Ctx) (hs : List Input) (bs : Bytes) (c' : Ctx) :
    Prop :=
  ∃ rs, BlockWire anyInt rs bs ∧ UpdatesFirst rs ∧ PendingMet c rs ∧
    (rs.filter Rep.isSizeUpdate).length ≤ 2 ∧
    ∃ out c₁, run c rs = some (out, c₁) ∧ c' = c₁.endBlock ∧
      out.length = hs.length ∧
      ∀ p ∈ out.zip hs,
        p.1.field = p.2.field ∧ (p.2.neverIndexed = true → p.1.neverIndexed = true)

/-! ## Appendix C checks

These check the definitions above against the RFC's worked examples. -/

/-- C.1.2: 1337 with a 5-bit prefix is `1f 9a 0a`. -/
example : IntWire 5 0 1337 [0x1f, 0x9a, 0x0a] := by decide

/-- C.1.1: 10 with a 5-bit prefix is `0a`. -/
example : IntWire 5 0 10 [0x0a] := by decide

/-- C.4.1: the Huffman encoding of "www.example.com" is
`f1e3 c2e5 f23a 6ba0 ab90 f4ff`. -/
example : HuffDecodes [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab,
    0x90, 0xf4, 0xff] (ascii "www.example.com") :=
  ⟨List.replicate 7 true, by decide, by decide, by decide⟩

/-- C.4.1: the first request with Huffman coding decodes to
`:method: GET`, `:scheme: http`, `:path: /`, `:authority: www.example.com`,
and the dynamic table then holds `:authority: www.example.com` (size 57). -/
example :
    Decodes ⟨fun _ => 1 <<< 20, fun _ => 8⟩ true (Ctx.initial 4096)
      [0x82, 0x86, 0x84, 0x41, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b,
        0xa0, 0xab, 0x90, 0xf4, 0xff]
      [ ⟨⟨ascii ":method", ascii "GET"⟩, false⟩,
        ⟨⟨ascii ":scheme", ascii "http"⟩, false⟩,
        ⟨⟨ascii ":path", ascii "/"⟩, false⟩,
        ⟨⟨ascii ":authority", ascii "www.example.com"⟩, false⟩ ]
      { table := [⟨ascii ":authority", ascii "www.example.com"⟩],
        maxSize := 4096, limit := 4096, pendingMin := none } := by
  refine ⟨[.indexed 2, .indexed 6, .indexed 4,
      .literal .incremental (.index 1) (ascii "www.example.com")], ?_, ?_, ?_, ?_⟩
  · refine ⟨[0x82], _, rfl, ?_, ?_⟩
    · simp only [RepWire, IntIn, Limits.policy]; decide
    refine ⟨[0x86], _, rfl, ?_, ?_⟩
    · simp only [RepWire, IntIn, Limits.policy]; decide
    refine ⟨[0x84], _, rfl, ?_, ?_⟩
    · simp only [RepWire, IntIn, Limits.policy]; decide
    refine ⟨_, [], (List.append_nil _).symm, ?_, rfl⟩
    refine ⟨by decide, [0x41], _, rfl, ?_, ?_⟩
    · simp only [IntIn, Limits.policy]; decide
    refine ⟨true, 12, [0x8c], _, rfl, ?_, rfl, ?_⟩
    · simp only [IntIn, Limits.policy]; decide
    exact ⟨List.replicate 7 true, by decide, by decide, by decide⟩
  · trivial
  · intro _
    exact ⟨[], _, rfl, by decide, by decide⟩
  · exact ⟨_, rfl, rfl⟩

/-! ## Remaining Appendix C examples and rejected representations

The state checks use the RFC's representation lists and expected fields,
table ordering and sizes. The framing spec additionally checks the complete
raw and Huffman wire blocks with its concrete HPACK decoder. These are
checks of the existing relations and functions, not alternate decoding rules.
-/

namespace Examples

set_option maxRecDepth 20000

private def field (name value : String) : Field := ⟨ascii name, ascii value⟩
private def decoded (name value : String) : Decoded := ⟨field name value, false⟩

/- C.4.2 and C.4.3: check the independent Huffman table used by this
relational spec, in addition to the concrete decoder's wire checks. -/
example : HuffDecodes [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf] (ascii "no-cache") :=
  ⟨List.replicate 5 true, by decide, by decide, by decide⟩
example : HuffDecodes [0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xa9, 0x7d, 0x7f] (ascii "custom-key") :=
  ⟨List.replicate 7 true, by decide, by decide, by decide⟩
example : HuffDecodes [0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xb8, 0xe8, 0xb4, 0xbf]
    (ascii "custom-value") := ⟨List.replicate 5 true, by decide, by decide, by decide⟩

/- C.6: all distinct response literals, including the updated date and cookie. -/
example : HuffDecodes [0x64, 0x02] (ascii "302") :=
  ⟨[], by decide, by decide, by decide⟩
example : HuffDecodes [0xae, 0xc3, 0x77, 0x1a, 0x4b] (ascii "private") :=
  ⟨List.replicate 1 true, by decide, by decide, by decide⟩
example : HuffDecodes [0x64, 0x0e, 0xff] (ascii "307") :=
  ⟨List.replicate 7 true, by decide, by decide, by decide⟩
example : HuffDecodes [0x9b, 0xd9, 0xab] (ascii "gzip") :=
  ⟨[], by decide, by decide, by decide⟩
example : HuffDecodes [0x9d, 0x29, 0xad, 0x17, 0x18, 0x63, 0xc7, 0x8f, 0x0b,
    0x97, 0xc8, 0xe9, 0xae, 0x82, 0xae, 0x43, 0xd3] (ascii "https://www.example.com") :=
  ⟨List.replicate 1 true, by decide, by decide, by decide⟩
example : HuffDecodes [0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8,
    0x20, 0x05, 0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x82, 0xa6, 0x2d, 0x1b, 0xff]
    (ascii "Mon, 21 Oct 2013 20:13:21 GMT") :=
  ⟨List.replicate 6 true, by decide, by decide, by decide⟩
example : HuffDecodes [0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8,
    0x20, 0x05, 0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x84, 0xa6, 0x2d, 0x1b, 0xff]
    (ascii "Mon, 21 Oct 2013 20:13:22 GMT") :=
  ⟨List.replicate 6 true, by decide, by decide, by decide⟩
example : HuffDecodes
    [0x94, 0xe7, 0x82, 0x1d, 0xd7, 0xf2, 0xe6, 0xc7, 0xb3, 0x35, 0xdf, 0xdf,
      0xcd, 0x5b, 0x39, 0x60, 0xd5, 0xaf, 0x27, 0x08, 0x7f, 0x36, 0x72, 0xc1,
      0xab, 0x27, 0x0f, 0xb5, 0x29, 0x1f, 0x95, 0x87, 0x31, 0x60, 0x65, 0xc0,
      0x03, 0xed, 0x4e, 0xe5, 0xb1, 0x06, 0x3d, 0x50, 0x07]
    (ascii "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1") :=
  ⟨List.replicate 2 true, by decide, by decide, by decide⟩

/-- C.1.3: the octet-boundary integer. -/
example : IntWire 8 0 42 [0x2a] := by decide

/-- C.2.1: a new name and incremental indexing. -/
example : RepWire anyInt
    (.literal .incremental (.literal (ascii "custom-key")) (ascii "custom-header"))
    ([0x40, 0x0a] ++ ascii "custom-key" ++ [0x0d] ++ ascii "custom-header") := by
  refine ⟨[0x40], [0x0a] ++ ascii "custom-key", [0x0d] ++ ascii "custom-header",
    rfl, by decide, ?_, ?_⟩
  · exact ⟨false, 10, [0x0a], ascii "custom-key", rfl, ⟨by decide, trivial⟩, rfl, rfl⟩
  · exact ⟨false, 13, [0x0d], ascii "custom-header", rfl, ⟨by decide, trivial⟩, rfl, rfl⟩

example : run (Ctx.initial 4096)
    [.literal .incremental (.literal (ascii "custom-key")) (ascii "custom-header")] =
    some ([decoded "custom-key" "custom-header"],
      { Ctx.initial 4096 with table := [field "custom-key" "custom-header"] }) ∧
    entrySize (field "custom-key" "custom-header") = 55 := by decide

/-- C.2.2: indexed name without indexing the field. -/
example : RepWire anyInt (.literal .withoutIndexing (.index 4) (ascii "/sample/path"))
    ([0x04, 0x0c] ++ ascii "/sample/path") := by
  refine ⟨by decide, [0x04], [0x0c] ++ ascii "/sample/path", rfl,
    ⟨by decide, trivial⟩, ?_⟩
  exact ⟨false, 12, [0x0c], ascii "/sample/path", rfl, ⟨by decide, trivial⟩, rfl, rfl⟩

example : run (Ctx.initial 4096) [.literal .withoutIndexing (.index 4) (ascii "/sample/path")] =
    some ([decoded ":path" "/sample/path"], Ctx.initial 4096) := by decide

/-- C.2.3: never-indexed literals retain the forwarding indication. -/
example : RepWire anyInt
    (.literal .neverIndexed (.literal (ascii "password")) (ascii "secret"))
    ([0x10, 0x08] ++ ascii "password" ++ [0x06] ++ ascii "secret") := by
  refine ⟨[0x10], [0x08] ++ ascii "password", [0x06] ++ ascii "secret", rfl,
    by decide, ?_, ?_⟩
  · exact ⟨false, 8, [0x08], ascii "password", rfl, ⟨by decide, trivial⟩, rfl, rfl⟩
  · exact ⟨false, 6, [0x06], ascii "secret", rfl, ⟨by decide, trivial⟩, rfl, rfl⟩

example : run (Ctx.initial 4096)
    [.literal .neverIndexed (.literal (ascii "password")) (ascii "secret")] =
    some ([⟨field "password" "secret", true⟩], Ctx.initial 4096) := by decide

/-- C.2.4: indexed static field. -/
example : RepWire anyInt (.indexed 2) [0x82] := ⟨by decide, by decide, trivial⟩
example : run (Ctx.initial 4096) [.indexed 2] =
    some ([decoded ":method" "GET"], Ctx.initial 4096) := by decide

private def requestTable : List Field := [field ":authority" "www.example.com"]
private def requestContext : Ctx := { Ctx.initial 4096 with table := requestTable }
private def cachedContext : Ctx :=
  { requestContext with table := field "cache-control" "no-cache" :: requestTable }

/-- C.3.1 and C.4.1 have identical decoded fields and table state. -/
example : run (Ctx.initial 4096)
    [.indexed 2, .indexed 6, .indexed 4,
      .literal .incremental (.index 1) (ascii "www.example.com")] =
    some ([decoded ":method" "GET", decoded ":scheme" "http", decoded ":path" "/",
      decoded ":authority" "www.example.com"], requestContext) ∧
    tableSize requestContext.table = 57 := by decide

/-- C.3.2 and C.4.2 reuse the first request's dynamic entry. -/
example : run requestContext
    [.indexed 2, .indexed 6, .indexed 4, .indexed 62,
      .literal .incremental (.index 24) (ascii "no-cache")] =
    some ([decoded ":method" "GET", decoded ":scheme" "http", decoded ":path" "/",
      decoded ":authority" "www.example.com", decoded "cache-control" "no-cache"],
      cachedContext) ∧ tableSize cachedContext.table = 110 := by decide

/-- C.3.3 and C.4.3 reuse index 63 after the second insertion. -/
example : run cachedContext
    [.indexed 2, .indexed 7, .indexed 5, .indexed 63,
      .literal .incremental (.literal (ascii "custom-key")) (ascii "custom-value")] =
    some ([decoded ":method" "GET", decoded ":scheme" "https", decoded ":path" "/index.html",
      decoded ":authority" "www.example.com", decoded "custom-key" "custom-value"],
      { cachedContext with table := field "custom-key" "custom-value" :: cachedContext.table }) ∧
    tableSize (field "custom-key" "custom-value" :: cachedContext.table) = 164 := by decide

private def responseContext : Ctx := { Ctx.initial 256 with table := [
  field "location" "https://www.example.com", field "date" "Mon, 21 Oct 2013 20:13:21 GMT",
  field "cache-control" "private", field ":status" "302"] }
private def redirectedContext : Ctx := { responseContext with table := [field ":status" "307",
  field "location" "https://www.example.com", field "date" "Mon, 21 Oct 2013 20:13:21 GMT",
  field "cache-control" "private"] }
private def cookie : String := "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"
private def finalContext : Ctx := { Ctx.initial 256 with table := [field "set-cookie" cookie,
  field "content-encoding" "gzip", field "date" "Mon, 21 Oct 2013 20:13:22 GMT"] }

/-- C.5.1 and C.6.1: response fields retain their order; table order is reversed. -/
example : run (Ctx.initial 256)
    [.literal .incremental (.index 8) (ascii "302"),
      .literal .incremental (.index 24) (ascii "private"),
      .literal .incremental (.index 33) (ascii "Mon, 21 Oct 2013 20:13:21 GMT"),
      .literal .incremental (.index 46) (ascii "https://www.example.com")] =
    some ([decoded ":status" "302", decoded "cache-control" "private",
      decoded "date" "Mon, 21 Oct 2013 20:13:21 GMT",
      decoded "location" "https://www.example.com"], responseContext) ∧
    tableSize responseContext.table = 222 := by decide

/-- C.5.2 and C.6.2: insertion evicts 302 and shifts the remaining indexes. -/
example : run responseContext
    [.literal .incremental (.index 8) (ascii "307"), .indexed 65, .indexed 64, .indexed 63] =
    some ([decoded ":status" "307", decoded "cache-control" "private",
      decoded "date" "Mon, 21 Oct 2013 20:13:21 GMT",
      decoded "location" "https://www.example.com"], redirectedContext) ∧
    tableSize redirectedContext.table = 222 := by decide

/-- C.5.3 and C.6.3: eviction during the block does not change already decoded fields. -/
example : run redirectedContext
    [.indexed 8, .indexed 65,
      .literal .incremental (.index 33) (ascii "Mon, 21 Oct 2013 20:13:22 GMT"),
      .indexed 64, .literal .incremental (.index 26) (ascii "gzip"),
      .literal .incremental (.index 55) (ascii cookie)] =
    some ([decoded ":status" "200", decoded "cache-control" "private",
      decoded "date" "Mon, 21 Oct 2013 20:13:22 GMT", decoded "location" "https://www.example.com",
      decoded "content-encoding" "gzip", decoded "set-cookie" cookie], finalContext) ∧
    tableSize finalContext.table = 215 := by decide

/-- Sections 2.3.3, 6.1 and 6.3: invalid indexes and excessive table size. -/
example : step (Ctx.initial 4096) (.indexed 0) = none := by decide
example : step (Ctx.initial 4096) (.indexed 62) = none := by decide
example : step (Ctx.initial 4096) (.sizeUpdate 4097) = none := by decide
example : ¬ RepWire anyInt (.indexed 0) [0x80] := by
  simp [RepWire]

/-- Section 2.3.2: duplicate entries remain legal and separately addressable. -/
example : run requestContext
    [.literal .incremental (.index 1) (ascii "www.example.com"), .indexed 63] =
    some ([decoded ":authority" "www.example.com", decoded ":authority" "www.example.com"],
      { requestContext with table := requestTable ++ requestTable }) := by decide

end Examples

end Hpack
