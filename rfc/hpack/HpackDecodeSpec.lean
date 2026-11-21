module

public import HpackProtoSpec

@[expose] public section

/-! # HPACK decoding contexts and the decoder relation (RFC 7541 sections 2 to 4
and 6)

The dynamic table, the decoding context, processing a block, `Decodes`,
`DecoderAllowed` and `EncoderAllowed`, with the Appendix C checks.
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

/- RFC 7541 §4.3, verbatim:

   Whenever the maximum size for the dynamic table is reduced, entries
   are evicted from the end of the dynamic table until the size of the
   dynamic table is less than or equal to the maximum size.
-/

/-- §4.3, §4.4: entries are evicted from the end of the dynamic table (the
oldest entry, since the table is newest first) until its size is at most
`max`. Each round removes one entry and the empty table has size 0, so
`t.length` rounds always end with a table that fits. -/
def evictTo (max : Nat) (t : List Field) : List Field :=
  evictLoop max t.length t

theorem evictLoop_fits (max : Nat) :
    ∀ (n : Nat) (t : List Field), t.length ≤ n → tableSize (evictLoop max n t) ≤ max
  | 0, t, h => by
    have : t = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    simp [evictLoop, tableSize]
  | n + 1, t, h => by
    simp only [evictLoop]
    split
    · assumption
    · exact evictLoop_fits max n t.dropLast (by simp only [List.length_dropLast]; omega)

/-- §4.3: after eviction the table's size is at most the maximum. -/
theorem evictTo_fits (max : Nat) (t : List Field) : tableSize (evictTo max t) ≤ max :=
  evictLoop_fits max t.length t (Nat.le_refl _)

/- RFC 7541 §4.4, verbatim:

   Before a new entry is added to the dynamic table, entries are evicted
   from the end of the dynamic table until the size of the dynamic table
   is less than or equal to (maximum size - new entry size) or until the
   table is empty.

   If the size of the new entry is less than or equal to the maximum
   size, that entry is added to the table.  It is not an error to
   attempt to add an entry that is larger than the maximum size; an
   attempt to add an entry larger than the maximum size causes the table
   to be emptied of all existing entries and results in an empty table.

   A new entry can reference the name of an entry in the dynamic table
   that will be evicted when adding this new entry into the dynamic
   table.  Implementations are cautioned to avoid deleting the
   referenced name if the referenced entry is evicted from the dynamic
   table prior to inserting the new entry.
-/
/- RFC 7541 §2.3.2, verbatim:

   The dynamic table consists of a list of header fields maintained in
   first-in, first-out order.  The first and newest entry in a dynamic
   table is at the lowest index, and the oldest entry of a dynamic table
   is at the highest index.

   The dynamic table is initially empty.  Entries are added as each
   header block is decompressed.

   The dynamic table can contain duplicate entries (i.e., entries with
   the same name and same value).  Therefore, duplicate entries MUST NOT
   be treated as an error by a decoder.
-/

/-- §4.4: adding a new entry. First evict from the end until the table size is
at most `max - entrySize e`, or until the table is empty. Then, if the entry's
size is at most `max`, add it at the beginning; otherwise the table ends up
empty and the entry is not added, which is not an error. -/
def insertEntry (max : Nat) (e : Field) (t : List Field) : List Field :=
  if entrySize e ≤ max then e :: evictTo (max - entrySize e) t else []

/-! ## §2.3.3 The index address space -/

/- RFC 7541 §2.3.3, verbatim:

   The static table and the dynamic table are combined into a single
   index address space.

   Indices between 1 and the length of the static table (inclusive)
   refer to elements in the static table (see Section 2.3.1).

   Indices strictly greater than the length of the static table refer to
   elements in the dynamic table (see Section 2.3.2).  The length of the
   static table is subtracted to find the index into the dynamic table.

   Indices strictly greater than the sum of the lengths of both tables
   MUST be treated as a decoding error.
-/

/-- §2.3.3: indices `1 ..= 61` name static table entries; indices above 61
name dynamic table entries, newest first (61 is subtracted to find the
dynamic index). Index 0 and indices above `61 + dynamic length` name nothing;
using them is a decoding error. -/
def lookup (dyn : List Field) (i : Nat) : Option Field :=
  if i = 0 then none else (staticTable ++ dyn)[i - 1]?

/-! ## §2.2, §4.2 Contexts -/

/- RFC 7541 §2.2, verbatim:

   To decompress header blocks, a decoder only needs to maintain a
   dynamic table (see Section 2.3.2) as a decoding context.  No other
   dynamic state is needed.

   When used for bidirectional communication, such as in HTTP, the
   encoding and decoding dynamic tables maintained by an endpoint are
   completely independent, i.e., the request and response dynamic tables
   are separate.
-/
/- RFC 7541 §4.2, verbatim:

   Protocols that use HPACK determine the maximum size that the encoder
   is permitted to use for the dynamic table.  In HTTP/2, this value is
   determined by the SETTINGS_HEADER_TABLE_SIZE setting (see
   Section 6.5.2 of [HTTP2]).

   An encoder can choose to use less capacity than this maximum size
   (see Section 6.3), but the chosen size MUST stay lower than or equal
   to the maximum set by the protocol.

   A change in the maximum size of the dynamic table is signaled via a
   dynamic table size update (see Section 6.3).  This dynamic table size
   update MUST occur at the beginning of the first header block
   following the change to the dynamic table size.  In HTTP/2, this
   follows a settings acknowledgment (see Section 6.5.3 of [HTTP2]).

   Multiple updates to the maximum table size can occur between the
   transmission of two header blocks.  In the case that this size is
   changed more than once in this interval, the smallest maximum table
   size that occurs in that interval MUST be signaled in a dynamic table
   size update.  The final maximum size is always signaled, resulting in
   at most two dynamic table size updates.  This ensures that the
   decoder is able to perform eviction based on reductions in dynamic
   table size (see Section 4.3).

   This mechanism can be used to completely clear entries from the
   dynamic table by setting a maximum size of 0, which can subsequently
   be restored.
-/

/-- An encoding or decoding context (§2.2). The two sides of a connection
keep matching copies; the request and response contexts are separate.

* `table`: the dynamic table, newest first (§2.3.2).
* `maxSize`: the dynamic table's current maximum size, as last set by a size
  update (§4.2, §6.3).
* `limit`: the maximum the protocol allows (§4.2); in HTTP/2 the last
  acknowledged SETTINGS_HEADER_TABLE_SIZE (§6.3).
* `pendingMin`: when the protocol has lowered `limit` below `maxSize` since
  the last header block, the smallest limit in that interval. The next header
  block must then begin with a size update no larger than it (§4.2). -/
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

/- RFC 7541 §4.2, verbatim:

   Multiple updates to the maximum table size can occur between the
   transmission of two header blocks.  In the case that this size is
   changed more than once in this interval, the smallest maximum table
   size that occurs in that interval MUST be signaled in a dynamic table
   size update.  The final maximum size is always signaled, resulting in
   at most two dynamic table size updates.  This ensures that the
   decoder is able to perform eviction based on reductions in dynamic
   table size (see Section 4.3).
-/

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

/- RFC 7541 §6.3, verbatim:

   The new maximum size MUST be lower than or equal to the limit
   determined by the protocol using HPACK.  A value that exceeds this
   limit MUST be treated as a decoding error.  In HTTP/2, this limit is
   the last value of the SETTINGS_HEADER_TABLE_SIZE parameter (see
   Section 6.5.2 of [HTTP2]) received from the decoder and acknowledged
   by the encoder (see Section 6.5.3 of [HTTP2]).

   Reducing the maximum size of the dynamic table can cause entries to
   be evicted (see Section 4.3).
-/
/- RFC 7541 §6.1, verbatim:

   The index value of 0 is not used.  It MUST be treated as a decoding
   error if found in an indexed header field representation.
-/

/- RFC 7541 §3.2, verbatim:

   The processing of a header block to obtain a header list is defined
   in this section.  To ensure that the decoding will successfully
   produce a header list, a decoder MUST obey the following rules.

   All the header field representations contained in a header block are
   processed in the order in which they appear, as specified below.
   Details on the formatting of the various header field representations
   and some additional processing instructions are found in Section 6.

   An _indexed representation_ entails the following actions:

   o  The header field corresponding to the referenced entry in either
      the static table or dynamic table is appended to the decoded
      header list.

   A _literal representation_ that is _not added_ to the dynamic table
   entails the following action:

   o  The header field is appended to the decoded header list.

   A _literal representation_ that is _added_ to the dynamic table
   entails the following actions:

   o  The header field is appended to the decoded header list.

   o  The header field is inserted at the beginning of the dynamic
      table.  This insertion could result in the eviction of previous
      entries in the dynamic table (see Section 4.4).
-/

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

/- RFC 7541 §3.1, verbatim:

   A decoder processes a header block sequentially to reconstruct the
   original header list.

   A header block is the concatenation of header field representations.
   The different possible header field representations are described in
   Section 6.

   Once a header field is decoded and added to the reconstructed header
   list, the header field cannot be removed.  A header field added to
   the header list can be safely passed to the application.
-/
/- RFC 7541 §2.1, verbatim:

   HPACK preserves the ordering of header fields inside the header list.
   An encoder MUST order header field representations in the header
   block according to their ordering in the original header list.  A
   decoder MUST order header fields in the decoded header list according
   to their ordering in the header block.
-/

/-- §3.2: the instructions are processed in order; the decoded header list is
in block order (§2.1). Any failing instruction makes the block a decoding
error. -/
def run (c : Ctx) : List Rep → Option (List Decoded × Ctx)
  | [] => some ([], c)
  | r :: rs => do
    let (o, c') ← step c r
    let (hs, c'') ← run c' rs
    pure (o.toList ++ hs, c'')

/- RFC 7541 §4.2, verbatim:

   A change in the maximum size of the dynamic table is signaled via a
   dynamic table size update (see Section 6.3).  This dynamic table size
   update MUST occur at the beginning of the first header block
   following the change to the dynamic table size.  In HTTP/2, this
   follows a settings acknowledgment (see Section 6.5.3 of [HTTP2]).
-/

/-- §4.2: size updates occur only at the beginning of a header block, before
any header field representation. -/
def UpdatesFirst (rs : List Rep) : Prop :=
  ∃ us fs, rs = us ++ fs ∧ (∀ r ∈ us, r.isSizeUpdate = true) ∧
    (∀ r ∈ fs, r.isSizeUpdate = false)

/- RFC 7541 §4.2, verbatim:

   Multiple updates to the maximum table size can occur between the
   transmission of two header blocks.  In the case that this size is
   changed more than once in this interval, the smallest maximum table
   size that occurs in that interval MUST be signaled in a dynamic table
   size update.  The final maximum size is always signaled, resulting in
   at most two dynamic table size updates.  This ensures that the
   decoder is able to perform eviction based on reductions in dynamic
   table size (see Section 4.3).
-/

/-- §4.2: when a reduction is pending, the block must start with a size update
no larger than the smallest limit since the last block. -/
def PendingMet (c : Ctx) (rs : List Rep) : Prop :=
  match c.pendingMin with
  | none => True
  | some m => ∃ v rest, rs = .sizeUpdate v :: rest ∧ v ≤ m

/-- After a header block the pending requirement is met. -/
def Ctx.endBlock (c : Ctx) : Ctx := { c with pendingMin := none }

/-! ## The decoder -/

/- RFC 7541 §3.2, verbatim:

   The processing of a header block to obtain a header list is defined
   in this section.  To ensure that the decoding will successfully
   produce a header list, a decoder MUST obey the following rules.
-/

/-- `bs` is a header block that decodes, against context `c`, to the header
list `hs`, leaving context `c'`: it is a concatenation of representations
(§3.1), each within the decoder's limits `L` (§5.1, §7.4), and processing
them in order (§3.2) gives `hs` and `c'`.

With `followsEncoderRules`, the block also follows the encoder's §4.2 rules
on size updates: they all come before the first header field
representation, and when the protocol lowered the maximum below the table's
size since the last block, the first one is no larger than the smallest such
maximum (`PendingMet`). RFC 7541 states these rules for the encoder only. -/
def Decodes (L : Limits) (followsEncoderRules : Bool) (c : Ctx) (bs : Bytes)
    (hs : List Decoded) (c' : Ctx) : Prop :=
  ∃ rs, BlockWire L.policy rs bs ∧
    (followsEncoderRules = true → UpdatesFirst rs ∧ PendingMet c rs) ∧
    ∃ c₁, run c rs = some (hs, c₁) ∧ c' = c₁.endBlock

/-- A block that decodes following the encoder's rules decodes. -/
theorem Decodes.decodes {L : Limits} {rules : Bool} {c : Ctx} {bs : Bytes} {hs : List Decoded}
    {c' : Ctx} (d : Decodes L rules c bs hs c') : Decodes L false c bs hs c' := by
  obtain ⟨rs, wire, _, rest⟩ := d
  exact ⟨rs, wire, (fun h => nomatch h), rest⟩

/-- The result of decoding one header block. -/
inductive Outcome where
  | ok (hs : List Decoded) (c' : Ctx)
  /-- The decoding error (§2.3.3, §5.1, §5.2, §6.1, §6.3). -/
  | decodingError

/- RFC 7541 §5.1, verbatim:

   This integer representation allows for values of indefinite size.  It
   is also possible for an encoder to send a large number of zero
   values, which can waste octets and could be used to overflow integer
   values.  Integer encodings that exceed implementation limits -- in
   value or octet length -- MUST be treated as decoding errors.
   Different limits can be set for each of the different uses of
   integers, based on implementation constraints.
-/
/- RFC 7541 §5.2, verbatim:

   Upon decoding, an incomplete code at the end of the encoded data is
   to be considered as padding and discarded.  A padding strictly longer
   than 7 bits MUST be treated as a decoding error.  A padding not
   corresponding to the most significant bits of the code for the EOS
   symbol MUST be treated as a decoding error.  A Huffman-encoded string
   literal containing the EOS symbol MUST be treated as a decoding
   error.
-/

/-- What a decoder may return for header block `bs` in context `c`, given its
implementation limits `L`.

* It may return `ok hs c'` only if `bs` decodes to `hs` and `c'` (§3.2).
* It may return `decodingError` only if `bs` does not decode following the
  encoder's rules. So every block that follows all the rules must be
  accepted, and every block that breaks a decoder rule must be rejected:
  index 0 or out of range (§2.3.3, §6.1), an integer over a limit (§5.1,
  §7.4), bad Huffman padding or EOS (§5.2), a size update over the protocol
  limit (§6.3), or octets that are not a concatenation of representations
  (§3.1), such as a truncated one.

A block that breaks only the encoder's §4.2 rules (a size update after a
header field, or no size update after the protocol lowered the maximum) may
be processed or rejected: RFC 7541 gives the decoder no rule for it. A
protocol using HPACK may add one; HTTP/2 does for the missing size update
(RFC 9113 §4.3.1, in `rfc/http2`).

A block has at most one parse, so `ok` names exactly one result
(`Reference.decodes_unique`). -/
def DecoderAllowed (L : Limits) (c : Ctx) (bs : Bytes) : Outcome → Prop
  | .ok hs c' => Decodes L false c bs hs c'
  | .decodingError => ¬ ∃ hs c', Decodes L true c bs hs c'

/- RFC 7541 §2.1, verbatim:

   HPACK preserves the ordering of header fields inside the header list.
   An encoder MUST order header field representations in the header
   block according to their ordering in the original header list.  A
   decoder MUST order header fields in the decoded header list according
   to their ordering in the header block.
-/
/- RFC 7541 §4.2, verbatim:

   An encoder can choose to use less capacity than this maximum size
   (see Section 6.3), but the chosen size MUST stay lower than or equal
   to the maximum set by the protocol.

   Multiple updates to the maximum table size can occur between the
   transmission of two header blocks.  In the case that this size is
   changed more than once in this interval, the smallest maximum table
   size that occurs in that interval MUST be signaled in a dynamic table
   size update.  The final maximum size is always signaled, resulting in
   at most two dynamic table size updates.  This ensures that the
   decoder is able to perform eviction based on reductions in dynamic
   table size (see Section 4.3).
-/
/- RFC 7541 §6.2.3, verbatim:

   A literal header field never-indexed representation results in
   appending a header field to the decoded header list without altering
   the dynamic table.  Intermediaries MUST use the same representation
   for encoding this header field.
-/
/- RFC 7541 §7.1.3, verbatim:

   An intermediary MUST NOT re-encode a value that uses the never-
   indexed literal representation with another representation that would
   index it.  If HPACK is used for re-encoding, the never-indexed
   literal representation MUST be used.
-/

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
      .literal .incremental (.index 1) (ascii "www.example.com")], ?_, ?_, ?_⟩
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
  · intro _
    exact ⟨⟨[], _, rfl, by decide, by decide⟩, trivial⟩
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
    rfl, ⟨by decide, trivial⟩, ?_, ?_⟩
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
    ⟨by decide, trivial⟩, ?_, ?_⟩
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
