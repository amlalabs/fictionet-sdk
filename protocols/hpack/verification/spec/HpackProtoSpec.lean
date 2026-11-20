module

public import HuffmanProtoSpec
public import Admission

@[expose] public section

/-!
# HPACK (RFC 7541): the wire format and its rules

## MUST and MUST NOT coverage
State and processing rules, including the RFC checks, live in
`HpackDecodeSpec`; the table below names them.
module `Http2EngineSpec.Hpack`; their `Hpack` names are preserved below.

| RFC section | Requirement | Definition |
| --- | --- | --- |
| 7541 §2.1 | Encode representations in original field order. | `EncoderAllowed` |
| 7541 §2.1 | Decode fields in representation order. | `run`, `Decodes` |
| 7541 §2.3.2 | Duplicate dynamic entries are accepted. | `insertEntry`, `step`, `DecoderAllowed` |
| 7541 §2.3.3 | Reject indexes beyond both tables. | `lookup`, `step`, `DecoderAllowed` |
| 7541 §3.2 | Process representations in order; indexed fields append the referenced field. | `step`, `run` |
| 7541 §3.2 | Literal fields append the field; incremental indexing also inserts it at the front and evicts as needed. | `step`, `insertEntry`, `evictTo`, `run` |
| 7541 §4.2 | The chosen capacity does not exceed the protocol maximum. | `step`, `EncoderAllowed` |
| 7541 §4.2 | A changed capacity is signaled at the start of the next block. | `UpdatesFirst`, `PendingMet`, `EncoderAllowed` |
| 7541 §4.2 | The smallest intervening maximum is signaled before the final maximum, in at most two size updates. | `Ctx.setLimit`, `PendingMet`, `EncoderAllowed` |
| 7541 §5.1 | Reject integers beyond the value limit. | `Limits.policy`, `IntIn`, `DecoderAllowed` |
| 7541 §5.1 | Reject integers beyond the encoded length limit. | `Limits.policy`, `IntIn`, `DecoderAllowed` |
| 7541 §5.2 | Reject Huffman padding longer than seven bits. | `HuffDecodes`, `StrWire`, `DecoderAllowed` |
| 7541 §5.2 | Reject padding that is not an EOS prefix. | `HuffDecodes`, `StrWire`, `DecoderAllowed` |
| 7541 §5.2 | Reject EOS in string data. | `Fictionet.Spec.Huffman.huffBits`, `HuffDecodes`, `DecoderAllowed` |
| 7541 §6.1 | Index zero is a decoding error. | `RepWire`, `lookup`, `step`, `DecoderAllowed` |
| 7541 §6.2.3 | Preserve the never-indexed representation when forwarding. | `Decoded.neverIndexed`, `EncoderAllowed` |
| 7541 §7.1.3 | A field received as never-indexed is always re-encoded as never-indexed; an intermediary never changes that representation. | `EncoderAllowed` |
| 7541 §6.3 | An update stays within the protocol limit; exceeding it is a decoding error. | `step`, `DecoderAllowed` |
| 9113 §4.3 | Report a field block decoding error; the framing layer maps it to connection COMPRESSION_ERROR. | `Outcome.decodingError`, `DecoderAllowed`; framing `fieldSectionViolations` |
| 9113 §4.3.1 | After an acknowledged reduction, start the next block with a conforming size update; reject omission with COMPRESSION_ERROR. | `Ctx.setLimit`, `PendingMet`, `DecoderAllowed`, `EncoderAllowed` |

This file states RFC 7541 in Lean, written from the RFC text alone. It does not
import any translation of Fictionet code. It says:

* which octet strings are header blocks, and what each one decodes to
  (the header list, and the dynamic table after it);
* which octet strings a decoder must reject with a decoding error;
* what an encoder may produce for a header list.

Where the RFC leaves a choice (integer padding, Huffman or raw strings,
indexed or literal names, which literal form, dynamic table sizes, how a
decoder treats a misplaced size update), the spec states the whole set of
allowed choices rather than one answer.

## Sections covered

* §1.3 terms; §2.1 ordering; §2.2 contexts; §2.3 static and dynamic tables
  and the index address space; §2.4 the representations.
* §3.1, §3.2 header block processing.
* §4.1 entry size; §4.2 maximum table size and when size updates must be
  sent; §4.3, §4.4 eviction.
* §5.1 integers, including implementation limits on value and octet length;
  §5.2 string literals, Huffman padding and EOS rules.
* §6.1, §6.2.1, §6.2.2, §6.2.3, §6.3 every representation's bit layout.
* §7.1.3 and §6.2.3 the never-indexed forwarding rule; §7.4 limits.
* Appendix A, the static table (61 entries). Appendix B, the Huffman code, is
  imported from the Huffman spec (`Fictionet.Spec.Huffman.codeTable`).
* RFC 9113 §4.3 and §4.3.1, the two HTTP/2 rules that complete §4.2 for the
  decoder: a decoding error is COMPRESSION_ERROR, and a field block after an
  acknowledged reduction of the maximum must start with a conformant size
  update.

## Left out, with reasons

* §7.1, §7.1.1, §7.1.2, §7.2, §7.3: security advice to encoders on which
  fields to index. These are choices, not wire rules; the encoder relation
  allows every choice, and the never-indexed MUSTs (§6.2.3, §7.1.3) are in.
* Header list size limits (SETTINGS_MAX_HEADER_LIST_SIZE) and field name and
  value validity (lowercase names, no CR/LF): these are HTTP/2 rules
  (RFC 9113 §6.5.2, §8.2). HPACK treats names and values as opaque octets
  (§1.3), so this spec accepts any octets, including empty names.
Appendix C worked examples are checked in `HpackDecodeSpec` and, on the
translated decoder, in `HpackRefines.Witnesses`.

## One error

RFC 7541 has exactly one error class, the "decoding error" (§2.3.3, §5.1,
§5.2, §6.1, §6.3). HTTP/2 maps it to a connection error of type
COMPRESSION_ERROR (RFC 9113 §4.3).
-/

namespace Hpack

/-- An octet string. Names and values are opaque octet sequences (§1.3). -/
abbrev Bytes := List UInt8

/-- Octets of an ASCII string; used only to write down Appendix A. -/
abbrev ascii := Fictionet.Spec.Huffman.ascii

/-! ## §1.3 Header fields -/

/-- A header field: a name-value pair, both opaque octet sequences (§1.3). -/
structure Field where
  name : Bytes
  value : Bytes
  deriving DecidableEq, Repr

/-! ## Appendix A: the static table -/

/-- The static table, Appendix A, Table 1. Entry `i` (1-based) is
`staticTable[i-1]`. Entries with an empty value in the RFC have value `[]`. -/
def staticTable : List Field :=
  [ ⟨ascii ":authority", []⟩,                          -- 1
    ⟨ascii ":method", ascii "GET"⟩,                    -- 2
    ⟨ascii ":method", ascii "POST"⟩,                   -- 3
    ⟨ascii ":path", ascii "/"⟩,                        -- 4
    ⟨ascii ":path", ascii "/index.html"⟩,              -- 5
    ⟨ascii ":scheme", ascii "http"⟩,                   -- 6
    ⟨ascii ":scheme", ascii "https"⟩,                  -- 7
    ⟨ascii ":status", ascii "200"⟩,                    -- 8
    ⟨ascii ":status", ascii "204"⟩,                    -- 9
    ⟨ascii ":status", ascii "206"⟩,                    -- 10
    ⟨ascii ":status", ascii "304"⟩,                    -- 11
    ⟨ascii ":status", ascii "400"⟩,                    -- 12
    ⟨ascii ":status", ascii "404"⟩,                    -- 13
    ⟨ascii ":status", ascii "500"⟩,                    -- 14
    ⟨ascii "accept-charset", []⟩,                      -- 15
    ⟨ascii "accept-encoding", ascii "gzip, deflate"⟩,  -- 16
    ⟨ascii "accept-language", []⟩,                     -- 17
    ⟨ascii "accept-ranges", []⟩,                       -- 18
    ⟨ascii "accept", []⟩,                              -- 19
    ⟨ascii "access-control-allow-origin", []⟩,         -- 20
    ⟨ascii "age", []⟩,                                 -- 21
    ⟨ascii "allow", []⟩,                               -- 22
    ⟨ascii "authorization", []⟩,                       -- 23
    ⟨ascii "cache-control", []⟩,                       -- 24
    ⟨ascii "content-disposition", []⟩,                 -- 25
    ⟨ascii "content-encoding", []⟩,                    -- 26
    ⟨ascii "content-language", []⟩,                    -- 27
    ⟨ascii "content-length", []⟩,                      -- 28
    ⟨ascii "content-location", []⟩,                    -- 29
    ⟨ascii "content-range", []⟩,                       -- 30
    ⟨ascii "content-type", []⟩,                        -- 31
    ⟨ascii "cookie", []⟩,                              -- 32
    ⟨ascii "date", []⟩,                                -- 33
    ⟨ascii "etag", []⟩,                                -- 34
    ⟨ascii "expect", []⟩,                              -- 35
    ⟨ascii "expires", []⟩,                             -- 36
    ⟨ascii "from", []⟩,                                -- 37
    ⟨ascii "host", []⟩,                                -- 38
    ⟨ascii "if-match", []⟩,                            -- 39
    ⟨ascii "if-modified-since", []⟩,                   -- 40
    ⟨ascii "if-none-match", []⟩,                       -- 41
    ⟨ascii "if-range", []⟩,                            -- 42
    ⟨ascii "if-unmodified-since", []⟩,                 -- 43
    ⟨ascii "last-modified", []⟩,                       -- 44
    ⟨ascii "link", []⟩,                                -- 45
    ⟨ascii "location", []⟩,                            -- 46
    ⟨ascii "max-forwards", []⟩,                        -- 47
    ⟨ascii "proxy-authenticate", []⟩,                  -- 48
    ⟨ascii "proxy-authorization", []⟩,                 -- 49
    ⟨ascii "range", []⟩,                               -- 50
    ⟨ascii "referer", []⟩,                             -- 51
    ⟨ascii "refresh", []⟩,                             -- 52
    ⟨ascii "retry-after", []⟩,                         -- 53
    ⟨ascii "server", []⟩,                              -- 54
    ⟨ascii "set-cookie", []⟩,                          -- 55
    ⟨ascii "strict-transport-security", []⟩,           -- 56
    ⟨ascii "transfer-encoding", []⟩,                   -- 57
    ⟨ascii "user-agent", []⟩,                          -- 58
    ⟨ascii "vary", []⟩,                                -- 59
    ⟨ascii "via", []⟩,                                 -- 60
    ⟨ascii "www-authenticate", []⟩ ]                   -- 61

theorem staticTable_length : staticTable.length = 61 := rfl

/-! ## §4.1 Entry and table size -/

/-- §4.1: the size of an entry is its name's length plus its value's length in
octets, plus 32, measured without Huffman encoding. -/
def entrySize (f : Field) : Nat := f.name.length + f.value.length + 32

/-- §4.1: the size of the dynamic table is the sum of its entries' sizes. -/
def tableSize (t : List Field) : Nat := Admission.charge entrySize t

/-! ## §5.1 Integer representation

An integer with an `N`-bit prefix starts in the low `N` bits of an octet whose
high `8 - N` bits belong to the representation (its pattern, or the `H` flag).
-/

/-- The value of a list of continuation octets (§5.1): the low 7 bits of each
octet, least significant group first. -/
abbrev contValue := PrefixInt.contValue

/-- The shape of the continuation octets (§5.1): one or more octets, the most
significant bit set on every octet except the last, clear on the last. This
is the prefix-int continuation list (`PrefixInt.isContList`). -/
abbrev ContShape (bs : Bytes) : Prop := PrefixInt.isContList bs = true

/-- §5.1: `bs` is a representation of the integer `v` with an `n`-bit prefix
(`1 ≤ n ≤ 8`), where the high `8 - n` bits of the first octet are `hi`: an
encoding the prefix-int encoder rule allows (`PrefixInt.EncoderMay`) for the
value with those flag bits.

If `v < 2^n - 1`, it is the prefix itself and nothing follows. Otherwise the
prefix is all ones and the continuation octets encode `v - (2^n - 1)`
(`intWire_cons_iff`). The continuation octets may end in groups of zero bits
(the RFC notes an encoder can send "a large number of zero values"); these
are valid encodings of the same value, and only an implementation limit can
reject them. -/
def IntWire (n hi v : Nat) (bs : Bytes) : Prop := PrefixInt.EncoderMayAt n hi v bs

instance decContShape (bs : Bytes) : Decidable (ContShape bs) :=
  inferInstanceAs (Decidable (PrefixInt.isContList bs = true))

instance decIntWire (n hi v : Nat) (bs : Bytes) : Decidable (IntWire n hi v bs) :=
  inferInstanceAs (Decidable (PrefixInt.EncoderMayAt n hi v bs))

/-- No integer representation is empty. -/
theorem intWire_nil {n hi v : Nat} : ¬ IntWire n hi v [] :=
  fun ⟨_, _, _, _, he, _⟩ => List.cons_ne_nil _ _ he.symm

/-- An integer representation names a prefix size the RFC defines. -/
theorem intWire_valid {n hi v : Nat} {bs : Bytes} (h : IntWire n hi v bs) : 1 ≤ n ∧ n ≤ 8 :=
  h.1

/-- §5.1, the representation octet by octet: the first octet keeps `hi` above
the prefix; a value below `2^n - 1` is the prefix alone; otherwise the prefix
is all ones and the continuation octets carry `v - (2^n - 1)`. -/
theorem intWire_cons_iff {n : Nat} (hn : 1 ≤ n ∧ n ≤ 8) (hi v : Nat) (b : UInt8) (rest : Bytes) :
    IntWire n hi v (b :: rest) ↔
      b.toNat / 2 ^ n = hi ∧
      if v < 2 ^ n - 1 then b.toNat % 2 ^ n = v ∧ rest = []
      else b.toNat % 2 ^ n = 2 ^ n - 1 ∧ ContShape rest ∧
        contValue rest = v - (2 ^ n - 1) :=
  PrefixInt.encoderMayAt_cons_iff hn hi v b rest

/-- The uses of integers (§5.1, and erratum 5094 adding the table size). An
implementation may set a different limit for each use (§5.1). -/
inductive IntUse where
  /-- The index in an indexed header field (§6.1). -/
  | fieldIndex
  /-- The name index in a literal header field (§6.2). -/
  | nameIndex
  /-- A string literal's length (§5.2); this is the string length limit of
  §7.4. -/
  | stringLength
  /-- The new maximum size in a dynamic table size update (§6.3). -/
  | maxSize
  deriving DecidableEq, Repr

/-- Which integer encodings a side accepts, by use, value and octet length.
The encoder side accepts every encoding; the decoder side applies its
implementation limits. -/
abbrev IntPolicy := IntUse → (value : Nat) → (octets : Nat) → Prop

/-- A decoder's implementation limits (§5.1, §7.4): for each use, the largest
value and the largest number of octets (prefix octet included) it accepts. -/
structure Limits where
  maxValue : IntUse → Nat
  maxOctets : IntUse → Nat

/-- §5.1: "Integer encodings that exceed implementation limits -- in value or
octet length -- MUST be treated as decoding errors." -/
def Limits.policy (L : Limits) : IntPolicy :=
  fun u v k => v ≤ L.maxValue u ∧ k ≤ L.maxOctets u

/-- An encoder may send any valid integer encoding (§5.1). -/
def anyInt : IntPolicy := fun _ _ _ => True

/-- An integer encoding of `v` that the policy accepts for use `u`. -/
def IntIn (P : IntPolicy) (u : IntUse) (n hi v : Nat) (bs : Bytes) : Prop :=
  IntWire n hi v bs ∧ P u v bs.length

/-! ## Appendix B: the Huffman code -/

/-- §5.2: the Huffman-encoded data `data` decodes to the octets `s`: the codes
of `s` (Appendix B) followed by at most 7 bits of padding that are a prefix of
the EOS code. The Huffman spec owns the code and this relation. -/
abbrev HuffDecodes := Fictionet.Spec.Huffman.HuffmanDecodesTo

/-! ## §5.2 String literals -/

/-- §5.2: `bs` is a string literal representing the octets `s`: the `H` flag,
the string length as an integer with a 7-bit prefix, then exactly that many
octets of string data. With `H = 0` the data is the raw octets of `s`; with
`H = 1` it is the Huffman encoding of `s`. -/
def StrWire (P : IntPolicy) (s bs : Bytes) : Prop :=
  ∃ (h : Bool) (len : Nat) (hdr data : Bytes),
    bs = hdr ++ data ∧
    IntIn P .stringLength 7 (if h then 1 else 0) len hdr ∧
    data.length = len ∧
    (if h then HuffDecodes data s else data = s)

/-! ## §2.4, §6 Representations -/

/-- The three literal forms (§2.4, §6.2). -/
inductive LitKind where
  /-- §6.2.1: appended to the header list and inserted into the dynamic
  table. Pattern `01`, 6-bit index prefix. -/
  | incremental
  /-- §6.2.2: appended without changing the dynamic table. Pattern `0000`,
  4-bit index prefix. -/
  | withoutIndexing
  /-- §6.2.3: appended without changing the dynamic table, and must keep this
  representation when re-encoded. Pattern `0001`, 4-bit index prefix. -/
  | neverIndexed
  deriving DecidableEq, Repr

/-- The prefix size of a literal form's name index (§6.2.1, §6.2.2,
§6.2.3). -/
def LitKind.prefixBits : LitKind → Nat
  | .incremental => 6
  | .withoutIndexing => 4
  | .neverIndexed => 4

/-- The bits above the name index prefix: `01`, `0000` or `0001`. -/
def LitKind.pattern : LitKind → Nat
  | .incremental => 1
  | .withoutIndexing => 0
  | .neverIndexed => 1

/-- How a literal gives its name: by a non-zero index into the address space,
or as a string literal (§6.2). -/
inductive NameSrc where
  | index (i : Nat)
  | literal (name : Bytes)
  deriving DecidableEq, Repr

/-- One instruction of a header block: a header field representation (§6.1,
§6.2) or a dynamic table size update (§6.3). String fields hold the decoded
octets; the wire relation below says which encodings stand for them. -/
inductive Rep where
  | indexed (i : Nat)
  | literal (kind : LitKind) (name : NameSrc) (value : Bytes)
  | sizeUpdate (maxSize : Nat)
  deriving DecidableEq, Repr

def Rep.isSizeUpdate : Rep → Bool
  | .sizeUpdate _ => true
  | _ => false

/-- §6: the octets `bs` are one encoding of the instruction `r`.

* §6.1 indexed: pattern `1`, the index with a 7-bit prefix. The index 0 "MUST
  be treated as a decoding error"; no encoding stands for `indexed 0`.
* §6.2.1-6.2.3 literal with an indexed name: the pattern, the name index
  (always non-zero) with a 6- or 4-bit prefix, then the value string.
* §6.2.1-6.2.3 literal with a new name: the pattern, 0 in the index prefix,
  then the name string, then the value string.
* §6.3 size update: pattern `001`, the new maximum size with a 5-bit prefix.
-/
def RepWire (P : IntPolicy) : Rep → Bytes → Prop
  | .indexed i, bs => i ≠ 0 ∧ IntIn P .fieldIndex 7 1 i bs
  | .literal k (.index i) v, bs =>
    i ≠ 0 ∧ ∃ a b, bs = a ++ b ∧
      IntIn P .nameIndex k.prefixBits k.pattern i a ∧ StrWire P v b
  | .literal k (.literal nm) v, bs =>
    ∃ a b c, bs = a ++ b ++ c ∧
      IntWire k.prefixBits k.pattern 0 a ∧ StrWire P nm b ∧ StrWire P v c
  | .sizeUpdate m, bs => IntIn P .maxSize 5 1 m bs

/-- §3.1: a header block is the concatenation of its instructions'
encodings. -/
def BlockWire (P : IntPolicy) : List Rep → Bytes → Prop
  | [], bs => bs = []
  | r :: rs, bs => ∃ a b, bs = a ++ b ∧ RepWire P r a ∧ BlockWire P rs b

/-! ## §3.2 Processing -/

/-- A decoded header field, with whether it arrived as a never-indexed
literal. That flag is what an intermediary needs to obey §6.2.3 and §7.1.3
when it forwards the field. -/
structure Decoded where
  field : Field
  neverIndexed : Bool
  deriving DecidableEq, Repr

/-! ## The encoder -/

/-- A header field to encode, with whether it must be sent as a never-indexed
literal: a field the application marks sensitive, or one an intermediary
received as never-indexed (§6.2.3, §7.1.3). -/
structure Input where
  field : Field
  neverIndexed : Bool
  deriving DecidableEq, Repr

/-! ## Interface

The representation codec as the HTTP/2 engine uses it. Below it are the
octets of one field block; above it is the decoding or encoding context
(`Hpack.Ctx` in the engine spec), which looks up indexes and keeps the
dynamic table. The codec itself keeps no table: it reads and writes the
wire form of one representation (§6) at a time, and the only thing it
carries from one representation to the next in a block is whether a header
field representation came before (§4.2). -/

namespace Interface

/-- The Rust `hpack::Error`. RFC 7541 has one error, the decoding error; the
variants say which check found it. -/
inductive Error where
  | cut
  | integer
  | tooLong
  | huffman
  | index
  | sizeUpdateOrder
  | text
  deriving DecidableEq, Repr

/-- What the reader reports for the octets at the start of a representation:
the representation and the octets after it, a need for more octets, or a
decoding error. -/
inductive ReadResult where
  | rep (r : Rep) (rest : Bytes)
  | more
  | error (e : Error)
  deriving DecidableEq, Repr

/-- §4.2: a dynamic table size update is placed where an encoder may send it
when no header field representation came before it in the block
(`started = false`). A decoder may refuse one that is not (the engine's
strict reading); it may also process it. -/
def Placed (started : Bool) (r : Rep) : Prop := started = true → r.isSizeUpdate = false

/-- §3.1, §5.1, §5.2, §6, for one representation, under the decoder's limits
`L`:
* the reader reports a representation only if a complete one starts the
  input;
* it asks for more octets only if no complete representation starts the
  input and some continuation of the input is one;
* it reports the decoding error only if no continuation of the input starts
  with a representation it must take (one within the limits, placed as §4.2
  allows). So a truncated representation is not an error until the block
  ends, and the error comes as soon as no continuation can help. -/
def ReadAllowed (L : Limits) (started : Bool) (bs : Bytes) : ReadResult → Prop
  | .rep r rest => ∃ a, bs = a ++ rest ∧ RepWire L.policy r a
  | .more => (¬ ∃ r a rest, bs = a ++ rest ∧ RepWire L.policy r a) ∧
      ∃ ext r, RepWire L.policy r (bs ++ ext)
  | .error _ => ¬ ∃ ext r a rest, bs ++ ext = a ++ rest ∧ RepWire L.policy r a ∧ Placed started r

/-- The codec (Rust `hpack`):
* `readRep L started bs`: a `Representations` reader with the integer
  limits `L`, given the block's octets from a representation boundary, and
  each Huffman-coded literal it reports decoded by the Huffman codec. Its
  `fields_started` is `started`.
* `writeRep r`: `Representation::emitter` emitted to the end, or `none` when
  it refuses (index 0). Each string is written raw or Huffman-coded, as the
  writer chooses (§5.2). -/
structure Codec where
  readRep : Limits → Bool → Bytes → ReadResult
  writeRep : Rep → Option Bytes

/-- The representations a block's octets hold, read one after another from the
start until the octets end (at most `fuel` of them): `none` when the reader
asks for more octets at the end of the block (a truncated representation) or
reports the decoding error. -/
def Codec.readBlock (c : Codec) (L : Limits) : Nat → Bool → Bytes → Option (List Rep)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n + 1, started, b :: bs =>
    match c.readRep L started (b :: bs) with
    | .rep r rest => (c.readBlock L n (started || !r.isSizeUpdate) rest).map (r :: ·)
    | _ => none

/-- The octets of a list of representations, written one after another. -/
def Codec.writeBlock (c : Codec) : List Rep → Option Bytes
  | [] => some []
  | r :: rs => match c.writeRep r, c.writeBlock rs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- What a representation codec must prove: every read is one `ReadAllowed`
permits; a complete representation the reader must take is read as that
representation; every write is an encoding of its representation (§6), and
every representation that has an encoding is written. -/
structure Obligations (c : Codec) : Prop where
  read : ∀ L started bs, ReadAllowed L started bs (c.readRep L started bs)
  readComplete : ∀ L started r a rest, RepWire L.policy r a → Placed started r →
    c.readRep L started (a ++ rest) = .rep r rest
  writeSound : ∀ r bs, c.writeRep r = some bs → RepWire anyInt r bs
  writeComplete : ∀ r, (∃ bs, RepWire anyInt r bs) → (c.writeRep r).isSome = true

/-- §3.1: a block read to its end is a concatenation of the encodings of the
representations read. -/
theorem Obligations.readBlock_sound {c : Codec} (h : Obligations c) (L : Limits) :
    ∀ (n : Nat) (started : Bool) (bs : Bytes) (rs : List Rep),
      c.readBlock L n started bs = some rs → BlockWire L.policy rs bs
  | n, _, [], rs, hr => by
    cases n <;> simp [Codec.readBlock] at hr <;> subst hr <;> rfl
  | 0, _, _ :: _, _, hr => by simp [Codec.readBlock] at hr
  | n + 1, started, b :: bs, rs, hr => by
    simp only [Codec.readBlock] at hr
    have hallowed := h.read L started (b :: bs)
    split at hr
    · rename_i r rest hread
      rw [hread] at hallowed
      obtain ⟨a, ha, hw⟩ := hallowed
      cases hrest : c.readBlock L n (started || !r.isSizeUpdate) rest with
      | none => rw [hrest] at hr; simp at hr
      | some rs' =>
        rw [hrest] at hr
        simp only [Option.map_some, Option.some.injEq] at hr
        subst hr
        exact ⟨a, rest, ha, hw, Obligations.readBlock_sound h L n _ rest rs' hrest⟩
    · simp at hr

/-- §3.1, §6: a block written by the codec is an encoding of its
representations. -/
theorem Obligations.writeBlock_sound {c : Codec} (h : Obligations c) :
    ∀ (rs : List Rep) (bs : Bytes), c.writeBlock rs = some bs → BlockWire anyInt rs bs
  | [], bs, hw => by simp [Codec.writeBlock] at hw; subst hw; rfl
  | r :: rs, bs, hw => by
    simp only [Codec.writeBlock] at hw
    cases ha : c.writeRep r with
    | none => rw [ha] at hw; simp at hw
    | some a =>
      cases hb : c.writeBlock rs with
      | none => rw [ha, hb] at hw; simp at hw
      | some b =>
        rw [ha, hb] at hw
        simp only [Option.some.injEq] at hw
        exact ⟨a, b, hw.symm, h.writeSound r a ha, Obligations.writeBlock_sound h rs b hb⟩

/-- Appendix C.2.4: under limits that admit index 2 in one octet, a codec that
meets the obligations reads `82` as the indexed field 2 (`:method: GET`). -/
example (c : Codec) (h : Obligations c) (L : Limits) (hv : 2 ≤ L.maxValue .fieldIndex)
    (ho : 1 ≤ L.maxOctets .fieldIndex) :
    c.readRep L false [0x82] = .rep (.indexed 2) [] :=
  h.readComplete L false (.indexed 2) [0x82] [] ⟨by decide, by decide, hv, ho⟩ (fun hs => nomatch hs)

end Interface

end Hpack
