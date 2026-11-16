/-!
# HPACK (RFC 7541): the wire format and its rules

## MUST and MUST NOT coverage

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
| 7541 §4.2 | The smallest intervening maximum is signaled before the final maximum. | `Ctx.setLimit`, `PendingMet`, `EncoderAllowed` |
| 7541 §5.1 | Reject integers beyond the value limit. | `Limits.policy`, `IntIn`, `DecoderAllowed` |
| 7541 §5.1 | Reject integers beyond the encoded length limit. | `Limits.policy`, `IntIn`, `DecoderAllowed` |
| 7541 §5.2 | Reject Huffman padding longer than seven bits. | `HuffDecodes`, `StrWire`, `DecoderAllowed` |
| 7541 §5.2 | Reject padding that is not an EOS prefix. | `HuffDecodes`, `StrWire`, `DecoderAllowed` |
| 7541 §5.2 | Reject EOS in string data. | `huffBits`, `HuffDecodes`, `DecoderAllowed` |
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
* Appendix A, the static table (61 entries). Appendix B, the Huffman code
  (257 symbols), copied from the RFC and checked against both its bit and its
  hex columns.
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
Appendix C worked examples are checked at the end of the file.

## One error

RFC 7541 has exactly one error class, the "decoding error" (§2.3.3, §5.1,
§5.2, §6.1, §6.3). HTTP/2 maps it to a connection error of type
COMPRESSION_ERROR (RFC 9113 §4.3).
-/

namespace Hpack

/-- An octet string. Names and values are opaque octet sequences (§1.3). -/
abbrev Bytes := List UInt8

/-- Octets of an ASCII string; used only to write down Appendix A. -/
def ascii (s : String) : Bytes := s.toList.map fun c => c.toNat.toUInt8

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
def tableSize (t : List Field) : Nat := (t.map entrySize).sum

/-! ## §2.3.2, §4.3, §4.4 The dynamic table

The dynamic table is a list, newest entry first (§2.3.2: the newest entry is
at the lowest index, the oldest at the highest). Duplicate entries are allowed
and are never an error (§2.3.2). -/

/-- Drop entries from the end, at most `n` times, until the size is at most
`max`. -/
def evictLoop (max : Nat) : Nat → List Field → List Field
  | 0, t => t
  | n + 1, t => if tableSize t ≤ max then t else evictLoop max n t.dropLast

/-- §4.3, §4.4: evict entries from the end of the dynamic table (the oldest)
until its size is less than or equal to `max`. After `t.length` drops the
table is empty, with size 0, so the loop always reaches the condition. -/
def evictTo (max : Nat) (t : List Field) : List Field :=
  evictLoop max t.length t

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

/-! ## §5.1 Integer representation

An integer with an `N`-bit prefix starts in the low `N` bits of an octet whose
high `8 - N` bits belong to the representation (its pattern, or the `H` flag).
-/

/-- The value of a list of continuation octets (§5.1): the low 7 bits of each
octet, least significant group first. -/
def contValue : Bytes → Nat
  | [] => 0
  | c :: cs => c.toNat % 128 + 128 * contValue cs

/-- The shape of the continuation octets (§5.1): one or more octets, the most
significant bit set on every octet except the last, clear on the last. -/
def ContShape : Bytes → Prop
  | [] => False
  | [c] => c.toNat < 128
  | c :: d :: cs => 128 ≤ c.toNat ∧ ContShape (d :: cs)

/-- §5.1: `bs` is a representation of the integer `v` with an `n`-bit prefix
(`1 ≤ n ≤ 8`), where the high `8 - n` bits of the first octet are `hi`.

If `v < 2^n - 1`, it is the prefix itself and nothing follows. Otherwise the
prefix is all ones and the continuation octets encode `v - (2^n - 1)`.
The continuation octets may end in groups of zero bits (the RFC notes an
encoder can send "a large number of zero values"); these are valid encodings
of the same value, and only an implementation limit can reject them. -/
def IntWire (n hi v : Nat) : Bytes → Prop
  | [] => False
  | b :: rest =>
    b.toNat / 2 ^ n = hi ∧
    if v < 2 ^ n - 1 then b.toNat % 2 ^ n = v ∧ rest = []
    else b.toNat % 2 ^ n = 2 ^ n - 1 ∧ ContShape rest ∧
      contValue rest = v - (2 ^ n - 1)

instance decContShape : (bs : Bytes) → Decidable (ContShape bs)
  | [] => isFalse id
  | [c] => inferInstanceAs (Decidable (c.toNat < 128))
  | c :: d :: cs =>
    have := decContShape (d :: cs)
    inferInstanceAs (Decidable (128 ≤ c.toNat ∧ ContShape (d :: cs)))

instance decIntWire (n hi v : Nat) : (bs : Bytes) → Decidable (IntWire n hi v bs)
  | [] => isFalse id
  | b :: rest =>
    inferInstanceAs (Decidable (b.toNat / 2 ^ n = hi ∧
      if v < 2 ^ n - 1 then b.toNat % 2 ^ n = v ∧ rest = []
      else b.toNat % 2 ^ n = 2 ^ n - 1 ∧ ContShape rest ∧
        contValue rest = v - (2 ^ n - 1)))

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

/-- Appendix B: the Huffman code. Entry `s` is `(code, len)` for symbol `s`,
with `code` aligned to the least significant bit ("code as hex") and `len` the
code length in bits. Symbols 0 to 255 are octets; symbol 256 is EOS. -/
def huffTable : List (Nat × Nat) := [
  (0x1ff8, 13),   (0x7fffd8, 23),   (0xfffffe2, 28),   (0xfffffe3, 28),
  (0xfffffe4, 28),   (0xfffffe5, 28),   (0xfffffe6, 28),   (0xfffffe7, 28),
  (0xfffffe8, 28),   (0xffffea, 24),   (0x3ffffffc, 30),   (0xfffffe9, 28),
  (0xfffffea, 28),   (0x3ffffffd, 30),   (0xfffffeb, 28),   (0xfffffec, 28),
  (0xfffffed, 28),   (0xfffffee, 28),   (0xfffffef, 28),   (0xffffff0, 28),
  (0xffffff1, 28),   (0xffffff2, 28),   (0x3ffffffe, 30),   (0xffffff3, 28),
  (0xffffff4, 28),   (0xffffff5, 28),   (0xffffff6, 28),   (0xffffff7, 28),
  (0xffffff8, 28),   (0xffffff9, 28),   (0xffffffa, 28),   (0xffffffb, 28),
  (0x14, 6),   (0x3f8, 10),   (0x3f9, 10),   (0xffa, 12),
  (0x1ff9, 13),   (0x15, 6),   (0xf8, 8),   (0x7fa, 11),
  (0x3fa, 10),   (0x3fb, 10),   (0xf9, 8),   (0x7fb, 11),
  (0xfa, 8),   (0x16, 6),   (0x17, 6),   (0x18, 6),
  (0x0, 5),   (0x1, 5),   (0x2, 5),   (0x19, 6),
  (0x1a, 6),   (0x1b, 6),   (0x1c, 6),   (0x1d, 6),
  (0x1e, 6),   (0x1f, 6),   (0x5c, 7),   (0xfb, 8),
  (0x7ffc, 15),   (0x20, 6),   (0xffb, 12),   (0x3fc, 10),
  (0x1ffa, 13),   (0x21, 6),   (0x5d, 7),   (0x5e, 7),
  (0x5f, 7),   (0x60, 7),   (0x61, 7),   (0x62, 7),
  (0x63, 7),   (0x64, 7),   (0x65, 7),   (0x66, 7),
  (0x67, 7),   (0x68, 7),   (0x69, 7),   (0x6a, 7),
  (0x6b, 7),   (0x6c, 7),   (0x6d, 7),   (0x6e, 7),
  (0x6f, 7),   (0x70, 7),   (0x71, 7),   (0x72, 7),
  (0xfc, 8),   (0x73, 7),   (0xfd, 8),   (0x1ffb, 13),
  (0x7fff0, 19),   (0x1ffc, 13),   (0x3ffc, 14),   (0x22, 6),
  (0x7ffd, 15),   (0x3, 5),   (0x23, 6),   (0x4, 5),
  (0x24, 6),   (0x5, 5),   (0x25, 6),   (0x26, 6),
  (0x27, 6),   (0x6, 5),   (0x74, 7),   (0x75, 7),
  (0x28, 6),   (0x29, 6),   (0x2a, 6),   (0x7, 5),
  (0x2b, 6),   (0x76, 7),   (0x2c, 6),   (0x8, 5),
  (0x9, 5),   (0x2d, 6),   (0x77, 7),   (0x78, 7),
  (0x79, 7),   (0x7a, 7),   (0x7b, 7),   (0x7ffe, 15),
  (0x7fc, 11),   (0x3ffd, 14),   (0x1ffd, 13),   (0xffffffc, 28),
  (0xfffe6, 20),   (0x3fffd2, 22),   (0xfffe7, 20),   (0xfffe8, 20),
  (0x3fffd3, 22),   (0x3fffd4, 22),   (0x3fffd5, 22),   (0x7fffd9, 23),
  (0x3fffd6, 22),   (0x7fffda, 23),   (0x7fffdb, 23),   (0x7fffdc, 23),
  (0x7fffdd, 23),   (0x7fffde, 23),   (0xffffeb, 24),   (0x7fffdf, 23),
  (0xffffec, 24),   (0xffffed, 24),   (0x3fffd7, 22),   (0x7fffe0, 23),
  (0xffffee, 24),   (0x7fffe1, 23),   (0x7fffe2, 23),   (0x7fffe3, 23),
  (0x7fffe4, 23),   (0x1fffdc, 21),   (0x3fffd8, 22),   (0x7fffe5, 23),
  (0x3fffd9, 22),   (0x7fffe6, 23),   (0x7fffe7, 23),   (0xffffef, 24),
  (0x3fffda, 22),   (0x1fffdd, 21),   (0xfffe9, 20),   (0x3fffdb, 22),
  (0x3fffdc, 22),   (0x7fffe8, 23),   (0x7fffe9, 23),   (0x1fffde, 21),
  (0x7fffea, 23),   (0x3fffdd, 22),   (0x3fffde, 22),   (0xfffff0, 24),
  (0x1fffdf, 21),   (0x3fffdf, 22),   (0x7fffeb, 23),   (0x7fffec, 23),
  (0x1fffe0, 21),   (0x1fffe1, 21),   (0x3fffe0, 22),   (0x1fffe2, 21),
  (0x7fffed, 23),   (0x3fffe1, 22),   (0x7fffee, 23),   (0x7fffef, 23),
  (0xfffea, 20),   (0x3fffe2, 22),   (0x3fffe3, 22),   (0x3fffe4, 22),
  (0x7ffff0, 23),   (0x3fffe5, 22),   (0x3fffe6, 22),   (0x7ffff1, 23),
  (0x3ffffe0, 26),   (0x3ffffe1, 26),   (0xfffeb, 20),   (0x7fff1, 19),
  (0x3fffe7, 22),   (0x7ffff2, 23),   (0x3fffe8, 22),   (0x1ffffec, 25),
  (0x3ffffe2, 26),   (0x3ffffe3, 26),   (0x3ffffe4, 26),   (0x7ffffde, 27),
  (0x7ffffdf, 27),   (0x3ffffe5, 26),   (0xfffff1, 24),   (0x1ffffed, 25),
  (0x7fff2, 19),   (0x1fffe3, 21),   (0x3ffffe6, 26),   (0x7ffffe0, 27),
  (0x7ffffe1, 27),   (0x3ffffe7, 26),   (0x7ffffe2, 27),   (0xfffff2, 24),
  (0x1fffe4, 21),   (0x1fffe5, 21),   (0x3ffffe8, 26),   (0x3ffffe9, 26),
  (0xffffffd, 28),   (0x7ffffe3, 27),   (0x7ffffe4, 27),   (0x7ffffe5, 27),
  (0xfffec, 20),   (0xfffff3, 24),   (0xfffed, 20),   (0x1fffe6, 21),
  (0x3fffe9, 22),   (0x1fffe7, 21),   (0x1fffe8, 21),   (0x7ffff3, 23),
  (0x3fffea, 22),   (0x3fffeb, 22),   (0x1ffffee, 25),   (0x1ffffef, 25),
  (0xfffff4, 24),   (0xfffff5, 24),   (0x3ffffea, 26),   (0x7ffff4, 23),
  (0x3ffffeb, 26),   (0x7ffffe6, 27),   (0x3ffffec, 26),   (0x3ffffed, 26),
  (0x7ffffe7, 27),   (0x7ffffe8, 27),   (0x7ffffe9, 27),   (0x7ffffea, 27),
  (0x7ffffeb, 27),   (0xffffffe, 28),   (0x7ffffec, 27),   (0x7ffffed, 27),
  (0x7ffffee, 27),   (0x7ffffef, 27),   (0x7fffff0, 27),   (0x3ffffee, 26),
  (0x3fffffff, 30) ]

set_option maxRecDepth 10000 in
theorem huffTable_length : huffTable.length = 257 := by decide

/-- The `len` low bits of `code`, most significant first. -/
def natBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, c => (c / 2 ^ k % 2 == 1) :: natBits k c

/-- The bits of the code for symbol `s` (0..256), most significant first
("code as bits aligned to MSB", Appendix B). -/
def codeBits (s : Nat) : List Bool :=
  match huffTable[s]? with
  | some (code, len) => natBits len code
  | none => []

/-- The code for EOS, symbol 256 (Appendix B). -/
def eosBits : List Bool := codeBits 256

/-- The bits of an octet string, each octet most significant bit first. -/
def bytesBits (bs : Bytes) : List Bool := bs.flatMap fun b => natBits 8 b.toNat

/-- §5.2: the Huffman encoding of `s` is the bitwise concatenation of the codes
of its octets. -/
def huffBits (s : Bytes) : List Bool := s.flatMap fun b => codeBits b.toNat

/-- §5.2: the Huffman-encoded data `data` decodes to the octets `s`.

The bits of `data` are the codes of `s` followed by padding. The padding is at
most 7 bits ("A padding strictly longer than 7 bits MUST be treated as a
decoding error") and is a prefix of the EOS code ("A padding not
corresponding to the most significant bits of the code for the EOS symbol
MUST be treated as a decoding error"). Since `s` holds octets only, the EOS
code can never occur as a symbol, so data containing EOS decodes to nothing
("A Huffman-encoded string literal containing the EOS symbol MUST be treated
as a decoding error"). The encoder rule is the same relation: the data is a
whole number of octets, so the padding is exactly the bits up to the next
octet boundary, as §5.2 requires. -/
def HuffDecodes (data s : Bytes) : Prop :=
  ∃ pad : List Bool, bytesBits data = huffBits s ++ pad ∧ pad.length ≤ 7 ∧
    pad <+: eosBits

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

/-! ## §3.2 Processing -/

/-- A decoded header field, with whether it arrived as a never-indexed
literal. That flag is what an intermediary needs to obey §6.2.3 and §7.1.3
when it forwards the field. -/
structure Decoded where
  field : Field
  neverIndexed : Bool
  deriving DecidableEq, Repr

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

/-! ## The encoder -/

/-- A header field to encode, with whether it must be sent as a never-indexed
literal: a field the application marks sensitive, or one an intermediary
received as never-indexed (§6.2.3, §7.1.3). -/
structure Input where
  field : Field
  neverIndexed : Bool
  deriving DecidableEq, Repr

/-- The octets `bs` are a header block an encoder in context `c` may send for
the header list `hs`, leaving context `c'` (which the decoder will also
reach).

* §4.2: any size updates come first. When a reduction is pending, the first
  is no larger than the smallest limit in the interval (`PendingMet`). Every
  size update is at most the protocol limit (§4.2, §6.3; checked by `run`).
  The encoder may change its own maximum with further updates; the last one
  is the final maximum.
* §2.1: then one field representation per header field, in list order, each
  decoding to exactly that field.
* §6.2.3, §7.1.3: a field marked never-indexed uses the never-indexed literal.
* §5.1, §5.2: integers may use any valid encoding; strings may be raw or
  Huffman; names may be indexed or literal; any literal form may be used for
  an unmarked field. -/
def EncoderAllowed (c : Ctx) (hs : List Input) (bs : Bytes) (c' : Ctx) :
    Prop :=
  ∃ rs, BlockWire anyInt rs bs ∧ UpdatesFirst rs ∧ PendingMet c rs ∧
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
