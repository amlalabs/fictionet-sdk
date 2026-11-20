import Http3ProtoSpec
import Http3Streaming
import Http3Writing

/-!
# The HTTP/3 varint definitions before they used the shared one

HTTP/3's variable-length integer (RFC 9000 section 16, used by RFC 9114
sections 6.2, 7.1 and 7.2) is now the shared `Wire.Varint`
(codec/verification/prelude, `WireVarint`), which the QUIC spec uses too:

* `varintMax` is `Wire.Varint.max`; `beValue` was `Wire.Varint.value` and
  `varintLength` was `Wire.Varint.width` (both removed);
* `decodeVarint` is `Wire.Varint.decode` and `VarintEncoding` is
  `Wire.Varint.Encodes`;
* the incremental reader `Streaming.Varint` and `Streaming.VarintResult` are
  `Wire.Varint.Partial` and `Wire.Varint.Result` over `UInt8`, with
  `Varint.prefix`, `Varint.Valid`, `varintTail`, `Varint.feed`,
  `VarintResult.Meaning` and `VarintResult.Suffix` now `Partial.prefix`,
  `Partial.Valid`, `resume`, `Partial.feed`, `Result.Meaning` and
  `Result.Suffix`;
* `Writing.widthTag`, `Writing.integer` and `Writing.writeInteger` are
  `Wire.Varint.minTag`, `Wire.Varint.write` and `Wire.Varint.writeChecked`.

The definitions they had before are kept here, unchanged, under
`Http3Spec.Before`, with a proof that each equals its replacement on every
input. `VarintEncoding` quantified its length tag over natural numbers below
four, the shared relation over `Fin 4`: the two are equivalent. The old and
new incremental states are different inductive types with the same
constructors; `Before.Streaming.Varint.toShared` is a bijection between them
that carries every operation and relation over. Nothing else imports this
file.

`exactlyOneVarint` (a payload that is exactly one integer, RFC 9114 section
7.1) and the reader interface `VarintReader` stay in the HTTP/3 spec: they
are rules of the fields and streams that carry integers, not of the integer.

The equivalences live beside the user rather than beside the shared
definitions, because they mention HTTP/3's own definitions and the prelude
cannot import the HTTP/3 spec.
-/

namespace Http3Spec.Before

open Http3Spec

/-- `varintMax` as it was. -/
def varintMax : Nat := 2 ^ 62 - 1

/-- `beValue` as it was. -/
def beValue (bs : Bytes) : Nat := Wire.beNat (bs.map fun b => ⟨b.toBitVec⟩)

/-- `varintLength` as it was. -/
def varintLength (first : UInt8) : Nat := 2 ^ (first.toNat / 64)

/-- `decodeVarint` as it was. -/
def decodeVarint (bs : Bytes) : Option (Nat × Bytes) :=
  match bs with
  | [] => none
  | b :: _ =>
    let n := varintLength b
    if bs.length < n then none
    else some (beValue (bs.take n) % 2 ^ (8 * n - 2), bs.drop n)

/-- `VarintEncoding` as it was. -/
def VarintEncoding (v : Nat) (bs : Bytes) : Prop :=
  ∃ k : Nat, k < 4 ∧ bs.length = 2 ^ k ∧ v < 2 ^ (8 * 2 ^ k - 2) ∧
    beValue bs = k * 2 ^ (8 * 2 ^ k - 2) + v

namespace Streaming

/-- `Streaming.Varint` as it was. -/
inductive Varint where
  | first
  | tail (first : UInt8) (bytes : Bytes)
  deriving DecidableEq, Repr

/-- `Varint.prefix` as it was. -/
def Varint.prefix : Varint → Bytes
  | .first => []
  | .tail byte bytes => byte :: bytes

/-- `Varint.Valid` as it was. -/
def Varint.Valid : Varint → Prop
  | .first => True
  | .tail byte bytes => bytes.length + 1 < varintLength byte

/-- `VarintResult` as it was. -/
inductive VarintResult where
  | more (state : Varint)
  | value (value : Nat) (rest : Bytes)
  deriving DecidableEq, Repr

/-- `varintTail` as it was. -/
def varintTail (first : UInt8) (stored input : Bytes) : VarintResult :=
  let width := varintLength first
  let needed := width - (stored.length + 1)
  if input.length < needed then .more (.tail first (stored ++ input))
  else
    let header := first :: (stored ++ input.take needed)
    .value (beValue header % 2 ^ (8 * width - 2)) (input.drop needed)

/-- `Varint.feed` as it was. -/
def Varint.feed : Varint → Bytes → VarintResult
  | .first, [] => .more .first
  | .first, byte :: rest => varintTail byte [] rest
  | .tail byte stored, input => varintTail byte stored input

/-- `VarintResult.Meaning` as it was. -/
def VarintResult.Meaning (before : Varint) (input : Bytes) : VarintResult → Prop
  | .more state => state.Valid ∧ state.prefix = before.prefix ++ input ∧
      decodeVarint (before.prefix ++ input) = none
  | .value number rest => decodeVarint (before.prefix ++ input) = some (number, rest)

/-- `VarintResult.Suffix` as it was. -/
def VarintResult.Suffix (input : Bytes) : VarintResult → Prop
  | .more _ => True
  | .value _ rest => ∃ consumed, input = consumed ++ rest

/-- The old state as the shared one. -/
def Varint.toShared : Varint → Http3Spec.Streaming.Varint
  | .first => .first
  | .tail byte bytes => .tail byte bytes

/-- The shared state as the old one. -/
def Varint.ofShared : Http3Spec.Streaming.Varint → Varint
  | .first => .first
  | .tail byte bytes => .tail byte bytes

/-- The old result as the shared one. -/
def VarintResult.toShared : VarintResult → Http3Spec.Streaming.VarintResult
  | .more state => .more state.toShared
  | .value number rest => .value number rest

end Streaming

namespace Writing

/-- `Writing.widthTag` as it was. -/
def widthTag (value : Nat) : Nat :=
  if value < 2 ^ 6 then 0 else if value < 2 ^ 14 then 1
  else if value < 2 ^ 30 then 2 else 3

/-- `Writing.integer` as it was. -/
def integer (value : Nat) : Bytes :=
  let tag := widthTag value
  protocolBytes (Wire.beBytes (2 ^ tag) (tag * 2 ^ (8 * 2 ^ tag - 2) + value))

/-- `Writing.writeInteger` as it was. -/
def writeInteger (value : Nat) : Option Bytes :=
  if value < 2 ^ 62 then some (integer value) else none

end Writing

end Http3Spec.Before

namespace Http3Spec.VarintEquivalence

open Http3Spec

theorem varintMax_eq : Before.varintMax = varintMax := rfl

theorem beValue_eq (bs : Bytes) : Before.beValue bs = Wire.Varint.value bs := rfl

theorem varintLength_eq (first : UInt8) : Before.varintLength first = Wire.Varint.width first := rfl

theorem decodeVarint_eq (bs : Bytes) : Before.decodeVarint bs = decodeVarint bs := by
  cases bs <;> rfl

/-- The tag ranged over naturals below four; the shared tag is a `Fin 4`. -/
theorem varintEncoding_iff (v : Nat) (bs : Bytes) :
    Before.VarintEncoding v bs ↔ VarintEncoding v bs := by
  constructor
  · intro ⟨k, hk, length, fits, meaning⟩
    exact ⟨⟨k, hk⟩, length, fits, meaning⟩
  · intro ⟨⟨k, hk⟩, length, fits, meaning⟩
    exact ⟨k, hk, length, fits, meaning⟩

namespace Streaming

open Before.Streaming

theorem toShared_ofShared (state : Http3Spec.Streaming.Varint) :
    (Varint.ofShared state).toShared = state := by
  cases state <;> rfl

theorem ofShared_toShared (state : Varint) : Varint.ofShared state.toShared = state := by
  cases state <;> rfl

/-- `toShared` is a bijection between the old and the shared states. -/
theorem toShared_bijective : Function.Bijective Varint.toShared :=
  ⟨fun a b h => by rw [← ofShared_toShared a, h, ofShared_toShared],
    fun s => ⟨Varint.ofShared s, toShared_ofShared s⟩⟩

theorem prefix_eq (state : Varint) : state.toShared.prefix = state.prefix := by
  cases state <;> rfl

theorem valid_iff (state : Varint) : state.toShared.Valid ↔ state.Valid := by
  cases state <;> exact Iff.rfl

theorem varintTail_eq (first : UInt8) (stored input : Bytes) :
    (varintTail first stored input).toShared = Wire.Varint.resume first stored input := by
  by_cases short : input.length < Wire.Varint.width first - (stored.length + 1)
  · have before : varintTail first stored input = .more (.tail first (stored ++ input)) :=
      ite_eq_left (c := input.length < Before.varintLength first - (stored.length + 1)) short
    have after : Wire.Varint.resume first stored input = .more (.tail first (stored ++ input)) :=
      ite_eq_left short
    rw [before, after]
    rfl
  · have before : varintTail first stored input =
        .value (Before.beValue (first :: (stored ++ input.take
            (Wire.Varint.width first - (stored.length + 1)))) % 2 ^ (8 * Wire.Varint.width first - 2))
          (input.drop (Wire.Varint.width first - (stored.length + 1))) :=
      ite_eq_right (c := input.length < Before.varintLength first - (stored.length + 1)) short
    have after : Wire.Varint.resume first stored input =
        .value (Wire.Varint.value (first :: (stored ++ input.take
            (Wire.Varint.width first - (stored.length + 1)))) % 2 ^ (8 * Wire.Varint.width first - 2))
          (input.drop (Wire.Varint.width first - (stored.length + 1))) :=
      ite_eq_right short
    rw [before, after]
    rfl

theorem feed_eq (state : Varint) (input : Bytes) :
    (state.feed input).toShared = state.toShared.feed input := by
  cases state with
  | first =>
    cases input with
    | nil => simp only [Varint.feed, Wire.Varint.Partial.feed, VarintResult.toShared, Varint.toShared]
    | cons byte rest => exact varintTail_eq byte [] rest
  | tail byte stored => exact varintTail_eq byte stored input

theorem meaning_iff (before : Varint) (input : Bytes) (result : VarintResult) :
    VarintResult.Meaning before input result ↔
      Wire.Varint.Result.Meaning before.toShared input result.toShared := by
  cases result with
  | more state =>
    simp only [VarintResult.Meaning, VarintResult.toShared, Wire.Varint.Result.Meaning,
      valid_iff, prefix_eq, decodeVarint_eq]
  | value number rest =>
    simp only [VarintResult.Meaning, VarintResult.toShared, Wire.Varint.Result.Meaning,
      prefix_eq, decodeVarint_eq]

theorem suffix_iff (input : Bytes) (result : VarintResult) :
    VarintResult.Suffix input result ↔ Wire.Varint.Result.Suffix input result.toShared := by
  cases result <;> exact Iff.rfl

end Streaming

namespace Writing

theorem widthTag_eq (value : Nat) : Before.Writing.widthTag value = Writing.widthTag value := rfl

theorem integer_eq (value : Nat) : Before.Writing.integer value = Writing.integer value := rfl

theorem writeInteger_eq (value : Nat) :
    Before.Writing.writeInteger value = Writing.writeInteger value := rfl

end Writing

#print axioms varintEncoding_iff
#print axioms decodeVarint_eq
#print axioms Streaming.toShared_bijective
#print axioms Streaming.feed_eq
#print axioms Streaming.meaning_iff
#print axioms Streaming.suffix_iff
#print axioms Writing.integer_eq

end Http3Spec.VarintEquivalence
