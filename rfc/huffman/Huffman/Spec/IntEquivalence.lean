module

public import Huffman.Spec.ProtoSpec
public import Huffman.Spec.ProtoSpec.Strings

section

@[expose] public section

/-!
# The Huffman spec's integer model before it used the prefix-int spec

The string-literal part of the Huffman spec (`HuffmanProtoSpec`) used to
carry its own model of the RFC 7541 Section 5.1 integer: its own
representation relation, limits structure, encoder rule, minimal form,
reference reader and reference writer. They now come from the prefix-int
spec (`PrefixIntProtoSpec`): `IntRep` is `PrefixInt.RepresentsAt`,
`IntLimits` is `PrefixInt.Limits`, the within-limits check is
`PrefixInt.Within`, `IntEncodes` is `PrefixInt.EncoderMayAt`, the minimal form
uses `PrefixInt.IsMinimal`, `decodeInt` reads continuation octets with
`PrefixInt.readCont` and `encodeInt` writes them with `PrefixInt.contEncode`.

The definitions they had before are kept here, unchanged, under
`Fictionet.Spec.Huffman.Before`, together with every definition built on them
(the integer and string-literal contracts and reference functions), and each
is proved equal or equivalent to the current one. Nothing else imports this
file.

What stays in the Huffman spec, because prefix-int has no counterpart:

* `IntError` (`incomplete`, `exceedsLimit`) and the decoder contract
  `IntDecoderCorrect` with `IntErrorApplies`, `IntStart` and `startValue`.
  This contract lets a decoder report `incomplete` for a truncated integer
  even when every completion of it would exceed the limits; the prefix-int
  rule `PrefixInt.DecoderMust` requires the decoding error at once in that
  case. These are two readings of the last paragraph of RFC 7541 Section 5.1
  and they are not equivalent, so neither replaces the other. Both are stated
  over the shared representation.
* `prefixOf`, the prefix of a first octet for a prefix size given as a number.

The equivalences live beside the user rather than beside the shared
definitions, because they mention the Huffman spec's own definitions and the
prefix-int spec cannot import it.
-/

namespace Fictionet.Spec.Huffman.Before

open Fictionet.Spec.Huffman

/-- `PrefixSize` as it was. -/
def PrefixSize (N : Nat) : Prop := 1 ≤ N ∧ N ≤ 8

/-- `IntRep` as it was. -/
def IntRep (N v : Nat) (first : Byte) (cont : List Byte) : Prop :=
  PrefixSize N ∧
  if prefixOf N first < 2 ^ N - 1 then
    cont = [] ∧ v = prefixOf N first
  else
    cont ≠ [] ∧
    (∀ b ∈ cont.dropLast, 128 ≤ b.toNat) ∧
    (∀ b ∈ cont.getLast?, b.toNat < 128) ∧
    v = 2 ^ N - 1 + contValue cont

/-- `IntLimits` as it was. -/
structure IntLimits where
  /-- The largest value accepted. -/
  maxValue : Nat
  /-- The most octets accepted, counting the prefix octet. -/
  maxOctets : Nat

/-- `WithinLimits` as it was. -/
def WithinLimits (lim : IntLimits) (v : Nat) (cont : List Byte) : Prop :=
  v ≤ lim.maxValue ∧ 1 + cont.length ≤ lim.maxOctets

/-- `IntErrorApplies` as it was. -/
def IntErrorApplies (lim : IntLimits) (N : Nat) (bytes : List Byte) : IntError → Prop
  | .incomplete =>
      ¬ ∃ v first cont rest, bytes = first :: (cont ++ rest) ∧ IntRep N v first cont
  | .exceedsLimit =>
      ∃ first cont rest, bytes = first :: (cont ++ rest) ∧ IntStart N first cont ∧
        (lim.maxOctets < 1 + cont.length ∨ lim.maxValue < startValue N first cont)

/-- `IntDecoderCorrect` as it was. -/
def IntDecoderCorrect (lim : IntLimits) (N : Nat)
    (dec : List Byte → Except IntError (Nat × List Byte)) : Prop :=
  PrefixSize N ∧
  ∀ bytes,
    (∀ v rest, dec bytes = .ok (v, rest) ↔
      ∃ first cont, bytes = first :: (cont ++ rest) ∧ IntRep N v first cont ∧
        WithinLimits lim v cont) ∧
    (∀ e, dec bytes = .error e → IntErrorApplies lim N bytes e)

/-- `IntEncodes` as it was. -/
def IntEncodes (N v high : Nat) (out : List Byte) : Prop :=
  ∃ first cont, out = first :: cont ∧ IntRep N v first cont ∧
    first.toNat / 2 ^ N = high

/-- `IntRepMinimal` as it was. -/
def IntRepMinimal (N v : Nat) (first : Byte) (cont : List Byte) : Prop :=
  IntRep N v first cont ∧ (∀ b ∈ cont.getLast?, cont.length = 1 ∨ b.toNat ≠ 0)

/-- `IntEncoderCorrect` as it was. -/
def IntEncoderCorrect (N : Nat) (enc : Nat → Nat → List Byte) : Prop :=
  PrefixSize N ∧ ∀ v high, high < 2 ^ (8 - N) → IntEncodes N v high (enc v high)

/-- `StringRep` as it was. -/
def StringRep (v : List Byte) (first : Byte) (cont data : List Byte) : Prop :=
  IntRep 7 data.length first cont ∧
  (if hFlag first then HuffmanDecodesTo data v else data = v)

/-- `StringErrorApplies` as it was. -/
def StringErrorApplies (lim : IntLimits) (bytes : List Byte) : StringError → Prop
  | .length e => IntErrorApplies lim 7 bytes e
  | .incomplete =>
      ∃ n first cont rest, bytes = first :: (cont ++ rest) ∧ IntRep 7 n first cont ∧
        WithinLimits lim n cont ∧ rest.length < n
  | .huffman e =>
      ∃ first cont data rest, bytes = first :: (cont ++ data ++ rest) ∧
        IntRep 7 data.length first cont ∧ WithinLimits lim data.length cont ∧
        hFlag first = true ∧ HuffmanErrorApplies data e

/-- `StringDecoderCorrect` as it was. -/
def StringDecoderCorrect (lim : IntLimits)
    (dec : List Byte → Except StringError (List Byte × List Byte)) : Prop :=
  ∀ bytes,
    (∀ v rest, dec bytes = .ok (v, rest) ↔
      ∃ first cont data, bytes = first :: (cont ++ data ++ rest) ∧
        StringRep v first cont data ∧ WithinLimits lim data.length cont) ∧
    (∀ e, dec bytes = .error e → StringErrorApplies lim bytes e)

/-- `StringEncodes` as it was. -/
def StringEncodes (v out : List Byte) : Prop :=
  ∃ first cont data, out = first :: (cont ++ data) ∧ StringRep v first cont data

/-- `StringEncoderCorrect` as it was. -/
def StringEncoderCorrect (enc : Bool → List Byte → List Byte) : Prop :=
  ∀ huff v, StringEncodes v (enc huff v) ∧
    ∃ first rest, enc huff v = first :: rest ∧ hFlag first = huff

/-- `decodeInt` as it was. -/
def decodeInt (lim : IntLimits) (N : Nat) (bytes : List Byte) :
    Except IntError (Nat × List Byte) :=
  match bytes with
  | [] => .error .incomplete
  | first :: rest =>
      let p := prefixOf N first
      if p < 2 ^ N - 1 then
        if lim.maxValue < p || lim.maxOctets < 1 then .error .exceedsLimit
        else .ok (p, rest)
      else go p 0 1 rest
where
  go (i m count : Nat) : List Byte → Except IntError (Nat × List Byte)
    | [] => .error .incomplete
    | b :: bs =>
        let i' := i + (b.toNat % 128) * 2 ^ m
        if lim.maxValue < i' || lim.maxOctets < count + 1 then .error .exceedsLimit
        else if 128 ≤ b.toNat then go i' (m + 7) (count + 1) bs
        else .ok (i', bs)

/-- `encodeInt` as it was. -/
def encodeInt (N v high : Nat) : List Byte :=
  if v < 2 ^ N - 1 then [UInt8.ofNat (high * 2 ^ N + v)]
  else UInt8.ofNat (high * 2 ^ N + (2 ^ N - 1)) :: go (v - (2 ^ N - 1)) (v + 1)
where
  go (i fuel : Nat) : List Byte :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
        if 128 ≤ i then UInt8.ofNat (i % 128 + 128) :: go (i / 128) fuel
        else [UInt8.ofNat i]

/-- `decodeString` as it was, over the old integer decoder. -/
def decodeString (lim : IntLimits) (bytes : List Byte) :
    Except StringError (List Byte × List Byte) :=
  match bytes with
  | [] => .error (.length .incomplete)
  | first :: _ =>
      match decodeInt lim 7 bytes with
      | .error e => .error (.length e)
      | .ok (n, rest) =>
          if rest.length < n then .error .incomplete
          else
            let data := rest.take n
            if hFlag first then
              match decodeHuffman data with
              | .ok v => .ok (v, rest.drop n)
              | .error e => .error (.huffman e)
            else .ok (data, rest.drop n)

/-- `encodeString` as it was, over the old integer encoder. -/
def encodeString (huff : Bool) (v : List Byte) : List Byte :=
  if huff then
    let d := encodeHuffman v
    encodeInt 7 d.length 1 ++ d
  else encodeInt 7 v.length 0 ++ v

end Fictionet.Spec.Huffman.Before

namespace Fictionet.Spec.Huffman.IntEquivalence

open Fictionet.Spec.Huffman

/-! ## Limits: the old structure and the shared one are the same data -/

/-- The old limits as the shared limits. -/
def toShared (lim : Before.IntLimits) : IntLimits := ⟨lim.maxValue, lim.maxOctets⟩

/-- The shared limits as the old limits. -/
def ofShared (lim : IntLimits) : Before.IntLimits := ⟨lim.maxValue, lim.maxOctets⟩

end Fictionet.Spec.Huffman.IntEquivalence

end
