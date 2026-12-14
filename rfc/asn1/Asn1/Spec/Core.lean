import Asn1.Spec.ProtoSpec
import Asn1.Spec.ProtoSpec.Tail2

section

set_option autoImplicit false

/-!
Work of DER header and TLV readers, in visited octets and scalar arithmetic
operations. The counter follows the same branches as the executable readers.
It counts taking, checking, decoding and dropping a prefix. No operation
walks the suffix after that prefix. Arithmetic on the mathematical tag and
length values is a scalar operation here; this is not a bound on bignum bit
operations.
-/

namespace Asn1Spec.Work

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def tagNumber : Bytes → Nat
  | [] => 1
  | b :: rest => 8 + if b.toNat ≥ 128 then tagNumber rest else 0

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- The identifier inspects one first octet, and, only in high-tag form,
one continuation stream. The first subsequent octet is checked twice. -/
def identifier : Bytes → Nat
  | [] => 1
  | b :: rest =>
    if b.toNat % 32 < 31 then 12
    else match rest with
      | [] => 12
      | s :: _ => if s.toNat % 128 = 0 then 16 else 16 + tagNumber rest

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- Long lengths have at most 126 subsequent octets by X.690 8.1.3.5.
The cost charges take, prefix length, two value folds and drop separately. -/
def length : Bytes → Nat
  | [] => 1
  | b :: rest =>
    if b.toNat < 128 ∨ b.toNat = 128 ∨ b.toNat = 255 then 12
    else 20 + 12 * min (b.toNat - 128) rest.length

/- States no RFC rule: work bound or proof helper about the spec functions. -/
def tlv (bytes : Bytes) : Nat :=
  identifier bytes +
    match readIdentifier bytes with
    | .error _ => 1
    | .ok (_, _, r1) =>
      length r1 +
        match readLength r1 with
        | .error _ => 1
        | .ok (count, r2) => 4 * min count r2.length + 3

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- Cost of consuming the successful sibling decomposition supplied by
`SplitTlvs`; each recursive call is the reader's actual suffix. -/
inductive Siblings : Bytes → Nat → Prop where
  | nil : Siblings [] 0
  | cons {bytes contents rest : Bytes} {header : Header} {tailCost : Nat} :
      readTlv bytes = .ok (header, contents, rest) → Siblings rest tailCost →
      Siblings bytes (tlv bytes + tailCost)

/- States no RFC rule: work bound or proof helper about the spec functions. -/
/-- A sibling reader may also stop at its first malformed/truncated value.
The final failure is a real call of the same reader, not a discarded input. -/
inductive Schedule : Bytes → Nat → Prop where
  | nil : Schedule [] 0
  | error {bytes : Bytes} {error : Error} : readTlv bytes = .error error → Schedule bytes (tlv bytes)
  | next {bytes contents rest : Bytes} {header : Header} {tailCost : Nat} :
      readTlv bytes = .ok (header, contents, rest) → Schedule rest tailCost →
      Schedule bytes (tlv bytes + tailCost)

end Asn1Spec.Work

end
