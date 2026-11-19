import TcpEngineSpec.Agreement
import TcpSerialEquivalence

/-!
# The TCP engine's sequence arithmetic before it used the shared serial arithmetic

`TcpSpec.modulus` and `TcpSpec.halfSpace` are now the shared
`SerialArithmetic.modulus` and `SerialArithmetic.half` at the TCP width.
`TcpSpec.liftSeq` lifts a wire sequence number by the shared unambiguous
displacement `SerialArithmetic.signedDistance` from the base's residue, and
`TcpSpec.olderTimestamp` is the protocol spec's `lt32`, itself the shared
classification. `wireSeq` is unchanged text over the new `modulus`.
The definitions they had before are kept here, unchanged, under
`TcpSpec.Before`, with a proof that each equals its replacement on every
input. Nothing else imports this file.

`liftSeq` is a total wrapper. RFC 1982 section 3.2 leaves the order of
antipodal values undefined, and the shared `signedDistance` returns `none`
there. The engine must give every received field a position, so at that one
point it keeps the value it always had, half a cycle below the base. This is
not a new tie rule: `liftSeq_eq` is equality with the old definition on every
input, and `liftSeq_allowed` shows the resulting order is one RFC 1982
section 3.2 permits at every input, the antipode included.

Bridge lemmas, where the 32-bit wire meets the engine's unbounded positions:
`liftSeq_shared` (off the antipode the lifted position is the base plus the
shared displacement), `liftSeq_antipode`, and `wireSeq_liftSeq` (a lifted
position projects back to the number it was lifted from).
-/

namespace TcpSpec.Before

/-- `modulus` as it was. -/
def modulus : Nat := 2 ^ 32

/-- `halfSpace` as it was. -/
def halfSpace : Nat := 2 ^ 31

/-- `wireSeq` as it was, over the old `modulus`. -/
def wireSeq (n : Int) : TcpSpec.Seq := UInt32.ofNat (n % (modulus : Int)).toNat

/-- `liftSeq` as it was. -/
def liftSeq (base : Int) (s : TcpSpec.Seq) : Int :=
  let d := ((s.toNat : Int) - base) % (modulus : Int)
  base + if d < (halfSpace : Int) then d else d - (modulus : Int)

/-- `olderTimestamp` as it was. -/
def olderTimestamp (a b : UInt32) : Bool :=
  decide (0 < (b - a).toNat ∧ (b - a).toNat < halfSpace)

end TcpSpec.Before

namespace TcpSpec.SerialEquivalence

open TcpSpec

theorem modulus_eq : Before.modulus = modulus := by decide

theorem halfSpace_eq : Before.halfSpace = halfSpace := by decide

theorem wireSeq_eq : Before.wireSeq = wireSeq := by
  funext n
  simp only [Before.wireSeq, wireSeq, modulus_eq]

theorem liftSeq_eq : Before.liftSeq = liftSeq := by
  funext base s
  rw [TcpSpec.liftSeq_eq]
  simp only [Before.liftSeq, Before.modulus, Before.halfSpace]
  norm_num

theorem olderTimestamp_eq : Before.olderTimestamp = olderTimestamp := by
  funext a b
  rw [olderTimestamp, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold Before.olderTimestamp TcpProtoSpec.Before.lt32
  rw [Bool.decide_and]
  rfl

/-- Bridge: wherever the shared displacement is defined, the lifted position
    is the base moved by it. -/
theorem liftSeq_shared (base : Int) (s : Seq) (k : Int)
    (h : SerialArithmetic.signedDistance SerialArithmetic.tcpBits
      (wireSeq base).toNat s.toNat = some k) :
    liftSeq base s = base + k := by
  simp [liftSeq, h]

/-- Bridge: at the antipode, where the shared displacement is undefined, the
    lifted position is half a cycle below the base. -/
theorem liftSeq_antipode (base : Int) (s : Seq)
    (h : SerialArithmetic.signedDistance SerialArithmetic.tcpBits
      (wireSeq base).toNat s.toNat = none) :
    liftSeq base s = base - halfSpace := by
  simp [liftSeq, h, Int.sub_eq_add_neg]

/-- Bridge: a lifted position projects back to the wire number it came from. -/
theorem wireSeq_liftSeq (base : Int) (s : Seq) : wireSeq (liftSeq base s) = s := by
  apply UInt32.toNat_inj.mp
  rw [wireSeq_toNat, TcpSpec.liftSeq_eq]
  have hs := s.toNat_lt
  split <;> omega

/-- The order of a lifted position relative to its base, read as an RFC 1982
    comparison of the base's residue with the received number. -/
def liftedOrder (base : Int) (s : Seq) : SerialArithmetic.Comparison :=
  if liftSeq base s = base then .equal
  else if base < liftSeq base s then .less
  else .greater

/-- The total wrapper never invents an order: on every input, the order its
    position gives is one RFC 1982 section 3.2 allows. Off the antipode it is
    the canonical classification; at the antipode, where either order is
    allowed, it is "greater" (the received number reads as older). -/
theorem liftSeq_allowed (base : Int) (s : Seq) :
    SerialArithmetic.ComparisonAllowed SerialArithmetic.tcpBits
      (wireSeq base).toNat s.toNat (some (liftedOrder base s)) := by
  have hw := wireSeq_toNat base
  have hs := s.toNat_lt
  have hb := (wireSeq base).toNat_lt
  have hl := TcpSpec.liftSeq_eq base s
  unfold SerialArithmetic.ComparisonAllowed liftedOrder
  rw [TcpProtoSpec.SerialEquivalence.classify_words]
  split_ifs <;> simp_all <;> omega

#print axioms modulus_eq
#print axioms halfSpace_eq
#print axioms wireSeq_eq
#print axioms liftSeq_eq
#print axioms olderTimestamp_eq
#print axioms liftSeq_shared
#print axioms liftSeq_antipode
#print axioms wireSeq_liftSeq
#print axioms liftSeq_allowed

end TcpSpec.SerialEquivalence
