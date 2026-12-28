import TcpLayer.Lemmas.Acceptable
import TcpProtoSpec.Endpoint.SendSequence

/-! # Segments on the wire and lifted positions

The octets a segment occupies, read as 64-bit positions from its lifted SEG.SEQ. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopStreamGoBack

/-- A lifted position at or past a segment's start and below its end is one it occupies. -/
theorem occupies_lift {s : Segment} {σ z : Nat} (seq : s.header.seq = UInt32.ofNat σ)
    (h1 : σ ≤ z) (h2 : z < σ + s.segLen) :
    occupies s (UInt32.ofNat z) = true := by
  unfold occupies
  rw [seq, TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq]
  simp only [UInt32.toNat_ofNat']
  omega

/-- A lifted position past a segment's end, within one cycle of its start, is not one it
occupies. -/
theorem occupies_lift_false {s : Segment} {σ z : Nat} (seq : s.header.seq = UInt32.ofNat σ)
    (h1 : σ + s.segLen ≤ z) (_hw : z - σ < 4294967296) :
    occupies s (UInt32.ofNat z) = false := by
  unfold occupies
  rw [seq, TcpLayerAcceptable.inRange32_eq, decide_eq_false_iff_not]
  simp only [UInt32.toNat_ofNat']
  omega

/-- A position in range from a lifted SND.UNA is a lifted position. -/
theorem lift_of_inRange32 {u n : Nat} {z : UInt32}
    (h : TcpProtoSpec.inRange32 (UInt32.ofNat u) n z = true) (_hn : n ≤ 4294967296) :
    ∃ Z, u ≤ Z ∧ Z < u + n ∧ UInt32.ofNat Z = z := by
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at h
  simp only [UInt32.toNat_ofNat'] at h
  refine ⟨u + (z.toNat + 4294967296 - u % 4294967296) % 4294967296, by omega, by omega, ?_⟩
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat']
  have hz := z.toNat_lt
  omega

end TcpLayerTopStreamGoBack
