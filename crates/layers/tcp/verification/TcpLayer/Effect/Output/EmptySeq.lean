import FictionetLayerTcp.Groups.output_Conn_empty_seq
import Library

/-! # `Conn::empty_seq`, the one place proofs read it

SEG.SEQ of a segment that takes no sequence number: SND.UNA while the peer's
window is closed and our SYN is acknowledged, otherwise SND.MAX. The value
is a function of the send fields alone (`emptySeqOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The position `empty_seq` answers. -/
def emptySeqOf (s : conn.Sending) : U64 :=
  if s.window = 0#u64 ∧ s.una > s.iss then s.una else s.max

/-- `Conn::empty_seq` as its value. -/
theorem empty_seq_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    output.Conn.empty_seq iR iM eR eM self = ok (emptySeqOf self.incarnation.send) := by
  unfold output.Conn.empty_seq emptySeqOf
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split <;> rfl

/-- Into a closed window with our SYN acknowledged: SND.UNA. -/
theorem emptySeqOf_closed {s : conn.Sending} (closed : s.window = 0#u64) (synAcked : s.una > s.iss) :
    emptySeqOf s = s.una := ite_eq_left ⟨closed, synAcked⟩

/-- Into an open window: SND.MAX. -/
theorem emptySeqOf_open {s : conn.Sending} (isOpen : s.window ≠ 0#u64) : emptySeqOf s = s.max :=
  ite_eq_right fun h => isOpen h.1

/-- Before our SYN is acknowledged: SND.MAX. -/
theorem emptySeqOf_syn {s : conn.Sending} (syn : s.una.val ≤ s.iss.val) : emptySeqOf s = s.max :=
  ite_eq_right fun h => absurd (show s.iss.val < s.una.val from h.2) (Nat.not_lt.mpr syn)

/-- With nothing outstanding the two positions are the same: SND.MAX. -/
theorem emptySeqOf_idle {s : conn.Sending} (idle : s.max = s.una) : emptySeqOf s = s.max := by
  unfold emptySeqOf; split
  · exact idle.symm
  · rfl

/-- It is SND.UNA or SND.MAX. -/
theorem emptySeqOf_cases (s : conn.Sending) :
    emptySeqOf s = s.una ∧ s.window = 0#u64 ∧ s.una > s.iss ∨ emptySeqOf s = s.max := by
  by_cases h : s.window = 0#u64 ∧ s.una > s.iss
  · exact .inl ⟨ite_eq_left h, h⟩
  · exact .inr (ite_eq_right h)

/-- It is never past SND.MAX. -/
theorem emptySeqOf_le_max {s : conn.Sending} (le : s.una.val ≤ s.max.val) :
    (emptySeqOf s).val ≤ s.max.val := by
  rcases emptySeqOf_cases s with ⟨h, -⟩ | h <;> rw [h]
  exact le

/-- It is never below SND.UNA. -/
theorem una_le_emptySeqOf {s : conn.Sending} (le : s.una.val ≤ s.max.val) :
    s.una.val ≤ (emptySeqOf s).val := by
  rcases emptySeqOf_cases s with ⟨h, -⟩ | h <;> rw [h]
  exact le

end TcpEffect
