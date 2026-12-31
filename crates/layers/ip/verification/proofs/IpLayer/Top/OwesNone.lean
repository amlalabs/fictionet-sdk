import FictionetLayerIp.Groups.Acquiring

/-! # A host with nothing of its own to send -/

open Aeneas Aeneas.Std
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host has nothing of its own to send: no report of a group, and no ICMP message. -/
def OwesNone (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop := h.reports.len = 0#usize ∧ h.icmp.len = 0#usize

instance (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Decidable (OwesNone h) := inferInstanceAs (Decidable (_ ∧ _))

theorem owes_none_val {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} :
    OwesNone h ↔ h.reports.len.val = 0 ∧ h.icmp.len.val = 0 := by
  unfold OwesNone
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq]

end IpEffect
