import FictionetLayerUdp.Groups.Udp_end_bootstrap
import FictionetLayerUdp.Groups.Udp_permit_bootstrap
import Library

/-! # What the two calls about a bootstrap permission write -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {s s' : Udp X M P R AD} {at_ : Usize}

/-- A permission refused writes nothing. One given revokes what was queued under an ended one on the socket's port,
if there was one to end, and is set on the socket. -/
theorem permit_bootstrap_run {answer} (run : Udp.permit_bootstrap mem s at_ = ok (answer, s')) :
    s' = s ∨ ∃ s1 slot back, (s1 = s ∨ ∃ port, Udp.revoke_ended mem s port = ok s1) ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s1.rows at_ = ok (slot, back) ∧
      s' = { s1 with rows := back (slot.map fun sock => { sock with bootstrap := .Acquiring }) } := by
  unfold Udp.permit_bootstrap at run
  obtain ⟨acquires, _, run⟩ := Library.bind_ok_inv run
  cases acquires with
  | false => exact .inl (Library.ok_pair_inj run).2.symm
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none => exact .inl (Library.ok_pair_inj run).2.symm
    | some sock =>
      obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact .inl (Library.ok_pair_inj run).2.symm
      split at run
      · exact .inl (Library.ok_pair_inj run).2.symm
      obtain ⟨shared, _, run⟩ := Library.bind_ok_inv run
      split at run
      · exact .inl (Library.ok_pair_inj run).2.symm
      obtain ⟨s1, revoked, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
      refine .inr ⟨s1, slot, back, ?_, row, ?_⟩
      · split at revoked
        · exact .inl (Library.ok_inj revoked).symm
        · exact .inr ⟨_, revoked⟩
      · cases slot <;> exact (Library.ok_pair_inj run).2.symm

/-- The end of a permission writes the socket alone. -/
theorem end_bootstrap_run (run : Udp.end_bootstrap mem s at_ = ok s') :
    ∃ slot back, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (slot, back) ∧
      s' = { s with rows := back (slot.map fun sock => { sock with bootstrap := .Off }) } := by
  unfold Udp.end_bootstrap at run
  obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
  refine ⟨slot, back, row, ?_⟩
  cases slot <;> exact (Library.ok_inj run).symm

end UdpEffect
