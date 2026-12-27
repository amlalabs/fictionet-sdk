import FictionetLayerUdp.Groups.Udp_port_shared_loop
import UdpLayer.Lemmas.Rfc.SendQueue

/-! # `Udp::port_shared`, the one place proofs read it

`Udp::port_shared at port` walks the rows `0 .. count - 1` for a socket other
than the one at `at` bound to `port`. `port_shared_spec`: when it answers no,
no other row below the count holds a socket bound to `port`. This is the
only file that unfolds `Udp.port_shared` or `Udp.port_shared_loop`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem port_shared_loop_spec
    (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (t : R) (at' : Usize) (port : U16) (count : Usize) :
    ∀ (k : Nat) (other : Usize), count.val - other.val = k →
      ∃ b, Udp.port_shared_loop mem t at' port count other = ok b ∧
        (b = false → ∀ j : Usize, other.val ≤ j.val → j.val < count.val → ∀ o,
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some o) → j ≠ at' →
          o.port ≠ port) := by
  intro k
  induction k with
  | zero =>
    intro other hk
    have hlt : ¬ other < count := by scalar_tac
    refine ⟨false, ?_, fun _ j hj hj' => by omega⟩
    rw [Udp.port_shared_loop]
    simp [hlt]
  | succ k ih =>
    intro other hk
    have hlt : other < count := by scalar_tac
    obtain ⟨o, _, hrowAt⟩ := hlaw.agree t other
    have ho := hrowAt.row
    obtain ⟨o1, ho1, ho1v⟩ := ok_of_spec (Usize.add_spec (x := other) (y := 1#usize) (by scalar_tac))
    have ho1' : o1.val = other.val + 1 := by rw [ho1v]; rfl
    obtain ⟨b, hb, halone⟩ := ih o1 (by omega)
    have hnext : (∀ x, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t other = ok (some x) →
          other ≠ at' → x.port ≠ port) →
        b = false → ∀ j : Usize, other.val ≤ j.val → j.val < count.val → ∀ x,
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some x) → j ≠ at' →
          x.port ≠ port := by
      intro hn hbf j hj hj' x hx hne
      by_cases e : j.val = other.val
      · have : j = other := UScalar.eq_of_val_eq e
        subst this
        exact hn x hx hne
      · exact halone hbf j (by omega) hj' x hx hne
    rcases o with _ | x
    · refine ⟨b, ?_, hnext (fun x hx => by rw [ho, Result.ok.injEq] at hx; cases hx)⟩
      rw [Udp.port_shared_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, ho1, hb]
    · by_cases hT : other ≠ at' ∧ x.port = port
      · refine ⟨true, ?_, fun h => by cases h⟩
        rw [Udp.port_shared_loop]
        simp [hlt, ho, hT.1, hT.2]
      · refine ⟨b, ?_, hnext (fun x' hx' hne => by
          rw [ho, Result.ok.injEq, Option.some.injEq] at hx'; subst hx'
          exact fun h => hT ⟨hne, h⟩)⟩
        rw [Udp.port_shared_loop]
        have hc : ¬ ((other != at') && (x.port == port)) = true := by
          intro h; apply hT; simpa using h
        simp only [hlt, ↓reduceIte, ho, bind_ok]
        rw [ite_eq_right (by simpa using hc)]
        simp only [ho1, bind_ok, hb]

/-- When `port_shared` answers no, no socket below the count other than the
one at `at'` is bound to `port`. -/
theorem port_shared_spec
    (hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (self : Udp X M P R AD) (at' : Usize) (port : U16) (n : Usize)
    (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n) :
    ∃ b, Udp.port_shared mem self at' port = ok b ∧
      (b = false → ∀ j : Usize, j.val < n.val → ∀ o,
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok (some o) → j ≠ at' →
        o.port ≠ port) := by
  obtain ⟨b, hb, halone⟩ := port_shared_loop_spec mem hlaw self.rows at' port n (n.val - 0) 0#usize
    (by simp)
  refine ⟨b, ?_, fun hbf j hj o ho hne => halone hbf j (Nat.zero_le _) hj o ho hne⟩
  unfold Udp.port_shared
  simp [hn, hb]

end UdpEffect
