import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt

/-! # `offer_reset` does not raise `mssBudget`

`offer_reset_mssBudget_le`: `Tcp::offer_reset` (lib.rs) writes back the row it
read, unchanged when it owes no reset, and otherwise with its reset moved onto
the owed ring (`owes`, `reset` written; `owe_with_ts` keeps the rows): every
row's state and send MSS are kept. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerStepClock (stepped step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopTimersBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem offer_reset_mssBudget_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (h : Tcp.offer_reset mem s at_ now = ok (o, s1)) :
    mssBudget mem s1 ≤ mssBudget mem s := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨places, _, h⟩ := bind_ok_inv h
  split at h
  · rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1; exact le_refl _
  · rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
    have hsr : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    rw [hsr] at h
    obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
    rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases o0 with
    | none =>
      have hbn : back0 none = s.rows := hRows.2.2.2 s.rows at_ back0 hmut0
      rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1
      change sumRows mem (back0 none) rowMssBudget ≤ sumRows mem s.rows rowMssBudget
      rw [hbn]
    | some row =>
      cases hr : row.reset with
      | None =>
        simp only [hr] at h
        rcases Prod.mk.inj (ok_inj h) with ⟨_, hs1⟩; subst hs1
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        have mss := mssBudget_update mem (s := s) (s' := { s with rows := back0 (some row) })
          (before := row) (after := row)
          hcnt (hc1.trans hcnt) hat hrow0
          (by show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _; rw [hread1 at_]; simp)
          (fun j hj => by show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _; rw [hread1 j]; simp [hj])
        change sumRows mem (back0 (some row)) rowMssBudget ≤ sumRows mem s.rows rowMssBudget
        change sumRows mem (back0 (some row)) rowMssBudget + _ = _ + _ at mss
        omega
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        simp only [hr] at h
        obtain ⟨⟨st', b⟩, hst', h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨b1, _, h⟩ := bind_ok_inv h
        obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o1, _, h⟩ := bind_ok_inv h
        have hs1_eq : s1 = { s2 with prepared := Prepared.Reset } := by
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          exact (Prod.mk.inj (ok_inj h)).2.symm
        subst hs1_eq
        have hst_eq : st' = row.incarnation.state := by
          cases hs : row.incarnation.state <;> rw [hs] at hst' <;>
            exact (Prod.mk.inj (ok_inj hst')).1.symm
        subst hst_eq
        let r2 : conn.Conn Bf Rn :=
          { row with incarnation.state := row.incarnation.state, owes := b1, reset := conn.Reset.None }
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 r2
        obtain ⟨hrows2, _, _, _, _⟩ :=
          owe_with_burst_fields mem _ s2 ends (.Reset sq) tos hop ts_p ts_v ts_e hs2
        dsimp only at hrows2
        have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok n := by
          rw [hrows2]; exact hc1.trans hcnt
        have hhr2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ =
            ok (some r2) := by
          rw [hrows2, hread1 at_]; simp
        have hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
          intro j hj; rw [hrows2, hread1 j]; simp [hj]
        have mss := mssBudget_update mem (s := s) (s' := s2) hcnt hcnt2 hat hrow0 hhr2 hother
        have same : rowMssBudget r2 = rowMssBudget row := rfl
        change mssBudget mem s2 ≤ mssBudget mem s
        omega

end TcpLayerTopTimersBurst
