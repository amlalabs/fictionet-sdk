import TcpLayer.Lemmas.NoHangs.Prepare.Host.Update
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Lex6Le

/-! # Moving a row's abort reset onto the owed ring does not raise `nhSilent`

`offer_reset_silent_le`: `offer_reset` takes the reset an ABORT left owed
on a row (its reset bit, 4) and puts it on the owed ring (2 for the place,
at most 1 for the head). The row may stop owing (a CLOSED row), which lowers
its deferral bit if anything. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A row's owed reset taken off it lowers its `rowSilent` by 4. -/
theorem reset_move_row_le {B E : Type} (e : Nat) (m : Bool) (row : conn.Conn B E)
    {ends : conn.Ends} {sq : U32} {tos : U8} {hop : Option U8} {tp : Bool} {tv te : U32}
    (hr : row.reset = conn.Reset.Owed ends sq tos hop tp tv te) (b1 : Bool)
    (hb1 : b1 = false ∨ b1 = row.owes) :
    rowSilent e m ({ row with
        incarnation := { row.incarnation with state := row.incarnation.state },
        owes := b1, reset := conn.Reset.None }) + 4 ≤ rowSilent e m row := by
  have hr1 : resetBit row = 1 := by unfold resetBit; rw [hr]
  have hd : (if b1 = true ∨ coldAt m row = false then 1 else 0) ≤
      (if row.owes = true ∨ coldAt m row = false then 1 else 0) := by
    rcases hb1 with h | h
    · rw [h]; split <;> split <;> simp_all
    · rw [h]
  unfold rowSilent
  show (if b1 = true ∨ coldAt m row = false then 1 else 0) +
      8 * tickingAt e (coldAt m row) row + 8 * probeAnsBit row + 4 * 0 +
      flightPart e (coldAt m row) row + 4 ≤ _
  omega

/-- **`offer_reset` does not raise `nhSilent`.** -/
theorem offer_reset_silent_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (o : Option Usize) (n : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (h : Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    nhSilent mem now s1 ≤ nhSilent mem now s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
      (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  have frame := TcpLayerColdWalk.offer_reset_frame mem s at_ _ o s1 h
  have heff := effAt_of_frame frame
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨places, _, h⟩ := bind_ok_inv h
  split at h
  · rcases Prod.mk.inj (ok_inj h) with ⟨_, rfl⟩
    exact ⟨le_refl _, hcnt, fun _ _ _ => rfl⟩
  · rw [TcpLayerStepClock.step_clock_eq, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    have hst_rows : (TcpLayerStepClock.stepped s (TcpLayerStepClock.clockAt now)).rows = s.rows := by
      unfold TcpLayerStepClock.stepped; split <;> rfl
    have hst_owed : (TcpLayerStepClock.stepped s (TcpLayerStepClock.clockAt now)).owed_len =
        s.owed_len := by unfold TcpLayerStepClock.stepped; split <;> rfl
    have hst_dm : (TcpLayerStepClock.stepped s (TcpLayerStepClock.clockAt now)).deferred_mask =
        s.deferred_mask := by unfold TcpLayerStepClock.stepped; split <;> rfl
    have hst_da : (TcpLayerStepClock.stepped s (TcpLayerStepClock.clockAt now)).deferred_at =
        s.deferred_at := by unfold TcpLayerStepClock.stepped; split <;> rfl
    rw [hst_rows] at h
    obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
    rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases o0 with
    | none =>
      have hbn : back0 none = s.rows := hRows.2.2.2 s.rows at_ back0 hmut0
      rcases Prod.mk.inj (ok_inj h) with ⟨_, rfl⟩
      refine ⟨le_of_eq (nhSilent_eq_of_rows (by rw [hbn]) (fun j => by rw [hbn]) heff hst_owed hst_da
        hst_dm), by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count (back0 none) = _
                    rw [hbn]; exact hcnt, fun _ j _ => by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 none) j = _
          rw [hbn]⟩
    | some row =>
      cases hr : row.reset with
      | None =>
        simp only [hr] at h
        rcases Prod.mk.inj (ok_inj h) with ⟨_, rfl⟩
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        have same : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            (back0 (some row)) j = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
          intro j
          rw [hread1 j]
          split
          · rename_i hj; subst hj; exact hrow0.symm
          · rfl
        exact ⟨le_of_eq (nhSilent_eq_of_rows hc1 same heff hst_owed hst_da hst_dm), hc1.trans hcnt,
          fun _ j _ => same j⟩
      | Owed ends sq tos hop tp tv te =>
        simp only [hr] at h
        obtain ⟨⟨st', b⟩, hstb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
        obtain ⟨self2, howe, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        rcases Prod.mk.inj (ok_inj h) with ⟨rfl, rfl⟩
        have hst'eq : st' = row.incarnation.state := by
          cases hs : row.incarnation.state <;> simp only [hs] at hstb <;>
            exact (Prod.mk.inj (ok_inj hstb)).1.symm
        subst hst'eq
        have hb1' : b1 = false ∨ b1 = row.owes := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb1 <;>
            (obtain rfl := ok_inj hb1) <;> simp
        obtain ⟨hrows2, _, _, hda2, howe2⟩ := owe_with_burst_fields mem _ self2 _ _ _ _ _ _ _ howe
        let row' : conn.Conn Bf Rn := { row with
          incarnation := { row.incarnation with state := row.incarnation.state },
          owes := b1, reset := conn.Reset.None }
        obtain ⟨hc2, hread2⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row'
        have hcnt2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self2.rows = ok n := by
          rw [hrows2]; exact hc2.trans hcnt
        refine ⟨?_, hcnt2, fun hc => by cases hc⟩
        have howe3 : self2.owed_len.val ≤ s.owed_len.val + 1 := by
          have h3 := howe2; dsimp only at h3; rw [hst_owed] at h3; exact h3
        have hda3 : self2.deferred_at = s.deferred_at := by
          have h3 := hda2; dsimp only at h3; rw [hst_da] at h3; exact h3
        refine nhSilent_le_of_reset_move (row := row) (row' := row') hcnt hcnt2 hat hrow0 ?_ ?_ heff
          howe3 hda3 ?_
        · rw [hrows2]; change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row')) at_ = _
          rw [hread2 at_]; simp
        · intro j hj
          rw [hrows2]; change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row')) j = _
          rw [hread2 j]; simp [hj]
        · exact le_trans (Nat.add_le_add_left (by decide) _)
            (reset_move_row_le (effAt now s) (marksAt (effAt now s) s) row hr b1 hb1')

end TcpLayerNoHangs
