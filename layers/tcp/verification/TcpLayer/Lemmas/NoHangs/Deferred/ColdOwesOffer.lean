import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.StepClock

/-! # Planning a row's segment does not raise `coldOwes`

`coldOwes` counts the rows marked deferred that owe again. A row's mark
(`COLD_DEFERRED`) is set only by `deferred_chosen`; `plan_row` keeps it
(`plan_row_cold_owes`), and so does moving a row's abort reset to the owed
ring (`offer_reset`), which leaves the row owing only if it owed. So:

* `offer_reset_coldOwes_le`: `offer_reset` does not raise `coldOwes`.
* `offerTail_coldOwes_le`: the plan step of an offer (`offerTail`) does not
  raise it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst
open TcpLayerStepClock (stepped step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type}

theorem coldOwesBit_le_of {B E : Type} {r r' : conn.Conn B E}
    (hc : coldBit r' = coldBit r) (ho : r'.owes = true → r.owes = true) :
    coldOwesBit r' ≤ coldOwesBit r := by
  unfold coldOwesBit
  by_cases h1 : (r'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ r'.owes = true
  · have h2 : (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ r.owes = true := by
      refine ⟨?_, ho h1.2⟩
      unfold coldBit at hc
      rw [← hc]
      exact h1.1
    rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h1]
    exact Nat.zero_le _

variable (mem : memory.Memory M Bf Rn Rw Ow)

/-- One row rewritten, its `coldOwesBit` not raised: `coldOwes` not raised. -/
theorem coldOwes_update_le {s s' : Tcp M Bf Rn Rw Ow} {n at_ : Usize} {r r' : conn.Conn Bf Rn}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (hlt : at_.val < n.val)
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r))
    (hr' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some r'))
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hle : coldOwesBit r' ≤ coldOwesBit r) :
    coldOwes mem s' ≤ coldOwes mem s := by
  have := sumRows_update mem s.rows s'.rows coldOwesBit n at_ r r' hcnt hcnt' hlt hr hr' hother
  unfold coldOwes
  omega

/-- A row written back through `row_mut`, its `coldOwesBit` not raised. -/
theorem coldOwes_back_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s s' : Tcp M Bf Rn Rw Ow} {n at_ : Usize} {r r' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hlt : at_.val < n.val)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some r, back))
    (hrows : s'.rows = back (some r'))
    (hle : coldOwesBit r' ≤ coldOwesBit r) :
    coldOwes mem s' ≤ coldOwes mem s := by
  obtain ⟨o0, back0, hr0, hm0⟩ := hRows.1 s.rows at_
  rw [hmut] at hm0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hm0)
  obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ r back hmut r'
  refine coldOwes_update_le mem hcnt (by rw [hrows]; exact hc1.trans hcnt) hlt hr0
    (by rw [hrows, hread1 at_]; simp) (fun j hj => by rw [hrows, hread1 j]; simp [hj]) hle

/-- **`offer_reset` does not raise `coldOwes`.** -/
theorem offer_reset_coldOwes_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s s' : Tcp M Bf Rn Rw Ow} {at_ n : Usize} {now : U64} {o : Option Usize}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hlt : at_.val < n.val)
    (h : Tcp.offer_reset mem s at_ now = ok (o, s')) :
    coldOwes mem s' ≤ coldOwes mem s := by
  simp only [TcpEffect.Tcp.offer_reset_eq] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact le_refl _
  · rw [step_clock_eq, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    rw [hst_rows] at h
    obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
    rw [hmut0, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    cases o0 with
    | none =>
      have hbn : back0 none = s.rows := hRows.2.2.2 s.rows at_ back0 hmut0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
      change sumRows mem (back0 none) coldOwesBit ≤ sumRows mem s.rows coldOwesBit
      rw [hbn]
    | some row =>
      cases hr : row.reset with
      | None =>
        simp only [hr] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact coldOwes_back_le mem hRows hcnt hlt hmut0 rfl (le_refl _)
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        simp only [hr] at h
        obtain ⟨⟨st', b⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
        obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
        obtain ⟨_, _, _, hs2eq⟩ := TcpEffect.owe_with_ts_frame mem hs2
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
        have howes : b1 = true → row.owes = true := by
          intro hb
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hb1
            rw [ok_inj hb1]; exact hb
          · simp only [↓reduceIte] at hb1
            rw [← ok_inj hb1] at hb; cases hb
        have hnew : coldOwesBit ({ row with
            incarnation := { row.incarnation with state := st' }
            owes := b1
            reset := conn.Reset.None } : conn.Conn Bf Rn) ≤ coldOwesBit row :=
          coldOwesBit_le_of rfl howes
        exact coldOwes_back_le mem hRows hcnt hlt hmut0 (by rw [hs2eq]) hnew

/-- **The plan step of an offer does not raise `coldOwes`.** -/
theorem offerTail_coldOwes_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s s' : Tcp M Bf Rn Rw Ow} {at_ n : Usize} {now : U64} {o : Option Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hlt : at_.val < n.val)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (h : TcpLayerTopTimersProgress.offerTail mem s at_ now row back = ok (o, s')) :
    coldOwes mem s' ≤ coldOwes mem s := by
  unfold TcpLayerTopTimersProgress.offerTail at h
  cases howes : row.owes with
  | false =>
    simp only [howes, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact coldOwes_back_le mem hRows hcnt hlt hmut rfl (le_refl _)
  | true =>
    simp only [howes, ↓reduceIte] at h
    obtain ⟨⟨r, b1⟩, hrb, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i, eff⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨res, c, b3⟩, planned, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨b4, selected, flags⟩, replanned, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have first := (plan_row_cold_owes mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst eff s.key { row with owes := true, reset := r } c
        s.built b3 res planned).1
      have hsel : coldBit selected = coldBit row := by
        unfold TcpLayerTopTimersProgress.offerReplan at replanned
        split at replanned
        · obtain ⟨⟨code, cand, packet⟩, second, result⟩ := bind_ok_inv replanned
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj result)
          exact ((plan_row_cold_owes mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst eff s.key c _ b3 _ _ second).1).trans
            first
        · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj replanned)
          exact first
      have hle : coldOwesBit selected ≤ coldOwesBit row :=
        coldOwesBit_le_of hsel (fun _ => howes)
      split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact coldOwes_back_le mem hRows hcnt hlt hmut rfl hle
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact coldOwes_back_le mem hRows hcnt hlt hmut rfl hle
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hr_eq : r = row.reset := by
        cases hreset : row.reset <;> rw [hreset] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
      have hrow_eq : ({ row with owes := true, reset := r } : conn.Conn Bf Rn) = row := by
        rw [hr_eq, ← howes]
      rw [hrow_eq] at h
      have hmid : coldOwes mem { s with rows := back (some row) } ≤ coldOwes mem s :=
        coldOwes_back_le mem hRows hcnt hlt hmut rfl (le_refl _)
      obtain ⟨hc1, _⟩ := hRows.2.1 s.rows at_ row back hmut row
      exact (offer_reset_coldOwes_le mem hRows (s := { s with rows := back (some row) })
        (n := n) (by exact hc1.trans hcnt) hlt h).trans hmid

end TcpLayerNoHangs
