import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame

/-! # `nhSilent` across one row's write-back

`nhSilent_le_of_row`: a host step that writes one row back, keeps every
other row, the owed ring's length and the deferral, and moves the clock only
within `effAt now` (`effAt_of_frame`), changes `nhSilent now` by that row's
`rowSilent` only. `nhSilent_le_of_reset_move`: when it also puts one reply on
the owed ring (2 for the place, at most 1 for the head), the row must lose
at least 3. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `effAt now` is the clock `step_clock` answers at `now`. -/
theorem effAt_eq_effNow (now : U64) (s : Tcp M Bf Rn Rw Ow) :
    effAt now s = (TcpLayerStepClock.effNow s now).val := by
  rw [TcpLayerStepClock.effNow_val]
  unfold effAt Machines.callTime
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  rw [hmax, hfar]
  split <;> omega

/-- An offer's frame keeps `effAt now`. -/
theorem effAt_of_frame {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (f : TcpLayerColdWalk.OfferFrame (TcpLayerStepClock.clockAt now) s s') :
    effAt now s' = effAt now s := by
  have h1 := f.clock_ge
  have h2 := f.clock_le
  rw [TcpLayerStepClock.clockAt_val] at h2
  rw [effAt_eq_effNow, effAt_eq_effNow, TcpLayerStepClock.effNow_val, TcpLayerStepClock.effNow_val]
  omega

/-- The head bit of `nhSilent`. -/
noncomputable def headBit (e : Nat) (s : Tcp M Bf Rn Rw Ow) : Nat := by
  classical
  exact if 0 < s.owed_len.val ∧ ¬ owedDeferredAt e s then 1 else 0

theorem nhSilent_eq (now : U64) (s : Tcp M Bf Rn Rw Ow) :
    nhSilent mem now s = 2 * s.owed_len.val + headBit (effAt now s) s +
      sumRows mem s.rows (rowSilent (effAt now s) (marksAt (effAt now s) s)) := by
  unfold nhSilent headBit; rfl

theorem headBit_le (e : Nat) (s : Tcp M Bf Rn Rw Ow) : headBit e s ≤ 1 := by
  unfold headBit; split <;> omega

theorem headBit_congr {e : Nat} {s s' : Tcp M Bf Rn Rw Ow} (ho : s'.owed_len = s.owed_len)
    (ha : s'.deferred_at = s.deferred_at) (hm : s'.deferred_mask = s.deferred_mask) :
    headBit e s' = headBit e s := by
  unfold headBit owedDeferredAt; rw [ho, ha, hm]

theorem marksAt_congr {e : Nat} {s s' : Tcp M Bf Rn Rw Ow} (ha : s'.deferred_at = s.deferred_at) :
    marksAt e s' = marksAt e s := by
  unfold marksAt; rw [ha]

/-- **One row written back.** -/
theorem nhSilent_le_of_row {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {n at_ : Usize}
    {row row' : conn.Conn Bf Rn}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (hat : at_.val < n.val)
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hr' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hoth : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (heff : effAt now s' = effAt now s) (ho : s'.owed_len = s.owed_len)
    (ha : s'.deferred_at = s.deferred_at) (hm : s'.deferred_mask = s.deferred_mask)
    (hle : rowSilent (effAt now s) (marksAt (effAt now s) s) row' ≤
      rowSilent (effAt now s) (marksAt (effAt now s) s) row) :
    nhSilent mem now s' ≤ nhSilent mem now s := by
  have upd := sumRows_update mem s.rows s'.rows (rowSilent (effAt now s) (marksAt (effAt now s) s))
    n at_ row row' hcnt hcnt' hat hr hr' hoth
  rw [nhSilent_eq, nhSilent_eq, heff, marksAt_congr ha, headBit_congr ho ha hm, ho]
  omega

/-- **One row's reset moved onto the owed ring.** -/
theorem nhSilent_le_of_reset_move {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {n at_ : Usize}
    {row row' : conn.Conn Bf Rn}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n)
    (hat : at_.val < n.val)
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hr' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hoth : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (heff : effAt now s' = effAt now s) (ho : s'.owed_len.val ≤ s.owed_len.val + 1)
    (ha : s'.deferred_at = s.deferred_at)
    (hle : rowSilent (effAt now s) (marksAt (effAt now s) s) row' + 3 ≤
      rowSilent (effAt now s) (marksAt (effAt now s) s) row) :
    nhSilent mem now s' ≤ nhSilent mem now s := by
  have upd := sumRows_update mem s.rows s'.rows (rowSilent (effAt now s) (marksAt (effAt now s) s))
    n at_ row row' hcnt hcnt' hat hr hr' hoth
  have h1 := headBit_le (effAt now s) s'
  rw [nhSilent_eq, nhSilent_eq, heff, marksAt_congr ha]
  omega

/-- Steps that keep every row read, the owed ring's length and the deferral,
and `effAt now`, keep `nhSilent now`. -/
theorem nhSilent_eq_of_rows {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (heff : effAt now s' = effAt now s) (ho : s'.owed_len = s.owed_len)
    (ha : s'.deferred_at = s.deferred_at) (hm : s'.deferred_mask = s.deferred_mask) :
    nhSilent mem now s' = nhSilent mem now s := by
  have hsum : sumRows mem s'.rows (rowSilent (effAt now s) (marksAt (effAt now s) s)) =
      sumRows mem s.rows (rowSilent (effAt now s) (marksAt (effAt now s) s)) := by
    unfold sumRows
    have hrc : rowsCount mem s'.rows = rowsCount mem s.rows := by
      unfold rowsCount; rw [hc]
    rw [hrc]
    apply list_range_sum_congr
    intro k _
    exact rowVal_congr_at mem _ _ _ k (fun u _ => hrows u)
  rw [nhSilent_eq, nhSilent_eq, heff, marksAt_congr ha, headBit_congr ho ha hm, ho, hsum]

end TcpLayerNoHangs
