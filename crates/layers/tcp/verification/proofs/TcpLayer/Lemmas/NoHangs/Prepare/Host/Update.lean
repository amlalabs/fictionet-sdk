import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame

/-! # `nhSilent` across one row's write-back

`nhSilent_le_of_row`: a host step that writes one row back, keeps every
other row, the owed ring's length and the deferral, and moves the clock only
within `effAt now` (`effAt_of_frame`), changes `nhSilent now` by that row's
`rowSilent` only. `nhSilent_le_of_reset_move`: when it also puts one reply on
the owed ring (at most 2), the row must lose at least 2. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- An offer's frame keeps `effAt now`. -/
theorem effAt_of_frame {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (f : TcpLayerColdWalk.OfferFrame (TcpLayerStepClock.clockAt now) s s') :
    effAt now s' = effAt now s := by
  have h1 := f.clock_ge
  have h2 := f.clock_le
  rw [TcpLayerStepClock.clockAt_val] at h2
  rw [effAt_eq, effAt_eq, TcpLayerStepClock.effNow_val, TcpLayerStepClock.effNow_val]
  omega

theorem replyPart_congr {e : Nat} {s s' : Tcp M Bf Rn Rw Ow} (ho : s'.owed_len = s.owed_len)
    (ha : s'.deferred_at = s.deferred_at) (hw : TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s) :
    replyPart e s' = replyPart e s := by
  unfold replyPart; rw [ho, ha, hw]

/-- Choosing a later reply does not raise `nhSilent`; it reads no choice of a segment. -/
theorem nhSilent_le_of_ahead {now : U64} {t : Tcp M Bf Rn Rw Ow} {behind : Usize} {prepared : Prepared}
    (ahead : (TcpEffect.chosenOwed t).val ≤
      (TcpEffect.chosenOwed ({ t with owed_behind := behind } : Tcp M Bf Rn Rw Ow)).val) :
    nhSilent mem now { t with owed_behind := behind, prepared := prepared } ≤ nhSilent mem now t := by
  refine Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le_sub_left ?_ _) _) _
  change (if t.deferred_at.val = effAt now t then _ else 0) ≤ if t.deferred_at.val = effAt now t then _ else 0
  split
  · exact ahead
  · exact le_rfl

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
    (ha : s'.deferred_at = s.deferred_at) (hw : TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s)
    (hle : rowSilent (effAt now s) (marksAt (effAt now s) s) row' ≤
      rowSilent (effAt now s) (marksAt (effAt now s) s) row) :
    nhSilent mem now s' ≤ nhSilent mem now s := by
  have upd := sumRows_update mem s.rows s'.rows (rowSilent (effAt now s) (marksAt (effAt now s) s))
    n at_ row row' hcnt hcnt' hat hr hr' hoth
  unfold nhSilent
  rw [heff, marksAt_congr ha, replyPart_congr ho ha hw]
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
    (ha : s'.deferred_at = s.deferred_at) (hw : TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s)
    (hle : rowSilent (effAt now s) (marksAt (effAt now s) s) row' + 2 ≤
      rowSilent (effAt now s) (marksAt (effAt now s) s) row) :
    nhSilent mem now s' ≤ nhSilent mem now s := by
  have upd := sumRows_update mem s.rows s'.rows (rowSilent (effAt now s) (marksAt (effAt now s) s))
    n at_ row row' hcnt hcnt' hat hr hr' hoth
  unfold nhSilent replyPart
  rw [heff, marksAt_congr ha, ha, hw]
  omega

/-- Steps that keep every row read, the owed ring's length and the deferral,
and `effAt now`, keep `nhSilent now`. -/
theorem nhSilent_eq_of_rows {now : U64} {s s' : Tcp M Bf Rn Rw Ow}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (heff : effAt now s' = effAt now s) (ho : s'.owed_len = s.owed_len)
    (ha : s'.deferred_at = s.deferred_at) (hw : TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s) :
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
  unfold nhSilent
  rw [heff, marksAt_congr ha, replyPart_congr ho ha hw, hsum]

end TcpLayerNoHangs
