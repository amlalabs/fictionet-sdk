import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes

/-! # A row's deferral mark leaves only its idle timer in `tickingCount`

`tickingCount` (a level of `retryBurst`) counts of a row marked deferred its
idle timer alone (`tickingCount_marked`), since only the user timeout ticks
it, and of a row not marked and not CLOSED at least one more than that
(`tickingCount_pos`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

theorem tickingCount_marked {B E : Type} (clk : U64) {r : conn.Conn B E} (marked : coldBit r ≠ 0) :
    tickingCount clk r = timerReached r.incarnation.timers.idle clk := by
  have m' : (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := marked
  unfold tickingCount
  rw [ite_eq_left m']

theorem tickingCount_pos {B E : Type} (clk : U64) {r : conn.Conn B E} (unmarked : coldBit r = 0)
    (live : r.incarnation.state ≠ .Closed) :
    timerReached r.incarnation.timers.idle clk + 1 ≤ tickingCount clk r := by
  have u' : ¬ ((r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) := fun hc => hc unmarked
  unfold tickingCount
  rw [ite_eq_right u']
  cases hs : r.incarnation.state
  all_goals first
    | exact absurd hs live
    | (simp only []; omega)

end TcpLayerNoHangs
