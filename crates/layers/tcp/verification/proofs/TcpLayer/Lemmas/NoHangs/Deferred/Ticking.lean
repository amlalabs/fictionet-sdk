import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes

/-! # A row's deferral mark leaves its idle timer and its probe in `tickingCount`

`tickingCount` (a level of `retryBurst`) counts of a row marked deferred its
idle timer and the work of its probes (`tickingCount_marked`), since only the
user timeout ticks it, and of a row not marked and not CLOSED at least one more than that
(`tickingCount_pos`), in SYN-RECEIVED with SND.NXT sent back at
least two (`tickingCount_syn_received`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

theorem tickingCount_marked {B E : Type} (clk : U64) {r : conn.Conn B E} (marked : coldBit r ≠ 0) :
    tickingCount clk r = timerReached r.incarnation.timers.idle clk + probeWork clk r := by
  have m' : (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := marked
  unfold tickingCount
  rw [ite_eq_left m']

theorem tickingCount_pos {B E : Type} (clk : U64) {r : conn.Conn B E} (unmarked : coldBit r = 0)
    (live : r.incarnation.state ≠ .Closed) :
    timerReached r.incarnation.timers.idle clk + probeWork clk r + 1 ≤ tickingCount clk r := by
  have u' : ¬ ((r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) := fun hc => hc unmarked
  unfold tickingCount
  rw [ite_eq_right u']
  have := liveCount_pos (timerReached r.incarnation.timers.retransmit clk) 1 live
  omega

theorem tickingCount_syn_received {B E : Type} (clk : U64) {r : conn.Conn B E} (unmarked : coldBit r = 0)
    (syn : r.incarnation.state = .SynReceived)
    (back : r.incarnation.send.next.val ≤ r.incarnation.send.una.val) :
    probeWork clk r + 2 ≤ tickingCount clk r := by
  have u' : ¬ ((r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) := fun hc => hc unmarked
  unfold tickingCount
  rw [ite_eq_right u', liveCount_syn _ _ syn, ite_eq_right (Nat.not_lt.mpr back)]
  omega

end TcpLayerNoHangs
