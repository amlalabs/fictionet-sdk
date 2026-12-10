import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes

/-! # A row's deferral mark stops its timers in `tickingCount`

`tickingCount` (a level of `retryBurst`) reads a row marked deferred as
ticking nothing (`tickingCount_marked`), and a row not marked and not
CLOSED as ticking at least once (`tickingCount_pos`). So a step that does
not raise a live row's burst and marks it lowers it (`rowBurstLt_of_marked`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerNoHangs

theorem tickingCount_marked {B E : Type} (clk : U64) {r : conn.Conn B E} (marked : coldBit r ≠ 0) :
    tickingCount clk r = 0 := by
  have m' : (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := marked
  unfold tickingCount
  rw [ite_eq_left m']

theorem tickingCount_pos {B E : Type} (clk : U64) {r : conn.Conn B E} (unmarked : coldBit r = 0)
    (live : r.incarnation.state ≠ .Closed) : 1 ≤ tickingCount clk r := by
  have u' : ¬ ((r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) := fun hc => hc unmarked
  unfold tickingCount
  rw [ite_eq_right u']
  cases hs : r.incarnation.state
  all_goals first
    | exact absurd hs live
    | (simp only []; exact Nat.le_add_left _ _)

/-- A row step that does not raise the row's burst and marks a live unmarked
row deferred lowers it: the mark zeroes `tickingCount`, at least 1 for a
row that is not CLOSED. -/
theorem rowBurstLt_of_marked {B E : Type} {clk : U64} {r r' : conn.Conn B E}
    (hle : rowBurstLe clk r r') (unmarked : coldBit r = 0) (live : r.incarnation.state ≠ .Closed)
    (marked : coldBit r' ≠ 0) : rowBurstLt clk r r' := by
  have h0 := tickingCount_marked clk marked
  have h1 := tickingCount_pos clk unmarked live
  rcases hle with h4 | ⟨h4e, h3 | ⟨h3e, _⟩⟩
  · exact Or.inl h4
  · exact Or.inr ⟨h4e, Or.inl h3⟩
  · omega

end TcpLayerNoHangs
