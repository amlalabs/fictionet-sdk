import LinkLayer.Top.LookupKeepsPlace
import StackProofs.Acceptance.Sent
import StackProofs.Top.Accept.HopSolicited

/-! # A lookup that keeps its place keeps the Neighbor Cache full -/

open LinkLayerTop

set_option autoImplicit false

namespace StackAccept

/-- A lookup that keeps its place by Link's record keeps it as the whole-stack statement reads that. -/
theorem full6_keeps {q : _root_.Link.Calls.NdState} {now : Nat} {a b : _root_.Link.Nd.Ip6} (asks : AsksFirst q b)
    (warm : ¬ q.CoolingDown b now) (looks : LooksUp (q.cache b)) (keeps : LookupKeepsPlace q now b) :
    q.sent b ≤ 3 ∧ (0 < q.sent b ∧ now < q.since b + q.vars.retransTimer ∨
      (∃ t ∈ (q.nsTimes b).getLast?, now < t + q.vars.retransTimer) ∨ Forgot6 q now b.toList) ∧
      (FailedBefore q b now → q.CoolingDown a now) := by
  obtain ⟨most, early, owed⟩ := keeps
  refine ⟨most, ?_, fun ⟨til, failed, before, _⟩ => (warm ⟨til, failed, before⟩).elim⟩
  rcases Nat.eq_zero_or_pos (q.sent b) with none_ | some_
  · exact .inr ((owed ((asks looks).resolve_right (· none_))).imp_right fun others => ⟨b, rfl, looks, none_, early, others⟩)
  · exact .inl ⟨some_, early⟩

end StackAccept
