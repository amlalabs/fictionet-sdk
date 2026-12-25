import TcpLayer.Inv.TopInv.RowDefs.EcnEcho
import TcpLayer.Inv.TopInv.RowDefs.TimerStart

/-! # Where the hold of an ECN-Echo came from

A row under the hold of RFC 3168 section 6.1.2 has the echo that started it on its log. The hold ends
at most one timeout after that echo and what it set off, and no timer ran out since. -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerEcnEcho
open TcpLayerRtoWhole
variable {Message : Type} {p : RtoProfile} {a : Agreed} {tr es : List (Entry Message)} {ends : Rat}

/-- An echo of the log, the first of its window, started a hold that ends no later than `ends`, and no
timer ran out since. -/
def EchoHoldsUntil (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (ends : Rat) : Prop :=
  ∃ i x m, tr[i]? = some (.received x m) ∧ EchoAtOneSegment a (tr.take i) x ∧
    ends ≤ (x.t : Rat) + wholeRto p a (tr.take (reactionEnd tr i)) ∧
    ∀ k, i < k → tr[k]?.bind Entry.ecnHoldExpiry? = none

/-- The hold goes on over entries that are no expiry and set off no sample next. -/
theorem EchoHoldsUntil.append (held : EchoHoldsUntil p a tr ends)
    (noExpiry : ∀ e ∈ es, e.ecnHoldExpiry? = none)
    (noSample : ∀ e ∈ es.takeWhile Entry.isReaction, e.isRtt = false) :
    EchoHoldsUntil p a (tr ++ es) ends := by
  obtain ⟨i, x, m, at_, echo, bound, none_⟩ := held
  obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp at_
  refine ⟨i, x, m, by rwa [List.getElem?_append_left inside], ?_, ?_, fun k after => ?_⟩
  · rwa [List.take_append_of_le_length inside.le]
  · rwa [TcpLayerTimerStart.wholeRto_reactionEnd_append at_ noSample]
  · by_cases old : k < tr.length
    · rw [List.getElem?_append_left old]
      exact none_ k after
    · rw [List.getElem?_append_right (Nat.le_of_not_lt old)]
      cases found : es[k - tr.length]? with
      | none => rfl
      | some e => exact noExpiry e (List.mem_of_getElem? found)

/-- The echo that comes now starts a hold for the timeout after the whole step. -/
theorem EchoHoldsUntil.start {x : Rx} {m : RecvMore} (echo : EchoAtOneSegment a tr x)
    (quiet : rtoAfter p a (tr ++ .received x m :: es) =
      rtoAfter p a (tr ++ .received x m :: es.takeWhile Entry.isReaction))
    (noSamples : ∀ e ∈ es.dropWhile Entry.isReaction, e.isRtt = false)
    (noExpiry : ∀ e ∈ es, e.ecnHoldExpiry? = none)
    (bound : ends ≤ (x.t : Rat) + wholeRto p a (tr ++ .received x m :: es)) :
    EchoHoldsUntil p a (tr ++ .received x m :: es) ends := by
  obtain ⟨k, e, at_, ⟨here, rfl⟩, most⟩ := TcpLayerTimerStart.StartedBy.set
    (P := fun before e => before = tr ∧ e = .received x m) ⟨rfl, rfl⟩ quiet noSamples bound
  obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp at_
  have place := congrArg List.length here
  rw [List.length_take_of_le inside.le] at place
  refine ⟨k, x, m, at_, by rwa [here], most, fun j after => ?_⟩
  rw [List.getElem?_append_right (by omega)]
  obtain ⟨n, next⟩ : ∃ n, j - tr.length = n + 1 := ⟨j - tr.length - 1, by omega⟩
  rw [next, List.getElem?_cons_succ]
  cases found : es[n]? with
  | none => rfl
  | some e => exact noExpiry e (List.mem_of_getElem? found)

/-- While the hold stands its window of data is reduced: the echo is counted, and no new data went
since (`EceTimerOk`). -/
theorem EchoHoldsUntil.reduced (held : EchoHoldsUntil p a tr ends) (counted : EchoesCounted a tr)
    (timers : EceTimerOk p a tr) : reducedThisWindow a tr = true := by
  obtain ⟨i, x, m, at_, ⟨echo, -⟩, -, none_⟩ := held
  obtain ⟨off, last, most⟩ := counted i x m at_ echo
  obtain ⟨processed, ece, may, notYet, w, now, small⟩ := echo
  obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp at_
  have quiet : sentNew a tr = sentNew a (tr.take i) := by
    conv_lhs => rw [← List.take_append_drop i tr]
    refine sentNew_quiet fun j s n late sent => ?_
    rw [List.take_append_drop] at sent ⊢
    rw [List.length_take_of_le inside.le] at late
    by_contra new
    have after : i < j := late.lt_of_ne fun same => by
      rw [← same, at_] at sent
      cases sent
    obtain ⟨k, t, past, -, expiry, -⟩ := timers.1 i x m at_ processed ece may notYet w now small
      j s n after sent (Nat.pos_of_ne_zero new)
    exact nomatch (none_ k past).symm.trans expiry
  unfold reducedThisWindow
  rw [last]
  exact decide_eq_true (Or.inr (quiet.le.trans most))

end TcpLayerEcnEcho
