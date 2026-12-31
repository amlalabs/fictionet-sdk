import LinkLayer.Top.Called.NeverDeferred
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.LookupKeepsPlace

/-! # Link wakes for neighbour timers

A lookup that may be asked for again, or the end of a cooldown, in the state reached by the Link log bounds the public wake. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop
open _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {clock : U64} {log : List LinkConfigEv}
  {crossed : LinkCrossed} {cs : LinkConfigState} {config : memory.Config}

private theorem wake_by_timer (called : LinkCalled config False s) {t : Nat}
    (timer : s.due.val < U64.max ∧ s.due.val ≤ t) :
    ∃ w, lm.layer.wake s = ok w ∧ w.val ≠ U64.max ∧ w.val ≤ t := by
  have free : LinkEffect.deferredAt s.deferred s.now = false := by
    rw [called.never_deferred]
    rfl
  refine ⟨LinkEffect.plainWake s, LinkEffect.wake_plain lm.mem s free, ?_⟩
  have early : (LinkEffect.plainWake s).val ≤ s.due.val := by
    unfold LinkEffect.plainWake
    split
    · exact Nat.zero_le _
    · split
      · scalar_tac
      · exact le_rfl
  omega

/-- Until Link wakes, a neighbour that it looks up keeps its place, when an address is assigned to ask from. -/
theorem LinkClockRelBody.lookup_keeps_or_wakes (rel : LinkClockRelBody c₀ s clock log crossed cs)
    (called : LinkCalled config False s) (assigned : ∃ a, cs.state.nd.assignedUnicast a = true)
    {hop : Ip6} {entry : Entry} (cached : cs.state.nd.cache hop = some entry)
    (incomplete : entry.reach = .incomplete) (t : Nat) :
    LookupKeepsPlace cs.state.nd t hop ∨ ∃ w, lm.layer.wake s = ok w ∧ w.val ≠ U64.max ∧ w.val ≤ t := by
  have inv := rel.at_target.inv
  by_cases rests : s.due.val = U64.max ∨ t < s.due.val
  · exact .inl (lookup_keeps inv (fun waits => (inv.awaitsTest_iff.mp waits).1 assigned) rests cached incomplete)
  · exact .inr (wake_by_timer called (by scalar_tac))

/-- Link wakes by the end of a cooldown that was still in force at or after the log's clock. -/
theorem LinkClockRelBody.wake_by_cooldown (rel : LinkClockRelBody c₀ s clock log crossed cs)
    (called : LinkCalled config False s) {hop : U128} (nonzero : hop ≠ 0#u128)
    {from_ t : Nat} (clock_le : clock.val ≤ from_) (cooling : cs.state.nd.CoolingDown (ip6Of hop) from_)
    (ended : ¬ cs.state.nd.CoolingDown (ip6Of hop) t) :
    ∃ w, lm.layer.wake s = ok w ∧ w.val ≠ U64.max ∧ w.val ≤ t := by
  obtain ⟨expiry, recorded, live⟩ := cooling
  have inv := rel.at_target.inv
  obtain ⟨row, member, rfl, failed, deadline⟩ :=
    (inv.nd_cooldown hop nonzero expiry (clock_le.trans_lt live)).mp recorded
  have bound := (inv.due_bound.2.2.1 row member nonzero).1
  have finite := (inv.cache_failed row member nonzero failed).2.2
  have expired : expiry ≤ t := Nat.le_of_not_gt fun later => ended ⟨expiry, recorded, later⟩
  exact wake_by_timer called ⟨bound.trans_lt finite, bound.trans (deadline.trans_le expired)⟩

end LinkLayerForm
