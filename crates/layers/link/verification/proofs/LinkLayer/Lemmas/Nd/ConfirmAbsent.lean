import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.Write

/-! # A confirmation for a neighbour without an entry changes nothing -/

open Aeneas Aeneas.Std LinkLayerState

set_option autoImplicit false

namespace LinkStep

/-- A confirmation for a neighbour without an entry is a step that keeps the whole state. -/
theorem confirm_absent {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {t : Nat}
    (neighbor : U128) (clock : q.arp.clock = t) (missed : _root_.Link.Calls.missedAt c q.nd t false)
    (absent : q.nd.cache (ip6Of neighbor) = none) (owed : q.nd.owedNs = [])
    (onTime : q.nd.missedDeadline = false) :
    _root_.Link.Calls.Step c q (.confirm t ⟨bytes16 neighbor⟩) q := by
  refine ⟨clock.le, false, missed, .inl ⟨ip6Of neighbor, ip6Of_toList neighbor, ?_⟩⟩
  rw [LinkLayerNdWire.state_at_self clock]
  obtain ⟨arp, addrs4, dups, nd⟩ := q
  have same : (fun x => if x = ip6Of neighbor then none else nd.cache x) = nd.cache := by
    funext x
    split_ifs with here
    · exact here ▸ absent.symm
    · rfl
  cases nd
  simp_all [_root_.Link.Nd.Host.nudStep, _root_.Link.Nd.Host.Confirm.event,
    _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
    _root_.Link.Calls.NdState.setEntry]

end LinkStep
