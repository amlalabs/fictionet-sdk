import LinkLayer.Inv.State.MarkDeferred

/-! # A "later" on record that the link was not told of

The stack does not tell the link that the device refused its frame. The record may still hold that "later", at the
link's time: the link holds no advertisement for an anycast address, the one frame that a "later" moves past its
window. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The record takes a "later" at the link's time, and the link stays as it is. -/
theorem StateInv.record_deferral {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (src m : Bool) (missed : q.nd.missedDeadline = true ∨ q.nd.Overdue c s.now.val → m = true)
    (none_ : ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8), out.anycast_at = .Never) :
    StateInv c s { q with nd := { q.nd.withDeferral s.now.val src with missedDeadline := m } } := by
  have no {out : ndwire.NdOut} {t0 : U64} (owed : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) :
      out.anycast_at ≠ .At t0 := by rw [none_ out owed]; exact nofun
  have told := inv.markDeferred src m missed fun _ owed _ at_ => absurd at_ (no owed)
  exact LinkStateFrame.inv_frame inv [] [.ndMissedDeadline, .ndDeferrals]
    (by frame_same)
    (by frame_same)
    (by
      state_frame_rest
      case deferralsRel =>
        intro t near known
        show (if t = s.now.val then some src else q.nd.deferrals t).isSome
        split
        · rfl
        · exact inv.deferrals_rel t near known
      case deferredNowFresh =>
        refine ⟨fun _ _ owed _ at_ => absurd at_ (no owed), fun t near some_ untold =>
          ⟨?_, fun _ owed _ at_ => absurd at_ (no owed)⟩⟩
        by_cases here : t = s.now.val
        · exact here.le
        · exact (inv.deferred_now_fresh.2 t near
            (by simpa [_root_.Link.Calls.NdState.withDeferral, here] using some_) untold).1
      case owedNdRel => exact told.owed_nd_rel)

end LinkLayerState
