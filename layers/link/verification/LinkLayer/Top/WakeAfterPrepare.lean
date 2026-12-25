import LinkLayer.Step.NoHangs.RestWake
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel

/-! # Link's wake after it was asked for a frame and offers none

With nothing owed up, the wake is after the time `now` of the call, for the three links of Link's Top,
also after calls that set them up. No premise says that no frame is held back: a held frame wakes
after `now` too. Before `U64.max / 2` the time has not come near the end of the clock, where no wake can
be later. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerBareIp LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {c : _root_.Link.Calls.Config} {s s' : ArrayLink} {l : List LinkConfigEv} {h : LinkCrossed} {now w : U64}

/-- Ethernet with IPv6. -/
theorem prepared_wake_later (rel : LinkConfigRel c s l h) (early : now.val < U64.max / 2)
    (run : linkLayer.prepare s now = ok (none, s')) (up : s'.owed_up_len = 0#usize)
    (read : linkLayer.wake s' = ok w) : now.val < w.val := by
  obtain ⟨_, body⟩ := rel
  exact LinkNoHangs.prepared_wake_later ⟨_, _, body.inv, body.solicit_at, body.cap_fresh.1⟩ early run up read

/-- Ethernet with IPv6 disabled. -/
theorem disabled_prepared_wake_later (rel : DisabledV6EthConfigRel c s l h) (early : now.val < U64.max / 2)
    (run : linkLayer.prepare s now = ok (none, s')) (up : s'.owed_up_len = 0#usize)
    (read : linkLayer.wake s' = ok w) : now.val < w.val := by
  obtain ⟨_, _, _, inv⟩ := rel
  exact LinkNoHangs.prepared_wake_later ⟨_, _, inv.shadow, inv.solicit_inv, inv.cap⟩ early
    (prepare_shadow_comm inv now _ _ run).1 up read

/-- Bare IP. -/
theorem bare_prepared_wake_later (rel : BareIpConfigRel c s l h) (early : now.val < U64.max / 2)
    (run : linkLayer.prepare s now = ok (none, s')) (up : s'.owed_up_len = 0#usize)
    (read : linkLayer.wake s' = ok w) : now.val < w.val := by
  obtain ⟨_, _, _, inv, _⟩ := rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((bare_prepare_none inv now).symm.trans run)
  obtain ⟨-, -, -, after⟩ := bare_tick inv now
  rw [bare_wake_eq after, up, ok.injEq] at read
  subst read
  simp [core.num.U64.MAX, U64.max_eq, U64.rMax] at early ⊢
  omega

#print axioms prepared_wake_later
#print axioms disabled_prepared_wake_later
#print axioms bare_prepared_wake_later

end LinkLayerForm
