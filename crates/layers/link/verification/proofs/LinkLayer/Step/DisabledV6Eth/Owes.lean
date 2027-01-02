import LinkLayer.Lemmas.Nd.Bridge.Arrive.HeldBack
import LinkLayer.Step.DisabledV6Eth.AnyMtu

/-! # A link without IPv6 that owes a frame offers it, or holds it back -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines.Calls

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}

private theorem owes_of_shadow {now : U64} (still : NdStill s) (mtu : s.nd.link_mtu = s.device_mtu)
    (owes : OwesPrepare lm.takes (shadowLink s) now) : OwesPrepare lm.takes s now := by
  obtain ⟨header, t, run⟩ := owes
  have own : withMtu s.device_mtu (shadowLink s) = s := withMtu_self mtu
  exact ⟨header, _, own ▸ ((still.mtu 1500#u32).prepare_withMtu s.device_mtu run).1⟩

theorem DisabledV6EthInv.owes (inv : DisabledV6EthInv c s q) (now : U64) (some_ : 0 < s.owed_len.val) :
    OwesPrepare lm.takes s now ∨ HeldBack lm.takes s now := by
  obtain owes | ⟨_, unblocked, owes⟩ := LinkLayerNdBridge.owes_of_settle ((inv.still.mtu 1500#u32).settles now)
    (inv.shadow.tick _ (LinkEffect.le_advancedNow s.now now)) some_
  · exact .inl (owes_of_shadow inv.still inv.s_link_mtu owes)
  · obtain rfl := Library.ok_inj ((LinkEffect.unblocked_eq lm.mem _).symm.trans unblocked)
    exact .inr ⟨_, LinkEffect.unblocked_eq lm.mem s,
      owes_of_shadow (s := { s with deferred := .Never }) { inv.still with } inv.s_link_mtu owes⟩

end LinkLayerDisabledV6Eth
