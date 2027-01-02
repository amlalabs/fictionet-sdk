import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Top.Form.BareIp.Meets
import LinkLayer.Top.Form.DisabledV6.Meets
import LinkLayer.Top.Form.Ethernet.Meets
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.StaysLater

/-! # The link where a frame was offered to the device

`FrameOffered s`: `prepare` ended in `s` with a frame of the link's own to send, or a transport had its turn at the settled
link `s`. Bare IP has no frame of its own. On an Ethernet with IPv6 the timers have then run. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdBridge LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s s' : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {t : U64}
  {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}

def FrameOffered (s : lm.State) : Prop :=
  s.medium = .Ethernet ∧ (s.device_mtu.val < 1280 ∨ Settled s)

theorem FrameOffered.of_settled {now : U64} {a : lm.State} (settled : LinkLayerTop.LinkSettled now a s)
    (ethernet : s.medium = .Ethernet) : FrameOffered s :=
  ⟨ethernet, .inr settled.settled⟩

/-- It does not read the receive limit. -/
theorem FrameOffered.any_limit {limit : Usize} : FrameOffered (LinkLayerTop.limited limit s) ↔ FrameOffered s := by
  rw [LinkLayerTop.limited]
  constructor <;> exact fun offered => offered.imp_right (.imp_right fun settled => settled.of_nd rfl rfl le_rfl)

theorem LinkConfigRel.offered_of_prepare (rel : LinkConfigRel c₀ s l h)
    (run : lm.layer.prepare s t = ok (some hd, s')) : FrameOffered s' := by
  obtain ⟨_, _, _, ran, ⟨_, after⟩, -⟩ := (linkConfigRel_logsOwn c₀).prepare t rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  obtain ⟨_, body⟩ := rel
  obtain ⟨_, _, _, _, again, -, settled⟩ := LinkLayerTop.prepare_runs (topDeps _) body.inv
    (body.inv.tick _ (LinkEffect.le_advancedNow s.now t))
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (again.symm.trans run)
  exact ⟨after.inv.medium, .inr settled⟩

theorem DisabledV6EthConfigRel.offered_of_prepare (rel : DisabledV6EthConfigRel c₀ s l h)
    (run : lm.layer.prepare s t = ok (some hd, s')) : FrameOffered s' := by
  obtain ⟨_, _, _, ran, after, -⟩ := (disabledV6EthConfigRel_logsOwn c₀).prepare t rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  obtain ⟨medium, small, -⟩ := disabledV6EthConfigRel_readback after
  exact ⟨medium, .inl small⟩

/-- Bare IP offers no frame of its own. -/
theorem BareIpLogRel.offered_of_prepare {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h)
    (run : lm.layer.prepare s t = ok (some hd, s')) : FrameOffered s' := by
  obtain ⟨_, body⟩ := rel
  exact nomatch (Library.ok_pair_inj ((LinkLayerBareIp.bare_prepare_none body.inv t).symm.trans run)).1

end LinkLayerForm
