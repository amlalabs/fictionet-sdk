import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Top.Form.BareIp.Meets
import LinkLayer.Top.Form.DisabledV6.Meets
import LinkLayer.Top.Form.Ethernet.Meets
import LinkLayer.Top.ReceiveLimit

/-! # The link after a `prepare` that offered a frame

`FrameOffered s`: `prepare` ended in `s` with a frame of the link's own to send. Bare IP has none. On an Ethernet with
IPv6 the timers have then run. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdBridge LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s s' : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} {t : U64}
  {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}

def FrameOffered (s : lm.State) : Prop :=
  s.medium = .Ethernet ∧ (s.device_mtu.val < 1280 ∨ Settled s)

/-- It does not read the receive limit. -/
theorem FrameOffered.any_limit {limit : Usize} : FrameOffered (LinkLayerTop.limited limit s) ↔ FrameOffered s := by
  rw [LinkLayerTop.limited]
  constructor <;> exact fun offered => offered.imp_right (.imp_right fun settled => settled.of_nd rfl rfl le_rfl)

/-- Asking for an ARP request leaves the timers settled. -/
private theorem settled_of_asked {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {o} (inv : StateInv c s q)
    (settled : Settled s) (asked : LinkEffect.PrepareArp lm.mem t s o s') : Settled s' := by
  cases asked with
  | quiet => exact settled
  | request _ run =>
    obtain ⟨_, _, _, _, post⟩ := request_header_spec_with_nd inv
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run.symm.trans post.run)
    exact settled.of_nd (by rw [post.frame]) (by rw [post.frame]) (request_header_upward_length_le inv run)
      (tablePlaces_eq.mp (LinkLayerArp.request_header_places run)).2.2

theorem LinkConfigRel.offered_of_prepare (rel : LinkConfigRel c₀ s l h)
    (run : lm.layer.prepare s t = ok (some hd, s')) : FrameOffered s' := by
  obtain ⟨_, _, _, ran, ⟨_, after⟩, -⟩ := (linkConfigRel_logsOwn c₀).prepare t rel
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
  obtain ⟨_, body⟩ := rel
  refine ⟨after.inv.medium, .inr ?_⟩
  cases (LinkEffect.prepare_effect lm.mem _ _ _ _).mp run with
  | owed settle | nd settle => exact (settle_post body.inv settle).choose_spec.settled
  | due settle _ _ _ _ _ next asked =>
    obtain ⟨_, post⟩ := settle_post body.inv settle
    obtain ⟨_, due, bound, -⟩ := LinkLayerNdCore.next_due_spec _ post.inv.own_len_le
    obtain rfl := Library.ok_inj (next.symm.trans due)
    exact settled_of_asked (post.inv.with_due bound) (post.settled.of_nd rfl rfl le_rfl) asked
  | idle settle _ _ _ asked =>
    obtain ⟨_, post⟩ := settle_post body.inv settle
    exact settled_of_asked post.inv post.settled asked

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
