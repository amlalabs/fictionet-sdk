import LinkLayer.Effect.Header
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel

/-! # The size that Link names when it refuses a packet for its size

It is the MTU for packets to that hop, and the packet is longer (`header_most`). That MTU is no less than the
device's, or than the 1280 octets that every IPv6 link must take (RFC 8200 section 5). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace LinkLayerTop

theorem header_most {link next : lm.State} {request : fictionet_interface_packets.Frame U32} {most : U32}
    (run : lm.layer.header link request = ok (.Never (.TooLarge most), next)) :
    Link.supports_family lm.mem link request.next_hop = ok true ∧
      Link.mtu_for lm.mem link request.next_hop = ok most ∧ most.val < request.bytes.val := by
  cases (LinkEffect.header_effect lm.mem _ _ _).mp (LinkEffect.header_answer_of_ok lm.mem _ _ _ _ run) with
  | tooLarge enabled big =>
    refine ⟨LinkEffect.supported_family lm.mem _ _ enabled, ?_, big⟩
    unfold Link.mtu_for LinkEffect.sendMtu
    cases request.next_hop <;> rfl
  | v4 _ _ _ send | v6 _ _ _ _ send => cases send

end LinkLayerTop

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
  {hop : addresses.Address} {most : U32}

private theorem least {device : Nat} (same : device = s.device_mtu.val)
    (six : 1280 ≤ s.device_mtu.val → 1280 ≤ s.nd.link_mtu.val)
    (carries : Link.supports_family lm.mem s hop = ok true) (mtu : Link.mtu_for lm.mem s hop = ok most) :
    min device 1280 ≤ most.val := by
  subst same
  unfold Link.mtu_for at mtu
  rw [LinkEffect.supports_family_eq, LinkEffect.min_link_mtu_eq] at carries
  cases hop with
  | V4 => cases Library.ok_inj mtu; exact Nat.min_le_left ..
  | V6 =>
    cases Library.ok_inj mtu
    have runs : ¬ s.device_mtu.val < 1280 := by simpa using Library.ok_inj carries
    exact (Nat.min_le_right ..).trans (six (Nat.not_lt.mp runs))

theorem LinkConfigRel.mtu_least (rel : LinkConfigRel c₀ s l h)
    (carries : Link.supports_family lm.mem s hop = ok true) (mtu : Link.mtu_for lm.mem s hop = ok most) :
    min c₀.deviceMtu 1280 ≤ most.val :=
  let ⟨_, body⟩ := rel
  least body.inv.device_mtu_eq (fun _ => body.inv.mtu_bounds.1) carries mtu

theorem DisabledV6EthConfigRel.mtu_least (rel : DisabledV6EthConfigRel c₀ s l h)
    (carries : Link.supports_family lm.mem s hop = ok true) (mtu : Link.mtu_for lm.mem s hop = ok most) :
    min c₀.deviceMtu 1280 ≤ most.val :=
  let ⟨_, body⟩ := rel
  least body.inv.device_mtu_eq (body.inv.s_link_mtu ▸ id) carries mtu

theorem BareIpLogRel.mtu_least {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h)
    (carries : Link.supports_family lm.mem s hop = ok true) (mtu : Link.mtu_for lm.mem s hop = ok most) :
    min c₀.deviceMtu 1280 ≤ most.val :=
  let ⟨_, body⟩ := rel
  least body.inv.device_mtu_eq.1 (body.inv.s_mtu ▸ id) carries mtu

end LinkLayerForm
