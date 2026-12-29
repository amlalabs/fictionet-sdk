import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.DisabledV6.Rel
import LinkLayer.Top.Form.Ethernet.Rel

/-! # The MTU a link holds for its device, and how many IPv4 addresses

The MTU is the one its configuration names, and the addresses are four or fewer, at every state of the link's form,
for each kind of link. -/

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}

theorem LinkConfigRel.device_mtu (rel : LinkConfigRel c₀ s l h) : s.device_mtu.val = c₀.deviceMtu :=
  let ⟨_, body⟩ := rel; body.inv.device_mtu_eq.symm

theorem DisabledV6EthConfigRel.device_mtu (rel : DisabledV6EthConfigRel c₀ s l h) : s.device_mtu.val = c₀.deviceMtu :=
  let ⟨_, body⟩ := rel; body.inv.device_mtu_eq.symm

theorem BareIpLogRel.device_mtu {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) :
    s.device_mtu.val = c₀.deviceMtu :=
  rel.outgoing_mtus.2.1

theorem BareIpConfigRel.device_mtu (rel : BareIpConfigRel c₀ s l h) : s.device_mtu.val = c₀.deviceMtu :=
  BareIpLogRel.device_mtu rel

theorem LinkConfigRel.addresses_few (rel : LinkConfigRel c₀ s l h) : s.addresses_len.val ≤ 4 :=
  let ⟨_, body⟩ := rel; body.inv.addrs4_len

theorem DisabledV6EthConfigRel.addresses_few (rel : DisabledV6EthConfigRel c₀ s l h) : s.addresses_len.val ≤ 4 :=
  let ⟨_, body⟩ := rel; body.inv.shadow.addrs4_len

theorem BareIpLogRel.addresses_few {ahead : Prop} (rel : BareIpLogRel ahead c₀ s l h) :
    s.addresses_len.val ≤ 4 :=
  let ⟨_, body⟩ := rel; body.inv.addrs4_len

theorem BareIpConfigRel.addresses_few (rel : BareIpConfigRel c₀ s l h) : s.addresses_len.val ≤ 4 :=
  BareIpLogRel.addresses_few rel

end LinkLayerForm
