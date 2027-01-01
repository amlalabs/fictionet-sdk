import LinkLayer.Top.Form.DeviceMtu
import LinkLayer.Top.Reading

/-! # What a program knows of a link is what the rules have

The MTU of the reading is the one the rules are configured with. In the state that the rules reached, the station has the
hardware address of the reading, and the clock shows its time. -/

set_option autoImplicit false

namespace LinkLayerForm

open LinkLayerTop (reading)

variable {lm : _root_.Link.Calls.LinkMemory} {c₀ : _root_.Link.Calls.Config} {s : lm.State} {l : List LinkConfigEv}
  {h : LinkCrossed}

/-- Ethernet with IPv6. -/
theorem LinkConfigRel.reading_rules (rel : LinkConfigRel c₀ s l h) : (reading s).mtu.val = c₀.deviceMtu ∧
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      cs.address.mac = _root_.Link.Calls.linkMacOf (reading s).address ∧ cs.state.arp.clock = (reading s).clock.val := by
  unfold reading
  have ⟨cs, body⟩ := rel
  exact ⟨rel.device_mtu, cs, body.runs, body.inv.station_mac, body.inv.clock_eq⟩

/-- Ethernet without IPv6. -/
theorem DisabledV6EthConfigRel.reading_rules (rel : DisabledV6EthConfigRel c₀ s l h) : (reading s).mtu.val = c₀.deviceMtu ∧
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧
      cs.address.mac = _root_.Link.Calls.linkMacOf (reading s).address ∧ cs.state.arp.clock = (reading s).clock.val := by
  unfold reading
  have ⟨cs, body⟩ := rel
  exact ⟨rel.device_mtu, cs, body.runs, body.inv.shadow.station_mac, body.inv.shadow.clock_eq⟩

/-- Bare IP, where the station has no hardware address. -/
theorem BareIpConfigRel.reading_rules (rel : BareIpConfigRel c₀ s l h) : (reading s).mtu.val = c₀.deviceMtu ∧
    ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs ∧ cs.state.arp.clock = (reading s).clock.val := by
  unfold reading
  have ⟨cs, body⟩ := rel
  exact ⟨rel.device_mtu, cs, body.runs, body.inv.clock_eq⟩

#print axioms LinkConfigRel.reading_rules
#print axioms DisabledV6EthConfigRel.reading_rules
#print axioms BareIpConfigRel.reading_rules

end LinkLayerForm
