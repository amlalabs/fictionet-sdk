import LinkLayer.Lemmas.BareIp.Def
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Step.DisabledV6Eth

/-! # What the stack's own facts read of a related link

The stack's own facts (`StackDriven.Own`) read four native fields of the
link: its clock, its medium, and on the bare IP medium its device MTU and
Neighbor Discovery's link MTU. Each of the link's three relations fixes
them: the clock is the log's latest time (the spec's clock tracks the log,
`runs_clock_eq_latest`, and the invariant ties the link's clock to the
spec's); the medium is the relation's; on the bare IP medium the device MTU
is the configuration's and the link MTU the device MTU. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

variable {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}

/-- **Ethernet (`TopRel`).** The clock is the log's latest time; the medium
is Ethernet. -/
theorem top_own {c : _root_.Link.Calls.Config} {s : lm.State} {l : List _root_.Link.Calls.Ev}
    (rel : TopRel c s l h) :
    s.now.val = (_root_.Link.Calls.rfc c).latest l ∧ s.medium = .Ethernet := by
  obtain ⟨q, body⟩ := rel
  exact ⟨body.inv.clock_eq.symm.trans (runs_clock_eq_latest body.runs), body.inv.medium⟩

/-- **Ethernet with IPv6 disabled.** The clock is the log's latest time; the
medium is Ethernet. -/
theorem disabled_v6_own {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} (rel : LinkLayerDisabledV6Eth.DisabledV6EthRel c s l h) :
    s.now.val = (_root_.Link.Calls.rfc c).latest l ∧ s.medium = .Ethernet := by
  obtain ⟨q, runs, -, inv⟩ := rel
  have clock : q.arp.clock = s.now.val := inv.shadow.clock_eq
  exact ⟨clock.symm.trans (runs_clock_eq_latest runs), inv.shadow.medium⟩

/-- **The bare IP medium.** The clock is the log's latest time; the medium
is IP; the device MTU is the configuration's and Neighbor Discovery's link
MTU the device MTU. -/
theorem bare_ip_own {c : _root_.Link.Calls.Config} {s : lm.State} {l : List _root_.Link.Calls.Ev}
    (rel : LinkLayerBareIp.BareIpRel c s l h) :
    s.now.val = (_root_.Link.Calls.rfc c).latest l ∧ s.medium = .Ip ∧
      s.device_mtu.val = c.deviceMtu ∧ s.nd.link_mtu = s.device_mtu := by
  obtain ⟨q, runs, -, inv⟩ := rel
  exact ⟨inv.clock_eq.symm.trans (runs_clock_eq_latest runs), inv.medium, inv.device_mtu_eq.1.symm,
    inv.s_mtu⟩

/-- **The bare IP medium plans no frame.** A related link's `prepare`
answers nothing: no Neighbor Discovery or ARP runs on it. -/
theorem bare_ip_plans_none {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} (rel : LinkLayerBareIp.BareIpRel c s l h) (now : U64) :
    ∃ s', lm.layer.prepare s now = ok (none, s') := by
  obtain ⟨q, -, -, inv⟩ := rel
  exact ⟨_, LinkLayerBareIp.bare_prepare_none inv now⟩

end LinkDriven
