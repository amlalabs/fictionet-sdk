import StackProofs.Top.Glue.PollNetStartInterface
import LinkLayer.Top.Form.StartTick
import LinkLayer.Top.Settings
import StackProofs.Top.Glue.PollNetTraceStationCallWrites
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps

/-! # A network starts at the station address of its settings

On Ethernet the constructor gives Link the address `link_of` picks, which the settings keep, so what it put on Link's
log set no other. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackAcceptJoin

open StackGlue.Poll LinkLayerForm

variable {p : PublicProfile}

/-- The first `n` events are the constructor ticks and leave Ethernet at its configured station. -/
structure StartsAtStation (n : Nat) (m : PublicModel p) : Prop where
  within : n ≤ m.linkLog.length
  ticks : OnlyTicks (m.linkLog.take n)
  same : m.base.medium = .Ethernet → (linkAddress m.base.linkCfg (m.linkLog.take n)).hw = m.base.linkCfg.station.st.hw

theorem StartsAtStation.step {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)}
    (starts : StartsAtStation n m) (follows : m.Follows seen next) : StartsAtStation n next where
  within := by rw [follows.linkLog, List.length_append]; exact Nat.le_add_right_of_le starts.within
  ticks := by
    rw [follows.linkLog, List.take_append_of_le_length starts.within]
    exact starts.ticks
  same := by
    rw [follows.linkLog, follows.base, List.take_append_of_le_length starts.within]
    exact starts.same

/-- The interface as made has the address of the settings it was made with. -/
theorem made_station {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource}
    {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : fictionet_core.Time} {s : ifaceOn! lm im} {medium : fictionet_layer_link.Medium} {mtu : U32}
    {cfg : _root_.Link.Calls.Config}
    (made : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now = ok (some s, dev'))
    (given : LinkMadeWith driver arenas address sources dev medium mtu cfg) :
    cfg.station.st.hw = s.stack.link.address.val.map _root_.Link.ofWire := by
  obtain ⟨caps, mac, _, capable, linked, rfl⟩ := given
  obtain ⟨caps', medium', mac', _, link, _, _, _, capable', ⟨_, linked'⟩, linkNew, linkEq, _, _⟩ :=
    (iface_new_initial_facts driver address sources ports ipv4Ids dev dev' now s made).readback
  obtain rfl := Library.ok_inj (capable.symm.trans capable')
  obtain rfl : mac = mac' := congrArg (·.2.1) (Option.some.inj (Library.ok_inj (linked.symm.trans linked')))
  have same : s.stack.link.address = mac := by
    rw [linkEq]; exact (LinkLayerTop.link_new_settings linkNew).2.1
  rw [same]; rfl

/-- What the constructor put on Link's log left the station at the address of the settings. -/
theorem starts_at_station {state : p.State} {m : PublicModel p} (start : PublicNetStart p state)
    (made : p.InitialModel start m) (reached : PublicReached p state m) : StartsAtStation m.linkLog.length m where
  within := le_refl _
  ticks := by rw [List.take_length]; exact made.linkStart.ticks
  same ethernet := by
    obtain ⟨-, unlimited, -, -⟩ := new_iface_with_receive_policy start.ifaceNew start.stackLimited
    have address : state.ifaceState.stack.link.address = start.fresh.stack.link.address :=
      (LinkLayerTop.limited_address ..).symm.trans (congrArg (·.stack.link.address) unlimited)
    rw [List.take_length, (reached.station_at (reached.lower.medium.trans ethernet)).1, address]
    exact (made_station start.ifaceNew made.linkCfg).symm

#print axioms starts_at_station

end StackAcceptJoin
