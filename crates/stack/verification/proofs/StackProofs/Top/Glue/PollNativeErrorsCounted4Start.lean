import IpLayer.Top.ErrorRate
import IpLayer.Top.Runs.CountersNew
import StackProofs.Top.Glue.PollInitialIface

/-! # A stack as it is made has counted no IPv4 error, and drawn no Identification -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

/-- The interface's constructor makes the limit on the rate of IPv4 errors anew. -/
theorem errorsCounted_of_iface_new {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time}
    {s : ifaceOn! lm im}
    (made : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev'))
    (clock : Nat) : IpLayerTop.ErrorsCounted s.stack.ip.host.limit4 clock [] := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s made
  obtain ⟨_, _, _, _, _, limits, ip0, config, _, _, _, _, _, _, _, _, _, ipNew, configured, ipIs, _, _⟩ :=
    f.readback
  rw [ipIs]
  exact .new ipNew configured clock

/-- No counter of Identifications of a new interface has been used. -/
theorem counters_of_iface_new {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time}
    {s : ifaceOn! lm im}
    (made : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) (b : Nat) :
    (IpLayerId4.hostIds s.stack.ip.host).counters b = (0, 0) := by
  have f := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s made
  obtain ⟨_, _, _, _, _, limits, ip0, config, _, _, _, _, _, _, _, _, _, ipNew, configured, ipIs, _, _⟩ :=
    f.readback
  rw [ipIs]
  exact IpLayerTop.counters_of_new ipNew configured b

end StackGlue.Poll
