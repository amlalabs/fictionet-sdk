import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Lemmas.SampleRoom
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange

/-! # Networks made at time 0 with owned storage and fixed keys -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

def keys : fictionet_layer_link.Sources := ⟨⟨Array.repeat 32#usize 0#u8⟩, ⟨Array.repeat 32#usize 0#u8⟩⟩
def ports : entropy.PortSource := ⟨Array.repeat 32#usize 0#u8⟩
def ipv4Ids : entropy.Ipv4IdKey := ⟨Array.repeat 32#usize 0#u8⟩
def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

/-- The state the constructors made at time 0. -/
theorem startOf {D : Type} {driver : device.Device D} {station : Option (Std.Array U8 6#usize)} {dev : D}
    {arenas : _root_.Link.Calls.LinkMemory.owned.Arenas}
    {fresh : (PublicProfile.owned IpMemory.owned driver .Off).Iface}
    {ss : (PublicProfile.owned IpMemory.owned driver .Off).Sockets}
    (make : iface.InterfaceOf.new _root_.Link.Calls.LinkMemory.owned.mem IpMemory.owned.mem driver arenas StackEffect.sampleIp station keys
      ports ipv4Ids 1500#usize dev ⟨0#u64⟩ = ok (some fresh, dev))
    (set : StandardOwnedSocketStart 0#u32 zeros zeros 0#u32 ss) :
    Nonempty (PublicNetStart (PublicProfile.owned IpMemory.owned driver .Off) ⟨fresh, dev, ss⟩) := by
  obtain ⟨_, tcp, udp, makeTcp, makeUdp, made, _⟩ := set.before_sync
  exact ⟨{ linkArenas := arenas, ipArenas := StackEffect.sampleIp, packetBytes := 1500#usize, waiting := StackEffect.sampleIp_waiting
           address := station, linkSources := keys, ports, ipv4Ids, device := dev, now := ⟨0#u64⟩, fresh
           receiveLimit := fresh.stack.link.receive_limit, id := 0#u32, tcpCfg := _, tcpArenas := _, tcpKey := zeros
           cookieKey := none, tcpFresh := tcp, tcpHost := tcp, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _
           udp, udpEntries := _, ifaceNew := make
           limited := interface_set_receive_limit_kept _
           tcpNew := makeTcp, installed := rfl, udpNew := makeUdp, socketsNew := made }⟩

/-- The stack's clock at time 0. -/
theorem clock_zero {now : fictionet_core.Time} {last : U64} (zero : now = ⟨0#u64⟩)
    (read : fictionet_core.Time.as_millis now = ok last) : last.val = 0 := by
  rw [zero] at read
  obtain ⟨ms, run, value⟩ := Machines.as_millis_spec ⟨0#u64⟩
  rw [Library.ok_inj (read.symm.trans run)]
  exact value

end NetAccept
