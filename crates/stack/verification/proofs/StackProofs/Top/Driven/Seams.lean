import StackForm
import FictionetInterfaceDatagrams
import StackProofs.Top.Driven.States

/-! # Names for what crosses each layer's sides

Short names for the items that cross the sides of the link, IP, TCP and
UDP as the stack joins them, for the events of each layer's log (`LinkEv`,
`IpEv`, `TcpEv`, `UdpEv`), and for IP's calls and UDP's API as translated
(`ipTakes`, `udpApi`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

/-- A frame below the link. -/
abbrev Frame := fictionet_interface_frames.Wire (Slice U8)
/-- The device below the link. -/
abbrev Device := fictionet_interface_frames.Device
/-- A SEND's error. -/
abbrev Refusal := fictionet_interface_datagrams.SendRefusal
/-- A packet the link hands IP. -/
abbrev ToIp := fictionet_interface_packets.ToIp (Slice U8)
/-- What IP asks the link to send. -/
abbrev LinkReq := fictionet_interface_packets.Frame U32
/-- A record IP hands a transport. -/
abbrev IpUp := fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.Errored (Slice U8))
/-- What a transport asks IP to send. -/
abbrev IpReq := fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading
/-- A transport's refusal of a record IP handed it. -/
abbrev Unreachable :=
  fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))
/-- What TCP hands up. -/
abbrev TcpUp := fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
  fictionet_interface_streams.tcp.TcpError
/-- What UDP hands up. -/
abbrev UdpUp := fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
  fictionet_interface_datagrams.IcmpMessage

/-- What crossed the link's sides. -/
abbrev LinkEv (Q A : Type) :=
  Ev Frame ToIp LinkReq fictionet_interface_packets.Taken Device Device Q A Refusal
/-- What crossed IP's sides. -/
abbrev IpEv (Q A : Type) :=
  Ev ToIp IpUp IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) LinkReq
    fictionet_interface_packets.Taken Q A Refusal
/-- What crossed TCP's sides. -/
abbrev TcpEv (Q X : Type) :=
  Ev IpUp TcpUp fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError IpReq Unreachable
    Q X Refusal
/-- What crossed UDP's sides. -/
abbrev UdpEv (Q X : Type) :=
  Ev IpUp UdpUp fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError IpReq
    Unreachable Q X Refusal

/-- IP as a layer of calls (the translated `Takes`). -/
abbrev ipTakes (im : IpMemory) :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
    (StackEffect.stackMem im)

/-- UDP's own API: `Udp::call`, with the buffer it writes. -/
def udpApi {UX UM UP UR UAD : Type} (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :
    Api (fictionet_layer_udp.Udp UX UM UP UR UAD)
      (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) where
  call s now qy := do
    let (x, s', out') ← fictionet_layer_udp.Udp.call umem s now qy.1 qy.2
    ok ((x, out'), s')

end StackDriven
