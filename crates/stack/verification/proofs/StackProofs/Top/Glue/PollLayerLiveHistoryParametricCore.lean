import LinkLayer.Top.LimitKept
import StackProofs.Top.Glue.PollLayerLiveHistoryCore
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollIpExpireStep
import StackProofs.Top.Glue.PollTransportChoice

/-! API-parametric reach-to-layer-invariant extraction and transfer across
typed poll egress receipts (`LowerCall`, `TurnStepJoinedByRows`,
`TurnHistoryOutcome`, and `EgressCursor`).

Parametric over any transport API pair `(a₃, a₄)` with `MeetsRfc`,
`JoinLessons`, and `JoinResolution`, supporting both base
`chainApi (pairApi a₃ a₄)` and `chainScheduleApi (networkTakes R MB) ...`, plus
pre-commit `chain_lower_prepare_none` transfer without requiring `chainScheduleApi`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Layer boundary event/reading abbreviations and parametric bundle -/

abbrev PollIpUp :=
  fictionet_interface_datagrams.Up
    (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8))

abbrev PollIpRefusal :=
  layer.PairRefusal PollIpUp
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))

abbrev PollLinkEv :=
  Ev (fictionet_interface_frames.Wire (Slice U8))
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    fictionet_interface_frames.Device
    fictionet_interface_frames.Device
    fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer
    fictionet_interface_datagrams.SendRefusal

abbrev PollIpEv :=
  Ev (fictionet_interface_packets.ToIp (Slice U8))
    PollIpUp
    (fictionet_interface_datagrams.IpSend U32 Unit)
    PollIpRefusal
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    RfcFormIpReading.IpCall
    RfcFormIpReading.IpAnswer
    fictionet_interface_datagrams.SendRefusal

abbrev PollTcpEv (Q₃ A₃ : Type) :=
  Ev PollIpUp
    (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
      fictionet_interface_streams.tcp.TcpError)
    layer.NoUnit fictionet_interface_streams.tcp.TcpError
    (fictionet_interface_datagrams.IpSend U32 Unit)
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))
    Q₃ A₃ fictionet_interface_datagrams.SendRefusal

abbrev PollUdpEv (Q₄ A₄ : Type) :=
  Ev PollIpUp
    (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
      fictionet_interface_datagrams.IcmpMessage)
    layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
    (fictionet_interface_datagrams.IpSend U32 Unit)
    (fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)))
    Q₄ A₄ fictionet_interface_datagrams.SendRefusal

abbrev PollIpReading (B₂ U₂ W₂ D₂ : Type) :=
  Reading B₂ U₂ W₂ D₂
    (Took (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_datagrams.SendRefusal)
    (Told PollIpUp RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal)
    (Asked (fictionet_interface_datagrams.IpSend U32 Unit) PollIpRefusal RfcFormIpReading.IpCall)
    (Item (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken)

end StackGlue.Poll
