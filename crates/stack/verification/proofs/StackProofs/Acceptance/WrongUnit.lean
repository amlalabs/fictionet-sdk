import LayerJoin.SpoiledUnit
import StackProofs.Top.Glue.PollPublicPollJoinTurnLayers

/-! # A join of link and IP that changes an octet of the datagram

`spoils` is the join that runs, and it also changes one octet of the packet it writes. Behind the header and
the options in front of the datagram there is no such octet: the options are all that IP may fill in. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend Leading)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {T : U64}

theorem spoiled_unit_refuted (spec : PublicIpSpec p) (cap : T.val < U64.max) (small : m.base.mtu.val ≤ 65535)
    {s prepared : Network p.link p.ip} {h} (stands : ChainInv (sending p.link.takes) (ipStill p.ip)
      (PublicLinkTurn m T) (PublicIpTurn m T) s h)
    {rq : IpSend U32 Leading} {hd} (header : (networkSending p.link p.ip).LayerInst.header s rq = ok (.Now hd, prepared))
    {out : Slice U8} (size : out.length - hd.len.val = rq.payload.val)
    {place : Usize} (behind : hd.len.val + rq.options.len.val ≤ place.val) (inside : place.val < out.length) :
    ¬ Lawful (spoils (networkSending p.link p.ip) place) (chainApi (ipApi (ipMem p.ip)))
      (_root_.Link.Calls.linkMaxFrameFor m.base.mtu + RfcFormIpReading.ipMaxPacketLen) (fun _ _ => True)
      (pairBack TcpProtoSpec.HostCalls.tcpBack) (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpTurn m T))
      (fun rq n => n = rq.payload.val) (_root_.Link.Calls.linkSizedDownFor m.base.mtu) (fun now => now = T)
      (ChainInside (sending p.link.takes) (ipStill p.ip) (fun _ _ => False) (fun _ _ => False)) (fun _ => False)
      (fills := some fun rq => rq.options.len.val) :=
  spoils_refuted (turnNet_lawful spec cap small) stands header rfl size behind inside

#print axioms spoiled_unit_refuted

end StackGlue.Poll
