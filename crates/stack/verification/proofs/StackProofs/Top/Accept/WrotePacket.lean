import IpLayer.Top.HeaderReady
import StackProofs.Top.Accept.PacketOf
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTraceWriteProducerIndex
import StackProofs.Top.Glue.PollReturnsUnitSends
import UdpLayer.Top.SentUnit
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerPayload

/-! # What the frame of a transport's unit says

A step of TCP or of UDP that writes gave IP one unit. IP put it into a packet and Link put that into the frame:
`TransportFrame` says what stands in it, from the request of the transport down to the octets the device got. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open fictionet_interface_datagrams (IpSend)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

/-- The frame that a transport's step wrote for `request`. IP had `head` for it at the start of the step, made `packet`
from `room`, where the transport's octets stood behind the header, and Link framed it for the next hop. -/
structure TransportFrame (turn : p.TransportTurn) (request : IpSend U32 fictionet_interface_datagrams.Leading)
    (head : layer.Header (fictionet_interface_packets.Frame U32)) (room packet : Slice U8) (frame : List U8) : Prop where
  header : fictionet_layer_ip.Host.header_for (ipMem p.ip) turn.iface.stack.ip.host request = ok (.Now head)
  size : room.length = head.requested.bytes.val
  ran : (ipTakes p.ip).LayerInst.wrap turn.iface.stack.ip turn.iface.stack.last_now request room =
    ok (turn.nextIface.stack.ip, packet)
  framed : FrameOf turn.iface.stack turn.nextIface.stack head.requested packet.val
    (isIpMediumBool turn.iface.stack.link.medium) frame
  holds : PacketOf request (room.val.drop head.len.val) packet.val
  away : tx.Stack.turns_back p.link.mem p.ip.mem turn.iface.stack request.destination = ok false

private theorem TurnProduced.frame {turn : p.TransportTurn} {m : PublicModel p} {dev : p.D} {now : fictionet_core.Time}
    {call : IpCallAt p.ip} {prepared : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading) → Prop} {Host : Type}
    {writer : Slice U8 → Result (Host × Slice U8)} {left : Host} {went : iface.Went} {write : DeviceTransmitFrame p.D}
    (made : TurnProduced (isIpMediumBool turn.iface.stack.link.medium) turn.iface.stack turn.nextIface.stack now [call]
      prepared writer left went [.wrote now write]) (writes : call.op.frames = true)
    (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ m)
    {Asked : IpSend U32 fictionet_interface_datagrams.Leading → Prop}
    (gives : ∀ unit, prepared unit → unit.len.val = unit.requested.payload.val ∧ Asked unit.requested) :
    ∃ request head room packet, ipCallUnit call = some (request, room.val.drop head.len.val) ∧ Asked request ∧
      TransportFrame turn request head room packet write.operation.emitted.val := by
  have alone := ipCallsFraming_alone writes
  cases made with
  | unwritten _ quiet => rw [alone] at quiet; cases quiet
  | @wrap _ unit head _ _ room packet asked header _ _ _ sized one ran _ frame away =>
    obtain rfl := (List.cons.inj (alone.symm.trans one)).1
    have ready := (IpLayerTop.header_ready.mp header).1
    obtain ⟨live, clock⟩ := reached.ipRel
    have size : room.length = head.requested.bytes.val := by
      rw [sized, (gives unit asked).1]
      exact (IpLayerPads.header_shape (ipMem p.ip) _ _ _ ready).2.2.symm
    obtain ⟨_, packet, _, wrapped, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, same, -, event, step, -⟩, -⟩ :=
      live.wraps ready _ size
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (wrapped.symm.trans ran)
    cases Library.ok_inj (same.symm.trans ready)
    have bare : isV6 unit.requested.destination = true → unit.requested.options.len = 0#u8 := by
      cases to_ : unit.requested.destination with
      | V4 => nofun
      | V6 => exact fun _ => IpLayerTop.header_six_bare ready to_
    exact ⟨_, head, room, packet, ipCallUnit_wrap header, (gives unit asked).2, ready, size, ran,
      by rw [publicWriteOf_operation]; exact frame, event.packetOf bare step, away⟩

/-- **What a transport's step wrote is the frame of the unit it gave IP**, which has the protocol number of TCP
and no IP options, or that of UDP. -/
theorem _root_.StackGlue.Poll.PublicStepRow.Stands.frame {row : PublicStepRow p} (stands : row.Stands)
    {turn : p.TransportTurn} (kind : row.step.kind.turn = some turn) {now : fictionet_core.Time} {call : IpCallAt p.ip}
    {write : DeviceTransmitFrame p.D} (wrote : WroteBy p now (row.step.kind, call) write) :
    ∃ request head room packet, ipCallUnit call = some (request, room.val.drop head.len.val) ∧
      ((∀ turn, row.step.kind = .udp turn → request.protocol = 17#u8) ∧ (request.protocol = 6#u8 ∧ request.options.len = 0#u8 ∨ request.protocol = 17#u8)) ∧
      TransportFrame turn request head room packet write.operation.emitted.val := by
  obtain ⟨_, reached⟩ := stands.starts turn (IpStepKind.states_of_turn kind)
  obtain ⟨synced, -⟩ := stands.transport turn kind
  have tcp := reached.tcp_prepares synced turn.iface.stack.last_now
  have udp := reached.udp_prepares turn.iface.stack.last_now
  obtain ⟨writes, _, _, _, made⟩ := wrote
  dsimp only at writes made
  generalize row.step.kind = by_ at kind made
  cases made with
  | lower => cases kind
  | transport made =>
    cases made with
    | tcp medium _ order made =>
      cases kind
      obtain rfl := medium (by cases order; rfl)
      refine TurnProduced.frame made writes reached fun unit asked => ?_
      obtain ⟨_, _, ran, sends⟩ := tcp
      cases Library.ok_inj (ran.symm.trans asked)
      exact ⟨(sends unit rfl).size, fun _ is => (by cases is),
          .inl (by simpa only [fictionet_layer_tcp.PROTOCOL] using (tcp_unit_request asked).2)⟩
    | udp medium _ order made =>
      cases kind
      obtain rfl := medium (by cases order; rfl)
      refine TurnProduced.frame made writes reached fun unit asked => ?_
      obtain ⟨_, _, ran, sends⟩ := udp
      cases Library.ok_inj (ran.symm.trans asked)
      have number := (UdpLayerTop.udp_prepare_receiver_limit_none _ _ _ _ _ asked).2
      exact ⟨(sends unit rfl).size, fun _ _ => number, .inr number⟩

end StackAccept
