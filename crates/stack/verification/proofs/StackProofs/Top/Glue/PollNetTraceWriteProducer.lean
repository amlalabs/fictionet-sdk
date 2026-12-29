import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollNetTraceIpLower
import StackProofs.Top.Glue.PollNetTraceIpTransport
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetFrame

/-! # Which call of IP made the write of one native step

A lower step, a TCP step and a UDP step write at most one frame. Each has its list of the
calls it made of IP (`lowerStepCalls`, `tcpStepCalls`, `udpStepCalls`). In that list one call,
and no other, stands for the write: IP's `emit` of a message of its own, the
`lower_progress` that follows a frame of Link, or the `wrap` of a transport's unit. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The octets in front of IP's packet. -/
def linkRoom (bare : Bool) : Nat := if bare then 0 else fictionet_layer_link.HEADER.val

/-- The frame of a transport's packet: the packet itself on bare IP, and on Ethernet the resolved
destination, the interface's address, the type of the next hop, the packet, and zeros up to
the shortest frame. -/
inductive FrameOf (s s' : stackOn! lm R MB) (request : fictionet_interface_packets.Frame U32) (packet : List U8) :
    Bool → List U8 → Prop
  | bare : FrameOf s s' request packet true packet
  | ethernet {mac : Array U8 6#usize} {link : lm.State}
      (resolved : fictionet_layer_link.Link.send_to lm.mem s.link request = ok (.Now mac, link)) :
      FrameOf s s' request packet false (Machines.Calls.pad fictionet_layer_link.MIN_FRAME.val
        (mac.val ++ s'.link.address.val ++ (core.num.U16.to_be_bytes (ethernetKind request.next_hop)).val ++ packet))

/-- The unit of a `wrap` is what stands in its room behind the header IP announced. -/
theorem ipCallUnit_wrap {ip after : StackEffect.StackIp R MB} {at_ : U64}
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {head : layer.Header (fictionet_interface_packets.Frame U32)}
    {room written : Slice U8} (header : (ipTakes R MB).LayerInst.header ip request = ok (.Now head, ip)) :
    ipCallUnit ⟨.wrap request room written, at_, ip, after⟩ = some (request, room.val.drop head.len.val) := by
  dsimp only [ipCallUnit] at header ⊢
  rw [header]
  rfl

section Step

variable {D : Type} {now : time.Instant}

/-- What one lower step wrote, and the call that stands for it. `s` and `s'` are the stack
before and after, and `device` is the device call of the step. The plan and the layers are
those that this step prepared, and `write.grantBuf` is the buffer the device lent. -/
inductive LowerProduced (s s' : stackOn! lm R MB) (now : time.Instant) (calls : List (IpCallAt R MB)) :
    iface.Went → List (PublicDeviceCall D) → Prop
  | unwritten {went : iface.Went} {device : List (PublicDeviceCall D)} (unsent : went ≠ .Sent)
      (none_ : ipCallsWriting calls = []) : LowerProduced s s' now calls went device
  /-- A frame of Link: the octets of Link's own emit, and no padding. IP then hears of it. -/
  | link {write : GrantFrameOp D} {ready : stackOn! lm R MB} {plan : tx.LinkPlan} {room wire : Slice U8}
      (prepared : tx.Stack.prepare_lower lm.mem s = ok (some (.Link plan), ready))
      (one : ipCallsWriting calls = [⟨.lowerProgress, s.last_now, ready.ip, s'.ip⟩])
      (ran : (ipTakes R MB).LayerInst.lower_progress ready.ip = ok s'.ip)
      (used : room.val = write.grantBuf.val.take plan.len.val)
      (emit : lm.takes.LayerInst.emit ready.link s.last_now room = ok (s'.link, wire))
      (extent : write.len = plan.len ∧ plan.frame_len = plan.len) (frame : write.emitted.val = wire.val) :
      LowerProduced s s' now calls .Sent [.wrote now (.throughLink write)]
  /-- A message of IP's own. Link wraps it for the next hop IP named, and zeros fill the frame. -/
  | ip {write : GrantFrameOp D} {ready : stackOn! lm R MB} {plan : tx.IpOnlyPlan} {room written framed wire : Slice U8}
      (prepared : tx.Stack.prepare_lower lm.mem s = ok (some (.Ip plan), ready))
      (one : ipCallsWriting calls = [⟨.emit room written, s.last_now, ready.ip, s'.ip⟩])
      (used : room.val = (write.grantBuf.val.take plan.total.val).drop plan.link_len.val)
      (fits : plan.total.val ≤ write.grantBuf.val.length)
      (ran : (ipTakes R MB).LayerInst.emit ready.ip s.last_now room = ok (s'.ip, written))
      (behind : framed.val = write.grantBuf.val.take plan.link_len.val ++ written.val)
      (wrapped : lm.takes.LayerInst.wrap ready.link s.last_now plan.request framed = ok (s'.link, wire))
      (header : plan.link_len.val = linkRoom (isIpMediumBool ready.link.medium))
      (carries : wire.val.drop plan.link_len.val = written.val) (extent : write.len = plan.frame_len)
      (frame : write.emitted.val = wire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8) :
      LowerProduced s s' now calls .Sent [.wrote now (.throughLink write)]

/-- What one step of a transport wrote, and the `wrap` that stands for it. `prepared` is the unit
the transport prepared in this step, and `writer` writes its octets and leaves the transport as
the step did. -/
inductive TurnProduced (isIp : Bool) (s s' : stackOn! lm R MB) (now : time.Instant) (calls : List (IpCallAt R MB))
    (prepared : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit) → Prop)
    (writer : Slice U8 → Slice U8 → Prop) : iface.Went → List (PublicDeviceCall D) → Prop
  | unwritten {went : iface.Went} {device : List (PublicDeviceCall D)} (unsent : went ≠ .Sent)
      (none_ : ipCallsWriting calls = []) : TurnProduced isIp s s' now calls prepared writer went device
  | wrap {write : GrantFrameOp D} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {head : layer.Header (fictionet_interface_packets.Frame U32)} {lent body room written : Slice U8}
      (asked : prepared unit) (header : (ipTakes R MB).LayerInst.header s.ip unit.requested = ok (.Now head, s.ip))
      (used : lent.val = (write.grantBuf.val.take (linkRoom isIp + head.len.val + unit.len.val)).drop
        (linkRoom isIp + head.len.val)) (length : lent.length = unit.len.val) (wrote : writer lent body)
      (sized : room.length = head.len.val + unit.len.val)
      (one : ipCallsWriting calls = [⟨.wrap unit.requested room written, s.last_now, s.ip, s'.ip⟩])
      (ran : (ipTakes R MB).LayerInst.wrap s.ip s.last_now unit.requested room = ok (s'.ip, written))
      (unitOf : ipCallUnit ⟨.wrap unit.requested room written, s.last_now, s.ip, s'.ip⟩ =
        some (unit.requested, body.val))
      (frame : FrameOf s s' head.requested written.val isIp write.emitted.val) :
      TurnProduced isIp s s' now calls prepared writer .Sent [.wrote now (publicWriteOf isIp write)]

end Step

end StackGlue.Poll
