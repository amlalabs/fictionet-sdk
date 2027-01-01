import IpLayer.Top.Inside.HeaderSize
import StackProofs.Top.Glue.PollNetTraceIpTransportCross
import StackProofs.Top.Glue.PollNetTraceWrapBehind
import StackProofs.Top.Glue.PollNetTraceWriteProducerWrap
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep

/-! # A transport's step inside the host gave IP one unit, and the device nothing -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackHeadlineJoin (tcpTakes udpTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {T U B G C O P Q Rows Addr : Type}

local notation "Unit'" => layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)
local notation "Head" => layer.Header (fictionet_interface_packets.Frame U32)

/-- The plan of a packet that stays inside the host. -/
structure InsidePlan (s : stackOn! lm im) (plan : tx.IpPlan) (unit : Unit') (head : Head) : Prop where
  header : fictionet_layer_ip.Ip.header_inside (ipMem im) s.ip unit.requested = ok (.Now head)
  headLen : plan.hdr_len = head.len
  total : plan.total.val = head.len.val + unit.len.val
  request : plan.request = unit.requested

private theorem inside_plan {s : stackOn! lm im} {unit : Unit'} {head : Head} {outside} {total : Usize}
    (found : StackEffect.Tx.HeaderFound s unit.requested outside true (.Now head)) (size : head.len + unit.len = ok total) :
    InsidePlan s ⟨head.len, total, unit.requested⟩ unit head := by
  have whole := UScalar.add_equiv head.len unit.len
  rw [size] at whole
  cases found with | stays header => exact ⟨header, rfl, whole.2.1, rfl⟩

theorem tcp_ip_inside {mem : fictionet_layer_tcp.memory.Memory T B G C O} {s ready : stackOn! lm im}
    {host host' : fictionet_layer_tcp.Tcp T B G C O} {plan : tx.IpPlan}
    (run : tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host = ok (.Local plan, ready, host')) :
    ∃ unit head, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (some unit, host') ∧
      InsidePlan s plan unit head ∧ ready = { s with turn := .First } := by
  cases StackEffect.Tx.PrepareTcpIp.of_run run with
  | inside offered found size => exact ⟨_, _, offered, inside_plan found size, rfl⟩

theorem tcp_eth_inside {mem : fictionet_layer_tcp.memory.Memory T B G C O} {s ready : stackOn! lm im}
    {host host' : fictionet_layer_tcp.Tcp T B G C O} {plan : tx.IpPlan}
    (run : tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (.Local plan, ready, host')) :
    ∃ unit head, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (some unit, host') ∧
      InsidePlan s plan unit head ∧ ready = { s with turn := .First } := by
  cases StackEffect.Tx.PrepareTcpEth.of_run run with
  | inside offered found size => exact ⟨_, _, offered, inside_plan found size, rfl⟩

theorem udp_ip_inside {mem : fictionet_layer_udp.memory.Memory U P Q Rows Addr} {s ready : stackOn! lm im}
    {host host' : fictionet_layer_udp.Udp U P Q Rows Addr} {plan : tx.IpPlan}
    (run : tx.Stack.prepare_udp_ip lm.mem im.mem mem s host = ok (.Local plan, ready, host')) :
    ∃ unit head, (udpTakes mem).LayerInst.prepare host s.last_now = ok (some unit, host') ∧
      InsidePlan s plan unit head ∧ ready = { s with turn := .Second } := by
  cases StackEffect.Tx.PrepareUdpIp.of_run run with
  | inside offered found size => exact ⟨_, _, offered, inside_plan found size, rfl⟩

theorem udp_eth_inside {mem : fictionet_layer_udp.memory.Memory U P Q Rows Addr} {s ready : stackOn! lm im}
    {host host' : fictionet_layer_udp.Udp U P Q Rows Addr} {plan : tx.IpPlan}
    (run : tx.Stack.prepare_udp_eth lm.mem im.mem mem s host = ok (.Local plan, ready, host')) :
    ∃ unit head, (udpTakes mem).LayerInst.prepare host s.last_now = ok (some unit, host') ∧
      InsidePlan s plan unit head ∧ ready = { s with turn := .Second } := by
  cases StackEffect.Tx.PrepareUdpEth.of_run run with
  | inside offered found size => exact ⟨_, _, offered, inside_plan found size, rfl⟩

/-- A turn inside the host leaves the device as it was. -/
theorem CrossCalls.order {D : Type} {driver : device.Device D} {dev : D} {isIp : Bool} {now : fictionet_core.Time}
    {s s' : stackOn! lm im} {plan : tx.IpPlan} {Host : Type} {writer : Slice U8 → Result (Host × Slice U8)} {went : iface.Went}
    {cross : List (IpCallAt im)} (made : CrossCalls writer s plan went s' cross) :
    PublicStepOrder driver now isIp dev went [] [] dev := by
  cases made with
  | later => exact .later
  | crossed => exact .inside

/-- The unit of a packet that crossed is what the transport wrote behind IP's header. -/
theorem crossed_unit {s : stackOn! lm im} {rq : fictionet_interface_datagrams.IpSend U32 Unit} {head : Head} {total : Usize}
    {lent body room packet : Slice U8} {wrapped} {now : U64} {after : StackEffect.StackIp im}
    (header : fictionet_layer_ip.Ip.header_inside (ipMem im) s.ip rq = ok (.Now head))
    (stood : StackEffect.Tx.BodyWritten ⟨head.len, total, rq⟩ lent body room) (same : body.length = lent.length)
    (wraps : fictionet_layer_ip.Host.wrap_inside (ipMem im) s.ip.host now rq room = ok (wrapped, packet)) :
    ipCallUnit ⟨.crosses rq packet, now, s.ip, after⟩ = some (rq, body.val) := by
  have size := (IpLayerTop.header_inside_size header).1
  rw [ipCallUnit_crosses header, host_wrap_behind (IpLayerTop.wrap_of_inside wraps) size.least size.six, (stood.stands same).2.2]

/-- **The calls of a turn inside the host.** The transport's octets are behind IP's header in the packet that crossed. -/
theorem CrossCalls.produced {D : Type} {isIp : Bool} {now : fictionet_core.Time}
    {s s' : stackOn! lm im} {turn : layer.Turn} {plan : tx.IpPlan} {unit : Unit'} {head : Head} {prepared : Unit' → Prop}
    {Host : Type} {writer : Slice U8 → Result (Host × Slice U8)} {left : Host} {went : iface.Went}
    {ask cross : List (IpCallAt im)} (made : CrossCalls writer { s with turn := turn } plan went s' cross)
    (planned : InsidePlan s plan unit head) (asked : prepared unit) (quiet : ipCallsWriting ask = [])
    (keeps : ∀ {lent body : Slice U8} {host : Host}, writer lent = ok (host, body) → body.length = lent.length) :
    TurnProduced (D := D) isIp s s' now (ask ++ cross) prepared writer left went [] := by
  cases made with
  | later => exact .unwritten nofun (by rw [List.append_nil, quiet])
  | @crossed _ _ _ packet _ _ _ wrote stood wraps =>
    obtain ⟨hdr_len, total, request⟩ := plan
    obtain ⟨header, rfl, sum, rfl⟩ := planned
    have long := (stood.stands (keeps wrote)).1
    dsimp only at long sum
    refine .crossed (packet := packet) asked header (by omega) wrote ?_ (crossed_unit header stood (keeps wrote) wraps)
    rw [ipCallsWriting_append, quiet, List.nil_append]; rfl

end StackGlue.Poll
