import IpLayer.Top.HostWrap
import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollNetTraceWriteProducer
import StackProofs.Top.Glue.PollNativeLowerFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerEthernetFrame
import StackProofs.Top.Glue.BareNetwork
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth

/-! # What a transport prepared, wrote and gave to IP's `wrap`

For both transports on both media: the plan of a step that can write, the octets its `emit`
left in the room, and the one call of IP that `wrapCalls` lists for it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)
open fictionet_layer_link (HEADER MIN_FRAME)

open private open_range open_prefix from StackProofs.Top.Glue.PollNativeLowerFrame

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {T U B G C O P Q Rows Addr : Type}

local notation "Unit'" => layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
local notation "Head" => layer.Header (fictionet_interface_packets.Frame U32)

/-! ## The plans -/

private theorem added {a b c : Usize} (sum : a + b = ok c) : c.val = a.val + b.val := by
  have whole := UScalar.add_equiv a b
  rw [sum] at whole
  exact whole.2.1

/-- The plan of a packet on bare IP. -/
structure BarePlan (s : stackOn! lm im) (plan : tx.IpPlan) (unit : Unit') (head : Head) : Prop where
  header : (ipTakes im).LayerInst.header s.ip unit.requested = ok (.Now head, s.ip)
  headLen : plan.hdr_len = head.len
  total : plan.total.val = head.len.val + unit.len.val
  request : plan.request = unit.requested
  away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false

/-- The plan of a packet on Ethernet, with the destination Link resolved. -/
structure EthernetPlan (s : stackOn! lm im) (plan : tx.EthPlan) (unit : Unit') (head : Head)
    (link : lm.State) : Prop where
  header : (ipTakes im).LayerInst.header s.ip unit.requested = ok (.Now head, s.ip)
  resolved : fictionet_layer_link.Link.send_to lm.mem s.link head.requested = ok (.Now plan.mac, link)
  headLen : plan.hdr_len.val = HEADER.val + head.len.val
  total : plan.total.val = plan.hdr_len.val + unit.len.val
  frame : plan.frame_len.val = max plan.total.val MIN_FRAME.val
  request : plan.ip_request = unit.requested
  link : plan.link_request = head.requested
  away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false

private theorem frame_max {total : Usize} :
    (if total < MIN_FRAME then MIN_FRAME else total).val = max total.val MIN_FRAME.val := by
  split
  · rename_i short; exact (Nat.max_eq_right (Nat.le_of_lt short)).symm
  · rename_i long; exact (Nat.max_eq_left (Nat.le_of_not_lt long)).symm

theorem tcp_ip_plan {mem : fictionet_layer_tcp.memory.Memory T B G C O} {s ready : stackOn! lm im}
    {host host' : fictionet_layer_tcp.Tcp T B G C O} {plan : tx.IpPlan}
    (run : tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host = ok (.Emit plan, ready, host')) :
    ∃ unit head, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (some unit, host') ∧
      BarePlan s plan unit head ∧ ready = { s with turn := .First } := by
  cases StackEffect.Tx.PrepareTcpIp.of_run run with
  | emit offered now size away =>
    exact ⟨_, _, offered, ⟨(StackGlue.tx_ip_header_now_inv now).2, rfl, added size, rfl, away⟩, rfl⟩

theorem udp_ip_plan {mem : fictionet_layer_udp.memory.Memory U P Q Rows Addr} {s ready : stackOn! lm im}
    {host host' : fictionet_layer_udp.Udp U P Q Rows Addr} {plan : tx.IpPlan}
    (run : tx.Stack.prepare_udp_ip lm.mem im.mem mem s host = ok (.Emit plan, ready, host')) :
    ∃ unit head, (udpTakes mem).LayerInst.prepare host s.last_now = ok (some unit, host') ∧
      BarePlan s plan unit head ∧ ready = { s with turn := .Second } := by
  cases StackEffect.Tx.PrepareUdpIp.of_run run with
  | emit offered now size away =>
    exact ⟨_, _, offered, ⟨(StackGlue.tx_ip_header_now_inv now).2, rfl, added size, rfl, away⟩, rfl⟩

theorem tcp_eth_plan {mem : fictionet_layer_tcp.memory.Memory T B G C O} {s ready : stackOn! lm im}
    {host host' : fictionet_layer_tcp.Tcp T B G C O} {plan : tx.EthPlan}
    (run : tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (.Emit plan, ready, host')) :
    ∃ unit head link, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (some unit, host') ∧
      EthernetPlan s plan unit head link ∧ ready = { s with link, turn := .First } := by
  cases StackEffect.Tx.PrepareTcpEth.of_run run with
  | @emit _ unit head _ link _ _ prepared header sentTo first second away =>
    exact ⟨unit, head, link, prepared, ⟨(StackGlue.tx_ip_header_now_inv header).2, sentTo, added first,
      added second, frame_max, rfl, rfl, away⟩, rfl⟩

theorem udp_eth_plan {mem : fictionet_layer_udp.memory.Memory U P Q Rows Addr} {s ready : stackOn! lm im}
    {host host' : fictionet_layer_udp.Udp U P Q Rows Addr} {plan : tx.EthPlan}
    (run : tx.Stack.prepare_udp_eth lm.mem im.mem mem s host = ok (.Emit plan, ready, host')) :
    ∃ unit head link, (udpTakes mem).LayerInst.prepare host s.last_now = ok (some unit, host') ∧
      EthernetPlan s plan unit head link ∧ ready = { s with link, turn := .Second } := by
  cases StackEffect.Tx.PrepareUdpEth.of_run run with
  | @emit _ unit head _ _ link _ _ prepared header sentTo first second away =>
    obtain rfl := ip_header_keeps_ip header
    exact ⟨unit, head, link, prepared, ⟨header, sentTo, added first, added second, frame_max, rfl, rfl, away⟩,
      rfl⟩

/-! ## The call that `wrapCalls` lists -/

/-- The call is the one that ran: the same room, the same clock, the same answer. -/
theorem wrap_calls_one {s : stackOn! lm im} {write : UnitWriter} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {start header total : Usize} {out lent body room written : Slice U8} {after : StackEffect.StackIp im}
    (first : start.val ≤ header.val) (second : header.val ≤ total.val) (fits : total.val ≤ out.length)
    (used : lent.val = (out.val.take total.val).drop header.val) (wrote : write lent = ok body)
    (length : body.length = total.val - header.val)
    (roomIs : room.val = (out.val.take header.val).drop start.val ++ body.val)
    (ran : (ipTakes im).LayerInst.wrap s.ip s.last_now request room = ok (after, written)) :
    wrapCalls s write request start header total out = ok [⟨.wrap request room written, s.last_now, s.ip, after⟩] := by
  have whole : total.val ≤ out.val.length := fits
  have size : body.val.length = total.val - header.val := length
  obtain ⟨sub, back, opened, subVal, filled⟩ := open_range out second fits
  obtain rfl : sub = lent := Slice.ext _ _ (subVal.trans used.symm)
  have now := filled body length
  have long : (back body).length = out.length := by
    rw [Slice.length, now]; simp only [List.length_append, List.length_take, List.length_drop]
    change _ = out.val.length; omega
  obtain ⟨part, back', opened', partVal, _⟩ := open_range (back body) (start := start) (stop := total)
    (le_trans first second) (by rw [long]; exact fits)
  have headLen : (out.val.take header.val).length = header.val := by rw [List.length_take]; omega
  obtain rfl : part = room := by
    refine Slice.ext _ _ (partVal.trans ?_)
    rw [now, roomIs, List.take_left' (by rw [List.length_append, headLen]; omega),
      List.drop_append_of_le_length (by rw [headLen]; exact first)]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap
    (StackEffect.Tx.ipMem im) s.ip s.last_now request part = _ at ran
  unfold wrapCalls
  simp only [opened, opened', wrote, ran, Std.bind_ok, uncurry_apply_pair]

/-! ## What `emit` wrote -/

/-- The octets a transport and IP left in a room of at least `total` octets, on bare IP. -/
theorem emit_udp_ip_written {mem : fictionet_layer_udp.memory.Memory U P Q Rows Addr} {s s' : stackOn! lm im}
    {host host' : fictionet_layer_udp.Udp U P Q Rows Addr} {plan : tx.IpPlan} {buf bytes : Slice U8}
    (ordered : plan.hdr_len.val ≤ plan.total.val) (fits : plan.total.val ≤ buf.length)
    (run : tx.Stack.emit_udp_ip lm.mem im.mem mem s host plan buf = ok (s', host', bytes)) :
    ∃ lent body room written : Slice U8, lent.val = (buf.val.take plan.total.val).drop plan.hdr_len.val ∧
      (udpTakes mem).LayerInst.emit host s.last_now lent = ok (host', body) ∧
      body.length = plan.total.val - plan.hdr_len.val ∧ room.val = buf.val.take plan.hdr_len.val ++ body.val ∧
      (ipTakes im).LayerInst.wrap s.ip s.last_now plan.request room = ok (s'.ip, written) ∧
      written.length = plan.total.val ∧ bytes.val = written.val ++ buf.val.drop plan.total.val := by
  have whole : plan.total.val ≤ buf.val.length := fits
  have g₁ : plan.hdr_len ≤ plan.total := ordered
  have g₂ : plan.total ≤ Slice.len buf := fits
  unfold tx.Stack.emit_udp_ip at run
  simp only [g₁, g₂, decide_true, Bool.and_self, ↓reduceIte] at run
  obtain ⟨lent, put, opened, lentVal, filled⟩ := open_range buf ordered fits
  rw [opened, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨next, body⟩, wrote, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have lentLen : lent.length = plan.total.val - plan.hdr_len.val := by
    rw [Slice.length, lentVal, List.length_drop, List.length_take]; omega
  have bodyLen : body.length = plan.total.val - plan.hdr_len.val := (UdpLayerTop.udp_emit_length wrote).trans lentLen
  have size : body.val.length = plan.total.val - plan.hdr_len.val := bodyLen
  have now := filled body bodyLen
  have headLen : (buf.val.take plan.hdr_len.val ++ body.val).length = plan.total.val := by
    rw [List.length_append, List.length_take]; omega
  obtain ⟨room, put', opened', roomVal, filled'⟩ := open_prefix (put body) (stop := plan.total) (by
    rw [Slice.length, now, List.length_append, headLen]; omega)
  rw [opened', bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨ip, written⟩, wrapped, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  have roomIs : room.val = buf.val.take plan.hdr_len.val ++ body.val := by rw [roomVal, now, List.take_left' headLen]
  have writtenLen : written.length = plan.total.val := by
    rw [IpLayerTop.wrap_length wrapped, Slice.length, roomIs]; exact headLen
  exact ⟨lent, body, room, written, lentVal, wrote, bodyLen, roomIs, wrapped, writtenLen, by
    rw [filled' written writtenLen, now, List.drop_left' headLen]⟩

/-- The same for TCP, which works in the first `total` octets of the room. -/
theorem emit_tcp_ip_written {mem : fictionet_layer_tcp.memory.Memory T B G C O} {s s' : stackOn! lm im}
    {host host' : fictionet_layer_tcp.Tcp T B G C O} {plan : tx.IpPlan} {buf bytes : Slice U8}
    (bare : plan.request.options.len = 0#u8) (ordered : plan.hdr_len.val ≤ plan.total.val) (fits : plan.total.val ≤ buf.length)
    (run : tx.Stack.emit_tcp_ip lm.mem im.mem mem s host plan buf = ok (s', host', bytes)) :
    ∃ lent body room written : Slice U8, lent.val = (buf.val.take plan.total.val).drop plan.hdr_len.val ∧
      (tcpTakes mem).LayerInst.emit host s.last_now lent = ok (host', body) ∧
      body.length = plan.total.val - plan.hdr_len.val ∧ room.val = buf.val.take plan.hdr_len.val ++ body.val ∧
      (ipTakes im).LayerInst.wrap s.ip s.last_now plan.request room = ok (s'.ip, written) ∧
      written.length = plan.total.val ∧ bytes.val = written.val ++ buf.val.drop plan.total.val := by
  have whole : plan.total.val ≤ buf.val.length := fits
  have g₂ : plan.total ≤ Slice.len buf := fits
  unfold tx.Stack.emit_tcp_ip at run
  simp only [g₂, ↓reduceIte] at run
  obtain ⟨part, put₀, opened₀, partVal, filled₀⟩ := open_prefix buf (stop := plan.total) fits
  rw [opened₀, bind_ok, uncurry_apply_pair] at run
  have partLen : part.length = plan.total.val := by rw [Slice.length, partVal, List.length_take]; omega
  have g₁ : plan.hdr_len ≤ Slice.len part := by change plan.hdr_len.val ≤ part.length; omega
  simp only [g₁, ↓reduceIte] at run
  obtain ⟨lent, put, opened, lentVal, filled⟩ := open_range part ordered (le_of_eq partLen.symm)
  rw [opened, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨next, body⟩, wrote, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have lentIs : lent.val = (buf.val.take plan.total.val).drop plan.hdr_len.val := by
    rw [lentVal, partVal, List.take_take, Nat.min_self]
  have lentLen : lent.length = plan.total.val - plan.hdr_len.val := by
    rw [Slice.length, lentIs, List.length_drop, List.length_take]; omega
  have bodyLen : body.length = plan.total.val - plan.hdr_len.val := (tcp_emit_length wrote).trans lentLen
  have size : body.val.length = plan.total.val - plan.hdr_len.val := bodyLen
  have headLen : (buf.val.take plan.hdr_len.val ++ body.val).length = plan.total.val := by
    rw [List.length_append, List.length_take]; omega
  have packet : (put body).val = buf.val.take plan.hdr_len.val ++ body.val := by
    rw [filled body bodyLen, partVal, List.take_take, Nat.min_eq_left ordered,
      List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.append_nil]
  have now := filled₀ (put body) (by rw [Slice.length, packet]; exact headLen)
  rw [packet] at now
  obtain ⟨room, put', opened', roomVal, filled'⟩ := open_prefix (put₀ (put body)) (stop := plan.total) (by
    rw [Slice.length, now, List.length_append, headLen]; omega)
  rw [opened', bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨_, written⟩, wrote_, run⟩ := Library.bind_ok_inv run
  have wrapped := IpLayerTop.wrap_iff.mpr ⟨_, rfl, (IpLayerTop.host_wrap_bare_iff bare).mpr wrote_⟩
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl⟩ := run
  have roomIs : room.val = buf.val.take plan.hdr_len.val ++ body.val := by rw [roomVal, now, List.take_left' headLen]
  have writtenLen : written.length = plan.total.val := by
    rw [IpLayerTop.wrap_length wrapped, Slice.length, roomIs]; exact headLen
  exact ⟨lent, body, room, written, lentIs, wrote, bodyLen, roomIs, wrapped, writtenLen, by
    rw [filled' written writtenLen, now, List.drop_left' headLen]⟩

/-! ## The step that went, from its parts -/

section Finish

variable {D : Type} {now : fictionet_core.Time} {s s' : stackOn! lm im} {calls : List (IpCallAt im)} {write : GrantFrameOp D}
variable {unit : Unit'} {head : Head} {prepared : Unit' → Prop} {Host : Type} {writer : Slice U8 → Result (Host × Slice U8)}
  {left : Host}
variable {lent body room written : Slice U8}

private theorem unit_of {after : StackEffect.StackIp im} {front : List U8}
    (header : (ipTakes im).LayerInst.header s.ip unit.requested = ok (.Now head, s.ip))
    (roomIs : room.val = front ++ body.val) (length : front.length = head.len.val) :
    ipCallUnit ⟨.wrap unit.requested room written, s.last_now, s.ip, after⟩ = some (unit.requested, body.val) := by
  rw [ipCallUnit_wrap header, roomIs, List.drop_left' length]

theorem BarePlan.produced {plan : tx.IpPlan} (planned : BarePlan s plan unit head) (asked : prepared unit)
    (fits : plan.total.val ≤ write.grantBuf.length)
    (used : lent.val = (write.grantBuf.val.take plan.total.val).drop plan.hdr_len.val) (wrote : writer lent = ok (left, body))
    (roomIs : room.val = write.grantBuf.val.take plan.hdr_len.val ++ body.val)
    (one : ipCallsWriting calls = [⟨.wrap plan.request room written, s.last_now, s.ip, s'.ip⟩])
    (ran : (ipTakes im).LayerInst.wrap s.ip s.last_now plan.request room = ok (s'.ip, written))
    (long : written.length = plan.total.val) (frame : write.emitted.val = written.val) :
    TurnProduced true s s' now calls prepared writer left .Sent [.wrote now (publicWriteOf true write)] := by
  have whole : plan.total.val ≤ write.grantBuf.val.length := fits
  have total := planned.total
  have headLen : plan.hdr_len.val = head.len.val := congrArg UScalar.val planned.headLen
  rw [planned.request] at one ran
  refine .wrap asked planned.header ?_ ?_ wrote ((IpLayerTop.wrap_length ran).symm.trans (long.trans total)) one ran
    (unit_of planned.header roomIs ?_) (frame ▸ .bare) planned.away
  · rw [used, total, headLen]; simp [linkRoom]
  · rw [Slice.length, used, List.length_drop, List.length_take]; omega
  · rw [List.length_take]; omega

theorem EthernetPlan.produced {plan : tx.EthPlan} {link : lm.State}
    (planned : EthernetPlan s plan unit head link) (asked : prepared unit)
    (fits : plan.total.val ≤ write.grantBuf.length)
    (used : lent.val = (write.grantBuf.val.take plan.total.val).drop plan.hdr_len.val) (wrote : writer lent = ok (left, body))
    (roomIs : room.val = (write.grantBuf.val.take plan.hdr_len.val).drop 14 ++ body.val)
    (one : ipCallsWriting calls = [⟨.wrap plan.ip_request room written, s.last_now, s.ip, s'.ip⟩])
    (ran : (ipTakes im).LayerInst.wrap s.ip s.last_now plan.ip_request room = ok (s'.ip, written)) {wire : List U8}
    (wireIs : wire = plan.mac.val ++ s'.link.address.val ++
      (core.num.U16.to_be_bytes (ethernetKind plan.link_request.next_hop)).val ++ written.val)
    (wireLen : wire.length = plan.total.val)
    (frame : write.emitted.val = wire ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8) :
    TurnProduced false s s' now calls prepared writer left .Sent [.wrote now (publicWriteOf false write)] := by
  have whole : plan.total.val ≤ write.grantBuf.val.length := fits
  have total := planned.total
  have headLen := planned.headLen
  have fourteen : HEADER.val = 14 := by simp [HEADER]
  rw [planned.request] at one ran
  rw [planned.link] at wireIs
  have padded : write.emitted.val = Machines.Calls.pad MIN_FRAME.val wire := by
    rw [frame, Machines.Calls.pad, wireLen, planned.frame]
    congr 2
    omega
  refine .wrap asked planned.header ?_ ?_ wrote ?_ one ran (unit_of planned.header roomIs ?_) ?_ planned.away
  · rw [used, total, headLen]; simp [linkRoom]
  · rw [Slice.length, used, List.length_drop, List.length_take]; omega
  · have long := (congrArg List.length wireIs).symm.trans (wireLen.trans total)
    simp only [List.length_append, headLen, fourteen] at long
    exact (IpLayerTop.wrap_length ran).symm.trans (by change written.val.length = _; scalar_tac)
  · rw [List.length_drop, List.length_take]; omega
  · rw [padded, wireIs]; exact .ethernet planned.resolved

end Finish

end StackGlue.Poll
