import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.EmitLocal
import StackProofs.Effect.Tx.TxIpHeader
import StackProofs.Lemmas.HeadlineBridges
import StackProofs.Top.Glue.PollNetTraceIpOp
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn
import FictionetStack.Groups.iface_egress_InterfaceOf_turn_back_tcp
import FictionetStack.Groups.iface_egress_InterfaceOf_turn_back_udp

/-! # The calls of IP that one step of a transport makes

Each definition follows the native function of its name, branch by branch. TCP, and UDP on
bare IP, read their header with `header_for`, or `header_inside` for a unit that stays inside the host; neither can
write IP. UDP on Ethernet calls IP's own `header` for a unit that leaves, which is listed. What a packet that stays
inside the host does to IP depends on both transports, so a step is given all the sockets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

local notation "Calls" => List (IpCallAt im)

/-- IP is asked for a route when it answered that the unit must wait. -/
def wantCalls (now : U64) (ip : StackEffect.StackIp im) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (answer : layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal) :
    Result Calls := do
  match answer with
  | .Later => do
    let after ← (ipTakes im).LayerInst.want ip now request
    ok [⟨.want request, now, ip, after⟩]
  | _ => ok []

/-- A unit the transport offers, on the path that reads its header. -/
def readAskCalls (s : stackOn! lm im) (offered : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))) :
    Result Calls := do
  match offered with
  | none => ok []
  | some unit => do
    let answer ← StackEffect.Tx.headerWithin s unit.requested (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested)
    wantCalls s.last_now s.ip unit.requested answer

/-- The datagram UDP offers on Ethernet. One that stays inside the host has its header read. -/
def headerAskCalls (s : stackOn! lm im) (offered : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))) :
    Result Calls := do
  match offered with
  | none => ok []
  | some unit => do
    let home ← tx.Stack.turns_back lm.mem im.mem s unit.requested.destination
    if home = true then readAskCalls s offered
    else do
      let (answer, read) ← (ipTakes im).LayerInst.header s.ip unit.requested
      let want ← wantCalls s.last_now read unit.requested answer
      ok (⟨.header unit.requested answer, s.last_now, s.ip, read⟩ :: want)

/-- What the transport writes into the octets it is given. -/
abbrev UnitWriter : Type := Slice U8 → Result (Slice U8)

/-- IP wraps the octets `start` to `total` of the room, after the transport wrote from
`header` to `total`. -/
def wrapCalls (s : stackOn! lm im) (write : UnitWriter) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (start header total : Usize) (out : Slice U8) : Result Calls := do
  let (body, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
    { start := header, «end» := total }
  let body ← write body
  let (packet, _) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) (back body)
    { start := start, «end» := total }
  let (after, written) ← (ipTakes im).LayerInst.wrap s.ip s.last_now request packet
  ok [⟨.wrap request packet written, s.last_now, s.ip, after⟩]

/-- TCP's two `emit` functions work in the first `size` octets of the room, when it has them. -/
def prefixRoom (size : Usize) (room : Option (Slice U8)) : Result (Option (Slice U8)) := do
  match room with
  | none => ok none
  | some out =>
    if size <= Slice.len out then do
      let (part, _) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out
        { «end» := size }
      ok (some part)
    else ok none

/-- `emit_tcp_ip` and `emit_udp_ip`, in the room the device lent, if it lent any. -/
def bareEmitCalls (s : stackOn! lm im) (write : UnitWriter) (plan : tx.IpPlan) (room : Option (Slice U8)) :
    Result Calls := do
  match room with
  | none => ok []
  | some out =>
    if (plan.hdr_len <= plan.total) && (plan.total <= Slice.len out) then
      wrapCalls s write plan.request 0#usize plan.hdr_len plan.total out
    else ok []

/-- `emit_tcp_eth` and `emit_udp_eth`. -/
def etherEmitCalls (s : stackOn! lm im) (write : UnitWriter) (plan : tx.EthPlan) (room : Option (Slice U8)) :
    Result Calls := do
  match room with
  | none => ok []
  | some out =>
    if (((fictionet_layer_link.HEADER <= plan.hdr_len) && (plan.hdr_len <= plan.total)) &&
        (plan.total <= plan.frame_len)) && (plan.frame_len <= Slice.len out) then
      wrapCalls s write plan.ip_request fictionet_layer_link.HEADER plan.hdr_len plan.total out
    else ok []

/-- A unit that stays inside the host is listed as one call, with what `write` put behind the header's place and the packet that
IP made of it. There is none when the
poll has taken in as many as it may, or the packet has no room. -/
def crossCalls {Host Rest : Type} (ready : stackOn! lm im) (write : UnitWriter) (plan : tx.IpPlan)
    (emit : Result (Option Usize × stackOn! lm im × Host)) (turned : Result (iface.Went × ifaceOn! lm im × Rest)) :
    Result Calls := do
  let (went, after, _) ← turned
  match went with
  | .Sent => do
    let (place, wrote, _) ← emit
    match place with
    | some start => do
      let stop ← start + plan.total
      let octets ← im.reassemblyRef.as_ref wrote.ip.reasm.memory
      let packet ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) octets
        { start := start, «end» := stop }
      let room ← StackEffect.Tx.localRoom ready.ip.reasm.memory plan start write
      ok [⟨.crosses plan.request room packet, ready.last_now, ready.ip, after.stack.ip⟩]
    | none => ok []
  | _ => ok []

section Step

variable {D TM UM TE UE B G C O P Q Rows Addr : Type}
  (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE P Q Rows Addr)

/-- What TCP writes of the unit it offered. -/
def tcpWriter (host : fictionet_layer_tcp.Tcp TM B G C O) (now : U64) : UnitWriter := fun body => do
  let (_, body) ← (tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.emit host now body
  ok body

/-- `tcp_step`. -/
def tcpStepCalls (isIp : Bool) (now : fictionet_core.Time) (s : ifaceOn! lm im) (dev : D)
    (set : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr) : Result Calls := do
  let (offered, _) ← (tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare set.tcp.host s.stack.last_now
  let ask ← readAskCalls s.stack offered
  if isIp then do
    let (step, ready, unit) ← tx.Stack.prepare_tcp_ip lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host
    match step with
    | .Emit plan => do
      let (room, _) ← iface.egress.lent driver dev now plan.total
      let room ← prefixRoom plan.total room
      let emit ← bareEmitCalls ready (tcpWriter tcp unit ready.last_now) plan room
      ok (ask ++ emit)
    | .Local plan => do
      let cross ← crossCalls ready (tcpWriter tcp unit ready.last_now) plan (tx.Stack.emit_local_tcp_into lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst ready
          unit plan)
        (iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp { s with stack := ready }
          { set with tcp := { set.tcp with host := unit } } plan)
      ok (ask ++ cross)
    | _ => ok ask
  else do
    let (step, ready, unit) ← tx.Stack.prepare_tcp_eth lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst s.stack set.tcp.host
    match step with
    | .Emit plan => do
      let (room, _) ← iface.egress.lent driver dev now plan.frame_len
      let room ← prefixRoom plan.frame_len room
      let emit ← etherEmitCalls ready (tcpWriter tcp unit ready.last_now) plan room
      ok (ask ++ emit)
    | .Local plan => do
      let cross ← crossCalls ready (tcpWriter tcp unit ready.last_now) plan (tx.Stack.emit_local_tcp_into lm.mem im.mem tcp.fictionet_layer_tcpmemoryMemoryInst ready
          unit plan)
        (iface.egress.InterfaceOf.turn_back_tcp lm.mem im.mem tcp udp { s with stack := ready }
          { set with tcp := { set.tcp with host := unit } } plan)
      ok (ask ++ cross)
    | _ => ok ask

/-- What UDP writes of the unit it offered. -/
def udpWriter (host : fictionet_layer_udp.Udp UM P Q Rows Addr) (now : U64) : UnitWriter := fun body => do
  let (_, body) ← (udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.emit host now body
  ok body

/-- `udp_step`. -/
def udpStepCalls (isIp : Bool) (now : fictionet_core.Time) (s : ifaceOn! lm im) (dev : D)
    (set : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr) : Result Calls := do
  let (offered, _) ← (udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare set.udp.udp s.stack.last_now
  if isIp then do
    let ask ← readAskCalls s.stack offered
    let (step, ready, unit) ← tx.Stack.prepare_udp_ip lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp
    match step with
    | .Emit plan => do
      let (room, _) ← iface.egress.lent driver dev now plan.total
      let emit ← bareEmitCalls ready (udpWriter udp unit ready.last_now) plan room
      ok (ask ++ emit)
    | .Local plan => do
      let cross ← crossCalls ready (udpWriter udp unit ready.last_now) plan (tx.Stack.emit_local_udp_into lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst ready
          unit plan)
        (iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp { s with stack := ready }
          { set with udp := { set.udp with udp := unit } } plan)
      ok (ask ++ cross)
    | _ => ok ask
  else do
    let ask ← headerAskCalls s.stack offered
    let (step, ready, unit) ← tx.Stack.prepare_udp_eth lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst s.stack set.udp.udp
    match step with
    | .Emit plan => do
      let (room, _) ← iface.egress.lent driver dev now plan.frame_len
      let emit ← etherEmitCalls ready (udpWriter udp unit ready.last_now) plan room
      ok (ask ++ emit)
    | .Local plan => do
      let cross ← crossCalls ready (udpWriter udp unit ready.last_now) plan (tx.Stack.emit_local_udp_into lm.mem im.mem udp.fictionet_layer_udpmemoryMemoryInst ready
          unit plan)
        (iface.egress.InterfaceOf.turn_back_udp lm.mem im.mem tcp udp { s with stack := ready }
          { set with udp := { set.udp with udp := unit } } plan)
      ok (ask ++ cross)
    | _ => ok ask

end Step

end StackGlue.Poll
