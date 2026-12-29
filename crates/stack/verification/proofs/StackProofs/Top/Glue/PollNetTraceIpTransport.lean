import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpOp
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Lemmas.HeadlineBridges

/-! # The calls of IP that one step of a transport makes

Each definition follows the native function of its name, branch by branch. TCP, and UDP on
bare IP, read their header with `header_for`, which cannot write IP; UDP on Ethernet calls
IP's own `header`, which is listed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize}

local notation "Calls" => List (IpCallAt R MB)

/-- IP is asked for a route when it answered that the unit must wait. -/
def wantCalls (now : U64) (ip : StackEffect.StackIp R MB) (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (answer : layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal) :
    Result Calls := do
  match answer with
  | .Later => do
    let after ← (ipTakes R MB).LayerInst.want ip now request
    ok [⟨.want request, now, ip, after⟩]
  | _ => ok []

/-- A unit the transport offers, on the path that reads its header. -/
def readAskCalls (s : stackOn! lm R MB) (offered : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))) :
    Result Calls := do
  match offered with
  | none => ok []
  | some unit => do
    let answer ← tx.Stack.tx_ip_header lm.mem s unit.requested
    wantCalls s.last_now s.ip unit.requested answer

/-- The datagram UDP offers on Ethernet. -/
def headerAskCalls (s : stackOn! lm R MB) (offered : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))) :
    Result Calls := do
  match offered with
  | none => ok []
  | some unit => do
    let (answer, read) ← (ipTakes R MB).LayerInst.header s.ip unit.requested
    let want ← wantCalls s.last_now read unit.requested answer
    ok (⟨.header unit.requested answer, s.last_now, s.ip, read⟩ :: want)

/-- What the transport writes into the octets it is given. -/
abbrev UnitWriter : Type := Slice U8 → Result (Slice U8)

/-- IP wraps the octets `start` to `total` of the room, after the transport wrote from
`header` to `total`. -/
def wrapCalls (s : stackOn! lm R MB) (write : UnitWriter) (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (start header total : Usize) (out : Slice U8) : Result Calls := do
  let (body, back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
    { start := header, «end» := total }
  let body ← write body
  let (packet, _) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) (back body)
    { start := start, «end» := total }
  let (after, written) ← (ipTakes R MB).LayerInst.wrap s.ip s.last_now request packet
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
def bareEmitCalls (s : stackOn! lm R MB) (write : UnitWriter) (plan : tx.IpPlan) (room : Option (Slice U8)) :
    Result Calls := do
  match room with
  | none => ok []
  | some out =>
    if (plan.hdr_len <= plan.total) && (plan.total <= Slice.len out) then
      wrapCalls s write plan.request 0#usize plan.hdr_len plan.total out
    else ok []

/-- `emit_tcp_eth` and `emit_udp_eth`. -/
def etherEmitCalls (s : stackOn! lm R MB) (write : UnitWriter) (plan : tx.EthPlan) (room : Option (Slice U8)) :
    Result Calls := do
  match room with
  | none => ok []
  | some out =>
    if (((fictionet_layer_link.HEADER <= plan.hdr_len) && (plan.hdr_len <= plan.total)) &&
        (plan.total <= plan.frame_len)) && (plan.frame_len <= Slice.len out) then
      wrapCalls s write plan.ip_request fictionet_layer_link.HEADER plan.hdr_len plan.total out
    else ok []

section Step

variable {D TM UM TE UE B G C O P Q Rows Addr : Type}
  (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE P Q Rows Addr)

/-- What TCP writes of the unit it offered. -/
def tcpWriter (host : fictionet_layer_tcp.Tcp TM B G C O) (now : U64) : UnitWriter := fun body => do
  let (_, body) ← (tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.emit host now body
  ok body

/-- `tcp_step`. -/
def tcpStepCalls (isIp : Bool) (now : time.Instant) (s : stackOn! lm R MB) (dev : D)
    (host : fictionet_layer_tcp.Tcp TM B G C O) : Result Calls := do
  let (offered, _) ← (tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare host s.last_now
  let ask ← readAskCalls s offered
  if isIp then do
    let (step, ready, unit) ← tx.Stack.prepare_tcp_ip lm.mem tcp.fictionet_layer_tcpmemoryMemoryInst s host
    match step with
    | .Emit plan => do
      let (room, _) ← iface.egress.lent driver dev now plan.total
      let room ← prefixRoom plan.total room
      let emit ← bareEmitCalls ready (tcpWriter tcp unit ready.last_now) plan room
      ok (ask ++ emit)
    | _ => ok ask
  else do
    let (step, ready, unit) ← tx.Stack.prepare_tcp_eth lm.mem tcp.fictionet_layer_tcpmemoryMemoryInst s host
    match step with
    | .Emit plan => do
      let (room, _) ← iface.egress.lent driver dev now plan.frame_len
      let room ← prefixRoom plan.frame_len room
      let emit ← etherEmitCalls ready (tcpWriter tcp unit ready.last_now) plan room
      ok (ask ++ emit)
    | _ => ok ask

/-- What UDP writes of the unit it offered. -/
def udpWriter (host : fictionet_layer_udp.Udp UM P Q Rows Addr) (now : U64) : UnitWriter := fun body => do
  let (_, body) ← (udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.emit host now body
  ok body

/-- `udp_step`. -/
def udpStepCalls (isIp : Bool) (now : time.Instant) (s : stackOn! lm R MB) (dev : D)
    (host : fictionet_layer_udp.Udp UM P Q Rows Addr) : Result Calls := do
  let (offered, _) ← (udpTakes udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare host s.last_now
  if isIp then do
    let ask ← readAskCalls s offered
    let (step, ready, unit) ← tx.Stack.prepare_udp_ip lm.mem udp.fictionet_layer_udpmemoryMemoryInst s host
    match step with
    | .Emit plan => do
      let (room, _) ← iface.egress.lent driver dev now plan.total
      let emit ← bareEmitCalls ready (udpWriter udp unit ready.last_now) plan room
      ok (ask ++ emit)
    | _ => ok ask
  else do
    let ask ← headerAskCalls s offered
    let (step, ready, unit) ← tx.Stack.prepare_udp_eth lm.mem udp.fictionet_layer_udpmemoryMemoryInst s host
    match step with
    | .Emit plan => do
      let (room, _) ← iface.egress.lent driver dev now plan.frame_len
      let emit ← etherEmitCalls ready (udpWriter udp unit ready.last_now) plan room
      ok (ask ++ emit)
    | _ => ok ask

end Step

end StackGlue.Poll
