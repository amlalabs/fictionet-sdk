import StackProofs.Top.Glue.PollPublicRoutedMixedSequence

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- Facade calls whose reached UDP layer state does not change. -/
inductive NativeUdpFacadeCall (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    UdpSocks → UdpSocks → Type where
  | setOptions {before after : UdpSocks} (handle : sockets.UdpHandle)
      (options : sockets.udp.UdpOptions) (answer : core.result.Result Unit sockets.udp.UdpOptionsError)
      (ran : sockets.udp_calls.UdpSockets.set_options udp before handle options = ok (answer, after)) :
      NativeUdpFacadeCall udp before after
  | takeIcmpError {before after : UdpSocks} (handle : sockets.UdpHandle)
      (answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle)
      (ran : sockets.udp_calls.UdpSockets.take_error udp before handle = ok (answer, after)) :
      NativeUdpFacadeCall udp before after
  | bindRefused {before after : UdpSocks} (handle : sockets.UdpHandle)
      (localEndpoint : sockets.ListenEndpoint) (error : sockets.udp.BindError)
      (ran : sockets.udp_calls.UdpSockets.bind udp before handle localEndpoint =
        ok (.Err error, after))
      (unchanged : after.udp = before.udp) :
      NativeUdpFacadeCall udp before after
  | sendSliceRefused {before after : UdpSocks} (handle : sockets.UdpHandle)
      (data : Slice U8) (destination : sockets.udp.UdpTo) (error : sockets.udp.UdpSendError)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data destination =
        ok (.Err error, after)) :
      NativeUdpFacadeCall udp before after
  | sendWrittenRefused {before after : UdpSocks} (handle : sockets.UdpHandle)
      (error : sockets.udp.UdpSendError)
      {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
      (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (.Err error, after)) :
      NativeUdpFacadeCall udp before after

/-- The model's exclusive receive-port boundary for a successful native bind. -/
def PublicUdpBindNonoverlap (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : State) (endpoint : sockets.ListenEndpoint) (count : Usize) : Prop :=
  ∀ j row port, j.val < count.val →
    (udpRowsOf udp).row before.sockets.udp.udp.rows j = ok (some row) → row.port ≠ 0#u16 →
    Socket.receive_port (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
      (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst row = ok port →
    overlaps port { address := endpoint.address, port := endpoint.port, remote := none } = ok false

/-- The reached binding domain includes the native socket identity and the row
selection rule of the layer bind used by the mixed replay. -/
structure PublicUdpBindDomain (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : State) (endpoint : sockets.ListenEndpoint) (handle : sockets.UdpHandle)
    (count slot : Usize) : Prop where
  tag : handle.tag ≠ 0#u64
  countRead : (udpRowsOf udp).count before.sockets.udp.udp.rows = ok count
  row : sockets.udp.UdpSockets.row_of udp before.sockets.udp handle = ok (.Ok slot)
  inside : slot.val < count.val
  first : ∀ j row, j.val < slot.val →
    (udpRowsOf udp).row before.sockets.udp.udp.rows j = ok (some row) → row.port ≠ 0#u16
  own : ∀ address, endpoint.address = some address →
    Udp.own (udpMemOf udp) before.sockets.udp.udp address = ok true
  nonoverlap : PublicUdpBindNonoverlap udp before endpoint count

/-- A specific native call, retaining its inputs, return, and states as data
so observations can identify that call even when other calls share its endpoints. -/
inductive NativeRoutedMixedCall
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : State → State → Type where
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | add_tcp {before after : State}
      (res : core.result.Result sockets.TcpHandle sockets.Full)
      (ran : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | listen {before after : State} (h : sockets.TcpHandle) (ep : sockets.ListenEndpoint)
      (res : core.result.Result Unit sockets.tcp.ListenError) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.listen tcp before.sockets.tcp h ep = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | connect {before after : State} (h : sockets.TcpHandle) (remote : sockets.Endpoint)
      (ep : sockets.ListenEndpoint) (res : core.result.Result Unit sockets.tcp.ConnectError)
      (ts' : TcpSocks) (cx' : iface.context.Context)
      (v6Adm : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
      (ran : sockets.tcp_calls.TcpSockets.connect tcp before.sockets.tcp h before.ifaceState.cx remote ep =
        ok (res, ts', cx'))
      (ifaceEq : after.ifaceState = { before.ifaceState with cx := cx' })
      (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | set_options {before after : State} (h : sockets.TcpHandle) (opts : sockets.tcp.TcpOptions)
      (res : core.result.Result Unit sockets.tcp.OptionsError) (ts' : TcpSocks)
      (ran : sockets.tcp.TcpSockets.set_options tcp before.sockets.tcp h opts = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | send_inplace {before after : State} (h : sockets.TcpHandle) (first payload : Slice U8)
      (back : core.result.Result (Slice U8) sockets.tcp.SendError → TcpSocks)
      (res : core.result.Result Unit sockets.tcp.SendError) (ts' : TcpSocks)
      (hNonempty : 0 < payload.val.length) (hFits : payload.val.length ≤ first.val.length)
      (hRoom : sockets.tcp_data.TcpSockets.send_room tcp before.sockets.tcp h = ok (.Ok first, back))
      (hWritten : sockets.tcp_data.TcpSockets.send_written tcp
        (back (.Ok (TcpProtoSpec.HostCalls.writtenOver first payload.val)))
        h (Slice.len payload) = ok (res, ts'))
      (hSent : res = .Ok ())
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | consume {before after : State} (h : sockets.TcpHandle) (n : Usize)
      (res : core.result.Result Unit sockets.tcp.RecvError) (ts' : TcpSocks)
      (ran : sockets.tcp_data.TcpSockets.consume tcp before.sockets.tcp h n = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | send_slice {before after : State} (h : sockets.TcpHandle) (data : Slice U8)
      (res : core.result.Result Usize sockets.tcp.SendError) (ts' : TcpSocks)
      (hRowPos : ∀ at_ row,
        layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          before.sockets.tcp.host.rows at_ = ok (some row) →
        ∀ n, res = .Ok n → 0 < n.val →
          row.orphaned = false ∧ (tcpCallClock before.sockets.tcp).val ≤ row.now.val)
      (ran : sockets.tcp_data.TcpSockets.send_slice tcp before.sockets.tcp h data = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | recv_slice {before after : State} (h : sockets.TcpHandle) (out out' : Slice U8)
      (res : core.result.Result Usize sockets.tcp.RecvError) (ts' : TcpSocks)
      (hRowPos : ∀ at_ row,
        layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          before.sockets.tcp.host.rows at_ = ok (some row) →
        ∀ n, res = .Ok n → 0 < n.val → (tcpCallClock before.sockets.tcp).val ≤ row.now.val)
      (ran : sockets.tcp_data.TcpSockets.recv_slice tcp before.sockets.tcp h out = ok (res, ts', out'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | close {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.tcp.CloseError) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.close tcp before.sockets.tcp h = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | abort {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.abort tcp before.sockets.tcp h = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | remove_tcp {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.remove_tcp tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | release_tcp {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.release_tcp tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | add_udp {before after : State} (res : core.result.Result sockets.UdpHandle sockets.Full)
      (ran : sockets.SocketSet.add_udp tcp udp before.sockets = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | udp_facade_stutter {before after : State}
      (call : NativeUdpFacadeCall udp before.sockets.udp after.sockets.udp)
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (udpEq : after.sockets.udp.udp = before.sockets.udp.udp)
      (tablePres : UdpSocketTableInv udp before.sockets.udp → UdpSocketTableInv udp after.sockets.udp)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | permit_ipv4_bootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.udp.BootstrapError)
      (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | end_ipv4_bootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (hNz : h.tag ≠ 0#u64)
      (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | udp_bind {before after : State} (handle : sockets.UdpHandle)
      (endpoint : sockets.ListenEndpoint) (count slot : Usize) (now : U64) (scratch : Slice U8)
      (answer : fictionet_interface_datagrams_with_ports.BindOutcome)
      (domain : PublicUdpBindDomain udp before endpoint handle count slot)
      (native : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp handle endpoint =
        ok (.Ok (), after.sockets.udp))
      (layerRun : Udp.call (udpMemOf udp) before.sockets.udp.udp now
        (.Bind { address := endpoint.address, port := endpoint.port, remote := none }) scratch =
          ok (some (.Bound answer (some slot)), after.sockets.udp.udp, scratch))
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (tooBigAfter : after.sockets.udp.udp.too_big = none)
      (tablePres : UdpSocketTableInv udp before.sockets.udp → UdpSocketTableInv udp after.sockets.udp)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after
  | udp_layer_call {before after : State} (now : U64)
      (cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8))
      (scratch scratch' : Slice U8)
      (ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage))
      (ran : Udp.call (udpMemOf udp) before.sockets.udp.udp now cmd scratch =
        ok (ans, after.sockets.udp.udp, scratch'))
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (tooBigAfter : after.sockets.udp.udp.too_big = none)
      (tablePres : UdpSocketTableInv udp before.sockets.udp → UdpSocketTableInv udp after.sockets.udp)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      NativeRoutedMixedCall driver tcp udp deviceMtu before after

/-- Route observations carry the exact operation and response. Socket
observations leave the routed state stable while retaining the action index. -/
def NativeRoutedMixedCall.Observation {deviceMtu : U32} {before after : State}
    (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after) : Prop :=
  match call with
  | .configure addr applied _ _ _ =>
    PublicDeferredRouteStepObservation driver tcp udp before (.configure addr applied) after
  | .poll timestamp answer _ =>
    PublicDeferredRouteStepObservation driver tcp udp before (.poll timestamp answer) after
  | _ =>
    after.ifaceState.stack = before.ifaceState.stack ∧
    after.ifaceState.cx.addressing = before.ifaceState.cx.addressing ∧
    after.ifaceState.changed = before.ifaceState.changed ∧ after.dev = before.dev

theorem NativeRoutedMixedCall.observe {deviceMtu : U32} {before after : State}
    {frames : List StackBoundary.Frame}
    (bounds : IpNativeLiveBounds before.ifaceState.stack.ip)
    (owed : IpLayerQueue.Owes (StackEffect.Tx.ipMem R MB) before.ifaceState.stack.ip.host.icmp frames)
    (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after) : call.Observation := by
  have socket (same : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      after.ifaceState.stack = before.ifaceState.stack ∧
      after.ifaceState.cx.addressing = before.ifaceState.cx.addressing ∧
      after.ifaceState.changed = before.ifaceState.changed ∧ after.dev = before.dev :=
    ⟨congrArg (·.stack) same, congrArg (·.cx.addressing) same, congrArg (·.changed) same, devEq⟩
  cases call <;> try exact socket (by assumption) (by assumption)
  case configure addr applied ran devEq sockEq =>
    exact public_deferred_route_step_observation_of_step bounds owed (.configure addr applied ran devEq sockEq)
  case poll timestamp answer ran =>
    exact public_deferred_route_step_observation_of_step bounds owed (.poll timestamp answer ran)
  case connect _ _ _ _ _ _ _ wrote ifaceEq devEq _ =>
    have addrEq := (tcpSockets_connect_keeps_addressing_and_mtu wrote).2
    exact ⟨by rw [ifaceEq], by rw [ifaceEq]; exact addrEq, by rw [ifaceEq], devEq⟩

/-- Native queries retain the handle and return value without changing the
TCP socket set. Peeking also retains the input and returned destination slice. -/
inductive NativeTcpReadCall (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Type where
  | status (handle : sockets.TcpHandle)
      (answer : core.result.Result sockets.tcp.TcpStatus sockets.InvalidHandle)
      (ran : sockets.tcp.TcpSockets.status tcp ts handle = ok answer) :
      NativeTcpReadCall tcp ts
  | peekSlice (handle : sockets.TcpHandle) (scratch : Slice U8)
      (answer : core.result.Result Usize sockets.tcp.RecvError) (returned : Slice U8)
      (ran : sockets.tcp_data.TcpSockets.peek_slice tcp ts handle scratch = ok (answer, returned)) :
      NativeTcpReadCall tcp ts

/-- A real sequence of routed mixed and deferred calls with concrete call
identity and an intermediate state at every step. -/
inductive NativeMixedDeferredCalls
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : State → State → Type where
  | nil (state : State) : NativeMixedDeferredCalls driver tcp udp deviceMtu state state
  | mixed {before middle after : State}
      (call : NativeRoutedMixedCall driver tcp udp deviceMtu before middle)
      (rest : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after) :
      NativeMixedDeferredCalls driver tcp udp deviceMtu before after
  | tcpRead {before after : State} (call : NativeTcpReadCall tcp before.sockets.tcp)
      (rest : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) :
      NativeMixedDeferredCalls driver tcp udp deviceMtu before after
  | setAddressing {before middle after : State} (addressing : iface.Addressing)
      (ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok middle.ifaceState)
      (devEq : middle.dev = before.dev) (sockEq : middle.sockets = before.sockets)
      (rest : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after) :
      NativeMixedDeferredCalls driver tcp udp deviceMtu before after

inductive NativeMixedDeferredCalls.Observations
    {deviceMtu : U32} : {before after : State} →
      NativeMixedDeferredCalls driver tcp udp deviceMtu before after → Prop where
  | nil (state : State) : Observations (.nil state)
  | mixed {before middle after : State}
      {call : NativeRoutedMixedCall driver tcp udp deviceMtu before middle}
      {rest : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after}
      (head : call.Observation) (tail : Observations rest) : Observations (.mixed call rest)
  | tcpRead {before after : State} {call : NativeTcpReadCall tcp before.sockets.tcp}
      {rest : NativeMixedDeferredCalls driver tcp udp deviceMtu before after}
      (tail : Observations rest) : Observations (.tcpRead call rest)
  | setAddressing {before middle after : State} {addressing : iface.Addressing}
      {ran : iface.InterfaceOf.set_addressing before.ifaceState addressing = ok middle.ifaceState}
      {devEq : middle.dev = before.dev} {sockEq : middle.sockets = before.sockets}
      {rest : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after}
      (head : PublicDeferredRouteStepObservation driver tcp udp before (.setAddressing addressing) middle)
      (tail : Observations rest) : Observations (.setAddressing addressing ran devEq sockEq rest)

/-- Concatenate two concrete call sequences at their shared native state. -/
def NativeMixedDeferredCalls.append {deviceMtu : U32} {before middle after : State}
    (prefixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle)
    (suffixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after) :
    NativeMixedDeferredCalls driver tcp udp deviceMtu before after :=
  match prefixCalls with
  | .nil _ => suffixCalls
  | .mixed call tail => .mixed call (tail.append suffixCalls)
  | .tcpRead call tail => .tcpRead call (tail.append suffixCalls)
  | .setAddressing addr ran devEq sockEq tail =>
    .setAddressing addr ran devEq sockEq (tail.append suffixCalls)

theorem NativeMixedDeferredCalls.Observations.append {deviceMtu : U32} {before middle after : State}
    {prefixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle}
    {suffixCalls : NativeMixedDeferredCalls driver tcp udp deviceMtu middle after}
    (prefixObs : prefixCalls.Observations) (suffixObs : suffixCalls.Observations) :
    (prefixCalls.append suffixCalls).Observations := by
  induction prefixObs with
  | nil _ => exact suffixObs
  | mixed head _ ih => exact .mixed head (ih suffixObs)
  | tcpRead _ ih => exact .tcpRead (ih suffixObs)
  | setAddressing head _ ih => exact .setAddressing head (ih suffixObs)

#print axioms NativeRoutedMixedCall.observe
#print axioms NativeMixedDeferredCalls.Observations.append
end StackGlue.Poll
