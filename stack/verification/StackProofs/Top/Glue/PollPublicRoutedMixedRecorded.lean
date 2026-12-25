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
  | peek_slice {before after : State} (h : sockets.TcpHandle) (scratch returned : Slice U8)
      (res : core.result.Result Usize sockets.tcp.RecvError) (ts' : TcpSocks)
      (ran : sockets.tcp_data.TcpSockets.peek_slice tcp before.sockets.tcp h scratch = ok (res, ts', returned))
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

theorem NativeRoutedMixedCall.toRoutedMixed {deviceMtu : U32} {before after : State}
    (call : NativeRoutedMixedCall driver tcp udp deviceMtu before after) :
    PublicRoutedMixedStep driver tcp udp deviceMtu before after := by
  cases call with
  | configure addr app ran devEq sockEq => exact .configure addr app ran devEq sockEq
  | poll ts ans ran => exact .poll ts ans ran
  | add_tcp res ran iEq dEq => exact .add_tcp res ran iEq dEq
  | listen h ep res ts' ran iEq dEq sEq => exact .listen h ep res ts' ran iEq dEq sEq
  | connect h rem ep res ts' cx' v6 ran iEq dEq sEq => exact .connect h rem ep res ts' cx' v6 ran iEq dEq sEq
  | set_options h opts res ts' ran iEq dEq sEq => exact .set_options h opts res ts' ran iEq dEq sEq
  | send_inplace h f p b r ts' hn hf hr hw hs iEq dEq sEq =>
    exact .send_inplace h f p b r ts' hn hf hr hw hs iEq dEq sEq
  | consume h n res ts' ran iEq dEq sEq => exact .consume h n res ts' ran iEq dEq sEq
  | peek_slice h o o' res ts' ran iEq dEq sEq => exact .peek_slice h o o' res ts' ran iEq dEq sEq
  | send_slice h d res ts' hp ran iEq dEq sEq => exact .send_slice h d res ts' hp ran iEq dEq sEq
  | recv_slice h o o' res ts' hp ran iEq dEq sEq => exact .recv_slice h o o' res ts' hp ran iEq dEq sEq
  | close h res ts' ran iEq dEq sEq => exact .close h res ts' ran iEq dEq sEq
  | abort h res ts' ran iEq dEq sEq => exact .abort h res ts' ran iEq dEq sEq
  | remove_tcp h res ran iEq dEq => exact .remove_tcp h res ran iEq dEq
  | release_tcp h res ran iEq dEq => exact .release_tcp h res ran iEq dEq
  | add_udp res ran iEq dEq => exact .add_udp res ran iEq dEq
  | udp_facade_stutter _ tEq uEq tp iEq dEq => exact .udp_facade_stutter tEq uEq tp iEq dEq
  | permit_ipv4_bootstrap h res ran iEq dEq => exact .permit_ipv4_bootstrap h res ran iEq dEq
  | end_ipv4_bootstrap h res hNz ran iEq dEq => exact .end_ipv4_bootstrap h res hNz ran iEq dEq
  | udp_bind _ _ _ _ now scratch _ _ _ ran tEq tb tp iEq dEq =>
    exact .udp_layer_call now _ scratch scratch _ ran tEq tb tp iEq dEq
  | udp_layer_call now cmd sc sc' ans ran tEq tb tp iEq dEq =>
    exact .udp_layer_call now cmd sc sc' ans ran tEq tb tp iEq dEq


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

theorem NativeRoutedMixedCall.Observation.toDeferred {deviceMtu : U32} {before after : State}
    {call : NativeRoutedMixedCall driver tcp udp deviceMtu before after}
    (obs : call.Observation) : PublicMixedDeferredObservation driver tcp udp before after := by
  cases call <;> try exact .socket obs.1 obs.2.1 obs.2.2.1 obs.2.2.2
  case configure addr applied _ _ _ => exact .route (.configure addr applied) obs
  case poll timestamp answer _ => exact .route (.poll timestamp answer) obs

/-- Native queries retain the handle and return value without changing the
TCP socket set. -/
inductive NativeTcpReadCall (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) : Type where
  | status (handle : sockets.TcpHandle)
      (answer : core.result.Result sockets.tcp.TcpStatus sockets.InvalidHandle)
      (ran : sockets.tcp.TcpSockets.status tcp ts handle = ok answer) :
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

theorem NativeMixedDeferredCalls.Observations.toDeferred {deviceMtu : U32} {before after : State}
    {calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after}
    (obs : calls.Observations) : PublicMixedDeferredObservations driver tcp udp before after := by
  induction obs with
  | nil state => exact .nil state
  | mixed head _ tail => exact .cons head.toDeferred tail
  | tcpRead _ tail => exact .cons (.socket rfl rfl rfl rfl) tail
  | setAddressing head _ tail => exact .cons (.route _ head) tail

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

section RecordedMixedReplay

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Replay the actual recorded calls, carrying the native poll observations on
their exact configure, poll, and socket-call indices. -/
theorem admitted_recorded_mixed_deferred_calls_at_reached_clock
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before after : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) :
    ∃ ctrlOut final appliedAfter,
      calls.Observations ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedAfter ∧
      InstalledRoutesFrom after.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
  have pollReplay {before after : State} {j : Layers} {ctrl : Control}
      {timestamp : time.Instant} {answer : iface.PollResult}
      (inv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial before.ifaceState before.sockets ctrl j)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      ∃ ctrlOut final,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
          initial after.ifaceState after.sockets ctrlOut final := by
    have hTrim := poll_trimmed_of_native (start := before) (out := after) ran
    obtain ⟨ctrlOut, final, _, _, liveOut, _⟩ :=
      admitted_routedMixed_poll_step_at_reached_clock (driver := trimmedDriver driver) laws
        (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws.rows entries copyValid sizeBound ipHeaderBound
        (fun t => trimmedDriver_exactTxGrant driver t)
        linkMediumStable ipPayloadFits bareIpMtus ethCoherent inv hTrim
    exact ⟨ctrlOut, final, liveOut⟩
  have run : ∃ ctrlOut final, calls.Observations ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial after.ifaceState after.sockets ctrlOut final := by
    clear installedBefore applied
    induction calls generalizing ctrl j with
    | nil state => exact ⟨ctrl, j, .nil state, stateInv⟩
    | @mixed start mid _ call _ ih =>
      have ipEq : j.lower.upper = start.ifaceState.stack.ip := by rw [stateInv.related.2]; rfl
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live stateInv.startLive.2.2.2 ipEq
      obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
      obtain ⟨_, _, live, _⟩ := admitted_routed_mixed_step_with_poll tcpRows udpLaws tcpEntriesLaw
        tcpBufLw tcpBufInj tcpRingWf laws entries copyValid pollReplay stateInv call.toRoutedMixed
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih live
      exact ⟨ctrlOut, final, .mixed (call.observe bounds owed) tail, liveOut⟩
    | tcpRead call rest ih =>
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih stateInv
      exact ⟨ctrlOut, final, .tcpRead tail, liveOut⟩
    | @setAddressing start mid _ addressing ran devEq sockEq _ ih =>
      obtain ⟨ifaceEq, _, _, _, _, _, sameRoutes⟩ := iface_set_addressing_exact ran
      have obs : PublicDeferredRouteStepObservation driver tcp udp start (.setAddressing addressing) mid :=
        .setAddressing addressing ifaceEq devEq sockEq sameRoutes
      have live := deferredRoute_iface_set_addressing_step stateInv ran
      rw [← sockEq] at live
      obtain ⟨ctrlOut, final, tail, liveOut⟩ := ih live
      exact ⟨ctrlOut, final, .setAddressing obs tail, liveOut⟩
  obtain ⟨ctrlOut, final, obs, liveOut⟩ := run
  obtain ⟨appliedAfter, history⟩ := obs.toDeferred.appliedRoutesHistory applied
  exact ⟨ctrlOut, final, appliedAfter, obs, history, history.keeps_routes_from installedBefore, liveOut⟩

/-- A completed native closing poll records the exact final call and supplies
live evidence for all four reached layer states. -/
theorem admitted_recorded_mixed_deferred_calls_then_poll_at_reached_clock
    {bundleInitial initial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {before middle out : State} {ctrl : Control} {j : Layers} {applied : iface.Addressing}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial before.ifaceState before.sockets ctrl j)
    (installedBefore : InstalledRoutesFrom before.ifaceState applied)
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle)
    (returned : iface.InterfaceOf.poll driver tcp udp middle.ifaceState timestamp middle.dev middle.sockets =
      ok (answer, out.toTuple)) :
    ∃ ctrlOut final appliedAfter,
      (calls.append (.mixed (.poll timestamp answer returned) (.nil out))).Observations ∧
      PublicGrantPollStepObservation driver tcp udp middle out timestamp answer ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
        initial out.ifaceState out.sockets ctrlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨ctrlMid, joinedMid, _, prefixObs, _, _, liveMid⟩ :=
    admitted_recorded_mixed_deferred_calls_at_reached_clock tcpRows udpLaws tcpEntriesLaw tcpBufLw
      tcpBufInj tcpRingWf laws entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits
      bareIpMtus ethCoherent stateInv installedBefore calls
  have trimmed := poll_trimmed_of_native (start := middle) (out := out) returned
  obtain ⟨ctrlOut, final, _, _, liveOut, states⟩ :=
    admitted_routedMixed_poll_step_at_reached_clock (driver := trimmedDriver driver) laws
      (PollFrameInvariant.of_tableInv udp) tcpRows udpLaws.rows entries copyValid sizeBound ipHeaderBound
      (fun t => trimmedDriver_exactTxGrant driver t)
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent liveMid trimmed
  have ipEq : joinedMid.lower.upper = middle.ifaceState.stack.ip := by rw [liveMid.related.2]; rfl
  obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live liveMid.startLive.2.2.2 ipEq
  obtain ⟨bounds, _, owed⟩ := laws.ipCommitReadback ipLive
  let last : NativeRoutedMixedCall driver tcp udp deviceMtu middle out := .poll timestamp answer returned
  have observations := prefixObs.append (.mixed (last.observe bounds owed) (.nil out))
  obtain ⟨appliedAfter, history⟩ := observations.toDeferred.appliedRoutesHistory applied
  have native := (public_grant_poll_step_observation_iff (start := middle) (out := out)).1 returned
  exact ⟨ctrlOut, final, appliedAfter, observations, native, history, history.keeps_routes_from installedBefore,
    liveOut, states⟩

end RecordedMixedReplay

#print axioms NativeRoutedMixedCall.toRoutedMixed
#print axioms NativeRoutedMixedCall.observe
#print axioms NativeRoutedMixedCall.Observation.toDeferred
#print axioms NativeMixedDeferredCalls.Observations.toDeferred
#print axioms NativeMixedDeferredCalls.Observations.append
#print axioms admitted_recorded_mixed_deferred_calls_at_reached_clock
#print axioms admitted_recorded_mixed_deferred_calls_then_poll_at_reached_clock

end StackGlue.Poll
