import StackProofs.Top.Glue.PollPublicRoutedMixedStep
import StackProofs.Top.Glue.PollPublicMixedLifecycleTrace

/-! # Interleaved routed mixed TCP + UDP + `configure` + `poll` traces and observations

Defines `PublicRoutedMixedStep` and `PublicRoutedMixedSequence`, unifying:
- accepted and refused routed `InterfaceOf.configure` (arbitrary IPv4/IPv6
  static routes and IPv6 addresses, no `EmptyRouting` or `EmptySixFitAddressing`
  restriction),
- native `InterfaceOf.poll` with step-local `MixedPollSyncAdmission`,
- all 12 public TCP socket operations, and
- all public UDP socket operations (with live UDP rows `count > 0`),

together with concrete per-step and sequence observations
(`PublicRoutedMixedStepObservation`, `PublicRoutedMixedSequenceObservations`,
and their exact-TX forms), plus exact embeddings from both `PublicRouteSequence`
and `PublicMixedLifecycleSequence`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedMixedTraceAndObservations

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- One public step in an interleaved routed mixed TCP + UDP + `configure` +
`poll` lifecycle sequence, carrying the original unstripped interface state
through every step and keeping every per-step admission condition explicit. -/
inductive PublicRoutedMixedStep.WithPollAdmission
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (pollAdmission : State → time.Instant → Prop) :
    State → State → Prop where
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (syncAdm : pollAdmission before timestamp)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | add_tcp {before after : State}
      (res : core.result.Result sockets.TcpHandle sockets.Full)
      (ran : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | listen {before after : State} (h : sockets.TcpHandle) (ep : sockets.ListenEndpoint)
      (res : core.result.Result Unit sockets.tcp.ListenError) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.listen tcp before.sockets.tcp h ep = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | connect {before after : State} (h : sockets.TcpHandle) (remote : sockets.Endpoint)
      (ep : sockets.ListenEndpoint) (res : core.result.Result Unit sockets.tcp.ConnectError)
      (ts' : TcpSocks) (cx' : iface.context.Context)
      (v6Adm : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
      (ran : sockets.tcp_calls.TcpSockets.connect tcp before.sockets.tcp h before.ifaceState.cx remote ep =
        ok (res, ts', cx'))
      (ifaceEq : after.ifaceState = { before.ifaceState with cx := cx' })
      (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | set_options {before after : State} (h : sockets.TcpHandle) (opts : sockets.tcp.TcpOptions)
      (res : core.result.Result Unit sockets.tcp.OptionsError) (ts' : TcpSocks)
      (ran : sockets.tcp.TcpSockets.set_options tcp before.sockets.tcp h opts = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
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
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | consume {before after : State} (h : sockets.TcpHandle) (n : Usize)
      (res : core.result.Result Unit sockets.tcp.RecvError) (ts' : TcpSocks)
      (ran : sockets.tcp_data.TcpSockets.consume tcp before.sockets.tcp h n = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | send_slice {before after : State} (h : sockets.TcpHandle) (data : Slice U8)
      (res : core.result.Result Usize sockets.tcp.SendError) (ts' : TcpSocks)
      (hRowPos : ∀ at_ row,
        layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          before.sockets.tcp.host.rows at_ = ok (some row) →
        ∀ n, res = .Ok n → 0 < n.val →
          row.orphaned = false ∧ before.sockets.tcp.host.clock.val ≤ row.now.val)
      (ran : sockets.tcp_data.TcpSockets.send_slice tcp before.sockets.tcp h data = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | recv_slice {before after : State} (h : sockets.TcpHandle) (out out' : Slice U8)
      (res : core.result.Result Usize sockets.tcp.RecvError) (ts' : TcpSocks)
      (hRowPos : ∀ at_ row,
        layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          before.sockets.tcp.host.rows at_ = ok (some row) →
        ∀ n, res = .Ok n → 0 < n.val → before.sockets.tcp.host.clock.val ≤ row.now.val)
      (ran : sockets.tcp_data.TcpSockets.recv_slice tcp before.sockets.tcp h out = ok (res, ts', out'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | close {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.close tcp before.sockets.tcp h = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | abort {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.abort tcp before.sockets.tcp h = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | remove_tcp {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.remove_tcp tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | release_tcp {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.release_tcp tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | add_udp {before after : State} (res : core.result.Result sockets.UdpHandle sockets.Full)
      (ran : sockets.SocketSet.add_udp tcp udp before.sockets = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | udp_facade_stutter {before after : State}
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (udpEq : after.sockets.udp.udp = before.sockets.udp.udp)
      (tablePres : UdpSocketTableInv udp before.sockets.udp → UdpSocketTableInv udp after.sockets.udp)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | permit_ipv4_bootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.udp.BootstrapError)
      (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
  | end_ipv4_bootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (hNz : h.tag ≠ 0#u64)
      (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after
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
      PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission before after

abbrev PublicRoutedMixedStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : State → State → Prop :=
  PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu
    (MixedPollSyncAdmission driver tcp udp)

/-- Finite interleaved sequence of routed `configure`, native `poll`, public TCP
socket operations, and public UDP socket operations. -/
inductive PublicRoutedMixedSequence.WithPollAdmission
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (pollAdmission : State → time.Instant → Prop) :
    State → State → Prop where
  | nil (s : State) : PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s s
  | cons {s₁ s₂ s₃ : State}
      (step : PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₁ s₂)
      (rest : PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₂ s₃) :
      PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₁ s₃

abbrev PublicRoutedMixedSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) : State → State → Prop :=
  PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu
    (MixedPollSyncAdmission driver tcp udp)

theorem PublicRoutedMixedSequence.append {deviceMtu : U32} {s₁ s₂ s₃ : State}
    {pollAdmission : State → time.Instant → Prop}
    (p : PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₁ s₂)
    (q : PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₂ s₃) :
    PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₁ s₃ := by
  induction p with
  | nil _ => exact q
  | cons step _ ih => exact .cons step (ih q)

theorem PublicRoutedMixedSequence.snoc {deviceMtu : U32} {s₁ s₂ s₃ : State}
    {pollAdmission : State → time.Instant → Prop}
    (p : PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₁ s₂)
    (step : PublicRoutedMixedStep.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₂ s₃) :
    PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu pollAdmission s₁ s₃ :=
  PublicRoutedMixedSequence.append p (.cons step (.nil _))

/-- Replay the original empty-route call domain with the native configure
and poll calls, using the original states and poll results. -/
theorem EmptyRoutePublicSequence.toRoutedMixed {deviceMtu : U32} {start out : State}
    (sequence : EmptyRoutePublicSequence driver tcp udp start out) :
    PublicRoutedMixedSequence.WithPollAdmission driver tcp udp deviceMtu (fun _ _ => True) start out := by
  induction sequence with
  | nil state => exact .nil state
  | cons step _ tail =>
    cases step with
    | configure addressing applied _ ran devEq socketsEq =>
      exact .cons (.configure addressing applied ran devEq socketsEq) tail
    | poll timestamp answer ran =>
      exact .cons (.poll timestamp answer trivial ran) tail

/-- Accepted empty-route configurations and completed polls preserve the
original context route restriction at a settled public boundary. -/
theorem EmptyRoutePublicSequence.keepsEmptyContext {start out : State}
    (sequence : EmptyRoutePublicSequence driver tcp udp start out)
    (empty : EmptyContextRoutes start.ifaceState.cx)
    (settled : start.ifaceState.changed = false) :
    EmptyContextRoutes out.ifaceState.cx ∧ out.ifaceState.changed = false := by
  induction sequence with
  | nil _ => exact ⟨empty, settled⟩
  | cons step _ tail =>
    cases step with
    | configure addressing applied hEmpty ran _ _ =>
      cases applied with
      | false =>
        have same := iface_configure_false_eq ran
        exact tail (same ▸ empty) (same ▸ settled)
      | true =>
        unfold iface.InterfaceOf.configure at ran
        obtain ⟨⟨applied, stack⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        cases applied with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ran
          cases (Library.ok_pair_inj ran).1
        | true =>
          simp only [↓reduceIte] at ran
          have after := (Library.ok_pair_inj ran).2
          exact tail (after ▸ hEmpty rfl) (after ▸ rfl)
    | poll timestamp answer ran =>
      obtain ⟨_, same, after⟩ := poll_keeps_installed_routes settled ran
      exact tail (same.symm ▸ empty) after

/-- Embed any empty-route mixed step verbatim into `PublicRoutedMixedStep`. -/
theorem PublicRoutedMixedStep.of_mixed_step {deviceMtu : U32} {before after : State}
    (step : PublicMixedLifecycleStep driver tcp udp deviceMtu before after) :
    PublicRoutedMixedStep driver tcp udp deviceMtu before after := by
  cases step with
  | configure addr app _ ran devEq sockEq => exact .configure addr app ran devEq sockEq
  | poll ts ans adm ran => exact .poll ts ans adm ran
  | add_tcp res ran iEq dEq => exact .add_tcp res ran iEq dEq
  | listen h ep res ts' ran iEq dEq sEq => exact .listen h ep res ts' ran iEq dEq sEq
  | connect h rem ep res ts' cx' v6 ran iEq dEq sEq => exact .connect h rem ep res ts' cx' v6 ran iEq dEq sEq
  | set_options h opts res ts' ran iEq dEq sEq => exact .set_options h opts res ts' ran iEq dEq sEq
  | send_inplace h f p b r ts' hn hf hr hw hs iEq dEq sEq =>
    exact .send_inplace h f p b r ts' hn hf hr hw hs iEq dEq sEq
  | consume h n res ts' ran iEq dEq sEq => exact .consume h n res ts' ran iEq dEq sEq
  | send_slice h d res ts' hp ran iEq dEq sEq => exact .send_slice h d res ts' hp ran iEq dEq sEq
  | recv_slice h o o' res ts' hp ran iEq dEq sEq => exact .recv_slice h o o' res ts' hp ran iEq dEq sEq
  | close h res ts' ran iEq dEq sEq => exact .close h res ts' ran iEq dEq sEq
  | abort h res ts' ran iEq dEq sEq => exact .abort h res ts' ran iEq dEq sEq
  | remove_tcp h res ran iEq dEq => exact .remove_tcp h res ran iEq dEq
  | release_tcp h res ran iEq dEq => exact .release_tcp h res ran iEq dEq
  | add_udp res ran iEq dEq => exact .add_udp res ran iEq dEq
  | udp_facade_stutter tEq uEq tp iEq dEq => exact .udp_facade_stutter tEq uEq tp iEq dEq
  | permit_ipv4_bootstrap h res ran iEq dEq => exact .permit_ipv4_bootstrap h res ran iEq dEq
  | end_ipv4_bootstrap h res hNz ran iEq dEq => exact .end_ipv4_bootstrap h res hNz ran iEq dEq
  | udp_layer_call now cmd sc sc' ans ran tEq tb tp iEq dEq =>
    exact .udp_layer_call now cmd sc sc' ans ran tEq tb tp iEq dEq

/-- Embed any empty-route mixed sequence verbatim into `PublicRoutedMixedSequence`. -/
theorem PublicRoutedMixedSequence.of_mixed_sequence {deviceMtu : U32} {start out : State}
    (seq : PublicMixedLifecycleSequence driver tcp udp deviceMtu start out) :
    PublicRoutedMixedSequence driver tcp udp deviceMtu start out := by
  induction seq with
  | nil s => exact .nil s
  | cons step _ ih => exact .cons (PublicRoutedMixedStep.of_mixed_step step) ih

/-- Embed any route-only `PublicRouteStep` into `PublicRoutedMixedStep` when
the poll branch carries a `MixedPollSyncAdmission`. -/
theorem PublicRoutedMixedStep.of_route_step {deviceMtu : U32} {before after : State}
    {act : PublicRouteAction}
    (step : PublicRouteStep driver tcp udp before act after)
    (hAdm : ∀ ts ans, act = .poll ts ans → MixedPollSyncAdmission driver tcp udp before ts) :
    PublicRoutedMixedStep driver tcp udp deviceMtu before after := by
  cases step with
  | configure addr app ran devEq sockEq => exact .configure addr app ran devEq sockEq
  | poll ts ans ran => exact .poll ts ans (hAdm ts ans rfl) ran

/-- Embed any zero-named-UDP `PublicRouteSequence` into
`PublicRoutedMixedSequence`, automatically discharging `MixedPollSyncAdmission`
at every poll step via `zeroNamed` using `udpCountInvariant_zero_named`. -/
theorem PublicRoutedMixedSequence.of_route_sequence_zero_named {deviceMtu : U32}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {start out : State} {acts : List PublicRouteAction}
    (hZero : start.sockets.udp.count = 0#usize)
    (hReady : ∀ s : State, s.sockets.udp.count = 0#usize →
      (∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n) →
      ∀ ts ans (s' : State), iface.InterfaceOf.poll driver tcp udp s.ifaceState ts s.dev s.sockets =
        ok (ans, s'.toTuple) →
      s'.sockets.udp.count = 0#usize ∧ ∃ n', (udpRowsOf udp).count s'.sockets.udp.udp.rows = ok n')
    (hRead0 : ∃ n, (udpRowsOf udp).count start.sockets.udp.udp.rows = ok n)
    (seq : PublicRouteSequence driver tcp udp start acts out) :
    PublicRoutedMixedSequence driver tcp udp deviceMtu start out := by
  have _ := udpRows; have _ := entries
  induction seq with
  | nil s => exact .nil s
  | @cons s₁ s₂ s₃ act rest step _ ih =>
    cases step with
    | configure addr app ran devEq sockEq =>
      have hZero2 : s₂.sockets.udp.count = 0#usize := by rw [sockEq]; exact hZero
      have hRead2 : ∃ n, (udpRowsOf udp).count s₂.sockets.udp.udp.rows = ok n := by
        rw [sockEq]; exact hRead0
      exact .cons (.configure addr app ran devEq sockEq) (ih hZero2 hRead2)
    | poll ts ans ran =>
      obtain ⟨hZero2, hRead2⟩ := hReady s₁ hZero hRead0 ts ans s₂ ran
      exact .cons (.poll ts ans (.zeroNamed hZero) ran) (ih hZero2 hRead2)

/-! ### UDP convenience constructors matching `PublicMixedLifecycleStep` -/

theorem PublicRoutedMixedStep.of_udp_bind_admissible {deviceMtu : U32}
    (udpRows : RowsLawful (udpRowsOf udp))
    {before : State} {us' : UdpSocks} {h : sockets.UdpHandle} {loc : sockets.ListenEndpoint}
    {count slot : Usize} (now : U64) (hNz : h.tag ≠ 0#u64)
    (hCount : (udpRowsOf udp).count before.sockets.udp.udp.rows = ok count)
    (hRowOf : sockets.udp.UdpSockets.row_of udp before.sockets.udp h = ok (.Ok slot))
    (hSlotLt : slot.val < count.val)
    (hFirstFree : ∀ (j : Usize) (s : Socket U P), j.val < slot.val →
      (udpRowsOf udp).row before.sockets.udp.udp.rows j = ok (some s) → s.port ≠ 0#u16)
    (hOwn : ∀ a, loc.address = some a → Udp.own (udpMemOf udp) before.sockets.udp.udp a = ok true)
    (hNoOverlap : ∀ (j : Usize) (s : Socket U P) rp, j.val < count.val →
      (udpRowsOf udp).row before.sockets.udp.udp.rows j = ok (some s) → s.port ≠ 0#u16 →
      Socket.receive_port (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
        (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst s = ok rp →
      overlaps rp { address := loc.address, port := loc.port, remote := none } = ok false)
    (hBind : sockets.udp_calls.UdpSockets.bind udp before.sockets.udp h loc = ok (.Ok (), us'))
    (hTooBig : us'.udp.too_big = none) :
    PublicRoutedMixedStep driver tcp udp deviceMtu before
      { before with sockets := { before.sockets with udp := us' } } :=
  .of_mixed_step (PublicMixedLifecycleStep.of_udp_bind_admissible udpRows now hNz
    hCount hRowOf hSlotLt hFirstFree hOwn hNoOverlap hBind hTooBig)

theorem PublicRoutedMixedStep.of_udp_close_empty_reset {deviceMtu : U32}
    (udpRows : RowsLawful (udpRowsOf udp)) (injective : RowsReadInjective (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {us' : UdpSocks} {h : sockets.UdpHandle} {slot : Usize}
    (now : U64) (inv : UdpSocketTableInv udp before.sockets.udp) (hNz : h.tag ≠ 0#u64)
    (hRowOf : sockets.udp.UdpSockets.row_of udp before.sockets.udp h = ok (.Ok slot))
    (hEmpty : ∀ row, (udpRowsOf udp).row before.sockets.udp.udp.rows slot = ok (some row) →
      row.tx.len = 0#usize ∧ row.deferred = false)
    (hClose : sockets.udp_calls.UdpSockets.close udp before.sockets.udp h = ok (.Ok (), us'))
    (hTooBig : us'.udp.too_big = none) :
    PublicRoutedMixedStep driver tcp udp deviceMtu before
      { before with sockets := { before.sockets with udp := us' } } :=
  .of_mixed_step (PublicMixedLifecycleStep.of_udp_close_empty_reset udpRows injective entries now inv hNz
    hRowOf hEmpty hClose hTooBig)

theorem PublicRoutedMixedStep.of_udp_remove_empty_reset {deviceMtu : U32}
    (udpRows : RowsLawful (udpRowsOf udp)) (injective : RowsReadInjective (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {ss' : Socks} {h : sockets.UdpHandle} {slot : Usize}
    (now : U64) (inv : UdpSocketTableInv udp before.sockets.udp) (hNz : h.tag ≠ 0#u64)
    (hRowOf : sockets.udp.UdpSockets.row_of udp before.sockets.udp h = ok (.Ok slot))
    (hEmpty : ∀ row, (udpRowsOf udp).row before.sockets.udp.udp.rows slot = ok (some row) →
      row.tx.len = 0#usize ∧ row.deferred = false)
    (hRem : sockets.SocketSet.remove_udp tcp udp before.sockets h = ok (.Ok (), ss'))
    (hTooBig : ss'.udp.udp.too_big = none) :
    PublicRoutedMixedStep driver tcp udp deviceMtu before { before with sockets := ss' } :=
  .of_mixed_step (PublicMixedLifecycleStep.of_udp_remove_empty_reset udpRows injective entries now inv hNz
    hRowOf hEmpty hRem hTooBig)

theorem PublicRoutedMixedStep.of_udp_set_options {deviceMtu : U32}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {us' : UdpSocks} {h : sockets.UdpHandle}
    {opts : sockets.udp.UdpOptions} {res : core.result.Result Unit sockets.udp.UdpOptionsError}
    (hNz : h.tag ≠ 0#u64)
    (hOpts : sockets.udp_calls.UdpSockets.set_options udp before.sockets.udp h opts = ok (res, us')) :
    PublicRoutedMixedStep driver tcp udp deviceMtu before
      { before with sockets := { before.sockets with udp := us' } } :=
  .of_mixed_step (PublicMixedLifecycleStep.of_udp_set_options entries hNz hOpts)

theorem PublicRoutedMixedStep.of_udp_take_icmp_error {deviceMtu : U32}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle}
    (hNz : h.tag ≠ 0#u64)
    (hTake : sockets.udp_calls.UdpSockets.take_icmp_error udp before.sockets.udp h = ok (res, us')) :
    PublicRoutedMixedStep driver tcp udp deviceMtu before
      { before with sockets := { before.sockets with udp := us' } } :=
  .of_mixed_step (PublicMixedLifecycleStep.of_udp_take_icmp_error entries hNz hTake)

/-! ### Concrete per-step and sequence observations -/

/-- Concrete per-step observation for a routed mixed lifecycle step (native-TX
driver):
- on accepted or refused `configure` and on `poll`: carries the exact
  `PublicRouteStepObservation` (effective capped route lengths, installed IPv4
  and IPv6 static routes, default routers, staged `six.addresses`, cleared
  caches on accepted `configure`; full `after = before` on refused `configure`;
  selected pre-poll state `before`, RX/TX device & socket traces, unchanged
  context, and `SameInstalledRoutes` on `poll`), plus preserved
  `UdpSocketTableInv`;
- on any TCP or UDP socket operation: carries unchanged stack (`SameInstalledRoutes`
  and unchanged `liveRoutes4`/`liveRoutes6`), unchanged `cx.addressing`,
  `cx.device_ip_mtu`, `changed = false`, `dev`, and preserved `UdpSocketTableInv`. -/
inductive PublicRoutedMixedStepObservation
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | routeAction {before after : State} (act : PublicRouteAction)
      (routeObs : PublicRouteStepObservation driver tcp udp before act after)
      (tableInv : UdpSocketTableInv udp after.sockets.udp) :
      PublicRoutedMixedStepObservation driver tcp udp before after
  | socketOp {before after : State}
      (stackEq : after.ifaceState.stack = before.ifaceState.stack)
      (devEq : after.dev = before.dev)
      (addrEq : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
      (mtuEq : after.ifaceState.cx.device_ip_mtu = before.ifaceState.cx.device_ip_mtu)
      (changedFalse : after.ifaceState.changed = false)
      (sameRoutes : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host)
      (routes4Eq : liveRoutes4 after.ifaceState.stack.ip = liveRoutes4 before.ifaceState.stack.ip)
      (routes6Eq : liveRoutes6 after.ifaceState.stack.ip = liveRoutes6 before.ifaceState.stack.ip)
      (tableInv : UdpSocketTableInv udp after.sockets.udp) :
      PublicRoutedMixedStepObservation driver tcp udp before after

/-- Exact-TX counterpart of `PublicRoutedMixedStepObservation`. -/
inductive PublicRoutedMixedStepObservationExactTx
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | routeAction {before after : State} (act : PublicRouteAction)
      (routeObs : PublicRouteStepObservationExactTx driver tcp udp before act after)
      (tableInv : UdpSocketTableInv udp after.sockets.udp) :
      PublicRoutedMixedStepObservationExactTx driver tcp udp before after
  | socketOp {before after : State}
      (stackEq : after.ifaceState.stack = before.ifaceState.stack)
      (devEq : after.dev = before.dev)
      (addrEq : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
      (mtuEq : after.ifaceState.cx.device_ip_mtu = before.ifaceState.cx.device_ip_mtu)
      (changedFalse : after.ifaceState.changed = false)
      (sameRoutes : SameInstalledRoutes before.ifaceState.stack.ip.host after.ifaceState.stack.ip.host)
      (routes4Eq : liveRoutes4 after.ifaceState.stack.ip = liveRoutes4 before.ifaceState.stack.ip)
      (routes6Eq : liveRoutes6 after.ifaceState.stack.ip = liveRoutes6 before.ifaceState.stack.ip)
      (tableInv : UdpSocketTableInv udp after.sockets.udp) :
      PublicRoutedMixedStepObservationExactTx driver tcp udp before after

theorem PublicRoutedMixedStepObservation.toExactTx {before after : State}
    (obs : PublicRoutedMixedStepObservation driver tcp udp before after)
    (exactTx : ∀ t, ExactTxGrant driver t) :
    PublicRoutedMixedStepObservationExactTx driver tcp udp before after := by
  cases obs with
  | routeAction act rObs tbl => exact .routeAction act (rObs.toExactTx exactTx) tbl
  | socketOp sEq dEq aEq mEq chg same r4 r6 tbl => exact .socketOp sEq dEq aEq mEq chg same r4 r6 tbl

/-- Ordered concrete per-step observations across a routed mixed sequence
(native-TX driver). -/
inductive PublicRoutedMixedSequenceObservations
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : PublicRoutedMixedSequenceObservations driver tcp udp s s
  | cons {s₁ s₂ s₃ : State}
      (head : PublicRoutedMixedStepObservation driver tcp udp s₁ s₂)
      (tail : PublicRoutedMixedSequenceObservations driver tcp udp s₂ s₃) :
      PublicRoutedMixedSequenceObservations driver tcp udp s₁ s₃

/-- Ordered concrete per-step observations across a routed mixed sequence
(exact-TX driver). -/
inductive PublicRoutedMixedSequenceObservationsExactTx
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : PublicRoutedMixedSequenceObservationsExactTx driver tcp udp s s
  | cons {s₁ s₂ s₃ : State}
      (head : PublicRoutedMixedStepObservationExactTx driver tcp udp s₁ s₂)
      (tail : PublicRoutedMixedSequenceObservationsExactTx driver tcp udp s₂ s₃) :
      PublicRoutedMixedSequenceObservationsExactTx driver tcp udp s₁ s₃

theorem PublicRoutedMixedSequenceObservations.append {s₁ s₂ s₃ : State}
    (first : PublicRoutedMixedSequenceObservations driver tcp udp s₁ s₂)
    (second : PublicRoutedMixedSequenceObservations driver tcp udp s₂ s₃) :
    PublicRoutedMixedSequenceObservations driver tcp udp s₁ s₃ := by
  induction first with
  | nil _ => exact second
  | cons head _ ih => exact .cons head (ih second)

theorem PublicRoutedMixedSequenceObservations.snoc {s₁ s₂ s₃ : State}
    (prefixObs : PublicRoutedMixedSequenceObservations driver tcp udp s₁ s₂)
    (last : PublicRoutedMixedStepObservation driver tcp udp s₂ s₃) :
    PublicRoutedMixedSequenceObservations driver tcp udp s₁ s₃ :=
  prefixObs.append (.cons last (.nil _))

theorem PublicRoutedMixedSequenceObservationsExactTx.append {s₁ s₂ s₃ : State}
    (first : PublicRoutedMixedSequenceObservationsExactTx driver tcp udp s₁ s₂)
    (second : PublicRoutedMixedSequenceObservationsExactTx driver tcp udp s₂ s₃) :
    PublicRoutedMixedSequenceObservationsExactTx driver tcp udp s₁ s₃ := by
  induction first with
  | nil _ => exact second
  | cons head _ ih => exact .cons head (ih second)

theorem PublicRoutedMixedSequenceObservationsExactTx.snoc {s₁ s₂ s₃ : State}
    (prefixObs : PublicRoutedMixedSequenceObservationsExactTx driver tcp udp s₁ s₂)
    (last : PublicRoutedMixedStepObservationExactTx driver tcp udp s₂ s₃) :
    PublicRoutedMixedSequenceObservationsExactTx driver tcp udp s₁ s₃ :=
  prefixObs.append (.cons last (.nil _))

theorem PublicRoutedMixedSequenceObservations.toExactTx {start out : State}
    (obs : PublicRoutedMixedSequenceObservations driver tcp udp start out)
    (exactTx : ∀ t, ExactTxGrant driver t) :
    PublicRoutedMixedSequenceObservationsExactTx driver tcp udp start out := by
  induction obs with
  | nil s => exact .nil s
  | cons head _ ih => exact .cons (head.toExactTx exactTx) ih

/-- `InstalledContextRoutes` is preserved by any state transition that keeps
`stack` and `cx.addressing` unchanged (in particular, TCP `connect` and all
other socket operations). -/
theorem InstalledContextRoutes.of_stack_and_addr_eq {s₁ s₂ : iface.InterfaceOf R MB}
    (h : InstalledContextRoutes s₁) (hStack : s₂.stack = s₁.stack)
    (hAddr : s₂.cx.addressing = s₁.cx.addressing) :
    InstalledContextRoutes s₂ :=
  ⟨by rw [hStack, hAddr]; exact h.1,
   by rw [hStack, hAddr]; exact h.2.1,
   by rw [hStack, hAddr]; exact h.2.2.1,
   by rw [hStack, hAddr]; exact h.2.2.2⟩

end RoutedMixedTraceAndObservations

#print axioms EmptyRoutePublicSequence.toRoutedMixed
#print axioms EmptyRoutePublicSequence.keepsEmptyContext
#print axioms PublicRoutedMixedSequence.append
#print axioms PublicRoutedMixedSequence.snoc
#print axioms PublicRoutedMixedStep.of_mixed_step
#print axioms PublicRoutedMixedSequence.of_mixed_sequence
#print axioms PublicRoutedMixedStep.of_route_step
#print axioms PublicRoutedMixedSequence.of_route_sequence_zero_named
#print axioms PublicRoutedMixedStep.of_udp_bind_admissible
#print axioms PublicRoutedMixedStep.of_udp_close_empty_reset
#print axioms PublicRoutedMixedStep.of_udp_remove_empty_reset
#print axioms PublicRoutedMixedStep.of_udp_set_options
#print axioms PublicRoutedMixedStep.of_udp_take_icmp_error
#print axioms PublicRoutedMixedStepObservation.toExactTx
#print axioms PublicRoutedMixedSequenceObservations.append
#print axioms PublicRoutedMixedSequenceObservations.snoc
#print axioms PublicRoutedMixedSequenceObservationsExactTx.append
#print axioms PublicRoutedMixedSequenceObservationsExactTx.snoc
#print axioms PublicRoutedMixedSequenceObservations.toExactTx
#print axioms InstalledContextRoutes.of_stack_and_addr_eq

end StackGlue.Poll
