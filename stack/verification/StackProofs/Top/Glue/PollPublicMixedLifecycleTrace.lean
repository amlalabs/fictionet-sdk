import StackProofs.Top.Glue.PollPublicMixedLifecycleStep
import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedSequence

/-! # Interleaved mixed TCP + UDP + `configure` + `poll` lifecycle sequences

Defines `PublicMixedLifecycleStep` and `PublicMixedLifecycleSequence`, unifying:
- accepted and refused `InterfaceOf.configure` (`applied = true → EmptySixFitAddressing`),
- native `InterfaceOf.poll` with step-local `MixedPollSyncAdmission`
  (`zeroNamed`, `emptyTx`, `noSyncTriggered`, `retainedSourceCompatible`),
- all 12 public TCP socket lifecycle operations (`add_tcp`, `listen`, `connect`,
  `set_options`, `send_inplace`, `consume`, `send_slice`, `recv_slice`, `close`,
  `abort`, `remove_tcp`, `release_tcp`), and
- all public UDP socket lifecycle operations (`add_udp`, `udp_facade_stutter`,
  `permit_ipv4_bootstrap`, `end_ipv4_bootstrap`, `udp_layer_call` with
  constructors for admissible `bind`, empty-reset `close`/`remove_udp`,
  `set_options`, and `take_icmp_error`),

preserving `AdmittedEmptySixFitStagedLive`, `EmptySixFitContext`,
`UdpSocketTableInv`, `RelatedByRows`, and `PollReach` across arbitrary
interleaved sequences, followed by a final `InterfaceOf.poll` carrying the same
step-local `MixedPollSyncAdmission` witness. -/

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

section MixedLifecycleStepAndSequence

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- One public step in an interleaved mixed TCP + UDP + `configure` + `poll`
lifecycle sequence, keeping every existing per-step admission condition and
refusal observation explicit. -/
inductive PublicMixedLifecycleStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :
    State → State → Prop where
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (sixFit : applied = true → EmptySixFitAddressing before.ifaceState.cx.device_ip_mtu addressing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (syncAdm : MixedPollSyncAdmission driver tcp udp before timestamp)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | add_tcp {before after : State}
      (res : core.result.Result sockets.TcpHandle sockets.Full)
      (ran : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | listen {before after : State} (h : sockets.TcpHandle) (ep : sockets.ListenEndpoint)
      (res : core.result.Result Unit sockets.tcp.ListenError) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.listen tcp before.sockets.tcp h ep = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | connect {before after : State} (h : sockets.TcpHandle) (remote : sockets.Endpoint)
      (ep : sockets.ListenEndpoint) (res : core.result.Result Unit sockets.tcp.ConnectError)
      (ts' : TcpSocks) (cx' : iface.context.Context)
      (v6Adm : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
      (ran : sockets.tcp_calls.TcpSockets.connect tcp before.sockets.tcp h before.ifaceState.cx remote ep =
        ok (res, ts', cx'))
      (ifaceEq : after.ifaceState = { before.ifaceState with cx := cx' })
      (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | set_options {before after : State} (h : sockets.TcpHandle) (opts : sockets.tcp.TcpOptions)
      (res : core.result.Result Unit sockets.tcp.OptionsError) (ts' : TcpSocks)
      (ran : sockets.tcp.TcpSockets.set_options tcp before.sockets.tcp h opts = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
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
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | consume {before after : State} (h : sockets.TcpHandle) (n : Usize)
      (res : core.result.Result Unit sockets.tcp.RecvError) (ts' : TcpSocks)
      (ran : sockets.tcp_data.TcpSockets.consume tcp before.sockets.tcp h n = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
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
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | recv_slice {before after : State} (h : sockets.TcpHandle) (out out' : Slice U8)
      (res : core.result.Result Usize sockets.tcp.RecvError) (ts' : TcpSocks)
      (hRowPos : ∀ at_ row,
        layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
          before.sockets.tcp.host.rows at_ = ok (some row) →
        ∀ n, res = .Ok n → 0 < n.val → before.sockets.tcp.host.clock.val ≤ row.now.val)
      (ran : sockets.tcp_data.TcpSockets.recv_slice tcp before.sockets.tcp h out = ok (res, ts', out'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | close {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.close tcp before.sockets.tcp h = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | abort {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle) (ts' : TcpSocks)
      (ran : sockets.tcp_calls.TcpSockets.abort tcp before.sockets.tcp h = ok (res, ts'))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev)
      (sockEq : after.sockets = { before.sockets with tcp := ts' }) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | remove_tcp {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.remove_tcp tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | release_tcp {before after : State} (h : sockets.TcpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.release_tcp tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | add_udp {before after : State} (res : core.result.Result sockets.UdpHandle sockets.Full)
      (ran : sockets.SocketSet.add_udp tcp udp before.sockets = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | udp_facade_stutter {before after : State}
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (udpEq : after.sockets.udp.udp = before.sockets.udp.udp)
      (tablePres : UdpSocketTableInv udp before.sockets.udp → UdpSocketTableInv udp after.sockets.udp)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | permit_ipv4_bootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.udp.BootstrapError)
      (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
  | end_ipv4_bootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (hNz : h.tag ≠ 0#u64)
      (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after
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
      PublicMixedLifecycleStep driver tcp udp deviceMtu before after

/-- Finite interleaved sequence of accepted/refused empty-route six-fit
`configure`, native `poll`, public TCP lifecycle operations, and public UDP
lifecycle operations. -/
inductive PublicMixedLifecycleSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :
    State → State → Prop where
  | nil (s : State) : PublicMixedLifecycleSequence driver tcp udp deviceMtu s s
  | cons {s₁ s₂ s₃ : State}
      (step : PublicMixedLifecycleStep driver tcp udp deviceMtu s₁ s₂)
      (rest : PublicMixedLifecycleSequence driver tcp udp deviceMtu s₂ s₃) :
      PublicMixedLifecycleSequence driver tcp udp deviceMtu s₁ s₃

theorem PublicMixedLifecycleSequence.append {deviceMtu : U32} {s₁ s₂ s₃ : State}
    (p : PublicMixedLifecycleSequence driver tcp udp deviceMtu s₁ s₂)
    (q : PublicMixedLifecycleSequence driver tcp udp deviceMtu s₂ s₃) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu s₁ s₃ := by
  induction p with
  | nil _ => exact q
  | cons step _ ih => exact .cons step (ih q)

/-- Construct a `PublicMixedLifecycleStep` from an admissible `UdpSockets.bind`. -/
theorem PublicMixedLifecycleStep.of_udp_bind_admissible {deviceMtu : U32}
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
    PublicMixedLifecycleStep driver tcp udp deviceMtu before
      { before with sockets := { before.sockets with udp := us' } } := by
  obtain ⟨bo, hCall⟩ := udpSockets_bind_eq_udp_call udpRows now (Slice.new U8)
    hCount hRowOf hSlotLt hFirstFree hOwn hNoOverlap hBind
  exact .udp_layer_call now (.Bind { address := loc.address, port := loc.port, remote := none })
    (Slice.new U8) (Slice.new U8) (some (.Bound bo (some slot))) hCall rfl hTooBig
    (fun inv => (udpSockets_bind_preserves_tableInv udpRows inv hNz hBind).1) rfl rfl

/-- A `UdpSockets.close` of an empty row that is not deferred is one step.
This trace keeps a table without Leaving entries, so a close with a datagram
queued is not one of its steps. -/
theorem PublicMixedLifecycleStep.of_udp_close_empty_reset {deviceMtu : U32}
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
    PublicMixedLifecycleStep driver tcp udp deviceMtu before
      { before with sockets := { before.sockets with udp := us' } } := by
  obtain ⟨capacity, table⟩ := inv.to_occupied
  obtain ⟨after, _, _, _, row, closed⟩ := udpSockets_close_outcome udpRows entries table hNz hClose
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (closed.lookup.symm.trans hRowOf))
  have settled : udpReclaimLength row = 0#usize := by
    cases row with
    | none => rfl
    | some sock => exact (hEmpty sock closed.priorRow).1
  exact .udp_layer_call now _ (Slice.new U8) (Slice.new U8) _
    (udpSockets_close_eq_udp_call udpRows injective entries now (Slice.new U8) table hNz hRowOf
      (fun row read _ => (hEmpty row read).2) hClose)
    rfl hTooBig (fun prior => closed.settled_tableInv after prior settled) rfl rfl

/-- A `SocketSet.remove_udp` of an empty row that is not deferred is the same step. -/
theorem PublicMixedLifecycleStep.of_udp_remove_empty_reset {deviceMtu : U32}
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
    PublicMixedLifecycleStep driver tcp udp deviceMtu before { before with sockets := ss' } := by
  unfold sockets.SocketSet.remove_udp at hRem
  obtain ⟨⟨_, us'⟩, hClose, hRem⟩ := Library.bind_ok_inv hRem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hRem)
  exact .of_udp_close_empty_reset udpRows injective entries now inv hNz hRowOf hEmpty hClose hTooBig

/-- Construct a `PublicMixedLifecycleStep` from `UdpSockets.set_options` (both
`.Ok ()` and `.Err` refusal). -/
theorem PublicMixedLifecycleStep.of_udp_set_options {deviceMtu : U32}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {us' : UdpSocks} {h : sockets.UdpHandle}
    {opts : sockets.udp.UdpOptions} {res : core.result.Result Unit sockets.udp.UdpOptionsError}
    (hNz : h.tag ≠ 0#u64)
    (hOpts : sockets.udp_calls.UdpSockets.set_options udp before.sockets.udp h opts = ok (res, us')) :
    PublicMixedLifecycleStep driver tcp udp deviceMtu before
      { before with sockets := { before.sockets with udp := us' } } := by
  have hU : us'.udp = before.sockets.udp.udp := by
    unfold sockets.udp_calls.UdpSockets.set_options at hOpts
    obtain ⟨r, _, hOpts⟩ := Library.bind_ok_inv hOpts
    cases r with
    | Err _ =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hOpts); rfl
    | Ok _ =>
      obtain ⟨⟨_, b⟩, _, hOpts⟩ := Library.bind_ok_inv hOpts
      cases b with
      | true =>
        dsimp only at hOpts
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hOpts); rfl
      | false =>
        dsimp only at hOpts
        obtain ⟨⟨_, _⟩, _, hOpts⟩ := Library.bind_ok_inv hOpts
        obtain ⟨⟨o1, _⟩, _, hOpts⟩ := Library.bind_ok_inv hOpts
        cases o1 <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hOpts); rfl)
  exact .udp_facade_stutter rfl hU
    (fun inv => (udpSockets_set_options_preserves_tableInv entries inv hNz hOpts).2.2) rfl rfl

/-- Construct a `PublicMixedLifecycleStep` from `UdpSockets.take_icmp_error`
(both `.Ok` and `.Err` refusal). -/
theorem PublicMixedLifecycleStep.of_udp_take_icmp_error {deviceMtu : U32}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before : State} {us' : UdpSocks} {h : sockets.UdpHandle}
    {res : core.result.Result (Option fictionet_interface_datagrams.IcmpMessage) sockets.InvalidHandle}
    (hNz : h.tag ≠ 0#u64)
    (hTake : sockets.udp_calls.UdpSockets.take_icmp_error udp before.sockets.udp h = ok (res, us')) :
    PublicMixedLifecycleStep driver tcp udp deviceMtu before
      { before with sockets := { before.sockets with udp := us' } } := by
  have hU : us'.udp = before.sockets.udp.udp := by
    unfold sockets.udp_calls.UdpSockets.take_icmp_error at hTake
    obtain ⟨r, _, hTake⟩ := Library.bind_ok_inv hTake
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hTake
      obtain ⟨_, _, hTake⟩ := Library.bind_ok_inv hTake
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTake); rfl
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at hTake
      obtain ⟨⟨_, _⟩, _, hTake⟩ := Library.bind_ok_inv hTake
      obtain ⟨⟨o1, _⟩, _, hTake⟩ := Library.bind_ok_inv hTake
      cases o1 <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hTake); rfl)
  exact .udp_facade_stutter rfl hU
    (fun inv => (udpSockets_take_icmp_error_preserves_tableInv entries inv hNz hTake).2.2) rfl rfl

/-- Embed any `PublicTcpSixFitStep` into `PublicMixedLifecycleStep` whenever
`before.sockets.udp.count = 0#usize` (using `MixedPollSyncAdmission.zeroNamed`
for `poll` steps). -/
theorem PublicMixedLifecycleStep.of_tcp_six_fit_step {deviceMtu : U32} {before after : State}
    (hZero : before.sockets.udp.count = 0#usize)
    (step : PublicTcpSixFitStep driver tcp udp deviceMtu before after) :
    PublicMixedLifecycleStep driver tcp udp deviceMtu before after := by
  cases step with
  | configure addressing applied sixFit ran devEq sockEq =>
    exact .configure addressing applied sixFit ran devEq sockEq
  | poll timestamp answer ran =>
    exact .poll timestamp answer (.zeroNamed hZero) ran
  | add_tcp res ran ifaceEq devEq =>
    exact .add_tcp res ran ifaceEq devEq
  | listen h ep res ts' ran ifaceEq devEq sockEq =>
    exact .listen h ep res ts' ran ifaceEq devEq sockEq
  | connect h remote ep res ts' cx' v6Adm ran ifaceEq devEq sockEq =>
    exact .connect h remote ep res ts' cx' v6Adm ran ifaceEq devEq sockEq
  | set_options h opts res ts' ran ifaceEq devEq sockEq =>
    exact .set_options h opts res ts' ran ifaceEq devEq sockEq
  | send_inplace h first payload back res ts' hNonempty hFits hRoom hWritten hSent ifaceEq devEq sockEq =>
    exact .send_inplace h first payload back res ts' hNonempty hFits hRoom hWritten hSent ifaceEq devEq sockEq
  | consume h n res ts' ran ifaceEq devEq sockEq =>
    exact .consume h n res ts' ran ifaceEq devEq sockEq
  | send_slice h data res ts' hRowPos ran ifaceEq devEq sockEq =>
    exact .send_slice h data res ts' hRowPos ran ifaceEq devEq sockEq
  | recv_slice h out out' res ts' hRowPos ran ifaceEq devEq sockEq =>
    exact .recv_slice h out out' res ts' hRowPos ran ifaceEq devEq sockEq
  | close h res ts' ran ifaceEq devEq sockEq =>
    exact .close h res ts' ran ifaceEq devEq sockEq
  | abort h res ts' ran ifaceEq devEq sockEq =>
    exact .abort h res ts' ran ifaceEq devEq sockEq
  | remove_tcp h res ran ifaceEq devEq =>
    exact .remove_tcp h res ran ifaceEq devEq
  | release_tcp h res ran ifaceEq devEq =>
    exact .release_tcp h res ran ifaceEq devEq

end MixedLifecycleStepAndSequence

end StackGlue.Poll
