import StackProofs.Top.Glue.PollUdpColdWildcardEnqueue
import StackProofs.Top.Glue.PollUdpColdWildcardSync
import StackProofs.Top.Glue.PollBuilderFirstPoll
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources

/-! # Public wildcard send followed by the first native slow sync

Starts from any retained UDP table, makes one successful public
`UdpSockets.send_slice` on an unbound-address row, writes the returned sockets
back, and runs the first public `InterfaceOf.poll` on that socket set. The
poll's own clock update, optional route update and `sync_sockets_slow` carry
the same queued datagram to its exact sync outcome. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPublicPrefix

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

private theorem drain_unique {mem : memory.Memory UM U P Rows Addr} {now : U64}
    {u out₁ out₂ : UdpState}
    (first : UdpSendErrorDrain mem now u out₁) (second : UdpSendErrorDrain mem now u out₂) :
    out₁ = out₂ := by
  induction first with
  | done empty =>
    cases second with
    | done _ => rfl
    | step pending _ _ => rw [empty] at pending; cases pending
  | step pending once _ ih =>
    cases second with
    | done empty => rw [empty] at pending; cases pending
    | step _ again rest =>
      cases (Library.ok_pair_inj (once.symm.trans again)).2
      exact ih rest

private theorem reports_unique {mem : memory.Memory UM U P Rows Addr} {now : U64} {n : Usize}
    {u out : UdpState} {reports₁ reports₂ : List Ab}
    (first : UdpSendErrorDrainReports mem now u out reports₁)
    (second : SetSizesDrainTrace mem now n u out reports₂) : reports₁ = reports₂ := by
  induction first generalizing reports₂ with
  | done empty =>
    cases second with
    | done _ => rfl
    | unfit pending => rw [empty] at pending; cases pending
    | ipRefusal pending => rw [empty] at pending; cases pending
  | unfit pending atUnfit _ pulled _ ih =>
    cases second with
    | done empty => rw [empty] at pending; cases pending
    | unfit _ _ again _ _ _ _ rest =>
      cases (Library.ok_pair_inj (pulled.symm.trans again)).2
      exact congrArg _ (ih rest)
    | ipRefusal _ atRow => exact (atRow atUnfit).elim
  | ipRefusal pending atRow _ pulled _ ih =>
    cases second with
    | done empty => rw [empty] at pending; cases pending
    | unfit _ atUnfit => exact (atRow atUnfit).elim
    | ipRefusal pending' _ again _ rest =>
      cases Option.some.inj (pending.symm.trans pending')
      cases (Library.ok_pair_inj (pulled.symm.trans again)).2
      exact congrArg _ (ih rest)

/-- The seven native sync steps determine every intermediate state. -/
private theorem sync_steps_unique {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    {a₁ a₂ : Addr} {p₁ p₂ z₁ z₂ d₁ d₂ c₁ c₂ : UdpState}
    {t₁ t₂ : fictionet_layer_tcp.Tcp TM B G C O}
    (first : SyncSocketsSlowSteps tcp udp s ss ss' a₁ p₁ z₁ d₁ c₁ t₁)
    (second : SyncSocketsSlowSteps tcp udp s ss ss' a₂ p₂ z₂ d₂ c₂ t₂) :
    a₁ = a₂ ∧ p₁ = p₂ ∧ z₁ = z₂ ∧ d₁ = d₂ ∧ c₁ = c₂ ∧ t₁ = t₂ := by
  obtain rfl := Library.ok_inj (first.setAddresses.symm.trans second.setAddresses)
  obtain rfl := drain_unique first.preDrain second.preDrain
  obtain rfl := Library.ok_inj (first.setSizes.symm.trans second.setSizes)
  obtain rfl := drain_unique first.postDrain second.postDrain
  obtain rfl := Library.ok_inj (first.checkSources.symm.trans second.checkSources)
  obtain rfl := Library.ok_inj (first.setDeviceMtu.symm.trans second.setDeviceMtu)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Public `send_slice` through `SocketSet.udp_mut`, with the returned UDP
sockets written back into the same socket set. -/
def publicUdpSend (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks)
    (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo) :
    Result (core.result.Result Unit sockets.udp.UdpSendError × Socks) := do
  let (view, put) ← sockets.SocketSet.udp_mut tcp udp ss
  let (answer, next) ← sockets.udp_calls.UdpSockets.send_slice udp view handle data to_
  ok (answer, put next)

/-- A successful public send is one `send_slice` on the socket set's own UDP
sockets, and only that field changes. -/
theorem publicUdpSend_factor {ss after : Socks} {handle : sockets.UdpHandle} {data : Slice U8}
    {to_ : sockets.udp.UdpTo}
    (send : publicUdpSend tcp udp ss handle data to_ = ok (.Ok (), after)) :
    ∃ us', sockets.udp_calls.UdpSockets.send_slice udp ss.udp handle data to_ = ok (.Ok (), us') ∧
      after = { ss with udp := us' } := by
  unfold publicUdpSend at send
  obtain ⟨⟨_, _⟩, view, send⟩ := Library.bind_ok_inv send
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj view)
  obtain ⟨⟨_, us'⟩, sent, send⟩ := Library.bind_ok_inv send
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj send)
  exact ⟨us', sent, rfl⟩

/-- Live UDP configuration read from the stack that runs the sync. -/
abbrev udpLiveOfStack (st : Stack R MB) : UdpLiveCfg :=
  { s4 := UdpEffect.source4Of st.sources.1 (addressListsOf st.addresses),
    s6 := st.sources.2, addrs := addressListsOf st.addresses,
    z4 := st.sizes.1, z6 := st.sizes.2 }

/-- The socket set reached by the first poll's slow sync, for one wildcard
datagram queued by the public send just before that poll. Both receipts
describe the same intermediate native states and the same ordered reports. -/
structure ColdWildcardFirstPollReached
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (s s1 s2 : iface.InterfaceOf R MB) (timestamp eff : time.Instant) (after synced : Socks)
    (slot : Usize) (srcPort : U16) (data : Slice U8) (to_ : sockets.udp.UdpTo)
    (occ : ColdWildcardOccurrence) (pos : Nat)
    (addrs' : Addr) (uPre uSized uDrained uChecked : UdpState)
    (tMtu : fictionet_layer_tcp.Tcp TM B G C O)
    (preReports postReports : List Ab) (k : Nat) (ipReports : List Ab) : Prop where
  slotEq : occ.slot = slot
  srcPortEq : occ.srcPort = srcPort
  dstPortEq : occ.dstPort = to_.remote.port
  remoteEq : occ.remote = to_.remote.address
  payloadEq : occ.payload = data.val
  queued : ColdWildcardAdmissionRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
    after.udp.udp l h occ pos .unchecked [.enqueueUnchecked occ pos]
  advance : iface.InterfaceOf.advance_time s timestamp = ok (eff, s1)
  routes : (if s1.changed then iface.InterfaceOf.routes_due s1 else ok s1) = ok s2
  deviceMtu : s2.cx.device_ip_mtu = s.cx.device_ip_mtu
  marked : StackConfigGenMarked s2.stack.config_gen
  generation : after.config_gen ≠ s2.stack.config_gen
  needsSync : facade.needs_config_sync after.config_gen s2.stack.config_gen = ok true
  sources : StackUdpSourcesValid s2.stack
  sync : iface.InterfaceOf.sync_sockets_slow tcp udp s2 after = ok synced
  syncedMtu : synced.tcp.host.device_mtu = s.cx.device_ip_mtu
  drained : UdpSyncDrainReceipt tcp udp s2 after synced n addrs' uPre uSized uDrained uChecked
    tMtu preReports postReports k ipReports
  reported : RetainedUdpSyncReportReceipt tcp udp s2 after synced addrs' uPre uSized uDrained
    uChecked tMtu preReports postReports
  outcome : ColdWildcardSyncOutcome udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
    synced.udp.udp l h occ pos .unchecked [.enqueueUnchecked occ pos]
    (udpLiveOfStack s2.stack) preReports postReports
  sendErrorNone : synced.udp.udp.send_error = none

/-- The native row after promotion: the tracked entry is `.Held` at its exact
queue position, still stores the zero address, and resolves to the nonzero
source now installed in the UDP layer. -/
theorem ColdWildcardAdmissionRel.syncedHeld_readback
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {pos : Nat} {wcLog : List ColdWildcardEvent}
    (rel : ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ pos .syncedHeld wcLog) :
    ∃ (sock : Socket U P) (before : List Meta) (m : Meta) (after : List Meta)
      (met : Slice Meta) (pay : Slice U8),
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows occ.slot = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx (before ++ [m] ++ after) met pay ∧
      before.length = pos ∧
      ColdWildcardEntryMatch occ .Held pay.val m ∧
      coldWildcardFallbackOk occ.family u.source4 u.source6 = true ∧
      resolved m.local u.source4 u.source6 =
        ok (coldWildcardResolvedAddr occ.family u.source4 u.source6) ∧
      coldWildcardResolvedAddr occ.family u.source4 u.source6 ≠ m.local := by
  obtain ⟨_, _, st⟩ := rel
  obtain ⟨sock, read, fallback, seen⟩ := st.body.fifoAtSlot
  obtain ⟨before, m, after, met, pay, tx⟩ := seen.tx
  rw [← st.body.config.source4, ← st.body.config.source6] at fallback
  refine ⟨sock, before, m, after, met, pay, read, tx.view, tx.posEq, tx.entry, fallback, ?_, ?_⟩
  · rw [tx.entry.localEq]; exact coldWildcard_resolved_eq _ _ _
  · rw [tx.entry.localEq]; exact coldWildcard_resolved_ne_zero fallback

/-- The same first transition when the caller reads valid UDP sources on the
stack reached by this poll's own clock and route updates. -/
theorem coldWildcardAdmission_of_first_public_poll_of_sources
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf c₀ facts₀)
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : Socks} {us' : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize}
    {row : Socket U P} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (rel : RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      before.udp.udp l h)
    (rowOf : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
    (rowRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.udp.udp.rows slot = ok (some row))
    (unbound : row.address = none) (noLocal : to_.local = none)
    (unchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    (send : sockets.udp_calls.UdpSockets.send_slice udp before.udp handle data to_ =
      ok (.Ok (), us'))
    (afterEq : after = { before with udp := us' })
    (cold : before.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    {s : iface.InterfaceOf R MB} {timestamp : time.Instant} {dev : D}
    {answer : iface.PollResult} {out : State}
    (marked : StackConfigGenMarked s.stack.config_gen)
    (sources : ∀ {eff : time.Instant} {s1 s2 : iface.InterfaceOf R MB},
      iface.InterfaceOf.advance_time s timestamp = ok (eff, s1) →
      (if s1.changed then iface.InterfaceOf.routes_due s1 else ok s1) = ok s2 →
      StackUdpSourcesValid s2.stack)
    (poll : iface.InterfaceOf.poll driver tcp udp s timestamp dev after =
      ok (answer, out.toTuple)) :
    ∃ occ pos eff s1 s2 synced addrs' uPre uSized uDrained uChecked tMtu preReports postReports
      k ipReports,
      ColdWildcardFirstPollReached tcp udp c₀ facts₀ n l h s s1 s2 timestamp eff after synced
        slot row.port data to_ occ pos addrs' uPre uSized uDrained uChecked tMtu
        preReports postReports k ipReports := by
  have slotLt : slot.val < n.val := by
    obtain ⟨_, _, st⟩ := rel
    by_contra outside
    have missing := storage.rows.2.2.1 before.udp.udp.rows n slot st.body.count (by omega)
    cases Library.ok_inj (rowRead.symm.trans missing)
  obtain ⟨occ, pos, slotEq, srcPortEq, dstPortEq, remoteEq, payloadEq, queued, _⟩ :=
    coldWildcardAdmission_of_send_slice storage entries rel rowOf slotLt rowRead unbound noLocal
      unchecked send
  subst afterEq
  have count : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      us'.udp.rows = ok n := by
    obtain ⟨_, _, st⟩ := queued
    exact st.body.count
  obtain ⟨eff, s1, s2, synced, addrs', uPre, uSized, uDrained, uChecked, tMtu, preReports,
    postReports, k, ipReports, advance, routes, deviceMtu, marked2, generation, needsSync, sync,
    syncedMtu, drained⟩ :=
    builder_first_poll_forces_sync_slow (ss := { before with udp := us' }) storage.rows cold marked
      count poll
  have valid := sources advance routes
  obtain ⟨pre, post, _, _, _, _, _, _, reported, outcome, sendErrorNone⟩ :=
    coldWildcardAdmission_sync_sockets_slow storage addresses layerFacts.send_facts valid
      (Or.inl rfl) queued sync
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := sync_steps_unique reported.steps drained.steps
  obtain rfl := reports_unique reported.preDrain drained.preTrace
  obtain rfl := reports_unique reported.postDrain drained.postTrace
  exact ⟨occ, pos, eff, s1, s2, synced, _, _, _, _, _, _, _, _, k, ipReports,
    { slotEq, srcPortEq, dstPortEq, remoteEq, payloadEq, queued, advance, routes, deviceMtu
      marked := marked2, generation, needsSync, sources := valid, sync, syncedMtu, drained
      reported, outcome, sendErrorNone }⟩

/-- From any retained UDP table, one successful public wildcard send and the
first public poll on the resulting socket set reach the exact slow-sync
outcome of that datagram. Source validity after the poll's own clock and route
updates comes from the unified IP relation at the start of the poll, which is
returned on the reached stack. -/
theorem coldWildcardAdmission_of_first_public_poll
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf c₀ facts₀)
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : Socks} {us' : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize}
    {row : Socket U P} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (rel : RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      before.udp.udp l h)
    (rowOf : sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot))
    (rowRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.udp.udp.rows slot = ok (some row))
    (unbound : row.address = none) (noLocal : to_.local = none)
    (unchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    (send : sockets.udp_calls.UdpSockets.send_slice udp before.udp handle data to_ =
      ok (.Ok (), us'))
    (afterEq : after = { before with udp := us' })
    (cold : before.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    {s : iface.InterfaceOf R MB} {timestamp : time.Instant} {dev : D}
    {answer : iface.PollResult} {out : State}
    (marked : StackConfigGenMarked s.stack.config_gen)
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {six : Whole.Six} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpLayerTop.IpEv}
    (ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor s.stack.ip ipLog ipHistory)
    (valid : StackUdpSourcesValid s.stack)
    (poll : iface.InterfaceOf.poll driver tcp udp s timestamp dev after =
      ok (answer, out.toTuple)) :
    ∃ occ pos eff s1 s2 synced addrs' uPre uSized uDrained uChecked tMtu preReports postReports
      k ipReports ipEvents,
      ColdWildcardFirstPollReached tcp udp c₀ facts₀ n l h s s1 s2 timestamp eff after synced
        slot row.port data to_ occ pos addrs' uPre uSized uDrained uChecked tMtu
        preReports postReports k ipReports ∧
      IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor s2.stack.ip (ipLog ++ ipEvents) ipHistory := by
  obtain ⟨occ, pos, eff, s1, s2, synced, addrs', uPre, uSized, uDrained, uChecked, tMtu,
    preReports, postReports, k, ipReports, reached⟩ :=
    coldWildcardAdmission_of_first_public_poll_of_sources storage entries addresses layerFacts rel
      rowOf rowRead unbound noLocal unchecked send afterEq cold marked
      (fun advance routes => (ip.first_poll_sources valid advance routes).1) poll
  obtain ⟨_, ipEvents, ipReached⟩ := ip.first_poll_sources valid reached.advance reached.routes
  exact ⟨occ, pos, eff, s1, s2, synced, addrs', uPre, uSized, uDrained, uChecked, tMtu,
    preReports, postReports, k, ipReports, ipEvents, reached, ipReached⟩

end ColdWildcardPublicPrefix

section Storage

variable {R MB : Usize} {D : Type} {driver : device.Device D}

/-- The first transition on owned `Vec` storage, with the send made through the
socket set's public UDP accessor. -/
theorem vec_coldWildcardAdmission_of_first_public_poll
    (boot : Bootstrap) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf c₀ facts₀)
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : AppVecSockets} {handle : sockets.UdpHandle} {slot : Usize}
    {row : Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (rel : RetainedUdpBundleRel (vecUdpMemory boot) c₀ facts₀ n before.udp.udp l h)
    (rowOf : sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory boot) before.udp handle = ok (.Ok slot))
    (rowRead : (vecUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.udp.udp.rows slot = ok (some row))
    (unbound : row.address = none) (noLocal : to_.local = none)
    (unchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    (send : publicUdpSend vecTcpSocketsMemory (vecUdpSocketsMemory boot) before handle data to_ =
      ok (.Ok (), after))
    (cold : before.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    {s : iface.InterfaceOf R MB} {timestamp : time.Instant} {dev : D}
    {answer : iface.PollResult} {out : AppVecState R MB D}
    (marked : StackConfigGenMarked s.stack.config_gen)
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {six : Whole.Six} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpLayerTop.IpEv}
    (ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor s.stack.ip ipLog ipHistory)
    (valid : StackUdpSourcesValid s.stack)
    (poll : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot) s timestamp
      dev after = ok (answer, out.toTuple)) :
    ∃ occ pos eff s1 s2 synced addrs' uPre uSized uDrained uChecked tMtu preReports postReports
      k ipReports ipEvents,
      ColdWildcardFirstPollReached vecTcpSocketsMemory (vecUdpSocketsMemory boot) c₀ facts₀ n l h
        s s1 s2 timestamp eff after synced slot row.port data to_ occ pos addrs' uPre uSized
        uDrained uChecked tMtu preReports postReports k ipReports ∧
      IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor s2.stack.ip (ipLog ++ ipEvents) ipHistory := by
  obtain ⟨_, sent, afterEq⟩ := publicUdpSend_factor send
  exact coldWildcardAdmission_of_first_public_poll (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) layerFacts rel rowOf rowRead unbound noLocal unchecked sent
    afterEq cold marked ip valid poll

/-- The first transition on borrowed slice storage, with the send made through
the socket set's public UDP accessor. -/
theorem slice_coldWildcardAdmission_of_first_public_poll
    (boot : Bootstrap) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf c₀ facts₀)
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : AppBorrowSockets} {handle : sockets.UdpHandle} {slot : Usize}
    {row : Socket (Slice Meta) (Slice U8)} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (rel : RetainedUdpBundleRel (borrowUdpMemory boot) c₀ facts₀ n before.udp.udp l h)
    (rowOf : sockets.udp.UdpSockets.row_of (borrowUdpSocketsMemory boot) before.udp handle = ok (.Ok slot))
    (rowRead : (borrowUdpMemory boot).fictionet_corelayerRowsSelf_RowsSocketInst.row
      before.udp.udp.rows slot = ok (some row))
    (unbound : row.address = none) (noLocal : to_.local = none)
    (unchecked : (∀ o, to_.remote.address = .V4 o → row.checked4 = .Unchecked) ∧
      (∀ o, to_.remote.address = .V6 o → row.checked6 = .Unchecked))
    (send : publicUdpSend borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) before handle data to_ =
      ok (.Ok (), after))
    (cold : before.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    {s : iface.InterfaceOf R MB} {timestamp : time.Instant} {dev : D}
    {answer : iface.PollResult} {out : AppBorrowState R MB D}
    (marked : StackConfigGenMarked s.stack.config_gen)
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128}
    {six : Whole.Six} {ctor : Whole.State → Prop}
    {ipLog : List IpNativeRoutedEv} {ipHistory : List IpLayerTop.IpEv}
    (ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor s.stack.ip ipLog ipHistory)
    (valid : StackUdpSourcesValid s.stack)
    (poll : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) s timestamp
      dev after = ok (answer, out.toTuple)) :
    ∃ occ pos eff s1 s2 synced addrs' uPre uSized uDrained uChecked tMtu preReports postReports
      k ipReports ipEvents,
      ColdWildcardFirstPollReached borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) c₀ facts₀ n l h
        s s1 s2 timestamp eff after synced slot row.port data to_ occ pos addrs' uPre uSized
        uDrained uChecked tMtu preReports postReports k ipReports ∧
      IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor s2.stack.ip (ipLog ++ ipEvents) ipHistory := by
  obtain ⟨_, sent, afterEq⟩ := publicUdpSend_factor send
  exact coldWildcardAdmission_of_first_public_poll (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) layerFacts rel rowOf rowRead unbound noLocal unchecked sent
    afterEq cold marked ip valid poll

end Storage

#print axioms publicUdpSend_factor
#print axioms ColdWildcardAdmissionRel.syncedHeld_readback
#print axioms coldWildcardAdmission_of_first_public_poll_of_sources
#print axioms coldWildcardAdmission_of_first_public_poll
#print axioms vec_coldWildcardAdmission_of_first_public_poll
#print axioms slice_coldWildcardAdmission_of_first_public_poll

end StackGlue.Poll
