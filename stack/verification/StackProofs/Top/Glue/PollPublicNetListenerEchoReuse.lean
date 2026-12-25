import StackProofs.Top.Glue.PollPublicNetListenerAccept
import StackProofs.Top.Glue.PollPublicNetAcceptLaws

/-! # Exact TCP echo, graceful/immediate release, stale-handle rejection, and same-slot reuse

Connects the generated `sockets.listener.SocketSet.accept` directly to the post-handoff stream
lifecycle over translated `FictionetStack` calls:
1. **`NetExactEchoStep`** (`Net::tcp(&s).recv` → `Net::tcp(&s).send`,
   `net/src/net/view.rs:135, 146`): nonempty `recv_slice` followed by
   `send_slice` on the exact received byte slice (`txSlice.val = rxBuf'.val.take rxCount.val`).
2. **`NetStreamReleaseStep`** (`Net::tcp(&s).shutdown()` + `Net::close(s)` or
   `Net::abort(s)`, `net/src/net.rs:728, 741`, `handles.rs:117`): covers
   graceful `close` + `release_tcp`, direct `release_tcp`, and immediate
   `remove_tcp`, proving immediate stale-handle rejection (`row_of = Err ()`,
   `status = Err ()`).
3. **`NetSameSlotReuseStep`**: covers both direct `add_tcp` and
   `accept` on an unarmed listener (`listen_fresh`) re-allocating the exact same row
   (`hReuse.row = hAccepted.row`), proving `hReuse.tag ≠ hAccepted.tag`,
   `hReuse ≠ hAccepted`, `row_of ... hReuse = Ok slot`, and stale-handle
   rejection `row_of ... hAccepted = Err ()` / `status ... hAccepted = Err ()`
   even after same-slot reuse.
4. **`NetListenerEchoReleaseReuseTrace`** and
   **`NetListenerMixedEchoReleaseReuseTrace`**: full end-to-end traces preserving
   the listener's configured `(local, options)` and the exact accepted
   handle identity `hAccepted` from handoff through echo, release, and reuse,
   embedding into `PublicTcpSixFitSequence` and `PublicMixedLifecycleSequence`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section NetListenerEchoReuse

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- A state whose interface and device are those of `pre` is `pre` with its sockets. -/
private theorem withSockets_of_same {pre post : State}
    (same : post.ifaceState = pre.ifaceState ∧ post.dev = pre.dev) :
    pre.withSockets post.sockets = post := by
  obtain ⟨hIface, hDev⟩ := same
  cases pre; cases post; simp_all

/-- An `accept` run, the interface and device unchanged, is a six-fit sequence. -/
private theorem accept_toTcpSixFit {deviceMtu : U32} {pre post : State}
    {l l' : sockets.listener.Listening}
    {r : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    (same : post.ifaceState = pre.ifaceState ∧ post.dev = pre.dev)
    (b : sockets.listener.SocketSet.accept tcp udp pre.sockets l = ok (r, post.sockets, l')) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu pre post :=
  withSockets_of_same same ▸ accept_tcpSixFit b

/-- An `accept` run, the interface and device unchanged, is a mixed lifecycle sequence. -/
private theorem accept_toMixedLifecycle {deviceMtu : U32} {pre post : State}
    {l l' : sockets.listener.Listening}
    {r : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    (same : post.ifaceState = pre.ifaceState ∧ post.dev = pre.dev)
    (b : sockets.listener.SocketSet.accept tcp udp pre.sockets l = ok (r, post.sockets, l')) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu pre post :=
  withSockets_of_same same ▸ accept_mixedLifecycle b

/-- Exact byte echo on a single accepted TCP handle `h`: nonempty `recv_slice`
followed by nonempty `send_slice` queueing the exact received prefix
`rxBuf'.val.take rxCount.val`. -/
structure NetExactEchoStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (h : sockets.TcpHandle) (before after : State) where
  stMid : State
  rxBuf : Slice U8
  rxBuf' : Slice U8
  rxCount : Usize
  txSlice : Slice U8
  txCount : Usize
  tsRecv : TcpSocks
  tsSend : TcpSocks
  hRxPos : 0 < rxCount.val
  hRxRowClk : ∀ at_ row,
    layer.Rows.row
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      before.sockets.tcp.host.rows at_ = ok (some row) →
    (tcpCallClock before.sockets.tcp).val ≤ row.now.val
  hRecv : sockets.tcp_data.TcpSockets.recv_slice tcp before.sockets.tcp h rxBuf =
    ok (.Ok rxCount, tsRecv, rxBuf')
  hMid : stMid = { before with sockets := { before.sockets with tcp := tsRecv } }
  hEchoBytes : txSlice.val = rxBuf'.val.take rxCount.val
  hTxPos : 0 < txCount.val
  hTxRowPos : ∀ at_ row,
    layer.Rows.row
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      stMid.sockets.tcp.host.rows at_ = ok (some row) →
    row.orphaned = false ∧ (tcpCallClock stMid.sockets.tcp).val ≤ row.now.val
  hSend : sockets.tcp_data.TcpSockets.send_slice tcp stMid.sockets.tcp h txSlice =
    ok (.Ok txCount, tsSend)
  hAfter : after = { stMid with sockets := { stMid.sockets with tcp := tsSend } }

theorem NetExactEchoStep.toTcpSixFitSequence {deviceMtu : U32}
    {h : sockets.TcpHandle} {before after : State}
    (step : NetExactEchoStep driver tcp udp h before after) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu before after :=
  .cons (.recv_slice h step.rxBuf step.rxBuf' (.Ok step.rxCount) step.tsRecv
    (fun at_ row hRow _ hOk _ => by cases hOk; exact step.hRxRowClk at_ row hRow)
    step.hRecv (by rw [step.hMid]) (by rw [step.hMid]) (by rw [step.hMid])) <|
  .cons (.send_slice h step.txSlice (.Ok step.txCount) step.tsSend
    (fun at_ row hRow _ hOk _ => by cases hOk; exact step.hTxRowPos at_ row hRow)
    step.hSend (congrArg (fun s => s.ifaceState) step.hAfter)
      (congrArg (fun s => s.dev) step.hAfter)
      (congrArg (fun s => s.sockets) step.hAfter)) <|
  .nil _

theorem NetExactEchoStep.toMixedLifecycleSequence {deviceMtu : U32}
    {h : sockets.TcpHandle} {before after : State}
    (step : NetExactEchoStep driver tcp udp h before after) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu before after :=
  .cons (.recv_slice h step.rxBuf step.rxBuf' (.Ok step.rxCount) step.tsRecv
    (fun at_ row hRow _ hOk _ => by cases hOk; exact step.hRxRowClk at_ row hRow)
    step.hRecv (by rw [step.hMid]) (by rw [step.hMid]) (by rw [step.hMid])) <|
  .cons (.send_slice h step.txSlice (.Ok step.txCount) step.tsSend
    (fun at_ row hRow _ hOk _ => by cases hOk; exact step.hTxRowPos at_ row hRow)
    step.hSend (congrArg (fun s => s.ifaceState) step.hAfter)
      (congrArg (fun s => s.dev) step.hAfter)
      (congrArg (fun s => s.sockets) step.hAfter)) <|
  .nil _

/-- Exact translated `FictionetStack` stream close/release paths corresponding to
`Net::tcp(&s).shutdown()` + `Net::close(s)` (`close` + `release_tcp`), direct
`Net::close(s)` (`release_tcp`), and `Net::abort(s)` (`remove_tcp`). -/
inductive NetStreamReleaseStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (h : sockets.TcpHandle) : State → State → Prop where
  | gracefulCloseRelease {before stMid after : State} {tsClose : TcpSocks}
      (hClose : sockets.tcp_calls.TcpSockets.close tcp before.sockets.tcp h = ok (.Ok (), tsClose))
      (hMid : stMid = { before with sockets := { before.sockets with tcp := tsClose } })
      (hRel : sockets.SocketSet.release_tcp tcp udp stMid.sockets h = ok (.Ok (), after.sockets))
      (hIface : after.ifaceState = stMid.ifaceState) (hDev : after.dev = stMid.dev) :
      NetStreamReleaseStep driver tcp udp h before after
  | gracefulRelease {before after : State}
      (hRel : sockets.SocketSet.release_tcp tcp udp before.sockets h = ok (.Ok (), after.sockets))
      (hIface : after.ifaceState = before.ifaceState) (hDev : after.dev = before.dev) :
      NetStreamReleaseStep driver tcp udp h before after
  | immediateAbort {before after : State}
      (hRem : sockets.SocketSet.remove_tcp tcp udp before.sockets h = ok (.Ok (), after.sockets))
      (hIface : after.ifaceState = before.ifaceState) (hDev : after.dev = before.dev) :
      NetStreamReleaseStep driver tcp udp h before after

/-- Every `NetStreamReleaseStep` immediately invalidates the released handle
(`row_of = Err ()` and `status = Err ()`) when `h.tag ≠ 0#u64`. -/
theorem NetStreamReleaseStep.invalidates_handle
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {h : sockets.TcpHandle} {before after : State}
    (hNz : h.tag ≠ 0#u64)
    (step : NetStreamReleaseStep driver tcp udp h before after) :
    sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp h = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp after.sockets.tcp h = ok (.Err ()) := by
  cases step with
  | gracefulCloseRelease _ _ hRel _ _ =>
    have p := socketSet_release_tcp_invalidates_handle entriesLaw hNz hRel
    exact ⟨p.2.2.2.1, p.2.2.2.2⟩
  | gracefulRelease hRel _ _ =>
    have p := socketSet_release_tcp_invalidates_handle entriesLaw hNz hRel
    exact ⟨p.2.2.2.1, p.2.2.2.2⟩
  | immediateAbort hRem _ _ =>
    have p := socketSet_remove_tcp_invalidates_handle entriesLaw hNz hRem
    exact ⟨p.2.2.2.1, p.2.2.2.2.1⟩

theorem NetStreamReleaseStep.toTcpSixFitSequence {deviceMtu : U32}
    {h : sockets.TcpHandle} {before after : State}
    (step : NetStreamReleaseStep driver tcp udp h before after) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu before after := by
  cases step with
  | gracefulCloseRelease hClose hMid hRel hIface hDev =>
    exact .cons (.close h (.Ok ()) _ hClose (by rw [hMid]) (by rw [hMid]) (by rw [hMid])) <|
      .cons (.release_tcp h (.Ok ()) hRel hIface hDev) <| .nil _
  | gracefulRelease hRel hIface hDev =>
    exact .cons (.release_tcp h (.Ok ()) hRel hIface hDev) (.nil _)
  | immediateAbort hRem hIface hDev =>
    exact .cons (.remove_tcp h (.Ok ()) hRem hIface hDev) (.nil _)

theorem NetStreamReleaseStep.toMixedLifecycleSequence {deviceMtu : U32}
    {h : sockets.TcpHandle} {before after : State}
    (step : NetStreamReleaseStep driver tcp udp h before after) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu before after := by
  cases step with
  | gracefulCloseRelease hClose hMid hRel hIface hDev =>
    exact .cons (.close h (.Ok ()) _ hClose (by rw [hMid]) (by rw [hMid]) (by rw [hMid])) <|
      .cons (.release_tcp h (.Ok ()) hRel hIface hDev) <| .nil _
  | gracefulRelease hRel hIface hDev =>
    exact .cons (.release_tcp h (.Ok ()) hRel hIface hDev) (.nil _)
  | immediateAbort hRem hIface hDev =>
    exact .cons (.remove_tcp h (.Ok ()) hRem hIface hDev) (.nil _)

/-- Exact translated `FictionetStack` listener close step corresponding to
`Net::close(listener)` (`net/src/net/handles.rs:102–107`). -/
inductive NetListenerCloseStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    sockets.listener.Listening → State → State → Prop where
  | armed {listener : sockets.listener.Listening} {before after : State} {h : sockets.TcpHandle}
      (hRow : listener.row = some h)
      (hRem : sockets.SocketSet.remove_tcp tcp udp before.sockets h = ok (.Ok (), after.sockets))
      (hIface : after.ifaceState = before.ifaceState) (hDev : after.dev = before.dev) :
      NetListenerCloseStep driver tcp udp listener before after
  | unarmed {listener : sockets.listener.Listening} {before : State}
      (hRow : listener.row = none) :
      NetListenerCloseStep driver tcp udp listener before before

theorem NetListenerCloseStep.toTcpSixFitSequence {deviceMtu : U32}
    {l : sockets.listener.Listening} {before after : State}
    (step : NetListenerCloseStep driver tcp udp l before after) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu before after := by
  cases step with
  | armed _ hRem hIface hDev => exact .cons (.remove_tcp _ (.Ok ()) hRem hIface hDev) (.nil _)
  | unarmed _ => exact .nil _

theorem NetListenerCloseStep.toMixedLifecycleSequence {deviceMtu : U32}
    {l : sockets.listener.Listening} {before after : State}
    (step : NetListenerCloseStep driver tcp udp l before after) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu before after := by
  cases step with
  | armed _ hRem hIface hDev => exact .cons (.remove_tcp _ (.Ok ()) hRem hIface hDev) (.nil _)
  | unarmed _ => exact .nil _

/-- Same-slot reuse step allocating a fresh handle `hReuse` on the exact row
index `hOld.row` previously held by the released stream `hOld` — either via
direct `SocketSet.add_tcp` or via `accept` rearming an unarmed listener
(`listen_fresh` on a listener left without a row by a handover). -/
inductive NetSameSlotReuseStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (hOld : sockets.TcpHandle) (gOld : U32) :
    sockets.listener.Listening → State → sockets.listener.Listening → State → sockets.TcpHandle → Prop where
  | directAdd {l : sockets.listener.Listening} {before after : State} {hReuse : sockets.TcpHandle}
      {es : Slice sockets.TcpEntry}
      (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
      (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp before.sockets.tcp = ok r → r.val ≤ U32.max)
      (hOldTag : sockets.tag_of before.sockets.tcp.set gOld = ok hOld.tag)
      (hGenPres : ∀ e, es[UScalar.cast .Usize hOld.row]? = some e → e.generation = gOld)
      (hAdd : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (.Ok hReuse, after.sockets))
      (hIface : after.ifaceState = before.ifaceState) (hDev : after.dev = before.dev)
      (hSameRow : hReuse.row = hOld.row) :
      NetSameSlotReuseStep driver tcp udp hOld gOld l before l after hReuse
  | unarmedRearm {l : sockets.listener.Listening} {before st1 st2 after : State}
      {hReuse : sockets.TcpHandle} {es : Slice sockets.TcpEntry}
      {tsOpts tsListen : TcpSocks}
      (hRowNone : l.row = none)
      (hLeft : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst
        before.sockets.tcp.host = ok true)
      (hRef : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
      (hRowsLe : ∀ r, sockets.tcp.TcpSockets.rows tcp before.sockets.tcp = ok r → r.val ≤ U32.max)
      (hOldTag : sockets.tag_of before.sockets.tcp.set gOld = ok hOld.tag)
      (hGenPres : ∀ e, es[UScalar.cast .Usize hOld.row]? = some e → e.generation = gOld)
      (hAdd : sockets.SocketSet.add_tcp tcp udp before.sockets = ok (.Ok hReuse, st1.sockets))
      (hSt1 : st1.ifaceState = before.ifaceState ∧ st1.dev = before.dev)
      (hOpts : sockets.tcp.TcpSockets.set_options tcp st1.sockets.tcp hReuse l.options =
        ok (.Ok (), tsOpts))
      (hSt2 : st2 = { st1 with sockets := { st1.sockets with tcp := tsOpts } })
      (hListen : sockets.tcp_calls.TcpSockets.listen tcp st2.sockets.tcp hReuse l.«local» =
        ok (.Ok (), tsListen))
      (hAfter : after = { st2 with sockets := { st2.sockets with tcp := tsListen } })
      (hSameRow : hReuse.row = hOld.row) :
      NetSameSlotReuseStep driver tcp udp hOld gOld l before { l with row := some hReuse } after hReuse

/-- Same-slot reuse guarantees: `hReuse.row = hOld.row`, `hReuse.tag ≠ hOld.tag`,
`hReuse ≠ hOld`, the new handle resolves via `row_of`, AND the prior handle
`hOld` is still rejected by both `row_of` and `status` after reuse! -/
theorem NetSameSlotReuseStep.fresh_and_stale_rejected
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {hOld hReuse : sockets.TcpHandle} {gOld : U32}
    {l l' : sockets.listener.Listening} {before after : State}
    (step : NetSameSlotReuseStep driver tcp udp hOld gOld l before l' after hReuse) :
    hReuse.row = hOld.row ∧
    hReuse.tag ≠ hOld.tag ∧
    hReuse ≠ hOld ∧
    sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp hReuse = ok (.Ok (UScalar.cast .Usize hReuse.row)) ∧
    sockets.tcp.TcpSockets.row_of tcp after.sockets.tcp hOld = ok (.Err ()) ∧
    sockets.tcp.TcpSockets.status tcp after.sockets.tcp hOld = ok (.Err ()) := by
  cases step with
  | directAdd hRef hRowsLe hOldTag hGenPres hAdd _ _ hSameRow =>
    have p := socketSet_add_tcp_same_slot_reuse_fresh entriesLaw hRef hRowsLe hOldTag hGenPres hAdd hSameRow
    exact ⟨hSameRow, p⟩
  | unarmedRearm _ _ hRef hRowsLe hOldTag hGenPres hAdd _ hOpts hSt2 hListen hAfter hSameRow =>
    have ⟨hTagNe, hNe, hRowNew1, hOldErr1, _⟩ :=
      socketSet_add_tcp_same_slot_reuse_fresh entriesLaw hRef hRowsLe hOldTag hGenPres hAdd hSameRow
    have ⟨_, _, hM1⟩ := tcpSockets_set_options_metaEq entriesLaw hOpts
    rw [hSt2] at hListen
    have ⟨_, _, hM2⟩ := tcpSockets_listen_metaEq entriesLaw hListen
    have hRowNew3 := tcpSockets_row_of_of_entriesMetaEq hM2 (tcpSockets_row_of_of_entriesMetaEq hM1 hRowNew1)
    have hOldErr3 := tcpSockets_row_of_of_entriesMetaEq hM2 (tcpSockets_row_of_of_entriesMetaEq hM1 hOldErr1)
    rw [hAfter, hSt2]; dsimp only
    exact ⟨hSameRow, hTagNe, hNe, hRowNew3, hOldErr3, tcpSockets_status_err_of_row_of_err hOldErr3⟩

theorem NetSameSlotReuseStep.toTcpSixFitSequence {deviceMtu : U32}
    {hOld hReuse : sockets.TcpHandle} {gOld : U32}
    {l l' : sockets.listener.Listening} {before after : State}
    (step : NetSameSlotReuseStep driver tcp udp hOld gOld l before l' after hReuse) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu before after := by
  cases step with
  | directAdd _ _ _ _ hAdd hIface hDev _ =>
    exact .cons (.add_tcp (.Ok hReuse) hAdd hIface hDev) (.nil _)
  | unarmedRearm hRowNone hLeft _ _ _ _ hAdd hSt1 hOpts hSt2 hListen hAfter _ =>
    subst hAfter hSt2
    have run := accept_unarmed hRowNone (listen_fresh_rearmed hLeft hAdd hOpts hListen) (.of_taken hOpts hListen)
    exact accept_toTcpSixFit hSt1 run

theorem NetSameSlotReuseStep.toMixedLifecycleSequence {deviceMtu : U32}
    {hOld hReuse : sockets.TcpHandle} {gOld : U32}
    {l l' : sockets.listener.Listening} {before after : State}
    (step : NetSameSlotReuseStep driver tcp udp hOld gOld l before l' after hReuse) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu before after := by
  cases step with
  | directAdd _ _ _ _ hAdd hIface hDev _ =>
    exact .cons (.add_tcp (.Ok hReuse) hAdd hIface hDev) (.nil _)
  | unarmedRearm hRowNone hLeft _ _ _ _ hAdd hSt1 hOpts hSt2 hListen hAfter _ =>
    subst hAfter hSt2
    have run := accept_unarmed hRowNone (listen_fresh_rearmed hLeft hAdd hOpts hListen) (.of_taken hOpts hListen)
    exact accept_toMixedLifecycle hSt1 run

/-- End-to-end TCP listener handoff → exact echo → release → same-slot reuse
trace over `PublicTcpSixFitSequence`, keeping the listener's configured
`(local, options)` and the exact accepted identity `hAccepted` across
every stage. -/
structure NetListenerEchoReleaseReuseTrace
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (start out : State) where
  stOpen : State
  stPreAccept : State
  stAccepted : State
  stEchoed : State
  stAfterEchoPoll : State
  stReleased : State
  stPreReuse : State
  stReused : State
  stPreFinal : State
  listener0 : sockets.listener.Listening
  listener1 : sockets.listener.Listening
  listener2 : sockets.listener.Listening
  hAccepted : sockets.TcpHandle
  gAccepted : U32
  hReuse : sockets.TcpHandle
  tEcho : time.Instant
  ansEcho : iface.PollResult
  tFinal : time.Instant
  ansFinal : iface.PollResult
  hOpen : NetListenerOpenStep driver tcp udp start stOpen listener0
  hPreAccept : PublicTcpSixFitSequence driver tcp udp deviceMtu stOpen stPreAccept
  hAccNz : hAccepted.tag ≠ 0#u64
  hAccept : sockets.listener.SocketSet.accept tcp udp stPreAccept.sockets listener0 =
    ok (.Ok (some hAccepted), stAccepted.sockets, listener1)
  same : stAccepted.ifaceState = stPreAccept.ifaceState ∧ stAccepted.dev = stPreAccept.dev
  hEcho : NetExactEchoStep driver tcp udp hAccepted stAccepted stEchoed
  hPollEcho : iface.InterfaceOf.poll driver tcp udp stEchoed.ifaceState tEcho
    stEchoed.dev stEchoed.sockets = ok (ansEcho, stAfterEchoPoll.toTuple)
  hRelease : NetStreamReleaseStep driver tcp udp hAccepted stAfterEchoPoll stReleased
  hSettle : PublicTcpSixFitSequence driver tcp udp deviceMtu stReleased stPreReuse
  hReuseStep : NetSameSlotReuseStep driver tcp udp hAccepted gAccepted
    listener1 stPreReuse listener2 stReused hReuse
  hCloseListener : NetListenerCloseStep driver tcp udp listener2 stReused stPreFinal
  hPollFinal : iface.InterfaceOf.poll driver tcp udp stPreFinal.ifaceState tFinal
    stPreFinal.dev stPreFinal.sockets = ok (ansFinal, out.toTuple)

theorem NetListenerEchoReleaseReuseTrace.toPrefixSequence {deviceMtu : U32} {start out : State}
    (tr : NetListenerEchoReleaseReuseTrace driver tcp udp deviceMtu start out) :
    PublicTcpSixFitSequence driver tcp udp deviceMtu start tr.stPreFinal :=
  tr.hOpen.toTcpSixFitSequence.append <|
  tr.hPreAccept.append <|
  (accept_toTcpSixFit tr.same tr.hAccept).append <|
  tr.hEcho.toTcpSixFitSequence.append <|
  .cons (.poll tr.tEcho tr.ansEcho tr.hPollEcho) <|
  tr.hRelease.toTcpSixFitSequence.append <|
  tr.hSettle.append <|
  tr.hReuseStep.toTcpSixFitSequence.append <|
  tr.hCloseListener.toTcpSixFitSequence

/-- End-to-end mixed TCP + UDP listener handoff → exact echo → release →
same-slot reuse trace over `PublicMixedLifecycleSequence` (admitting live UDP
rows `count > 0` alongside the TCP listener and accepted connection). -/
structure NetListenerMixedEchoReleaseReuseTrace
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) (start out : State) where
  stOpen : State
  stPreAccept : State
  stAccepted : State
  stEchoed : State
  stAfterEchoPoll : State
  stReleased : State
  stPreReuse : State
  stReused : State
  stPreFinal : State
  listener0 : sockets.listener.Listening
  listener1 : sockets.listener.Listening
  listener2 : sockets.listener.Listening
  hAccepted : sockets.TcpHandle
  gAccepted : U32
  hReuse : sockets.TcpHandle
  tEcho : time.Instant
  ansEcho : iface.PollResult
  tFinal : time.Instant
  ansFinal : iface.PollResult
  hOpen : NetListenerOpenStep driver tcp udp start stOpen listener0
  hPreAccept : PublicMixedLifecycleSequence driver tcp udp deviceMtu stOpen stPreAccept
  hAccNz : hAccepted.tag ≠ 0#u64
  hAccept : sockets.listener.SocketSet.accept tcp udp stPreAccept.sockets listener0 =
    ok (.Ok (some hAccepted), stAccepted.sockets, listener1)
  same : stAccepted.ifaceState = stPreAccept.ifaceState ∧ stAccepted.dev = stPreAccept.dev
  hEcho : NetExactEchoStep driver tcp udp hAccepted stAccepted stEchoed
  hPollEcho : iface.InterfaceOf.poll driver tcp udp stEchoed.ifaceState tEcho
    stEchoed.dev stEchoed.sockets = ok (ansEcho, stAfterEchoPoll.toTuple)
  hRelease : NetStreamReleaseStep driver tcp udp hAccepted stAfterEchoPoll stReleased
  hSettle : PublicMixedLifecycleSequence driver tcp udp deviceMtu stReleased stPreReuse
  hReuseStep : NetSameSlotReuseStep driver tcp udp hAccepted gAccepted
    listener1 stPreReuse listener2 stReused hReuse
  hCloseListener : NetListenerCloseStep driver tcp udp listener2 stReused stPreFinal
  hPollFinal : iface.InterfaceOf.poll driver tcp udp stPreFinal.ifaceState tFinal
    stPreFinal.dev stPreFinal.sockets = ok (ansFinal, out.toTuple)

theorem NetListenerMixedEchoReleaseReuseTrace.toPrefixSequence {deviceMtu : U32} {start out : State}
    (tr : NetListenerMixedEchoReleaseReuseTrace driver tcp udp deviceMtu start out) :
    PublicMixedLifecycleSequence driver tcp udp deviceMtu start tr.stPreFinal :=
  tr.hOpen.toMixedLifecycleSequence.append <|
  tr.hPreAccept.append <|
  (accept_toMixedLifecycle tr.same tr.hAccept).append <|
  tr.hEcho.toMixedLifecycleSequence.append <|
  .cons (.poll tr.tEcho tr.ansEcho tr.hPollEcho) <|
  tr.hRelease.toMixedLifecycleSequence.append <|
  tr.hSettle.append <|
  tr.hReuseStep.toMixedLifecycleSequence.append <|
  tr.hCloseListener.toMixedLifecycleSequence

end NetListenerEchoReuse

#print axioms NetExactEchoStep.toTcpSixFitSequence
#print axioms NetExactEchoStep.toMixedLifecycleSequence
#print axioms NetStreamReleaseStep.invalidates_handle
#print axioms NetSameSlotReuseStep.fresh_and_stale_rejected
#print axioms NetListenerEchoReleaseReuseTrace.toPrefixSequence
#print axioms NetListenerMixedEchoReleaseReuseTrace.toPrefixSequence

end StackGlue.Poll
