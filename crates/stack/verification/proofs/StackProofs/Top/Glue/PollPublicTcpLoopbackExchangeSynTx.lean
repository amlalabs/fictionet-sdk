import TcpLayer.Lemmas.Flight.NoText
import StackProofs.Top.Glue.PollPublicTcpLoopbackWaitKept
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeThreeSchedule
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.FullHeaderLen
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.BeginSyn
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Output.SentKarn
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult

/-! # Bare-IP loopback TCP SYN prepare, emit, and post-SYN quiet step

Proves the concrete TCP layer transitions for the first bare-IP loopback poll:
1. `Tcp.prepare` skips the quiet listening server row (`row 0`) and selects
   the active client row (`row 1`), seating its deterministic ISN and preparing
   a 32-byte SYN segment (`MSS = 1460`, `WS = 0`, `SACK-Permitted`, window `8192`).
2. `Tcp.emit` serializes the exact RFC SYN wire bytes into a 32-byte slice,
   advances the client row (`send.next = send.max = iss + 1`, `owes = false`,
   retransmit timer armed at `1000 ms`), and leaves both rows quiet at `now = 0`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk3 {α β γ δ : Type} {run : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} {target : Result δ}
    (first : run = ok (a, b, c)) (rest : f a b c = target) :
    (do let (x, y, z) ← run; f x y z) = target := by
  rw [first, Std.bind_ok]; exact rest

theorem loopback_choose_len_two (h h1 : AppVecTcpHost) (r0 r1 : LoopbackTcpRow)
    (hOwed : h.owed_len = 0#usize) (hDef : h.deferred_mask = 0#u8)
    (hRows : h.rows = loopbackTwoTcpRows r0 r1) (hTurn : h.turn = 0#usize)
    (hQ0 : Tcp.offer vecTcpMemory h 0#usize 0#u64 = ok (none, h))
    (o1 : Option Usize) (hQ1 : Tcp.offer vecTcpMemory h 1#usize 0#u64 = ok (o1, h1)) :
    Tcp.choose_len vecTcpMemory h 0#u64 =
      ok (o1, match o1 with | none => { h1 with prepared := .Nothing } | some _ => h1) := by
  have hClk0 : seq.clock_at 0#u64 = ok 0#u64 := by
    unfold seq.clock_at
    rw [ite_eq_left (by unfold seq.FAR core.num.U64.MAX U64.rMax; decide)]
  rw [TcpEffect.Tcp.choose_len_eq]
  apply thenOk hClk0
  rw [hOwed, hDef]
  rw [ite_eq_right (by decide : ¬ (((0#usize : Usize) > 0#usize) || (0#u8 != 0#u8)) = true)]
  apply thenOk (by rw [hRows]; exact loopback_row_count r0 r1)
  rw [ite_eq_left (by decide : (2#usize : Usize) > 0#usize)]
  apply thenOk (a := 0#usize) (by rw [hTurn, ite_eq_left (by decide)])
  rw [TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 h 2#usize 0#usize 0#usize
    (by decide) (by decide)]
  apply thenOk2 hQ0
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  apply thenOk (a := 1#usize) (by rw [ite_eq_right (by decide)])
  rw [ite_eq_right (by decide : ¬ (1#usize : Usize) = 0#usize)]
  rw [TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 h 2#usize 0#usize 1#usize
    (by decide) (by decide)]
  apply thenOk2 hQ1
  cases o1 with
  | none =>
    apply thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
    apply thenOk (a := 0#usize) (by rw [ite_eq_left rfl])
    rw [ite_eq_left rfl]
  | some _ => rfl

/-- Deterministic native row calls common to both SYN scheduler capacities. -/
structure LoopbackClientSynTxRun (source seated after : LoopbackTcpRow)
    (key : Array U8 32#usize) (micros : U64) (iss : U64) (built : output.Built) : Prop where
  seat : seat_syn_iss bRef bMut eRef eMut source key micros 0#u64 = ok seated
  seatedIss : seated.incarnation.send.iss = iss
  plan : built = {
    plan := { seq := iss, text := 0#u64, flags := arrive.SYN }
    header := 32#usize
    window := 8192#u16 }
  sent : output.Conn.sent bRef bMut eRef eMut seated built 0#u64 = ok after

/-- Result bundle for the concrete bare-IP loopback TCP SYN prepare, emit, and
post-SYN quiet check at `now = 0`. -/
structure BareIpLoopbackSynTxOutcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) where
  iss32 : U32
  iss64 : U64
  next64 : U64
  rowSeated : LoopbackTcpRow
  rowAfter : LoopbackTcpRow
  hostPrep : AppVecTcpHost
  hostAfter : AppVecTcpHost
  synBuilt : output.Built
  issVal : iss64.val = seq.CYCLE.val + iss32.val
  nextVal : next64.val = iss64.val + 1
  prepareSyn :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory opened.ssConnect.tcp.host 0#u64 =
      ok (some { len := 32#usize, requested := loopbackSynIpSend, least := 0#usize }, hostPrep)
  hostPrepEq : hostPrep =
    { opened.ssConnect.tcp.host with
      rows := loopbackTwoTcpRows opened.listenRow rowSeated
      prepared := .Row 1#usize
      built := synBuilt }
  emitSyn : ∀ (out : Slice U8), out.length = 32 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
      out'.length = 32 ∧
      TcpSegmentRfc.tb out'.val =
        TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (loopbackSynSpec serverPort clientPort iss32)
  hostAfterEq : hostAfter =
    { opened.ssConnect.tcp.host with
      rows := loopbackTwoTcpRows opened.listenRow rowAfter
      turn := 0#usize
      prepared := .Nothing
      built := synBuilt }
  afterState : rowAfter.incarnation.state = .SynSent
  afterEnds : rowAfter.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := clientPort, remote_port := serverPort }
  afterIss : rowAfter.incarnation.send.iss = iss64
  afterUna : rowAfter.incarnation.send.una = iss64
  afterNext : rowAfter.incarnation.send.next = next64
  afterMax : rowAfter.incarnation.send.max = next64
  afterOwes : rowAfter.owes = false
  afterWake : rowAfter.incarnation.timers.wake = 1000#u64
  afterTwAtFar : rowAfter.incarnation.tw_at_far = false
  afterReset : rowAfter.reset = .None
  afterReportsPending : rowAfter.reports.pending = false
  prepareQuiet :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter)
  rowRun : LoopbackClientSynTxRun opened.synSentRow rowSeated rowAfter tcpKey opened.ssConnect.tcp.host.micros iss64
      synBuilt


/-- Physical TCP rows with the optional closed slot carried through both writes. -/
def loopbackSynTable (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    alloc.vec.Vec LoopbackTcpRow :=
  match extra with
  | none => loopbackTwoTcpRows server client
  | some spare => loopbackThreeTcpRows server client spare

/-- Native successor of TCP slot 1 with either supported table capacity. -/
def loopbackSynNextTurn (extra : Option LoopbackTcpRow) : Usize :=
  match extra with
  | none => 0#usize
  | some _ => 2#usize

private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem loopback_syn_table_count (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    tcpRows.count (loopbackSynTable server client extra) =
      ok (if extra.isSome then 3#usize else 2#usize) := by
  change (do
    let table ← (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref
      (loopbackSynTable server client extra)
    ok table.len) = _
  exact thenOk (a := (loopbackSynTable server client extra).slice) rfl
    (by cases extra <;> rfl)

private theorem syn_table_get0 (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    (loopbackSynTable server client extra).slice.val[(0#usize).val]? = some server := by
  cases extra <;> rfl

private theorem syn_table_get1 (server client : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    (loopbackSynTable server client extra).slice.val[(1#usize).val]? = some client := by
  cases extra <;> rfl

private theorem syn_table_write0 (server client next : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    alloc.vec.Vec.mk ((loopbackSynTable server client extra).slice.set_opt 0#usize (some next)) =
      loopbackSynTable next client extra := by
  cases extra <;> rfl

private theorem syn_table_write1 (server client next : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    alloc.vec.Vec.mk ((loopbackSynTable server client extra).slice.set_opt 1#usize (some next)) =
      loopbackSynTable server next extra := by
  cases extra <;> rfl

/-- Exact lower TCP SYN outcome with native capacity reflected in the returned
scheduler turn. -/
structure BareIpLoopbackNativeSynTxOutcome
    (host : AppVecTcpHost) (listenRow : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (serverPort clientPort : U16) where
  iss32 : U32
  iss64 : U64
  next64 : U64
  rowSeated : LoopbackTcpRow
  rowAfter : LoopbackTcpRow
  hostPrep : AppVecTcpHost
  hostAfter : AppVecTcpHost
  synBuilt : output.Built
  issVal : iss64.val = seq.CYCLE.val + iss32.val
  nextVal : next64.val = iss64.val + 1
  prepareSyn :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory host 0#u64 =
      ok (some { len := 32#usize, requested := loopbackSynIpSend, least := 0#usize }, hostPrep)
  hostPrepEq : hostPrep =
    { host with
      rows := loopbackSynTable listenRow rowSeated extra
      prepared := .Row 1#usize
      built := synBuilt }
  emitSyn : ∀ (out : Slice U8), out.length = 32 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
      out'.length = 32 ∧
      TcpSegmentRfc.tb out'.val =
        TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (loopbackSynSpec serverPort clientPort iss32)
  hostAfterEq : hostAfter =
    { host with
      rows := loopbackSynTable listenRow rowAfter extra
      turn := loopbackSynNextTurn extra
      prepared := .Nothing
      built := synBuilt }
  afterState : rowAfter.incarnation.state = .SynSent
  afterEnds : rowAfter.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := clientPort, remote_port := serverPort }
  afterIss : rowAfter.incarnation.send.iss = iss64
  afterUna : rowAfter.incarnation.send.una = iss64
  afterNext : rowAfter.incarnation.send.next = next64
  afterMax : rowAfter.incarnation.send.max = next64
  afterOwes : rowAfter.owes = false
  afterWake : rowAfter.incarnation.timers.wake = 1000#u64
  afterTwAtFar : rowAfter.incarnation.tw_at_far = false
  afterReset : rowAfter.reset = .None
  afterReportsPending : rowAfter.reports.pending = false
  prepareQuiet :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter)
  rowRun : ∃ source,
    host.rows = loopbackSynTable listenRow source extra ∧
    LoopbackClientSynTxRun source rowSeated rowAfter host.key host.micros iss64 synBuilt


/-- The native SYN transition uses the same row and wire argument for either
table capacity and proves the reached scheduler turn and immediate quiescence. -/
theorem bare_ip_loopback_native_syn_tx
    (host : AppVecTcpHost) (listenRow synSentRow : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (serverPort clientPort : U16) (tcpKey : Array U8 32#usize)
    (hostRows : host.rows = loopbackSynTable listenRow synSentRow extra)
    (hostClock : host.clock = 0#u64) (hostKey : host.key = tcpKey)
    (hostTurn : host.turn = 0#usize) (hostOwed : host.owed_len = 0#usize)
    (hostDeferred : host.deferred_mask = 0#u8)
    (hL : listenRow.incarnation.timers.wake = seq.FAR ∧ listenRow.owes = false)
    (hS : LoopbackSynSentReadyFields synSentRow serverPort clientPort)
    (hRx : LoopbackClientSynAckRowReady synSentRow)
    (spareQuiet : ∀ spare, extra = some spare →
      spare.incarnation.state = .Closed ∧ spare.owes = false ∧ spare.incarnation.timers.wake = seq.FAR) :
    ∃ tx : BareIpLoopbackNativeSynTxOutcome host listenRow extra serverPort clientPort,
      LoopbackClientSynAckRowReady tx.rowAfter := by
  obtain ⟨iss32, iss64, rowSeated, hSeat, hIssVal, hCycLe, hStartLt, -, -, hSeatedEq⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec bRef bMut eRef eMut synSentRow tcpKey host.micros 0#u64
  have hWireIss : seq.wire iss64 = ok iss32 := loopback_seq_wire_of_cycle_add iss32 iss64 hIssVal
  let synPlan : output.Plan := { seq := iss64, text := 0#u64, flags := arrive.SYN }
  let synBuilt : output.Built := { plan := synPlan, header := 32#usize, window := 8192#u16 }
  have hSeatedSC : rowSeated.incarnation.send_cold = synSentRow.incarnation.send_cold := by
    rw [hSeatedEq]; simp [hS.urgentActive]
  have hSeatedUrg : rowSeated.incarnation.send_cold.urgent_active = false := by
    rw [hSeatedSC]; exact hS.urgentActive
  have hSeatedNet : rowSeated.incarnation.ends.network =
      .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address := by
    rw [hSeatedEq, hS.ends]
  have hSeatedWin : output.Conn.window_field bRef bMut eRef eMut rowSeated arrive.SYN = ok 8192#u16 :=
    loopback_syn_row_window_8192 rowSeated arrive.SYN (by unfold arrive.SYN; decide)
      (by rw [hSeatedEq]; exact hS.recvBufStorage)
      (by rw [hSeatedEq]; exact hS.recvBufLen)
      (by rw [hSeatedEq]; exact hS.recvNext.trans hS.recvEdge.symm)
      (by rw [hSeatedEq, hS.recvEdge]; omega)
  have hSeatedOut : output.Conn.outgoing bRef bMut eRef eMut rowSeated synPlan 8192#u16 =
      ok (loopbackSynOutgoing serverPort clientPort iss32) :=
    loopback_syn_row_outgoing rowSeated serverPort clientPort iss32 iss64
      (by rw [hSeatedEq]; exact hS.ends) (by rw [hSeatedEq]; exact hS.stamps)
      (by rw [hSeatedEq]; exact hS.agreedEcn)
      (by rw [hSeatedEq, hS.ecn]; unfold conn.EcnState.OFF; rfl)
      hSeatedUrg (by rw [hSeatedEq]; exact hS.synTimestamp)
      (by rw [hSeatedSC]; exact hS.activeTsMode)
      (by rw [hSeatedEq]; exact hS.receiveShift) (by rw [hSeatedEq]; exact hS.receiveMss)
      hWireIss
  have hCast0 : UScalar.cast .Usize (0#u64 : U64) = 0#usize :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have hBuild : output.Conn.build bRef bMut eRef eMut rowSeated synPlan = ok (some synBuilt) := by
    refine (TcpEffect.build_effect bRef bMut eRef eMut rowSeated synPlan (some synBuilt)).mpr ?_
    refine .full_some hSeatedWin
      (by rw [TcpEffect.needs_full_header_val]; simp [synPlan, arrive.SYN])
      (by
        change output.Conn.full_header_len bRef bMut eRef eMut rowSeated synPlan 8192#u16
          (UScalar.cast .Usize 0#u64) = ok (some 32#usize)
        rw [hCast0]
        refine (TcpEffect.full_header_len_effect bRef bMut eRef eMut rowSeated synPlan 8192#u16
          0#usize (some 32#usize)).mpr ?_
        exact .mk hSeatedOut (by rw [hSeatedNet]; exact loopback_syn_header_len serverPort clientPort iss32))
  have hPlanRow : plan_row bRef bMut eRef eMut synSentRow tcpKey host.micros
      host.built 0#u64 = ok (1#u8, rowSeated, synBuilt) := by
    rw [TcpEffect.plan_row_eq, loopback_clock_kept hS.now, Std.bind_ok]
    have hUnsent : user.Conn.syn_unsent bRef bMut eRef eMut synSentRow = ok true := by
      unfold user.Conn.syn_unsent; rw [hS.state, hS.isn, hS.sendMax, hS.sendIss]; simp
    rw [hUnsent, Std.bind_ok, ite_eq_left rfl, hSeat, Std.bind_ok]
    have hPlan : output.Conn.plan bRef bMut eRef eMut rowSeated = ok (.Segment synPlan) := by
      refine (TcpEffect.plan_effect bRef bMut eRef eMut rowSeated (.Segment synPlan)).mpr ?_
      refine .syn (by rw [hSeatedEq]; exact hS.state)
        (TcpEffect.plan_syn_at_iss bRef bMut eRef eMut arrive.SYN (by rw [hSeatedEq]))
        (by
          unfold output.segment_or_nothing
          have hIssSeated : rowSeated.incarnation.send.iss = iss64 := by rw [hSeatedEq]
          rw [hIssSeated])
    rw [loopback_wait_kept (by rw [hSeatedEq]; exact hS.sendBufLen)
      (.inr (TcpEffect.finUnsent_none _ (by rw [hSeatedEq]; exact hS.sendFin))), Std.bind_ok, hPlan, Std.bind_ok]
    simp only [synPlan, show ¬ ((0#u64 : U64) > 0#u64) by decide,
      show ¬ (iss64 < rowSeated.incarnation.send.max) by rw [hSeatedEq]; exact lt_irrefl _,
      ↓reduceIte]
    rw [hBuild, Std.bind_ok]
  let hostPrep : AppVecTcpHost :=
    { host with
      rows := loopbackSynTable listenRow rowSeated extra
      prepared := .Row 1#usize
      built := synBuilt }
  have hRow0Quiet : Tcp.offer vecTcpMemory host 0#usize 0#u64 = ok (none, host) :=
    loopback_tcp_row_prepare_quiet_at host listenRow 0#usize
      (by rw [hostRows]; exact syn_table_get0 _ _ _)
      (by rw [hostRows]; exact syn_table_write0 _ _ _ _) hostClock
      (by rw [hL.1]; unfold seq.FAR; decide) hL.2
  have hRow1Syn : Tcp.offer vecTcpMemory host 1#usize 0#u64 =
      ok (some 32#usize, hostPrep) := by
    rw [TcpEffect.Tcp.offer_eq, hostRows, loopback_vec_row_mut,
      Std.bind_ok, Std.uncurry_apply_pair]
    have hGet1 : ((loopbackSynTable listenRow synSentRow extra).slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some synSentRow := syn_table_get1 _ _ _
    rw [hGet1]; dsimp only
    have hWakeOff : TcpLayerTier1.offerWakeActive synSentRow = false := by
      unfold TcpLayerTier1.offerWakeActive
      rw [hS.timers, hS.twAtFar]; unfold conn.Timers.NONE; simp
    rw [hWakeOff]
    simp only [Bool.false_eq_true, ↓reduceIte, hostClock, hostKey,
      show ¬ ((0#u64 : U64) > 0#u64) by decide, Std.bind_ok, Std.uncurry_apply_pair]
    have hOwesReset : synSentRow.owes = true ∧ synSentRow.reset = conn.Reset.None :=
      ⟨hS.owes, hS.reset⟩
    rw [hOwesReset.1, hOwesReset.2]
    simp only [↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
    have hEta : ({ synSentRow with owes := true, reset := conn.Reset.None } : LoopbackTcpRow) =
        synSentRow := by rw [← hS.owes, ← hS.reset]
    rw [hEta]
    apply thenOk3 hPlanRow
    have hNotAgain : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
    have hLenBuilt : output.Built.length synBuilt = ok 32#usize := by
      unfold output.Built.length
      simp only [synBuilt, synPlan, lift, Std.bind_ok, hCast0]
      exact StackDifftest.usize_add_eq 32#usize 0#usize 32#usize rfl
    apply thenOk3 (a := synBuilt) (b := rowSeated) (c := 1#u8) (by
      rw [ite_eq_right (by intro h; exact hNotAgain h)])
    rw [ite_eq_right (by decide : ¬ ((1#u8 : U8) != 1#u8) = true)]
    apply thenOk hLenBuilt
    have hSet1 : alloc.vec.Vec.mk ((loopbackSynTable listenRow synSentRow extra).slice.set_opt
        1#usize (some rowSeated)) = loopbackSynTable listenRow rowSeated extra := syn_table_write1 _ _ _ _
    rw [hSet1]; congr 1; simp [hostPrep, hostClock, hostKey]
  have hPrep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory host 0#u64 =
      ok (some { len := 32#usize, requested := loopbackSynIpSend, least := 0#usize }, hostPrep) := by
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose : Tcp.choose_len vecTcpMemory host 0#u64 = ok (some 32#usize, hostPrep) := by
      cases extra with
      | none =>
        exact loopback_choose_len_two host hostPrep listenRow synSentRow hostOwed hostDeferred
          hostRows hostTurn hRow0Quiet (some 32#usize) hRow1Syn
      | some spare =>
        exact loopback_three_choose_client_from_zero host hostPrep listenRow synSentRow spare
          hostRows hostOwed hostDeferred hostTurn 32#usize hRow0Quiet hRow1Syn
    apply thenOk2 hChoose
    dsimp only [hostPrep]
    apply thenOk (loopback_vec_row (loopbackSynTable listenRow rowSeated extra) 1#usize)
    have hGet1S : ((loopbackSynTable listenRow rowSeated extra).slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some rowSeated := syn_table_get1 _ _ _
    rw [hGet1S]
    apply thenOk (a := (rowSeated.incarnation.cold_mask &&& conn.COLD_TX)) rfl
    have hColdClear : (rowSeated.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
      rw [hSeatedEq]; exact hS.coldTxClear
    rw [hColdClear]
    apply thenOk2 (a := synBuilt) (b := (0#u8, none)) (by rw [ite_eq_right (by decide)])
    rw [hSeatedNet]
    apply thenOk (loopback_send_of_with_syn)
    rfl
  obtain ⟨next64, hNextAdd, hNextVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := iss64) (y := 1#u64) (by
      have h1 : (1#u64 : U64).val = 1 := rfl
      have hLim : seq.LIMIT.val ≤ U64.max := by unfold seq.LIMIT; scalar_tac
      omega))
  let cleared : LoopbackTcpRow := { rowSeated with incarnation.wait_v6 := 0#u128 }
  have hEndRun (again : Bool) : TcpEffect.SentEndRun bRef bMut eRef eMut cleared synPlan 32#usize false
      again cleared iss64 next64 := by
    have hTxt0 : (iss64 + 0#u64 : Result U64) = ok iss64 := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := iss64) (y := 0#u64) (by scalar_tac))
      rwa [show v = iss64 from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hEnd0 : (next64 + 0#u64 : Result U64) = ok next64 := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := next64) (y := 0#u64) (by scalar_tac))
      rwa [show v = next64 from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hHasSyn : TcpEffect.sentHasSyn synPlan = 1#u64 := by
      unfold TcpEffect.sentHasSyn TcpEffect.sentSynFin; dsimp only [synPlan]; unfold arrive.SYN arrive.FIN; decide
    have hHasFin : TcpEffect.sentHasFin synPlan = 0#u64 := by
      unfold TcpEffect.sentHasFin TcpEffect.sentSynFin; dsimp only [synPlan]; unfold arrive.SYN arrive.FIN; decide
    exact .syn_only (by unfold TcpEffect.sentSynFin; dsimp only [synPlan]; unfold arrive.SYN arrive.FIN; decide)
      hHasFin hTxt0 (by rw [hHasSyn]; exact hNextAdd) (by rw [hHasFin]; exact hEnd0)
  have hKarn : output.Conn.sent_karn bRef bMut eRef eMut cleared iss64 next64
      rowSeated.incarnation.send.max 0#u64 =
      ok { cleared with incarnation := { cleared.incarnation with
        karn := { cleared.incarnation.karn with
          seq := next64, sent_at := 0#u64, active := true } } } :=
    TcpEffect.sent_karn_arm_any bRef bMut eRef eMut cleared iss64 next64
      rowSeated.incarnation.send.max 0#u64 (by rw [hSeatedEq])
      (by change rowSeated.incarnation.karn.active = false; rw [hSeatedEq]; exact hS.karnActive)
  let self4 : LoopbackTcpRow := { cleared with incarnation := { cleared.incarnation with
    karn := { cleared.incarnation.karn with
          seq := next64, sent_at := 0#u64, active := true } } }
  let self5 : LoopbackTcpRow := TcpEffect.sentWithSend self4 synPlan next64 self4.flight
  have hRto : conn.Conn.rto_ms bRef bMut eRef eMut self5 = ok 1000#u64 := by
    rw [TcpEffect.rto_ms_eq]; congr 1
    apply UScalar.eq_of_val_eq
    rw [TcpEffect.rtoMs_val]
    have hRtoV : self5.incarnation.rtt.rto = 1000#u128 := by
      change rowSeated.incarnation.rtt.rto = _; rw [hSeatedEq]; exact hS.rttRto
    rw [hRtoV, seq.FAR_val]; decide
  have hNextNe : next64 ≠ iss64 := by
    intro hEq; have h1 : (1#u64 : U64).val = 1 := rfl; have := congrArg UScalar.val hEq; omega
  have hNextGt : next64 > iss64 := by
    have h1 : (1#u64 : U64).val = 1 := rfl; change iss64.val < next64.val; omega
  have hRetFar : self5.incarnation.timers.retransmit = seq.FAR := by
    change rowSeated.incarnation.timers.retransmit = _; rw [hSeatedEq, hS.timers]; unfold conn.Timers.NONE; rfl
  have hEcnHoldOff : self5.incarnation.ecn.timer_hold = false := by
    change rowSeated.incarnation.ecn.timer_hold = _; rw [hSeatedEq, hS.ecn]; unfold conn.EcnState.OFF; rfl
  have hNeedsRetrans : TcpEffect.sentNeedsRetrans rowSeated self5 synPlan next64 = true := by
    unfold TcpEffect.sentNeedsRetrans
    simp [synPlan, hNextNe, hRetFar]
  let self6 : LoopbackTcpRow :=
    TcpEffect.sentArmRow rowSeated self5 self5 synPlan next64 0#u64 1000#u64 false
  let tc2 : Bool :=
    (TcpEffect.sentArmFields rowSeated self5 self5 synPlan next64 0#u64 1000#u64 false).timerChanged
  have hTc2 : tc2 = true := by
    change (TcpEffect.sentArmFields rowSeated self5 self5 synPlan next64 0#u64 1000#u64 false).timerChanged = true
    unfold TcpEffect.sentArmFields
    simp [synPlan, hNextNe, hRetFar, hEcnHoldOff]
  have hUnsent0 : conn.Conn.unsent bRef bMut eRef eMut self6 = ok 0#u64 := by
    unfold conn.Conn.unsent
    have hBuf0 : self6.send_buffer.len = 0#usize := by
      change rowSeated.send_buffer.len = _; rw [hSeatedEq]; exact hS.sendBufLen
    have hCastU64 : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    rw [hBuf0, TcpEffect.sub0_eq, Std.bind_ok, hCastU64, lift, Std.bind_ok, TcpEffect.sub0_eq]
    congr 1; exact UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_sub_val]
      have h0 : (0#u64 : U64).val = 0 := rfl
      omega)
  have hNoPersist : TcpEffect.sentNeedsPersistArm self6 0#u64 = false := by
    refine TcpEffect.sentNeedsPersistArm_of_done (TcpEffect.finUnsent_none _ ?_)
    change rowSeated.incarnation.send.fin = _; rw [hSeatedEq]; exact hS.sendFin
  let self8 : LoopbackTcpRow :=
    { self6 with incarnation := { self6.incarnation with
      timers := { self6.incarnation.timers with persist := TcpEffect.sentPersistNoArm self6 0#u64 } } }
  obtain ⟨wake64, hSettleEq, hWakeVal⟩ := TcpEffect.settle_exists self8.incarnation.timers
  have hWake1000 : wake64 = 1000#u64 := by
    apply UScalar.eq_of_val_eq
    have hRet1000 : self8.incarnation.timers.retransmit = 1000#u64 := by
      change (TcpEffect.sentArmFields rowSeated self5 self5 synPlan next64 0#u64 1000#u64 false).retransAt = 1000#u64
      unfold TcpEffect.sentArmFields
      have hSat1000 : core.num.U64.saturating_add 0#u64 1000#u64 = 1000#u64 :=
        UScalar.eq_of_val_eq (by
          rw [Library.u64_saturating_add_val]
          have h0 : (0#u64 : U64).val = 0 := rfl
          have h1000 : (1000#u64 : U64).val = 1000 := rfl
          have hMax : U64.max = 18446744073709551615 := by scalar_tac
          omega)
      simp [synPlan, hNextNe, hRetFar, hEcnHoldOff, hSat1000]
    have hAckFar : self8.incarnation.timers.ack = seq.FAR := by
      change rowSeated.incarnation.timers.ack = _; rw [hSeatedEq, hS.timers]; unfold conn.Timers.NONE; rfl
    have hTwFar : self8.incarnation.timers.time_wait = seq.FAR := by
      change rowSeated.incarnation.timers.time_wait = _; rw [hSeatedEq, hS.timers]; unfold conn.Timers.NONE; rfl
    have hIdleFar : self8.incarnation.timers.idle = seq.FAR := by
      change rowSeated.incarnation.timers.idle = _; rw [hSeatedEq, hS.timers]; unfold conn.Timers.NONE; rfl
    have hPersFar0 : self6.incarnation.timers.persist = seq.FAR := by
      change rowSeated.incarnation.timers.persist = _; rw [hSeatedEq, hS.timers]; unfold conn.Timers.NONE; rfl
    have hPersFar : self8.incarnation.timers.persist = seq.FAR := by
      change TcpEffect.sentPersistNoArm self6 0#u64 = seq.FAR
      unfold TcpEffect.sentPersistNoArm; simp [hPersFar0]
    rw [hWakeVal, hRet1000, hAckFar, hTwFar, hPersFar, hIdleFar]
    have h1000 : (1000#u64 : U64).val = 1000 := rfl
    have hFarVal : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR core.num.U64.MAX U64.rMax; decide
    omega
  let self9 : LoopbackTcpRow :=
    { self8 with incarnation := { self8.incarnation with
      timers := { self8.incarnation.timers with wake := wake64 } } }
  let rowAfter : LoopbackTcpRow := TcpEffect.sentFinalRow self9 false
  have hColdClear : (rowSeated.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
    rw [hSeatedEq]; exact hS.coldTxClear
  have hRepFinFalse : TcpEffect.sentRepairsFin rowSeated synPlan = false := by
    unfold TcpEffect.sentRepairsFin; dsimp only [synPlan]
    rw [show decide ((0#u64 : U64) > 0#u64) = false by decide,
      show (arrive.SYN &&& arrive.FIN != 0#u8) = false by unfold arrive.SYN arrive.FIN; decide]
    simp
  have hSent : output.Conn.sent bRef bMut eRef eMut rowSeated synBuilt 0#u64 = ok rowAfter := by
    refine (TcpEffect.sent_effect bRef bMut eRef eMut rowSeated synBuilt 0#u64 rowAfter).mpr ?_
    refine .mk
      (.skip (by intro h; rw [hSeatedEq] at h; exact lt_irrefl _ h.1))
      (.no_resend (by rw [hSeatedEq]; exact hS.resend))
      (.off (by unfold alive.Conn.idle_on; rw [hSeatedEq, hS.idle]))
      (by show TcpEffect.SentEndRun bRef bMut eRef eMut cleared synPlan 32#usize
            (TcpEffect.sentRepairsFin rowSeated synPlan) _ cleared iss64 next64
          rw [hRepFinFalse]; exact hEndRun _)
      (.karn hNextNe hKarn)
      .no_text
      (.no_ack (by change synPlan.flags &&& arrive.ACK = 0#u8; dsimp only [synPlan]; unfold arrive.SYN arrive.ACK; decide))
      (.empty hNeedsRetrans (by dsimp only [synBuilt, synPlan]; decide) hRto)
      (.skip (Or.inr (Or.inr hColdClear)))
      (.mk hUnsent0 (.no_arm hNoPersist) (.off rfl)
        (.settle (by
          change TcpEffect.sentPersistNoArmChanged self6 0#u64 tc2 = true
          unfold TcpEffect.sentPersistNoArmChanged; simp [hTc2]) hSettleEq)
        (.no_unsent (by decide)))
  have hAfterOwes : rowAfter.owes = false := by
    unfold rowAfter TcpEffect.sentFinalRow
    have hClr : TcpEffect.sentClearsOwes self9 false = true := by
      unfold TcpEffect.sentClearsOwes
      have hAckO : self9.incarnation.ack_owed = false := by
        change rowSeated.incarnation.ack_owed = false; rw [hSeatedEq]; exact hS.ackOwed
      have hNxtNeIss : self9.incarnation.send.next ≠ self9.incarnation.send.iss := by
        change TcpEffect.sentNextSeq self4 synPlan next64 ≠ rowSeated.incarnation.send.iss
        rw [hSeatedEq]
        unfold TcpEffect.sentNextSeq
        have hGt' : next64 > self4.incarnation.send.next := by
          change next64 > rowSeated.incarnation.send.next; rw [hSeatedEq]; exact hNextGt
        simp [synPlan, hNextNe, hGt']
      have hRetry0 : self9.flight.retry_end = 0#u64 := by
        change rowSeated.flight.retry_end = 0#u64; rw [hSeatedEq]; exact hS.flightRetryEnd
      have hResendNo : self9.incarnation.resend = .No := by
        change rowSeated.incarnation.resend = .No; rw [hSeatedEq]; exact hS.resend
      have hKaNo : self9.incarnation.keep_alive_owed = .No := by
        change rowSeated.incarnation.keep_alive_owed = .No; rw [hSeatedEq]; exact hS.keepAliveOwed
      have hRstNone : self9.reset = .None := by
        change rowSeated.reset = .None; rw [hSeatedEq]; exact hS.reset
      have hFinUnsent : TcpEffect.finUnsent self9 = false := by
        unfold TcpEffect.finUnsent
        have hFin : self9.incarnation.send.fin = .None := by
          change rowSeated.incarnation.send.fin = _; rw [hSeatedEq]; exact hS.sendFin
        rw [hFin]
      simp [hAckO, hNxtNeIss, hRetry0, hResendNo, hKaNo, hRstNone, hFinUnsent]
    simp [hClr]
  let hostAfter : AppVecTcpHost :=
    { host with
      rows := loopbackSynTable listenRow rowAfter extra
      turn := loopbackSynNextTurn extra
      prepared := .Nothing
      built := synBuilt }
  have hEmit : ∀ (out : Slice U8), out.length = 32 →
      ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
          vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
        out'.length = 32 ∧
        TcpSegmentRfc.tb out'.val =
          TcpProtoSpec.WireRoundTrip.encode
            (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
            (loopbackSynSpec serverPort clientPort iss32) := by
    intro out hOutLen
    have hOutSliceLen : Slice.len out = 32#usize :=
      UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hOutLen)
    obtain ⟨⟨hdr, backHdr⟩, hIdxHdr, hHdrVal, hHdrLen, hBackHdr⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 32#usize } out
        (by simp [hOutLen]))
    have hBackId : ∀ s : Slice U8, s.length = 32 → backHdr s = s := by
      intro s hs
      have hLenS : s.val.length = 32 := hs
      have hLenOut : out.val.length = 32 := hOutLen
      apply Slice.ext; rw [hBackHdr s]
      rw [TcpSegmentRfc.setSlice_zero _ _ (by omega), List.drop_of_length_le (by omega), List.append_nil]
    obtain ⟨⟨sumOpt, hdr1⟩, hBeg, hBegSpec⟩ := Library.ok_of_spec
      (TcpSegmentRfc.begin_spec (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        (loopbackSynOutgoing serverPort clientPort iss32)
        (Std.Array.to_slice (Std.Array.empty U8)) hdr 0#usize)
    have hHl32 : TcpSegmentRfc.HlOut (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        (loopbackSynOutgoing serverPort clientPort iss32) 0 0 (some 32#usize) := by
      refine ⟨by simp [loopbackSynOutgoing], ?_, ?_, ?_⟩
      · simp [loopbackSynOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
          TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
      · simp [loopbackSynOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
          TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
      · simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    have hHdrSlice32 : Slice.len hdr = 32#usize :=
      UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hHdrLen)
    cases sumOpt with
    | none =>
      exfalso; exact hBegSpec.2 (by rw [hHdrSlice32]; exact hHl32)
    | some sum0 =>
      obtain ⟨_, hHdr1Val, hSumHolds⟩ := hBegSpec
      have hHdr1Len : hdr1.length = 32 := by
        show hdr1.val.length = 32
        rw [hHdr1Val, hHdrLen]; simp [TcpSegmentRfc.hdrR, loopbackSynOutgoing,
          TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR, TcpSegmentRfc.wsR,
          TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
      have hBack1 : backHdr hdr1 = hdr1 := hBackId hdr1 hHdr1Len
      obtain ⟨⟨hdrSeal, backSeal⟩, hIdxSeal, hSealVal, hSealLen, hBackSeal⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 32#usize } hdr1
          (by simp [hHdr1Len]))
      have hSealEq : hdrSeal = hdr1 := by
        apply Slice.ext; rw [hSealVal]; simp [List.slice, hHdr1Len]
      obtain ⟨c, hcVal, hcEq⟩ := Library.ok_of_spec (CodecMeaning.value_holds _ _ hSumHolds)
      obtain ⟨sealed, hPut16, hSealedVal⟩ := Library.ok_of_spec
        (TcpSegmentRfc.put16_spec hdrSeal 16#usize c (by simp [hSealLen]))
      have hSealCall : fictionet_proto_tcp.segment.seal hdrSeal sum0 = ok sealed := by
        unfold fictionet_proto_tcp.segment.seal; rw [hcVal, Std.bind_ok]; exact hPut16
      have hSealedLen : sealed.length = 32 := by
        show sealed.val.length = 32; rw [hSealedVal]; simp [TcpSegmentRfc.wr, hSealLen]
      have hBackSealId : backSeal sealed = sealed := by
        have hLenSealed : sealed.val.length = 32 := hSealedLen
        have hLenHdr1 : hdr1.val.length = 32 := hHdr1Len
        apply Slice.ext; rw [hBackSeal sealed]
        rw [TcpSegmentRfc.setSlice_zero _ _ (by omega), List.drop_of_length_le (by omega), List.append_nil]
      have hEncBytes : TcpSegmentRfc.tb sealed.val =
          TcpProtoSpec.WireRoundTrip.encode
            (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
            (loopbackSynSpec serverPort clientPort iss32) := by
        have hEmpVal : (Std.Array.to_slice (Std.Array.empty U8)).val = [] := rfl
        have hHdr1Val' : hdr1.val =
            TcpSegmentRfc.hdrR (loopbackSynOutgoing serverPort clientPort iss32) [] 32 := by
          rw [hHdr1Val, hHdrLen, hEmpVal]; rfl
        rw [hSealedVal, hSealEq, hHdr1Val', hcEq]
        have hEnc := TcpSegmentRfc.encode_eq
          (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          (loopbackSynOutgoing serverPort clientPort iss32) [] [] [] rfl (by simp [loopbackSynOutgoing])
          (by simp [loopbackSynOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
            TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]) 32
          (by simp [loopbackSynOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
            TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR])
        simpa [loopbackSynSpec, TcpSegmentRfc.hdrR, hHdr1Val', hHdrLen] using hEnc
      have hWrite : output.Conn.write bRef bMut eRef eMut rowSeated synBuilt out = ok (true, sealed) := by
        have hLenOk : (32#usize + UScalar.cast .Usize 0#u64 : Result Usize) = ok 32#usize := by
          rw [hCast0]; exact StackDifftest.usize_add_eq 32#usize 0#usize 32#usize rfl
        have hBegSyn : output.Conn.begin_syn bRef bMut eRef eMut rowSeated synBuilt hdr 0#usize =
            ok (some sum0, hdr1) :=
          (TcpEffect.begin_syn_effect bRef bMut eRef eMut rowSeated synBuilt hdr 0#usize _).mpr
            (.mk hSeatedOut (by rw [hSeatedNet]; exact hBeg))
        have hWriteText0 : TcpEffect.writeText synBuilt = 0#usize := hCast0
        refine (TcpEffect.output_write_effect bRef bMut eRef eMut rowSeated synBuilt out (true, sealed)).mpr ?_
        rw [← hBackSealId]
        exact .written hLenOk hOutSliceLen
          (.full (by rw [TcpEffect.needs_full_header_val]; simp [synBuilt, synPlan, arrive.SYN])
            hIdxHdr (by rw [hWriteText0]; exact hBegSyn))
          (by rw [hBack1]; exact .empty_text hWriteText0 hIdxSeal hSealCall)
      refine ⟨sealed, ?_, hSealedLen, hEncBytes⟩
      rw [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq]
      apply thenOk2 (loopback_step_clock_zero hostPrep hostClock)
      dsimp only [hostPrep]
      apply thenOk2 (loopback_vec_row_mut (loopbackSynTable listenRow rowSeated extra) 1#usize)
      have hGet1S : ((loopbackSynTable listenRow rowSeated extra).slice.val :
          List LoopbackTcpRow)[(1#usize : Usize).val]? = some rowSeated := syn_table_get1 _ _ _
      rw [hGet1S]
      have hStep1 :
          (do
            let (ok_, out1) ← output.Conn.write bRef bMut eRef eMut rowSeated synBuilt out
            if ok_ = true then
              let i ← if (0#u64 : U64) > rowSeated.now then ok 0#u64 else ok rowSeated.now
              let conn1 ← output.Conn.sent bRef bMut eRef eMut { rowSeated with now := i } synBuilt 0#u64
              ok (({ slice := (loopbackSynTable listenRow rowSeated extra).slice.set_opt 1#usize (some conn1) } : alloc.vec.Vec LoopbackTcpRow), out1)
            else
              ok (({ slice := (loopbackSynTable listenRow rowSeated extra).slice.set_opt 1#usize (some rowSeated) } : alloc.vec.Vec LoopbackTcpRow), out1)) =
          ok (loopbackSynTable listenRow rowAfter extra, sealed) := by
        apply thenOk2 hWrite
        rw [ite_eq_left rfl]
        apply thenOk (a := rowSeated.now) (by rw [ite_eq_right (by rw [hSeatedEq, hS.now]; decide)])
        have hRowEta : ({ rowSeated with now := rowSeated.now } : LoopbackTcpRow) = rowSeated := rfl
        rw [hRowEta]
        apply thenOk hSent
        exact congrArg (fun rows => ok (rows, sealed)) (syn_table_write1 _ _ _ _)
      apply thenOk2 hStep1
      apply thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
      apply thenOk (loopback_syn_table_count listenRow rowAfter extra)
      cases extra with
      | none =>
        change (if (2#usize : Usize) < 2#usize then _ else _) = _
        rw [ite_eq_right (by decide : ¬ (2#usize : Usize) < 2#usize)]
        rfl
      | some spare =>
        change (if (2#usize : Usize) < 3#usize then _ else _) = _
        rw [ite_eq_left (by decide : (2#usize : Usize) < 3#usize)]
        rfl
  have hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
    have hQ0 : Tcp.offer vecTcpMemory hostAfter 0#usize 0#u64 = ok (none, hostAfter) :=
      loopback_tcp_row_prepare_quiet_at hostAfter listenRow 0#usize (syn_table_get0 _ _ _)
        (syn_table_write0 _ _ _ _) hostClock (by rw [hL.1]; unfold seq.FAR; decide) hL.2
    have hAfterWakeEq : rowAfter.incarnation.timers.wake = 1000#u64 := by
      unfold rowAfter TcpEffect.sentFinalRow; split <;> exact hWake1000
    have hQ1 : Tcp.offer vecTcpMemory hostAfter 1#usize 0#u64 = ok (none, hostAfter) :=
      loopback_tcp_row_prepare_quiet_at hostAfter rowAfter 1#usize (syn_table_get1 _ _ _)
        (syn_table_write1 _ _ _ _) hostClock (by rw [hAfterWakeEq]; decide) hAfterOwes
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose : Tcp.choose_len vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
      cases extra with
      | none =>
        exact loopback_choose_len_two hostAfter hostAfter listenRow rowAfter hostOwed hostDeferred
          rfl rfl hQ0 none hQ1
      | some spare =>
        obtain ⟨closed, owes, wake⟩ := spareQuiet spare rfl
        exact loopback_three_choose_quiet_from_spare hostAfter listenRow rowAfter spare
          rfl hostOwed hostDeferred rfl closed owes wake hQ0 hQ1
    exact thenOk2 hChoose rfl
  refine ⟨{
    iss32, iss64, next64, rowSeated, rowAfter, hostPrep, hostAfter, synBuilt,
    issVal := hIssVal, nextVal := hNextVal,
    prepareSyn := hPrep, hostPrepEq := rfl, emitSyn := hEmit, hostAfterEq := rfl,
    afterState := by unfold rowAfter TcpEffect.sentFinalRow; split <;> (change rowSeated.incarnation.state = _; rw [hSeatedEq]; exact hS.state),
    afterEnds := by unfold rowAfter TcpEffect.sentFinalRow; split <;> (change rowSeated.incarnation.ends = _; rw [hSeatedEq]; exact hS.ends),
    afterIss := by unfold rowAfter TcpEffect.sentFinalRow; split <;> (change rowSeated.incarnation.send.iss = _; rw [hSeatedEq]),
    afterUna := by unfold rowAfter TcpEffect.sentFinalRow; split <;> (change rowSeated.incarnation.send.una = _; rw [hSeatedEq]),
    afterNext := by
      have hGtN : next64 > self4.incarnation.send.next := by
        change next64 > rowSeated.incarnation.send.next; rw [hSeatedEq]; exact hNextGt
      unfold rowAfter TcpEffect.sentFinalRow
      split <;>
        (change TcpEffect.sentNextSeq self4 synPlan next64 = next64
         unfold TcpEffect.sentNextSeq; simp [synPlan, hNextNe, hGtN]),
    afterMax := by
      have hGtM : next64 > self4.incarnation.send.max := by
        change next64 > rowSeated.incarnation.send.max; rw [hSeatedEq]; exact hNextGt
      unfold rowAfter TcpEffect.sentFinalRow
      split <;>
        (change TcpEffect.sentMaxSeq self4 next64 = next64
         unfold TcpEffect.sentMaxSeq; simp [hGtM]),
    afterOwes := hAfterOwes,
    afterWake := by unfold rowAfter TcpEffect.sentFinalRow; split <;> exact hWake1000,
    afterTwAtFar := by unfold rowAfter TcpEffect.sentFinalRow; split <;> (change rowSeated.incarnation.tw_at_far = false; rw [hSeatedEq]; exact hS.twAtFar),
    afterReset := by unfold rowAfter TcpEffect.sentFinalRow; split <;> (change rowSeated.reset = _; rw [hSeatedEq]; exact hS.reset),
    afterReportsPending := by unfold rowAfter TcpEffect.sentFinalRow; split <;> (change rowSeated.reports.pending = _; rw [hSeatedEq]; exact hS.reportsPending),
    prepareQuiet := hPrepQuiet
    rowRun := ⟨synSentRow, hostRows, by
      rw [hostKey]
      exact ⟨hSeat, by rw [hSeatedEq], rfl, hSent⟩⟩ }, ?_⟩
  unfold rowAfter TcpEffect.sentFinalRow
  split <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | change rowSeated.now = _; rw [hSeatedEq]; exact hRx.now
    | change rowSeated.incarnation.agreed.receive_shift = _; rw [hSeatedEq]; exact hRx.receiveShift
    | change rowSeated.incarnation.agreed.receive_mss = _; rw [hSeatedEq]; exact hRx.receiveMss
    | change rowSeated.incarnation.send_cold.path_mss = _; rw [hSeatedSC]; exact hRx.pathMss
    | change rowSeated.recv_buffer.len = _; rw [hSeatedEq]; exact hRx.recvBufLen
    | change rowSeated.incarnation.send.fin = _; rw [hSeatedEq]; exact hRx.sendFin
    | change rowSeated.send_buffer.len = _; rw [hSeatedEq]; exact hRx.sendBufLen
    | change (RttProofs.config rowSeated.rtt_config).Valid; rw [hSeatedEq]; exact hRx.rttValid
    | change (RttProofs.tcp rowSeated.rtt).Bounded; rw [hSeatedEq]; exact hRx.rttBounded

/-- Constructive TCP SYN prepare, exact RFC wire emission, and post-SYN quiet
check for the opened bare-IP loopback server/client pair at `now = 0`. -/
theorem bare_ip_loopback_tcp_syn_tx_rx_ready
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    ∃ tx : BareIpLoopbackSynTxOutcome opened, LoopbackClientSynAckRowReady tx.rowAfter := by
  have listenFields := loopback_listen_row_quiet_fields opened
  obtain ⟨ready, receiveReady⟩ := loopback_syn_sent_row_ready_fields_with_receive opened
  obtain ⟨tx, afterReady⟩ :=
    bare_ip_loopback_native_syn_tx opened.ssConnect.tcp.host opened.listenRow opened.synSentRow
      none serverPort clientPort tcpKey opened.rowsEq opened.hostClock opened.hostKey opened.hostTurn
      opened.hostOwedLen opened.hostDeferredMask ⟨listenFields.1, listenFields.2.2.1⟩
      ready receiveReady (by intro spare impossible; cases impossible)
  refine ⟨⟨tx.iss32, tx.iss64, tx.next64, tx.rowSeated, tx.rowAfter, tx.hostPrep, tx.hostAfter,
    tx.synBuilt, tx.issVal, tx.nextVal, tx.prepareSyn, tx.hostPrepEq, tx.emitSyn, tx.hostAfterEq,
    tx.afterState, tx.afterEnds, tx.afterIss, tx.afterUna, tx.afterNext, tx.afterMax, tx.afterOwes,
    tx.afterWake, tx.afterTwAtFar, tx.afterReset, tx.afterReportsPending, tx.prepareQuiet, ?_⟩, afterReady⟩
  obtain ⟨source, rows, native⟩ := tx.rowRun
  have sameRow : source = opened.synSentRow := by
    have same := congrArg (fun rows : alloc.vec.Vec LoopbackTcpRow => rows.slice.val[1]?)
      (rows.symm.trans opened.rowsEq)
    exact Option.some.inj same
  rwa [sameRow, opened.hostKey] at native

theorem bare_ip_loopback_tcp_syn_tx
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    Nonempty (BareIpLoopbackSynTxOutcome opened) := by
  obtain ⟨tx, _⟩ := bare_ip_loopback_tcp_syn_tx_rx_ready opened
  exact ⟨tx⟩

theorem BareIpLoopbackSynTxOutcome.receive_ready
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    (tx : BareIpLoopbackSynTxOutcome opened) (bytes : Slice U8) (hLen : bytes.length = 32) :
    LoopbackClientSynAckRowReady tx.rowAfter := by
  obtain ⟨canonical, ready⟩ := bare_ip_loopback_tcp_syn_tx_rx_ready opened
  have prep : tx.hostPrep = canonical.hostPrep := by
    have h := tx.prepareSyn.symm.trans canonical.prepareSyn
    exact (Prod.mk.inj (Result.ok_injective h)).2
  obtain ⟨out1, emit1, _, _⟩ := tx.emitSyn bytes hLen
  obtain ⟨out2, emit2, _, _⟩ := canonical.emitSyn bytes hLen
  rw [prep] at emit1
  have host : tx.hostAfter = canonical.hostAfter :=
    (Prod.mk.inj (Result.ok_injective (emit1.symm.trans emit2))).1
  have rowEq := congrArg (fun h : AppVecTcpHost => h.rows.slice.val[1]?) host
  rw [tx.hostAfterEq, canonical.hostAfterEq] at rowEq
  change some tx.rowAfter = some canonical.rowAfter at rowEq
  rwa [Option.some.inj rowEq]

#print axioms bare_ip_loopback_native_syn_tx
#print axioms BareIpLoopbackSynTxOutcome
#print axioms bare_ip_loopback_tcp_syn_tx
#print axioms bare_ip_loopback_tcp_syn_tx_rx_ready
#print axioms BareIpLoopbackSynTxOutcome.receive_ready

end StackGlue.Poll
