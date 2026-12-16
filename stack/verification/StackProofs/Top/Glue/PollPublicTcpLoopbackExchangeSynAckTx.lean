import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckHelpers

/-! # Bare-IP loopback TCP SYN-ACK prepare, emit, and post-SYN-ACK quiet step

Proves the concrete TCP layer transitions for the server SYN-ACK reply during
the second bare-IP loopback poll:
1. `Tcp.prepare` selects server `row 0` (in `SynReceived`), seats its
   deterministic ISN, and builds a 32-byte SYN-ACK segment (`MSS = 1460`,
   `WS = 0`, `SACK-Permitted`, window `8192`, `ack = cliIss32 + 1 mod 2^32`).
2. `Tcp.emit` serializes the exact RFC SYN-ACK wire bytes into a 32-byte slice,
   advances server `row 0` (`send.next = send.max = srvIss + 1`, `owes = false`,
   retransmit timer armed at `1000 ms`, `turn = 1`), and leaves both rows quiet
   at `now = 0`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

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

/-- Result bundle for the concrete bare-IP loopback TCP SYN-ACK prepare, emit,
and post-SYN-ACK quiet check at `now = 0`. -/
structure BareIpLoopbackSynAckTxOutcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64) where
  srvIss32 : U32
  srvIss64 : U64
  srvNext64 : U64
  cliAck32 : U32
  serverSeated : LoopbackTcpRow
  serverAfter : LoopbackTcpRow
  hostPrep : AppVecTcpHost
  hostAfter : AppVecTcpHost
  synAckBuilt : output.Built
  srvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val
  srvNextVal : srvNext64.val = srvIss64.val + 1
  cliAckWire : seq.wire cliNext64 = ok cliAck32
  cliAckVal : cliAck32.val = (synTx.iss32.val + 1) % 2 ^ 32
  prepareSynAck :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory
      { synTx.hostAfter with rows := loopbackTwoTcpRows serverSynRcvd synTx.rowAfter }
      0#u64 =
      ok (some { len := 32#usize, requested := loopbackSynIpSend, least := 0#usize }, hostPrep)
  hostPrepEq : hostPrep =
    { synTx.hostAfter with
      rows := loopbackTwoTcpRows serverSeated synTx.rowAfter
      prepared := .Row 0#usize
      built := synAckBuilt }
  emitSynAck : ∀ (out : Slice U8), out.length = 32 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
      out'.length = 32 ∧
      TcpSegmentRfc.tb out'.val =
        TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32)
  hostAfterEq : hostAfter =
    { synTx.hostAfter with
      rows := loopbackTwoTcpRows serverAfter synTx.rowAfter
      turn := 1#usize
      prepared := .Nothing
      built := synAckBuilt }
  afterState : serverAfter.incarnation.state = .SynReceived
  afterEnds : serverAfter.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := serverPort, remote_port := clientPort }
  afterIss : serverAfter.incarnation.send.iss = srvIss64
  afterUna : serverAfter.incarnation.send.una = srvIss64
  afterNext : serverAfter.incarnation.send.next = srvNext64
  afterMax : serverAfter.incarnation.send.max = srvNext64
  afterRecvNext : serverAfter.incarnation.recv.next = cliNext64
  afterRecvEdge : serverAfter.incarnation.recv.edge = cliEdge64
  afterOwes : serverAfter.owes = false
  afterWake : serverAfter.incarnation.timers.wake = 1000#u64
  afterTwAtFar : serverAfter.incarnation.tw_at_far = false
  afterReset : serverAfter.reset = .None
  afterReportsPending : serverAfter.reports.pending = false
  prepareQuiet :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter)

/-- Native SYN-ACK result for either physical table size. -/
structure BareIpLoopbackNativeSynAckTxOutcome
    (host : AppVecTcpHost) (clientRow : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (clientIss : U32) (serverPort clientPort : U16)
    (serverSynRcvd : LoopbackTcpRow) (cliNext64 cliEdge64 : U64) where
  srvIss32 : U32
  srvIss64 : U64
  srvNext64 : U64
  cliAck32 : U32
  serverSeated : LoopbackTcpRow
  serverAfter : LoopbackTcpRow
  hostPrep : AppVecTcpHost
  hostAfter : AppVecTcpHost
  synAckBuilt : output.Built
  srvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val
  srvNextVal : srvNext64.val = srvIss64.val + 1
  cliAckWire : seq.wire cliNext64 = ok cliAck32
  cliAckVal : cliAck32.val = (clientIss.val + 1) % 2 ^ 32
  prepareSynAck :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory
      { host with rows := loopbackSynTable serverSynRcvd clientRow extra }
      0#u64 =
      ok (some { len := 32#usize, requested := loopbackSynIpSend, least := 0#usize }, hostPrep)
  hostPrepEq : hostPrep =
    { host with
      rows := loopbackSynTable serverSeated clientRow extra
      prepared := .Row 0#usize
      built := synAckBuilt }
  emitSynAck : ∀ (out : Slice U8), out.length = 32 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
      out'.length = 32 ∧
      TcpSegmentRfc.tb out'.val =
        TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32)
  hostAfterEq : hostAfter =
    { host with
      rows := loopbackSynTable serverAfter clientRow extra
      turn := 1#usize
      prepared := .Nothing
      built := synAckBuilt }
  afterState : serverAfter.incarnation.state = .SynReceived
  afterEnds : serverAfter.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := serverPort, remote_port := clientPort }
  afterIss : serverAfter.incarnation.send.iss = srvIss64
  afterUna : serverAfter.incarnation.send.una = srvIss64
  afterNext : serverAfter.incarnation.send.next = srvNext64
  afterMax : serverAfter.incarnation.send.max = srvNext64
  afterRecvNext : serverAfter.incarnation.recv.next = cliNext64
  afterRecvEdge : serverAfter.incarnation.recv.edge = cliEdge64
  afterOwes : serverAfter.owes = false
  afterWake : serverAfter.incarnation.timers.wake = 1000#u64
  afterTwAtFar : serverAfter.incarnation.tw_at_far = false
  afterReset : serverAfter.reset = .None
  afterReportsPending : serverAfter.reports.pending = false
  prepareQuiet :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter)
/-- Readback of the server row committed by native SYN-ACK emission. -/
structure BareIpLoopbackServerSynAckFields
    (before after : LoopbackTcpRow) (serverNext : U64) : Prop where
  generation : after.generation = 1#u64
  owned : after.orphaned = false
  now : after.now = 0#u64
  idle : after.incarnation.idle = .Off
  earlyLen : after.early.len = before.early.len
  lastKeepAlive : after.incarnation.last_keep_alive = before.incarnation.last_keep_alive
  mask : after.incarnation.cold_mask = before.incarnation.cold_mask
  nativeColdTx : TcpLayerTopInv.coldTx after = TcpLayerTopInv.coldTx before
  nativeColdRx : TcpLayerTopInv.coldRx after = TcpLayerTopInv.coldRx before
  stamps : after.incarnation.agreed.stamps = .Off
  sendShift : after.incarnation.agreed.send_shift = 0#u8
  sendWindow : after.incarnation.send.window = 8192#u64
  sendFin : after.incarnation.send.fin = .None
  sendBuffer : after.send_buffer = before.send_buffer
  recvBuffer : after.recv_buffer = before.recv_buffer
  recvBufStart : after.recv_buffer.start = 0#usize
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const after.incarnation.ends.network = ok pc ∧
    after.incarnation.tx_base_sum.val =
      pc.val + after.incarnation.ends.local_port.val + after.incarnation.ends.remote_port.val
  txMaxLen : fictionet_proto_tcp.segment.max_segment_len after.incarnation.ends.network =
    ok after.incarnation.tx_max_len
  recvBufStorage : after.recv_buffer.storage = loopbackTcpBuf
  recvBufLen : after.recv_buffer.len = 0#usize
  recvEdgeOffset : after.incarnation.recv.edge.val = after.incarnation.recv.next.val + 8192
  sacked : after.sacked = before.sacked
  flight : after.flight = before.flight
  rtt : after.incarnation.rtt = before.incarnation.rtt
  rttConfig : after.incarnation.rtt_config = before.incarnation.rtt_config
  karn : after.incarnation.karn = { seq := serverNext, sent_at := 0#u64, active := true }
  retransmit : after.incarnation.timers.retransmit = 1000#u64
  timers : after.incarnation.timers =
    { conn.Timers.NONE with retransmit := 1000#u64, wake := 1000#u64 }
  sendBufLen : after.send_buffer.len = 0#usize
  flightRetryEnd : after.flight.retry_end = 0#u64
  recovery : after.incarnation.congestion.recovery = .None
  ackOwed : after.incarnation.ack_owed = false
  resend : after.incarnation.resend = .No
  keepAliveOwed : after.incarnation.keep_alive_owed = .No
  noTimerHold : after.incarnation.ecn.timer_hold = false
  receiveShift : after.incarnation.agreed.receive_shift = 0#u8
  sendMss : after.incarnation.agreed.send_mss = 1460#u64
  reset : after.reset = .None

/-- The send ring, flight, SACK scoreboard and RTT state read by the native
sequence advancement on the server. -/
structure BareIpLoopbackServerAckStorage (row : LoopbackTcpRow) : Prop where
  ring : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  flight : RowFlightWf (runsLaw vecTcpStorageLaws) row
  sacked : TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) row.sacked
    (row.incarnation.send.una.val + 1) row.incarnation.send.max.val
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded

/-- Native SYN-ACK prepare and emission from the received server row.
With three physical rows the initial scan starts at the original closed slot. -/
theorem bare_ip_loopback_native_syn_ack_tx
    (host : AppVecTcpHost) (clientRow : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (clientIss : U32) (serverPort clientPort : U16) (tcpKey : Array U8 32#usize)
    (hostClock : host.clock = 0#u64) (hostOwed : host.owed_len = 0#usize)
    (hostDeferred : host.deferred_mask = 0#u8) (hostTurn : host.turn = loopbackSynNextTurn extra)
    (hostKey : host.key = tcpKey)
    (clientWake : clientRow.incarnation.timers.wake = 1000#u64) (clientOwes : clientRow.owes = false)
    (spareQuiet : ∀ spare, extra = some spare →
      spare.incarnation.state = .Closed ∧ spare.owes = false ∧ spare.incarnation.timers.wake = seq.FAR)
    (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64)
    (hCliIss : cliIss64.val = seq.CYCLE.val + clientIss.val)
    (hCliNext : cliNext64.val = cliIss64.val + 1)
    (hCliEdge : cliEdge64.val = cliNext64.val + 8192)
    (hR : LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64) :
    ∃ tx : BareIpLoopbackNativeSynAckTxOutcome host clientRow extra clientIss serverPort clientPort
        serverSynRcvd cliNext64 cliEdge64,
      BareIpLoopbackServerSynAckFields serverSynRcvd tx.serverAfter tx.srvNext64 ∧
      (LoopbackSynRcvdStorage serverSynRcvd → BareIpLoopbackServerAckStorage tx.serverAfter) := by
  let host0 : AppVecTcpHost :=
    { host with rows := loopbackSynTable serverSynRcvd clientRow extra }
  have hCliAckWire0 : ∃ cliAck32 : U32, seq.wire cliNext64 = ok cliAck32 ∧
      cliAck32.val = (clientIss.val + 1) % 2 ^ 32 := by
    rw [TcpEffect.wire_eq]
    refine ⟨UScalar.cast .U32 (cliNext64 &&& 4294967295#u64), rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    have hand : (cliNext64 &&& 4294967295#u64).val = cliNext64.val &&& (4294967295#u64).val := rfl
    have hm : (4294967295#u64).val = 2 ^ 32 - 1 := by decide
    have hcyc : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    simp only [UScalarTy.numBits]
    rw [hand, hm, Nat.and_two_pow_sub_one_eq_mod, hCliNext, hCliIss, hcyc, Nat.add_assoc,
      Nat.add_mod_left, Nat.mod_mod]
  obtain ⟨cliAck32, hCliAckWire, hCliAckVal⟩ := hCliAckWire0
  let fl := arrive.SYN ||| arrive.ACK
  obtain ⟨srvIss32, srvIss64, serverSeated, hSeat, hIssVal, hIssLo, hIssHi, -, -, hSeatedEq⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec bRef bMut eRef eMut serverSynRcvd tcpKey 0#u64
  have hWireSrvIss : seq.wire srvIss64 = ok srvIss32 :=
    loopback_seq_wire_of_cycle_add srvIss32 srvIss64 hIssVal
  let synAckPlan : output.Plan := { seq := srvIss64, text := 0#u64, flags := fl }
  let synAckBuilt : output.Built := { plan := synAckPlan, header := 32#usize, window := 8192#u16 }
  have hSeatedSC : serverSeated.incarnation.send_cold = serverSynRcvd.incarnation.send_cold := by
    rw [hSeatedEq]; simp [hR.urgentActive]
  have hSeatedUrg : serverSeated.incarnation.send_cold.urgent_active = false := by
    rw [hSeatedSC]; exact hR.urgentActive
  have hSeatedNet : serverSeated.incarnation.ends.network =
      .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address := by
    rw [hSeatedEq, hR.ends]
  have hSeatedWin : output.Conn.window_field bRef bMut eRef eMut serverSeated fl = ok 8192#u16 :=
    loopback_syn_ack_window_8192 serverSeated cliNext64 cliEdge64
      (by rw [hSeatedEq]; exact hR.recvBufStorage)
      (by rw [hSeatedEq]; exact hR.recvBufLen)
      (by rw [hSeatedEq]; exact hR.recvNext)
      (by rw [hSeatedEq]; exact hR.recvEdge) hCliEdge
  have hSeatedOut : output.Conn.outgoing bRef bMut eRef eMut serverSeated synAckPlan 8192#u16 =
      ok (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) :=
    loopback_syn_ack_outgoing_eq serverSeated serverPort clientPort srvIss32 cliAck32 srvIss64
      (by rw [hSeatedEq]; exact hR.ends)
      (by rw [hSeatedEq]; exact hR.stamps)
      (by rw [hSeatedEq]; exact hR.scaling)
      (by rw [hSeatedEq]; exact hR.sack)
      (by rw [hSeatedEq]; exact hR.agreedEcn)
      (by rw [hSeatedEq, hR.ecn]; unfold conn.EcnState.OFF; rfl)
      hSeatedUrg
      (by rw [hSeatedEq]; exact hR.synTimestamp)
      (by rw [hSeatedSC]; exact hR.activeTsMode)
      (by rw [hSeatedEq]; exact hR.receiveShift)
      (by rw [hSeatedEq]; exact hR.receiveMss)
      hWireSrvIss
      (by rw [hSeatedEq, hR.recvNext]; exact hCliAckWire)
  have hCast0 : UScalar.cast .Usize (0#u64 : U64) = 0#usize :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have hBuild : output.Conn.build bRef bMut eRef eMut serverSeated synAckPlan = ok (some synAckBuilt) := by
    refine (TcpEffect.build_effect bRef bMut eRef eMut serverSeated synAckPlan (some synAckBuilt)).mpr ?_
    refine .full_some hSeatedWin
      (by rw [TcpEffect.needs_full_header_val]; simp [synAckPlan, fl, arrive.SYN, arrive.ACK])
      (by
        change output.Conn.full_header_len bRef bMut eRef eMut serverSeated synAckPlan 8192#u16
          (UScalar.cast .Usize 0#u64) = ok (some 32#usize)
        rw [hCast0]
        refine (TcpEffect.full_header_len_effect bRef bMut eRef eMut serverSeated synAckPlan 8192#u16
          0#usize (some 32#usize)).mpr ?_
        exact .mk hSeatedOut (by rw [hSeatedNet]; exact loopback_syn_ack_header_len serverPort clientPort srvIss32 cliAck32))
  have hPlanRow : plan_row bRef bMut eRef eMut serverSynRcvd tcpKey host0.built 0#u64 =
      ok (1#u8, serverSeated, synAckBuilt) := by
    rw [TcpEffect.plan_row_eq]
    have hUnsent : user.Conn.syn_unsent bRef bMut eRef eMut serverSynRcvd = ok true := by
      unfold user.Conn.syn_unsent; rw [hR.state, hR.isn, hR.sendMax, hR.sendIss]; simp
    rw [hUnsent, Std.bind_ok, ite_eq_left rfl, hSeat, Std.bind_ok]
    have hPlan : output.Conn.plan bRef bMut eRef eMut serverSeated = ok (.Segment synAckPlan) := by
      refine (TcpEffect.plan_effect bRef bMut eRef eMut serverSeated (.Segment synAckPlan)).mpr ?_
      refine .synReceived (by rw [hSeatedEq]; exact hR.state)
        ((TcpEffect.plan_syn_received_effect bRef bMut eRef eMut serverSeated (.Segment synAckPlan)).mpr ?_)
      exact .syn (by rw [hSeatedEq])
        (TcpEffect.plan_syn_at_iss bRef bMut eRef eMut fl (by rw [hSeatedEq]))
        (by
          unfold output.segment_or_nothing
          have hIssSeated : serverSeated.incarnation.send.iss = srvIss64 := by rw [hSeatedEq]
          rw [hIssSeated])
    rw [hPlan, Std.bind_ok]
    simp only [synAckPlan, show ¬ ((0#u64 : U64) > 0#u64) by decide,
      show ¬ (srvIss64 < serverSeated.incarnation.send.max) by rw [hSeatedEq]; exact lt_irrefl _,
      show ¬ ((0#u64 : U64) > serverSeated.now) by rw [hSeatedEq, hR.now]; decide,
      ↓reduceIte]
    have hRowEta : ({ serverSeated with now := serverSeated.now } : LoopbackTcpRow) = serverSeated := rfl
    rw [Std.bind_ok, hRowEta, hBuild, Std.bind_ok]
  let hostPrep : AppVecTcpHost :=
    { host with
      rows := loopbackSynTable serverSeated clientRow extra
      prepared := .Row 0#usize
      built := synAckBuilt }
  have hRow0SynAck : Tcp.offer vecTcpMemory host0 0#usize 0#u64 = ok (some 32#usize, hostPrep) := by
    rw [TcpEffect.Tcp.offer_eq, loopback_vec_row_mut (loopbackSynTable serverSynRcvd clientRow extra) 0#usize,
      Std.bind_ok, Std.uncurry_apply_pair]
    have hGet0 : ((loopbackSynTable serverSynRcvd clientRow extra).slice.val :
        List LoopbackTcpRow)[(0#usize : Usize).val]? = some serverSynRcvd := by cases extra <;> rfl
    rw [hGet0]; dsimp only
    have hWakeOff : TcpLayerTier1.offerWakeActive serverSynRcvd = false := by
      unfold TcpLayerTier1.offerWakeActive
      rw [hR.timers, hR.twAtFar]; unfold conn.Timers.NONE; simp
    rw [hWakeOff]
    simp only [Bool.false_eq_true, ↓reduceIte, show host0.clock = 0#u64 from hostClock,
      show host0.key = tcpKey from hostKey,
      show ¬ ((0#u64 : U64) > 0#u64) by decide, Std.bind_ok, Std.uncurry_apply_pair]
    have hOwesReset : serverSynRcvd.owes = true ∧ serverSynRcvd.reset = conn.Reset.None := ⟨hR.owes, hR.reset⟩
    rw [hOwesReset.1, hOwesReset.2]
    simp only [↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
    have hEta : ({ serverSynRcvd with owes := true, reset := conn.Reset.None } : LoopbackTcpRow) =
        serverSynRcvd := by rw [← hR.owes, ← hR.reset]
    rw [hEta]
    apply thenOk3 hPlanRow
    have hNotAgain : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
    have hLenBuilt : output.Built.length synAckBuilt = ok 32#usize := by
      unfold output.Built.length
      simp only [synAckBuilt, synAckPlan, lift, Std.bind_ok, hCast0]
      exact StackDifftest.usize_add_eq 32#usize 0#usize 32#usize rfl
    apply thenOk3 (a := synAckBuilt) (b := serverSeated) (c := 1#u8) (by
      rw [ite_eq_right (by intro h; exact hNotAgain h)])
    rw [ite_eq_right (by decide : ¬ ((1#u8 : U8) != 1#u8) = true)]
    apply thenOk hLenBuilt
    have hSet0 : alloc.vec.Vec.mk ((loopbackSynTable serverSynRcvd clientRow extra).slice.set_opt
        0#usize (some serverSeated)) = loopbackSynTable serverSeated clientRow extra := by cases extra <;> rfl
    rw [hSet0]; congr 1; simp [hostPrep, host0]; exact ⟨hostKey.symm, hostClock.symm⟩
  have hPrep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory host0 0#u64 =
      ok (some { len := 32#usize, requested := loopbackSynIpSend, least := 0#usize }, hostPrep) := by
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose : Tcp.choose_len vecTcpMemory host0 0#u64 = ok (some 32#usize, hostPrep) := by
      cases extra with
      | none =>
        exact loopback_choose_len_two_pick0 host0 hostPrep serverSynRcvd clientRow
          hostOwed hostDeferred rfl hostTurn 32#usize hRow0SynAck
      | some spare =>
        obtain ⟨closed, owes, wake⟩ := spareQuiet spare rfl
        exact loopback_three_choose_server_from_spare host0 hostPrep serverSynRcvd clientRow spare
          rfl hostOwed hostDeferred hostTurn 32#usize closed owes wake hRow0SynAck
    apply thenOk2 hChoose
    dsimp only [hostPrep]
    apply thenOk (loopback_vec_row (loopbackSynTable serverSeated clientRow extra) 0#usize)
    have hGet0S : ((loopbackSynTable serverSeated clientRow extra).slice.val :
        List LoopbackTcpRow)[(0#usize : Usize).val]? = some serverSeated := by cases extra <;> rfl
    rw [hGet0S]
    apply thenOk (a := (serverSeated.incarnation.cold_mask &&& conn.COLD_TX)) rfl
    have hColdClear : (serverSeated.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
      rw [hSeatedEq]; exact hR.coldTxClear
    rw [hColdClear]
    apply thenOk2 (a := synAckBuilt) (b := (0#u8, none)) (by rw [ite_eq_right (by decide)])
    rw [hSeatedNet]
    exact thenOk loopback_send_of_with_syn rfl
  obtain ⟨srvNext64, hNextAdd, hNextVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := srvIss64) (y := 1#u64) (by
      have h1 : (1#u64 : U64).val = 1 := rfl
      have hC : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
      have hB : srvIss32.val < 2 ^ 32 := srvIss32.hBounds
      have hM : U64.max = 18446744073709551615 := by scalar_tac
      omega))
  have hEndRun : TcpEffect.SentEndRun bRef bMut eRef eMut serverSeated synAckPlan 32#usize false
      serverSeated srvIss64 srvNext64 := by
    have hTxt0 : (srvIss64 + 0#u64 : Result U64) = ok srvIss64 := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := srvIss64) (y := 0#u64) (by scalar_tac))
      rwa [show v = srvIss64 from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hEnd0 : (srvNext64 + 0#u64 : Result U64) = ok srvNext64 := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := srvNext64) (y := 0#u64) (by scalar_tac))
      rwa [show v = srvNext64 from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hHasSyn : TcpEffect.sentHasSyn synAckPlan = 1#u64 := by
      unfold TcpEffect.sentHasSyn TcpEffect.sentSynFin; dsimp only [synAckPlan]; unfold fl arrive.SYN arrive.ACK arrive.FIN; decide
    have hHasFin : TcpEffect.sentHasFin synAckPlan = 0#u64 := by
      unfold TcpEffect.sentHasFin TcpEffect.sentSynFin; dsimp only [synAckPlan]; unfold fl arrive.SYN arrive.ACK arrive.FIN; decide
    exact .syn_only (by unfold TcpEffect.sentSynFin; dsimp only [synAckPlan]; unfold fl arrive.SYN arrive.ACK arrive.FIN; decide)
      hHasFin hTxt0 (by rw [hHasSyn]; exact hNextAdd) (by rw [hHasFin]; exact hEnd0)
  have hKarn : output.Conn.sent_karn bRef bMut eRef eMut serverSeated srvIss64 srvNext64
      serverSeated.incarnation.send.max 0#u64 =
      ok { serverSeated with incarnation := { serverSeated.incarnation with
        karn := { seq := srvNext64, sent_at := 0#u64, active := true } } } :=
    TcpEffect.sent_karn_arm_any bRef bMut eRef eMut serverSeated srvIss64 srvNext64
      serverSeated.incarnation.send.max 0#u64 (by rw [hSeatedEq]) (by rw [hSeatedEq]; exact hR.karnActive)
  let self4 : LoopbackTcpRow := { serverSeated with incarnation := { serverSeated.incarnation with
    karn := { seq := srvNext64, sent_at := 0#u64, active := true } } }
  let self5Pre : LoopbackTcpRow :=
    TcpEffect.sentPreOfferedSyn self4 synAckPlan srvNext64 serverSeated.incarnation.send.max self4.flight
  have hOfferedSyn : arrive.Conn.offered_syn bRef bMut eRef eMut self5Pre 8192#u16 = ok self5Pre := by
    unfold arrive.Conn.offered_syn
    have hCast8192 : core.convert.num.FromU64U16.from 8192#u16 = 8192#u64 :=
      UScalar.eq_of_val_eq (by change (UScalar.cast .U64 8192#u16).val = 8192; rw [UScalar.cast_val_eq]; decide)
    have hRNext : self5Pre.incarnation.recv.next = cliNext64 := by
      change serverSeated.incarnation.recv.next = _; rw [hSeatedEq]; exact hR.recvNext
    have hREdge : self5Pre.incarnation.recv.edge = cliEdge64 := by
      change serverSeated.incarnation.recv.edge = _; rw [hSeatedEq]; exact hR.recvEdge
    have hAddEdge : (cliNext64 + 8192#u64 : Result U64) = ok cliEdge64 := by
      have h8192 : (8192#u64 : U64).val = 8192 := rfl
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (U64.add_spec (x := cliNext64) (y := 8192#u64) (by
          have hC : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
          have hB : clientIss.val < 2 ^ 32 := clientIss.hBounds
          have hM : U64.max = 18446744073709551615 := by scalar_tac
          omega))
      rwa [show v = cliEdge64 from UScalar.eq_of_val_eq (by omega)] at hv
    have hMaxEdge : seq.max64 cliEdge64 cliEdge64 = ok cliEdge64 := by
      unfold seq.max64; rw [ite_eq_right (lt_irrefl _)]
    have hEdgeEta : ∀ (c : LoopbackTcpRow) (n e : U64),
        c.incarnation.recv.next = n → c.incarnation.recv.edge = e →
        { c with incarnation := { c.incarnation with
          recv := { c.incarnation.recv with next := n, edge := e } } } = c := by
      intro c n e hn he
      cases c with | mk inc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        cases inc with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ recv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          cases recv; cases hn; cases he; rfl
    simp only [lift, Std.bind_ok, hCast8192, hRNext, hREdge, hAddEdge, hMaxEdge]
    exact congrArg ok (hEdgeEta self5Pre cliNext64 cliEdge64 hRNext hREdge)
  have hAckTcFalse : TcpEffect.sentAckTimerChanged self4 false = false := by
    rw [TcpEffect.sentAckTimerChanged_eq_false]
    exact ⟨by change serverSeated.incarnation.timers.ack = _; rw [hSeatedEq, hR.timers]; unfold conn.Timers.NONE; rfl, rfl⟩
  have hRto : conn.Conn.rto_ms bRef bMut eRef eMut self5Pre = ok 1000#u64 := by
    rw [TcpEffect.rto_ms_eq]; congr 1
    apply UScalar.eq_of_val_eq
    rw [TcpEffect.rtoMs_val]
    have hRtoV : self5Pre.incarnation.rtt.rto = 1000#u128 := by
      change serverSeated.incarnation.rtt.rto = _; rw [hSeatedEq]; exact hR.rttRto
    rw [hRtoV, seq.FAR_val]; decide
  have hNextNe : srvNext64 ≠ srvIss64 := by
    intro hEq; have h1 : (1#u64 : U64).val = 1 := rfl; have := congrArg UScalar.val hEq; omega
  have hNextGt : srvNext64 > srvIss64 := by
    have h1 : (1#u64 : U64).val = 1 := rfl; change srvIss64.val < srvNext64.val; omega
  have hRetFar : self5Pre.incarnation.timers.retransmit = seq.FAR := by
    change serverSeated.incarnation.timers.retransmit = _; rw [hSeatedEq, hR.timers]; unfold conn.Timers.NONE; rfl
  have hEcnHoldOff : self5Pre.incarnation.ecn.timer_hold = false := by
    change serverSeated.incarnation.ecn.timer_hold = _; rw [hSeatedEq, hR.ecn]; unfold conn.EcnState.OFF; rfl
  have hNeedsRetrans : TcpEffect.sentNeedsRetrans serverSeated self5Pre synAckPlan srvNext64 = true := by
    unfold TcpEffect.sentNeedsRetrans; simp [synAckPlan, hNextNe, hRetFar]
  let self6 : LoopbackTcpRow :=
    TcpEffect.sentArmRow serverSeated self5Pre self5Pre synAckPlan srvNext64 0#u64 1000#u64 false
  let tc2 : Bool :=
    (TcpEffect.sentArmFields serverSeated self5Pre self5Pre synAckPlan srvNext64 0#u64 1000#u64 false).timerChanged
  have hTc2 : tc2 = true := by
    change (TcpEffect.sentArmFields serverSeated self5Pre self5Pre synAckPlan srvNext64 0#u64 1000#u64 false).timerChanged = true
    unfold TcpEffect.sentArmFields; simp [synAckPlan, hNextNe, hRetFar, hEcnHoldOff]
  have hUnsent0 : conn.Conn.unsent bRef bMut eRef eMut self6 = ok 0#u64 := by
    unfold conn.Conn.unsent
    have hBuf0 : self6.send_buffer.len = 0#usize := by
      change serverSeated.send_buffer.len = _; rw [hSeatedEq]; exact hR.sendBufLen
    have hCastU64 : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    rw [hBuf0, TcpEffect.sub0_eq, Std.bind_ok, hCastU64, lift, Std.bind_ok, TcpEffect.sub0_eq]
    congr 1; exact UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_sub_val]; have h0 : (0#u64 : U64).val = 0 := rfl; omega)
  have hNoPersist : TcpEffect.sentNeedsPersistArm self6 0#u64 = false := by
    unfold TcpEffect.sentNeedsPersistArm; simp
  let self8 : LoopbackTcpRow :=
    { self6 with incarnation := { self6.incarnation with
      timers := { self6.incarnation.timers with persist := TcpEffect.sentPersistNoArm self6 0#u64 } } }
  obtain ⟨wake64, hSettleEq, hWakeVal⟩ := TcpEffect.settle_exists self8.incarnation.timers
  have hRet1000 : self8.incarnation.timers.retransmit = 1000#u64 := by
    change (TcpEffect.sentArmFields serverSeated self5Pre self5Pre synAckPlan srvNext64 0#u64 1000#u64 false).retransAt = 1000#u64
    unfold TcpEffect.sentArmFields
    have hSat1000 : core.num.U64.saturating_add 0#u64 1000#u64 = 1000#u64 :=
      UScalar.eq_of_val_eq (by
        rw [Library.u64_saturating_add_val]
        have h0 : (0#u64 : U64).val = 0 := rfl
        have h1000 : (1000#u64 : U64).val = 1000 := rfl
        have hMax : U64.max = 18446744073709551615 := by scalar_tac
        omega)
    simp [synAckPlan, hNextNe, hRetFar, hEcnHoldOff, hSat1000]
  have hAckFar : self8.incarnation.timers.ack = seq.FAR := rfl
  have hTwFar : self8.incarnation.timers.time_wait = seq.FAR := by
    change serverSeated.incarnation.timers.time_wait = _; rw [hSeatedEq, hR.timers]; unfold conn.Timers.NONE; rfl
  have hIdleFar : self8.incarnation.timers.idle = seq.FAR := by
    change serverSeated.incarnation.timers.idle = _; rw [hSeatedEq, hR.timers]; unfold conn.Timers.NONE; rfl
  have hPersFar0 : self6.incarnation.timers.persist = seq.FAR := by
    change serverSeated.incarnation.timers.persist = _; rw [hSeatedEq, hR.timers]; unfold conn.Timers.NONE; rfl
  have hPersFar : self8.incarnation.timers.persist = seq.FAR := by
    change TcpEffect.sentPersistNoArm self6 0#u64 = seq.FAR
    unfold TcpEffect.sentPersistNoArm; simp [hPersFar0]
  have hWake1000 : wake64 = 1000#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hWakeVal, hRet1000, hAckFar, hTwFar, hPersFar, hIdleFar]
    have h1000 : (1000#u64 : U64).val = 1000 := rfl
    have hFarVal : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR core.num.U64.MAX U64.rMax; decide
    omega
  let self9 : LoopbackTcpRow :=
    { self8 with incarnation := { self8.incarnation with
      timers := { self8.incarnation.timers with wake := wake64 } } }
  let serverAfter : LoopbackTcpRow := TcpEffect.sentFinalRow self9 false
  have hColdClear : (serverSeated.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
    rw [hSeatedEq]; exact hR.coldTxClear
  have hRepFinFalse : TcpEffect.sentRepairsFin serverSeated synAckPlan = false := by
    unfold TcpEffect.sentRepairsFin; dsimp only [synAckPlan]
    rw [show decide ((0#u64 : U64) > 0#u64) = false by decide,
      show (fl &&& arrive.FIN != 0#u8) = false by unfold fl arrive.SYN arrive.ACK arrive.FIN; decide]
    simp
  have hRetransRun : TcpEffect.SentRetransRun bRef bMut eRef eMut serverSeated self5Pre
      synAckPlan srvNext64 0#u64 (TcpEffect.sentAckTimerChanged self4 false) self6 tc2 := by
    rw [hAckTcFalse]
    exact .empty hNeedsRetrans (lt_irrefl 0#u64) hRto
  have hColdClear6 : (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := hColdClear
  have hSent : output.Conn.sent bRef bMut eRef eMut serverSeated synAckBuilt 0#u64 = ok serverAfter := by
    refine (TcpEffect.sent_effect bRef bMut eRef eMut serverSeated synAckBuilt 0#u64 serverAfter).mpr ?_
    refine .mk
      (.skip (by intro h; rw [hSeatedEq] at h; exact lt_irrefl _ h.1))
      (.no_resend (by rw [hSeatedEq]; exact hR.resend))
      (.off (by unfold alive.Conn.idle_on; rw [hSeatedEq, hR.idle]))
      (by show TcpEffect.SentEndRun bRef bMut eRef eMut serverSeated synAckPlan 32#usize
            (TcpEffect.sentRepairsFin serverSeated synAckPlan) serverSeated srvIss64 srvNext64
          rw [hRepFinFalse]; exact hEndRun)
      (.karn hNextNe hKarn)
      (.small_text (by change srvNext64 > serverSeated.incarnation.send.max; rw [hSeatedEq]; exact hNextGt)
        (by dsimp only [synAckBuilt, synAckPlan]; decide))
      (.ack_syn (by change fl &&& arrive.ACK ≠ 0#u8; unfold fl arrive.SYN arrive.ACK; decide)
        (by unfold TcpEffect.sentSynFin; dsimp only [synAckBuilt, synAckPlan]; unfold fl arrive.SYN arrive.ACK arrive.FIN; decide)
        hOfferedSyn)
      hRetransRun
      (.skip (Or.inr (Or.inr hColdClear6)))
      (.mk hUnsent0 (.no_arm hNoPersist) (.off rfl)
        (.settle (by unfold TcpEffect.sentPersistNoArmChanged; simp [hTc2]) hSettleEq)
        (.no_unsent (by decide)))
  have hClr : TcpEffect.sentClearsOwes self9 false = true := by
    unfold TcpEffect.sentClearsOwes
    have hAckO : self9.incarnation.ack_owed = false := rfl
    have hNxtNeIss : self9.incarnation.send.next ≠ self9.incarnation.send.iss := by
      change TcpEffect.sentNextSeq self4 synAckPlan srvNext64 ≠ serverSeated.incarnation.send.iss
      rw [hSeatedEq]; unfold TcpEffect.sentNextSeq
      have hGt' : srvNext64 > self4.incarnation.send.next := by
        change srvNext64 > serverSeated.incarnation.send.next; rw [hSeatedEq]; exact hNextGt
      simp [synAckPlan, hNextNe, hGt']
    have hRetry0 : self9.flight.retry_end = 0#u64 := by
      change serverSeated.flight.retry_end = 0#u64; rw [hSeatedEq]; exact hR.flightRetryEnd
    have hResendNo : self9.incarnation.resend = .No := by
      change serverSeated.incarnation.resend = .No; rw [hSeatedEq]; exact hR.resend
    have hKaNo : self9.incarnation.keep_alive_owed = .No := by
      change serverSeated.incarnation.keep_alive_owed = .No; rw [hSeatedEq]; exact hR.keepAliveOwed
    have hRstNone : self9.reset = .None := by
      change serverSeated.reset = .None; rw [hSeatedEq]; exact hR.reset
    have hFinUnsent : TcpEffect.finUnsent self9 = false := by
      unfold TcpEffect.finUnsent
      have hFin : self9.incarnation.send.fin = .None := by
        change serverSeated.incarnation.send.fin = _; rw [hSeatedEq]; exact hR.sendFin
      rw [hFin]
    simp [hAckO, hNxtNeIss, hRetry0, hResendNo, hKaNo, hRstNone, hFinUnsent]
  have hAfterOwes : serverAfter.owes = false := by
    simp [serverAfter, TcpEffect.sentFinalRow, hClr]
  let hostAfter : AppVecTcpHost :=
    { host with
      rows := loopbackSynTable serverAfter clientRow extra
      turn := 1#usize
      prepared := .Nothing
      built := synAckBuilt }
  have hEmit : ∀ (out : Slice U8), out.length = 32 →
      ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
          vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
        out'.length = 32 ∧
        TcpSegmentRfc.tb out'.val =
          TcpProtoSpec.WireRoundTrip.encode
            (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
            (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32) := by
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
        (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32)
        (Std.Array.to_slice (Std.Array.empty U8)) hdr 0#usize)
    have hHl32 : TcpSegmentRfc.HlOut (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
        (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) 0 0 (some 32#usize) := by
      refine ⟨by simp [loopbackSynAckOutgoing], ?_, ?_, ?_⟩
      · simp [loopbackSynAckOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
          TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
      · simp [loopbackSynAckOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
          TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
      · simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    have hHdrSlice32 : Slice.len hdr = 32#usize :=
      UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hHdrLen)
    cases sumOpt with
    | none => exfalso; exact hBegSpec.2 (by rw [hHdrSlice32]; exact hHl32)
    | some sum0 =>
      obtain ⟨_, hHdr1Val, hSumHolds⟩ := hBegSpec
      have hHdr1Len : hdr1.length = 32 := by
        show hdr1.val.length = 32
        rw [hHdr1Val, hHdrLen]; simp [TcpSegmentRfc.hdrR, loopbackSynAckOutgoing,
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
            (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32) := by
        have hEmpVal : (Std.Array.to_slice (Std.Array.empty U8)).val = [] := rfl
        have hHdr1Val' : hdr1.val =
            TcpSegmentRfc.hdrR (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) [] 32 := by
          rw [hHdr1Val, hHdrLen, hEmpVal]; rfl
        rw [hSealedVal, hSealEq, hHdr1Val', hcEq]
        have hEnc := TcpSegmentRfc.encode_eq
          (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
          (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) [] [] [] rfl
          (by simp [loopbackSynAckOutgoing])
          (by simp [loopbackSynAckOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
            TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]) 32
          (by simp [loopbackSynAckOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
            TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR])
        simpa [loopbackSynAckSpec, TcpSegmentRfc.hdrR, hHdr1Val', hHdrLen] using hEnc
      have hWrite : output.Conn.write bRef bMut eRef eMut serverSeated synAckBuilt out = ok (true, sealed) := by
        have hLenOk : (32#usize + UScalar.cast .Usize 0#u64 : Result Usize) = ok 32#usize := by
          rw [hCast0]; exact StackDifftest.usize_add_eq 32#usize 0#usize 32#usize rfl
        have hBegSyn : output.Conn.begin_syn bRef bMut eRef eMut serverSeated synAckBuilt hdr 0#usize =
            ok (some sum0, hdr1) :=
          (TcpEffect.begin_syn_effect bRef bMut eRef eMut serverSeated synAckBuilt hdr 0#usize _).mpr
            (.mk hSeatedOut (by rw [hSeatedNet]; exact hBeg))
        have hWriteText0 : TcpEffect.writeText synAckBuilt = 0#usize := hCast0
        refine (TcpEffect.output_write_effect bRef bMut eRef eMut serverSeated synAckBuilt out (true, sealed)).mpr ?_
        rw [← hBackSealId]
        exact .written hLenOk hOutSliceLen
          (.full (by rw [TcpEffect.needs_full_header_val]; simp [synAckBuilt, synAckPlan, fl, arrive.SYN, arrive.ACK])
            hIdxHdr (by rw [hWriteText0]; exact hBegSyn))
          (by rw [hBack1]; exact .empty_text hWriteText0 hIdxSeal hSealCall)
      refine ⟨sealed, ?_, hSealedLen, hEncBytes⟩
      rw [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq]
      apply thenOk2 (loopback_step_clock_zero hostPrep hostClock)
      dsimp only [hostPrep]
      apply thenOk2 (loopback_vec_row_mut (loopbackSynTable serverSeated clientRow extra) 0#usize)
      have hGet0S : ((loopbackSynTable serverSeated clientRow extra).slice.val :
          List LoopbackTcpRow)[(0#usize : Usize).val]? = some serverSeated := by cases extra <;> rfl
      rw [hGet0S]
      have hStep0 :
          (do
            let (ok_, out1) ← output.Conn.write bRef bMut eRef eMut serverSeated synAckBuilt out
            if ok_ = true then
              let i ← if (0#u64 : U64) > serverSeated.now then ok 0#u64 else ok serverSeated.now
              let conn1 ← output.Conn.sent bRef bMut eRef eMut { serverSeated with now := i } synAckBuilt 0#u64
              ok (({ slice := (loopbackSynTable serverSeated clientRow extra).slice.set_opt 0#usize (some conn1) } : alloc.vec.Vec LoopbackTcpRow), out1)
            else
              ok (({ slice := (loopbackSynTable serverSeated clientRow extra).slice.set_opt 0#usize (some serverSeated) } : alloc.vec.Vec LoopbackTcpRow), out1)) =
          ok (loopbackSynTable serverAfter clientRow extra, sealed) := by
        apply thenOk2 hWrite
        rw [ite_eq_left rfl]
        apply thenOk (a := serverSeated.now) (by rw [ite_eq_right (by rw [hSeatedEq, hR.now]; decide)])
        have hRowEta : ({ serverSeated with now := serverSeated.now } : LoopbackTcpRow) = serverSeated := rfl
        rw [hRowEta]
        apply thenOk hSent
        cases extra <;> rfl
      apply thenOk2 hStep0
      apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
      cases extra with
      | none =>
        apply thenOk (loopback_row_count serverAfter clientRow)
        rw [ite_eq_left (by decide : (1#usize : Usize) < 2#usize)]
      | some spare =>
        have count : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            (loopbackThreeTcpRows serverAfter clientRow spare) = ok 3#usize := by
          change (do
            let table ← (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref
              (loopbackThreeTcpRows serverAfter clientRow spare)
            ok table.len) = _
          exact thenOk (a := (loopbackThreeTcpRows serverAfter clientRow spare).slice) rfl rfl
        apply thenOk count
        rw [ite_eq_left (by decide : (1#usize : Usize) < 3#usize)]
  have hAfterWakeEq : serverAfter.incarnation.timers.wake = 1000#u64 := by
    unfold serverAfter TcpEffect.sentFinalRow; split <;> exact hWake1000
  have hAfterTwEq : serverAfter.incarnation.tw_at_far = false := by
    unfold serverAfter TcpEffect.sentFinalRow
    split <;> (change serverSeated.incarnation.tw_at_far = false; rw [hSeatedEq]; exact hR.twAtFar)
  have hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
    have hQ0 : Tcp.offer vecTcpMemory hostAfter 0#usize 0#u64 = ok (none, hostAfter) :=
      loopback_tcp_row_prepare_quiet_at hostAfter serverAfter 0#usize
        (by cases extra <;> rfl) (by cases extra <;> rfl) hostClock
        (by rw [hAfterWakeEq]; decide) hAfterOwes
    have hQ1 : Tcp.offer vecTcpMemory hostAfter 1#usize 0#u64 = ok (none, hostAfter) :=
      loopback_tcp_row_prepare_quiet_at hostAfter clientRow 1#usize
        (by cases extra <;> rfl) (by cases extra <;> rfl) hostClock
        (by rw [clientWake]; decide) clientOwes
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose : Tcp.choose_len vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
      cases extra with
      | none =>
        exact loopback_choose_len_two_turn1_quiet hostAfter serverAfter clientRow
          hostOwed hostDeferred rfl rfl hQ0 hQ1
      | some spare =>
        obtain ⟨closed, owes, wake⟩ := spareQuiet spare rfl
        exact loopback_three_choose_quiet_from_one hostAfter serverAfter clientRow spare rfl
          hostOwed hostDeferred rfl closed owes wake hQ0 hQ1
    exact thenOk2 hChoose rfl
  refine ⟨{
    srvIss32, srvIss64, srvNext64, cliAck32, serverSeated, serverAfter, hostPrep, hostAfter, synAckBuilt,
    srvIssVal := hIssVal, srvNextVal := hNextVal, cliAckWire := hCliAckWire, cliAckVal := hCliAckVal,
    prepareSynAck := hPrep, hostPrepEq := rfl, emitSynAck := hEmit, hostAfterEq := rfl,
    afterState := by unfold serverAfter TcpEffect.sentFinalRow; split <;> (change serverSeated.incarnation.state = _; rw [hSeatedEq]; exact hR.state),
    afterEnds := by unfold serverAfter TcpEffect.sentFinalRow; split <;> (change serverSeated.incarnation.ends = _; rw [hSeatedEq]; exact hR.ends),
    afterIss := by unfold serverAfter TcpEffect.sentFinalRow; split <;> (change serverSeated.incarnation.send.iss = _; rw [hSeatedEq]),
    afterUna := by unfold serverAfter TcpEffect.sentFinalRow; split <;> (change serverSeated.incarnation.send.una = _; rw [hSeatedEq]),
    afterNext := by
      have hGtN : srvNext64 > self4.incarnation.send.next := by
        change srvNext64 > serverSeated.incarnation.send.next; rw [hSeatedEq]; exact hNextGt
      unfold serverAfter TcpEffect.sentFinalRow
      split <;>
        (change TcpEffect.sentNextSeq self4 synAckPlan srvNext64 = srvNext64
         unfold TcpEffect.sentNextSeq; simp [synAckPlan, hNextNe, hGtN]),
    afterMax := by
      have hGtM : srvNext64 > self4.incarnation.send.max := by
        change srvNext64 > serverSeated.incarnation.send.max; rw [hSeatedEq]; exact hNextGt
      unfold serverAfter TcpEffect.sentFinalRow
      split <;>
        (change TcpEffect.sentMaxSeq self4 srvNext64 = srvNext64
         unfold TcpEffect.sentMaxSeq; simp [hGtM]),
    afterRecvNext := by unfold serverAfter TcpEffect.sentFinalRow; split <;> (change serverSeated.incarnation.recv.next = _; rw [hSeatedEq]; exact hR.recvNext),
    afterRecvEdge := by unfold serverAfter TcpEffect.sentFinalRow; split <;> (change serverSeated.incarnation.recv.edge = _; rw [hSeatedEq]; exact hR.recvEdge),
    afterOwes := hAfterOwes,
    afterWake := hAfterWakeEq,
    afterTwAtFar := hAfterTwEq,
    afterReset := by unfold serverAfter TcpEffect.sentFinalRow; split <;> (change serverSeated.reset = _; rw [hSeatedEq]; exact hR.reset),
    afterReportsPending := by unfold serverAfter TcpEffect.sentFinalRow; split <;> (change serverSeated.reports.pending = _; rw [hSeatedEq]; exact hR.reportsPending),
    prepareQuiet := hPrepQuiet }, ?_⟩
  have seatedTx : TcpLayerTopInv.coldTx serverSeated = TcpLayerTopInv.coldTx serverSynRcvd := by
    rw [hSeatedEq]
    simp [TcpLayerTopInv.coldTx, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn,
      conn.Conn.agreed, conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.state, conn.Conn.send,
      hR.urgentActive]
  have seatedRx : TcpLayerTopInv.coldRx serverSeated = TcpLayerTopInv.coldRx serverSynRcvd := by
    rw [hSeatedEq]
    simp [TcpLayerTopInv.coldRx, conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.retrans,
      conn.Conn.ecn, conn.Conn.agreed, conn.Conn.recv_cold, hR.urgentActive]
  have seatedR1 : serverSeated.incarnation.retrans.r1_advised = false := by
    rw [hSeatedEq]
    exact hR.r1Clear
  have sentR1 : self9.incarnation.retrans.r1_advised = false :=
    loopback_syn_ack_arm_r1_clear serverSeated self5Pre synAckPlan srvNext64
      (by change serverSeated.incarnation.send.max = serverSeated.incarnation.send.una; rw [hSeatedEq])
      (bne_iff_ne.mpr hNextNe) hRetFar seatedR1
  have hFinal : serverAfter = { self9 with owes := false } := by
    simp [serverAfter, TcpEffect.sentFinalRow, hClr]
  change BareIpLoopbackServerSynAckFields serverSynRcvd serverAfter srvNext64 ∧
    (LoopbackSynRcvdStorage serverSynRcvd → BareIpLoopbackServerAckStorage serverAfter)
  rw [hFinal]
  refine ⟨?_, ?_⟩
  · refine {
      generation := ?_
      owned := ?_
      now := ?_
      idle := ?_
      earlyLen := ?_
      lastKeepAlive := ?_
      mask := by change serverSeated.incarnation.cold_mask = _; rw [hSeatedEq]
      nativeColdTx := seatedTx
      nativeColdRx := by
        rw [← seatedRx]
        simp only [TcpLayerTopInv.coldRx]
        congr 5
        exact sentR1.trans seatedR1.symm
      stamps := ?_
      sendShift := ?_
      sendWindow := ?_
      sendFin := ?_
      sendBuffer := ?_
      recvBuffer := ?_
      recvBufStart := ?_
      txBaseSum := ?_
      txMaxLen := ?_
      recvBufStorage := ?_
      recvBufLen := ?_
      recvEdgeOffset := ?_
      sacked := ?_
      flight := ?_
      rtt := ?_
      rttConfig := ?_
      karn := rfl
      retransmit := hRet1000
      timers := ?_
      sendBufLen := ?_
      flightRetryEnd := ?_
      recovery := ?_
      ackOwed := rfl
      resend := ?_
      keepAliveOwed := ?_
      noTimerHold := hEcnHoldOff
      receiveShift := ?_
      sendMss := ?_
      reset := ?_ }
    · change serverSeated.generation = _; rw [hSeatedEq]; exact hR.generation
    · change serverSeated.orphaned = _; rw [hSeatedEq]; exact hR.owned
    · change serverSeated.now = _; rw [hSeatedEq]; exact hR.now
    · change serverSeated.incarnation.idle = _; rw [hSeatedEq]; exact hR.idle
    · change serverSeated.early.len = _; rw [hSeatedEq]
    · change serverSeated.incarnation.last_keep_alive = _; rw [hSeatedEq]
    · change serverSeated.incarnation.agreed.stamps = _; rw [hSeatedEq]; exact hR.stamps
    · change serverSeated.incarnation.agreed.send_shift = _; rw [hSeatedEq]; exact hR.sendShift
    · change serverSeated.incarnation.send.window = _; rw [hSeatedEq]; exact hR.sendWindow
    · change serverSeated.incarnation.send.fin = _; rw [hSeatedEq]; exact hR.sendFin
    · change serverSeated.send_buffer = _; rw [hSeatedEq]
    · change serverSeated.recv_buffer = _; rw [hSeatedEq]
    · change serverSeated.recv_buffer.start = _; rw [hSeatedEq]; exact hR.recvBufStart
    · change ∃ pc, fictionet_proto_tcp.segment.pseudo_const serverSeated.incarnation.ends.network =
          ok pc ∧ serverSeated.incarnation.tx_base_sum.val =
            pc.val + serverSeated.incarnation.ends.local_port.val + serverSeated.incarnation.ends.remote_port.val
      rw [hSeatedEq]
      exact hR.txBaseSum
    · change fictionet_proto_tcp.segment.max_segment_len serverSeated.incarnation.ends.network =
        ok serverSeated.incarnation.tx_max_len
      rw [hSeatedEq]
      exact hR.txMaxLen
    · change serverSeated.recv_buffer.storage = _; rw [hSeatedEq]; exact hR.recvBufStorage
    · change serverSeated.recv_buffer.len = _; rw [hSeatedEq]; exact hR.recvBufLen
    · change serverSeated.incarnation.recv.edge.val = serverSeated.incarnation.recv.next.val + 8192
      rw [hSeatedEq, hR.recvEdge, hR.recvNext]
      exact hCliEdge
    · change serverSeated.sacked = _; rw [hSeatedEq]
    · change serverSeated.flight = _; rw [hSeatedEq]
    · change serverSeated.incarnation.rtt = _; rw [hSeatedEq]
    · change serverSeated.incarnation.rtt_config = _; rw [hSeatedEq]
    · have adjusted : self9.incarnation.timers =
          { conn.Timers.NONE with retransmit := 1000#u64, wake := 1000#u64 } := by
        change conn.Timers.mk self8.incarnation.timers.retransmit self8.incarnation.timers.persist
          self8.incarnation.timers.time_wait self8.incarnation.timers.ack
          self8.incarnation.timers.idle wake64 = _
        rw [hRet1000, hPersFar, hTwFar, hAckFar, hIdleFar, hWake1000]
        simp [conn.Timers.NONE, seq.FAR]
      exact adjusted
    · change serverSeated.send_buffer.len = _; rw [hSeatedEq]; exact hR.sendBufLen
    · change serverSeated.flight.retry_end = _; rw [hSeatedEq]; exact hR.flightRetryEnd
    · change serverSeated.incarnation.congestion.recovery = _; rw [hSeatedEq]; exact hR.recovery
    · change serverSeated.incarnation.resend = _; rw [hSeatedEq]; exact hR.resend
    · change serverSeated.incarnation.keep_alive_owed = _; rw [hSeatedEq]; exact hR.keepAliveOwed
    · change serverSeated.incarnation.agreed.receive_shift = _; rw [hSeatedEq]; exact hR.receiveShift
    · change serverSeated.incarnation.agreed.send_mss = _; rw [hSeatedEq]; exact hR.sendMss
    · change serverSeated.reset = _; rw [hSeatedEq]; exact hR.reset
  · intro input
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change RingWf (bufLaw vecTcpStorageLaws) serverSeated.send_buffer
      rw [hSeatedEq]; exact input.ring
    · unfold RowFlightWf
      change FlightWf (runsLaw vecTcpStorageLaws) serverSeated.flight _ _ _ _
      have hFlight : serverSeated.flight = serverSynRcvd.flight := by rw [hSeatedEq]
      rw [hFlight]
      exact input.flight _ _ _ _
    · change TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) serverSeated.sacked _ _
      have hSacked : serverSeated.sacked = serverSynRcvd.sacked := by rw [hSeatedEq]
      rw [hSacked]
      exact input.sacked _ _
    · refine ⟨?_, ?_, ?_⟩
      · change serverSeated.incarnation.congestion.mss.val ≤ 65535
        rw [hSeatedEq]; exact input.congestionMss
      · change seq.CYCLE.val ≤ serverSeated.incarnation.congestion.recover.val
        rw [hSeatedEq]; exact hIssLo
      · change serverSeated.incarnation.congestion.recover.val < seq.LIMIT.val
        rw [hSeatedEq]
        change srvIss64.val < seq.LIMIT.val
        omega
    · change (RttProofs.config serverSeated.incarnation.rtt_config).Valid
      rw [hSeatedEq]; exact input.rttConfig
    · change (RttProofs.tcp serverSeated.incarnation.rtt).Bounded
      rw [hSeatedEq]; exact input.rtt

theorem bare_ip_loopback_tcp_syn_ack_tx_with_storage
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64)
    (hCliIss : cliIss64.val = seq.CYCLE.val + synTx.iss32.val)
    (hCliNext : cliNext64.val = cliIss64.val + 1)
    (hCliEdge : cliEdge64.val = cliNext64.val + 8192)
    (hR : LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64) :
    ∃ tx : BareIpLoopbackSynAckTxOutcome opened synTx serverSynRcvd cliIss64 cliNext64 cliEdge64,
      BareIpLoopbackServerSynAckFields serverSynRcvd tx.serverAfter tx.srvNext64 ∧
      (LoopbackSynRcvdStorage serverSynRcvd → BareIpLoopbackServerAckStorage tx.serverAfter) := by
  obtain ⟨tx, fields, storage⟩ := bare_ip_loopback_native_syn_ack_tx synTx.hostAfter synTx.rowAfter none
    synTx.iss32 serverPort clientPort tcpKey
    (by rw [synTx.hostAfterEq]; exact opened.hostClock)
    (by rw [synTx.hostAfterEq]; exact opened.hostOwedLen)
    (by rw [synTx.hostAfterEq]; exact opened.hostDeferredMask)
    (by rw [synTx.hostAfterEq]; rfl) (by rw [synTx.hostAfterEq]; exact opened.hostKey)
    synTx.afterWake synTx.afterOwes (by intro spare impossible; cases impossible)
    serverSynRcvd cliIss64 cliNext64 cliEdge64 hCliIss hCliNext hCliEdge hR
  exact ⟨⟨tx.srvIss32, tx.srvIss64, tx.srvNext64, tx.cliAck32, tx.serverSeated, tx.serverAfter,
    tx.hostPrep, tx.hostAfter, tx.synAckBuilt, tx.srvIssVal, tx.srvNextVal, tx.cliAckWire, tx.cliAckVal,
    tx.prepareSynAck, tx.hostPrepEq, tx.emitSynAck, tx.hostAfterEq, tx.afterState, tx.afterEnds,
    tx.afterIss, tx.afterUna, tx.afterNext, tx.afterMax, tx.afterRecvNext, tx.afterRecvEdge,
    tx.afterOwes, tx.afterWake, tx.afterTwAtFar, tx.afterReset, tx.afterReportsPending, tx.prepareQuiet⟩,
    fields, storage⟩

theorem bare_ip_loopback_tcp_syn_ack_tx_with_server_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64)
    (hCliIss : cliIss64.val = seq.CYCLE.val + synTx.iss32.val)
    (hCliNext : cliNext64.val = cliIss64.val + 1)
    (hCliEdge : cliEdge64.val = cliNext64.val + 8192)
    (hR : LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64) :
    ∃ tx : BareIpLoopbackSynAckTxOutcome opened synTx serverSynRcvd cliIss64 cliNext64 cliEdge64,
      BareIpLoopbackServerSynAckFields serverSynRcvd tx.serverAfter tx.srvNext64 := by
  obtain ⟨tx, hFields, _⟩ := bare_ip_loopback_tcp_syn_ack_tx_with_storage opened synTx
    serverSynRcvd cliIss64 cliNext64 cliEdge64 hCliIss hCliNext hCliEdge hR
  exact ⟨tx, hFields⟩

/-- Constructive TCP SYN-ACK prepare, exact RFC wire emission, and post-SYN-ACK
quiet check for server `row 0` in `SynReceived` at `now = 0`. -/
theorem bare_ip_loopback_tcp_syn_ack_tx
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64)
    (hCliIss : cliIss64.val = seq.CYCLE.val + synTx.iss32.val)
    (hCliNext : cliNext64.val = cliIss64.val + 1)
    (hCliEdge : cliEdge64.val = cliNext64.val + 8192)
    (hR : LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64) :
    Nonempty (BareIpLoopbackSynAckTxOutcome opened synTx serverSynRcvd cliIss64 cliNext64 cliEdge64) := by
  obtain ⟨tx, _⟩ := bare_ip_loopback_tcp_syn_ack_tx_with_server_fields opened synTx
    serverSynRcvd cliIss64 cliNext64 cliEdge64 hCliIss hCliNext hCliEdge hR
  exact ⟨tx⟩

#print axioms bare_ip_loopback_native_syn_ack_tx
#print axioms bare_ip_loopback_tcp_syn_ack_tx_with_server_fields
#print axioms bare_ip_loopback_tcp_syn_ack_tx_with_storage
#print axioms BareIpLoopbackSynAckTxOutcome
#print axioms bare_ip_loopback_tcp_syn_ack_tx

end StackGlue.Poll
