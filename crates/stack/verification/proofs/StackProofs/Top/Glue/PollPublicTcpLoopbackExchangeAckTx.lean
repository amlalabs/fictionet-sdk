import TcpLayer.Lemmas.Flight.NoText
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckRx
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.PlanOpen
import TcpLayer.Effect.Output.PlanNoResend
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.WindowField
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Arrive.Offered
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedSpec
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! # Bare-IP loopback TCP third-poll client bare ACK row-level TX

Proves row-level `loopback_conn_ack_tx`: for an `Established` client row right
after taking the server's SYN-ACK, `output.Conn.plan`, `output.Conn.build`,
`output.Conn.write`, and `output.Conn.sent` produce the exact 20-byte RFC bare
ACK segment (`flags = ACK`, `window = 8192`, empty options) and leave the
client row quiet (`ack_owed = false`, `owes = false`, `timers = NONE`),
together with `loopback_send_of_with_ack` and `loopback_choose_len_two_turn1_pick1`. -/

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

/-- Outgoing 20-byte bare ACK descriptor emitted by the client during the third
poll (`flags = ACK`, `window = 8192`, empty TCP options). -/
def loopbackAckOutgoing (serverPort clientPort : U16) (cliAck32 srvAck32 : U32) :
    fictionet_proto_tcp.segment.Outgoing :=
  { source_port := clientPort
    destination_port := serverPort
    sequence := cliAck32
    acknowledgment := srvAck32
    flags := arrive.ACK
    window := 8192#u16
    urgent := 0#u16
    options := TcpLayerSegmentOut.estSummary none }

/-- RFC segment specification corresponding to `loopbackAckOutgoing`. -/
def loopbackAckSpec (serverPort clientPort : U16) (cliAck32 srvAck32 : U32) :
    TcpProtoSpec.Segment :=
  TcpSegmentRfc.segOf (loopbackAckOutgoing serverPort clientPort cliAck32 srvAck32) [] []

/-- Loopback IPv4 send descriptor for a 20-byte bare TCP ACK segment. -/
def loopbackAckIpSend : fictionet_interface_datagrams.IpSend U32 Unit :=
  { loopbackSynIpSend with payload := 20#u32 }

/-- Field summary of client `row 1` after emitting the 20-byte bare ACK during
the third poll (`Established`, `ack_owed = false`, `owes = false`, quiet timers). -/
structure LoopbackClientQuietEstabFields (row : LoopbackTcpRow)
    (serverPort clientPort : U16)
    (cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 : U64) : Prop where
  state : row.incarnation.state = .Established
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := clientPort, remote_port := serverPort }
  sendIss : row.incarnation.send.iss = cliIss64
  sendUna : row.incarnation.send.una = cliNext64
  sendNext : row.incarnation.send.next = cliNext64
  sendMax : row.incarnation.send.max = cliNext64
  sendFin : row.incarnation.send.fin = .None
  sendWindow : row.incarnation.send.window = 8192#u64 ∧ LoopbackSendOpen row.incarnation.send
  recvIrs : row.incarnation.recv.irs = srvIss64
  recvNext : row.incarnation.recv.next = srvNext64
  recvEdge : row.incarnation.recv.edge = srvEdge64
  recvFin : row.incarnation.recv.fin = false
  agreedEcn : row.incarnation.agreed.ecn = .Off
  ackOwed : row.incarnation.ack_owed = false
  owes : row.owes = false
  generation : row.generation = 2#u64
  owned : row.orphaned = false
  now : row.now = 0#u64
  timers : row.incarnation.timers = conn.Timers.NONE
  twAtFar : row.incarnation.tw_at_far = false
  reset : row.reset = .None
  reportsPending : row.reports.pending = false
  recvBufLen : row.recv_buffer.len = 0#usize
  recvBufOrigin : row.recv_buffer.start = 0#usize
  emptyFlight : ∀ iss una maxBound textBound,
    FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una maxBound textBound
  sackedLen : row.sacked.len = 0#usize
  coldSound : ColdMaskSound row
  congestionWf : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  congestionRecovery : row.incarnation.congestion.recovery = .None
  issFloor : seq.CYCLE.val ≤ cliIss64.val
  issBelow : cliIss64.val < cliNext64.val
  sendAckBound : cliNext64.val + 6 ≤ seq.LIMIT.val
  recvEdgeValue : srvEdge64.val = srvNext64.val + 8192
  recvBound : srvNext64.val < 2 ^ 61
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  noTimerHold : row.incarnation.ecn.timer_hold = false
  rttConfigDefault : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rttBounded : (RttProofs.tcp row.incarnation.rtt).Bounded
  sendBufLen : row.send_buffer.len = 0#usize
  sendBufOrigin : row.send_buffer.start = 0#usize
  sendBufStorage : row.send_buffer.storage = loopbackTcpBuf
  recvBufStorage : row.recv_buffer.storage = loopbackTcpBuf
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  stamps : row.incarnation.agreed.stamps = .Off
  initialWndSent : row.incarnation.send_cold.iw_sent = 0#u64
  cwnd : row.incarnation.congestion.cwnd = 4380#u64
  rtoFloor : 1000 ≤ row.incarnation.rtt.rto.val
  rtoCap : row.incarnation.rtt.rto.val ≤ 60000
  keepAliveFar : row.incarnation.last_keep_alive = seq.FAR
  txBaseSum : ∃ pc : U64,
    fictionet_proto_tcp.segment.pseudo_const
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + clientPort.val + serverPort.val
  txMaxLen : row.incarnation.tx_max_len = 65515#usize
  earlyLen : row.early.len = 0#usize
  initialWindow : (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val
  coldTxClear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  idle : row.incarnation.idle = .Off
  resend : row.incarnation.resend = .No
  retryEnd : row.flight.retry_end = 0#u64
  keepAliveOwed : row.incarnation.keep_alive_owed = .No
  settings : row.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 }

/-- Loopback IPv4 `send_of_with` witness for a 20-byte bare TCP ACK segment. -/
theorem loopback_send_of_with_ack :
    send_of_with (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      20#usize 0#u8 none = ok loopbackAckIpSend := by
  rw [TcpEffect.send_of_with_eq, TcpEffect.addresses_of_eq]
  dsimp only
  have hAddr : addresses.Address.v4 bareIpLoopbackCidr.address = ok (.V4 loopbackIpv4Octets) := by
    unfold addresses.Address.v4
    simp only [lift, Std.bind_ok, ok.injEq, addresses.Address.V4.injEq]
    apply Aeneas.Std.Array.ext
    rw [CodecMeaning.u32_to_be_bytes]
    unfold bareIpLoopbackCidr loopbackIpv4Octets; decide
  have hU32Max : core.num.U32.MAX = 4294967295#u32 :=
    UScalar.eq_of_val_eq (by unfold core.num.U32.MAX U32.rMax; decide)
  have hLen20 : fictionet_interface_datagrams.length 20#usize = ok 20#u32 := by
    unfold fictionet_interface_datagrams.length
    rw [hU32Max,
      show lift (UScalar.cast .Usize 4294967295#u32) = ok (UScalar.cast .Usize 4294967295#u32) from rfl,
      Std.bind_ok, ite_eq_right (by intro hGt; scalar_tac)]
    congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)
  rw [hAddr, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.uncurry_apply_pair, hLen20, Std.bind_ok]
  rfl

private theorem loopback_window_offered_8192_at_full (row : LoopbackTcpRow)
    (hBuf : row.recv_buffer.storage = loopbackTcpBuf)
    (hLen : row.recv_buffer.len = 0#usize)
    (hDiff : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8192) :
    conn.Conn.window_offered bRef bMut eRef eMut row = ok 8192#u64 := by
  have hAsRef : bRef.as_ref row.recv_buffer.storage = ok row.recv_buffer.storage.slice := rfl
  have hSLen : row.recv_buffer.storage.slice.len = 8192#usize := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val, hBuf]; exact loopback_tcp_buf_len
  have hRoom8192 : ring.Ring.room bRef bMut row.recv_buffer = ok 8192#usize := by
    unfold ring.Ring.room; rw [hAsRef, Std.bind_ok, hSLen, hLen]
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by scalar_tac))
    rwa [show v = 8192#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
  have hKept8192 : core.num.U64.saturating_sub row.incarnation.recv.edge row.incarnation.recv.next =
      8192#u64 := UScalar.eq_of_val_eq (by
    rw [TcpLayerScoreboard.sat_val]; have h8 : (8192#u64 : U64).val = 8192 := rfl; omega)
  have hCast8192 : UScalar.cast .U64 8192#usize = 8192#u64 :=
    UScalar.eq_of_val_eq (by scalar_tac)
  simp only [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq, conn.Conn.room_eq,
    TcpEffect.sub0_eq, Std.bind_ok, hRoom8192, hKept8192, hCast8192, ↓reduceIte]

/-- Two-row `Tcp.choose_len` starting at `turn = 1` when `row 1` immediately
produces a segment of length `len`. -/
theorem loopback_choose_len_two_turn1_pick1 (h h1 : AppVecTcpHost)
    (r0 r1 : LoopbackTcpRow)
    (hOwed : h.owed_len = 0#usize) (hDef : h.deferred_mask = 0#u8)
    (hRows : h.rows = loopbackTwoTcpRows r0 r1) (hTurn : h.turn = 1#usize)
    (len : Usize) (hRow1 : Tcp.offer vecTcpMemory h 1#usize 0#u64 = ok (some len, h1)) :
    Tcp.choose_len vecTcpMemory h 0#u64 = ok (some len, h1) := by
  have hClk0 : seq.clock_at 0#u64 = ok 0#u64 := by
    unfold seq.clock_at
    rw [ite_eq_left (by unfold seq.FAR core.num.U64.MAX U64.rMax; decide)]
  rw [TcpEffect.Tcp.choose_len_eq]
  apply thenOk hClk0
  rw [hOwed, hDef]
  rw [ite_eq_right (by decide : ¬ (((0#usize : Usize) > 0#usize) || (0#u8 != 0#u8)) = true)]
  apply thenOk (by rw [hRows]; exact loopback_row_count r0 r1)
  rw [ite_eq_left (by decide : (2#usize : Usize) > 0#usize)]
  apply thenOk (a := 1#usize) (by rw [hTurn, ite_eq_left (by decide)])
  rw [TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 h 2#usize 1#usize 1#usize
    (by decide) (by decide)]
  exact thenOk2 hRow1 rfl

/-- Row-level bare-IP loopback client 20-byte bare ACK plan, build, RFC wire
serialization, and post-send update, reusable across two-row and three-row
socket tables. -/
theorem loopback_conn_ack_tx_and_mask (clientEstab : LoopbackTcpRow)
    (serverPort clientPort : U16) (cliIss32 cliAck32 srvIss32 : U32)
    (cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 : U64)
    (hE : LoopbackClientEstabFields clientEstab serverPort clientPort
      cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64)
    (hCliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val)
    (hCliNextVal : cliNext64.val = cliIss64.val + 1)
    (hCliAckWire : seq.wire cliNext64 = ok cliAck32)
    (hSrvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val)
    (hSrvNextVal : srvNext64.val = srvIss64.val + 1)
    (hSrvEdgeVal : srvEdge64.val = srvNext64.val + 8192) :
    ∃ (srvAck32 : U32) (clientQuiet : LoopbackTcpRow),
      let ackPlan : output.Plan := { seq := cliNext64, text := 0#u64, flags := arrive.ACK }
      let ackBuilt : output.Built := { plan := ackPlan, header := 20#usize, window := 8192#u16 }
      seq.wire srvNext64 = ok srvAck32 ∧
      srvAck32.val = (srvIss32.val + 1) % 2 ^ 32 ∧
      output.Conn.plan bRef bMut eRef eMut clientEstab = ok (.Segment ackPlan) ∧
      output.Conn.build bRef bMut eRef eMut clientEstab ackPlan = ok (some ackBuilt) ∧
      (∀ out : Slice U8, out.length = 20 →
        ∃ out' : Slice U8,
          output.Conn.write bRef bMut eRef eMut clientEstab ackBuilt out = ok (true, out') ∧
          out'.length = 20 ∧
          TcpSegmentRfc.tb out'.val =
            TcpProtoSpec.WireRoundTrip.encode
              (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
              (loopbackAckSpec serverPort clientPort cliAck32 srvAck32)) ∧
      output.Conn.sent bRef bMut eRef eMut clientEstab ackBuilt 0#u64 = ok clientQuiet ∧
      LoopbackClientQuietEstabFields clientQuiet serverPort clientPort
        cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 ∧
      clientQuiet.incarnation.cold_mask = clientEstab.incarnation.cold_mask := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  have hSrvAckWire0 : ∃ srvAck32 : U32, seq.wire srvNext64 = ok srvAck32 ∧
      srvAck32.val = (srvIss32.val + 1) % 2 ^ 32 := by
    rw [TcpEffect.wire_eq]
    refine ⟨UScalar.cast .U32 (srvNext64 &&& 4294967295#u64), rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    have hand : (srvNext64 &&& 4294967295#u64).val = srvNext64.val &&& (4294967295#u64).val := rfl
    have hm : (4294967295#u64).val = 2 ^ 32 - 1 := by decide
    have hcyc : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    simp only [UScalarTy.numBits]
    rw [hand, hm, Nat.and_two_pow_sub_one_eq_mod, hSrvNextVal, hSrvIssVal, hcyc, Nat.add_assoc,
      Nat.add_mod_left, Nat.mod_mod]
  obtain ⟨srvAck32, hSrvAckWire, hSrvAckVal⟩ := hSrvAckWire0
  let ackPlan : output.Plan := { seq := cliNext64, text := 0#u64, flags := arrive.ACK }
  let ackBuilt : output.Built := { plan := ackPlan, header := 20#usize, window := 8192#u16 }
  have hUnsent0 : conn.Conn.unsent bRef bMut eRef eMut clientEstab = ok 0#u64 := by
    unfold conn.Conn.unsent
    have hCast0 : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    rw [hE.sendBufLen, TcpEffect.sub0_eq, Std.bind_ok, hCast0, lift, Std.bind_ok, TcpEffect.sub0_eq]
    congr 1; exact UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_sub_val]; have h0 : (0#u64 : U64).val = 0 := rfl; omega)
  have hPlanAck : output.Conn.plan_ack bRef bMut eRef eMut clientEstab = ok (some ackPlan) := by
    have hEq : TcpEffect.ackPlan clientEstab = ackPlan := by
      unfold TcpEffect.ackPlan
      rw [TcpEffect.emptySeqOf_idle (hE.sendMax.trans hE.sendUna.symm), hE.sendMax]
    rw [← hEq]
    refine (TcpEffect.plan_ack_effect bRef bMut eRef eMut _ _).mpr (.owed hE.ackOwed ?_)
    rw [hE.state]; rintro (h | h | h) <;> cases h
  have hPlanNoResend : output.Conn.plan_no_resend bRef bMut eRef eMut clientEstab = ok (.Segment ackPlan) :=
    (TcpEffect.plan_no_resend_effect bRef bMut eRef eMut _ _).mpr
      (.ack_only hUnsent0 hE.sendFin hE.keepAliveOwed hPlanAck rfl)
  have hNextNeIss : clientEstab.incarnation.send.next ≠ clientEstab.incarnation.send.iss := by
    rw [hE.sendNext, hE.sendIss]
    intro h; have := congrArg UScalar.val h; omega
  have hNoRetry : fictionet_layer_tcp.flight.Flight.has_retry clientEstab.flight = ok false := by
    unfold fictionet_layer_tcp.flight.Flight.has_retry
    rw [hE.retryEnd]; rfl
  have hPlanOpen : output.Conn.plan_open bRef bMut eRef eMut clientEstab = ok (.Segment ackPlan) :=
    (TcpEffect.plan_open_effect bRef bMut eRef eMut _ _).mpr
      (.fresh hNextNeIss hE.resend (Or.inl hNoRetry) hPlanNoResend)
  have hPlan : output.Conn.plan bRef bMut eRef eMut clientEstab = ok (.Segment ackPlan) :=
    (TcpEffect.plan_effect bRef bMut eRef eMut _ _).mpr (.opened (Or.inl hE.state) hPlanOpen)
  have hWinOff : conn.Conn.window_offered bRef bMut eRef eMut clientEstab = ok 8192#u64 :=
    loopback_window_offered_8192_at_full clientEstab hE.recvBufStorage hE.recvBufLen
      (by rw [hE.recvEdge, hE.recvNext]; exact hSrvEdgeVal)
  have hShr0 : (8192#u64 >>> 0#u8 : Result U64) = ok 8192#u64 := by
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec (U64.ShiftRight_spec 8192#u64 0#u8 (by decide))
    rwa [show v = 8192#u64 from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
  have hWinField : output.Conn.window_field bRef bMut eRef eMut clientEstab ackPlan.flags =
      ok 8192#u16 := by
    have hCast16 : UScalar.cast .U16 8192#u64 = 8192#u16 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    rw [← hCast16]
    refine (TcpEffect.window_field_effect bRef bMut eRef eMut _ _ _).mpr
      (.scaled (by dsimp only [ackPlan]; unfold arrive.ACK arrive.SYN; decide)
        hWinOff (by rw [hE.receiveShift]; exact hShr0)
        (by rw [TcpEffect.min64_eq]; unfold TcpEffect.lesser; rfl)
        (rounded := none) (by simp only [TcpEffect.tryRoundedWindow, hE.receiveShift, ↓reduceIte]))
  have hNotFull : output.Conn.needs_full_header bRef bMut eRef eMut clientEstab ackPlan = ok false := by
    rw [TcpEffect.needs_full_header_val, hE.coldTxClear]
    dsimp only [ackPlan]; unfold arrive.ACK arrive.SYN; rfl
  have hCast0 : UScalar.cast .Usize (0#u64 : U64) = 0#usize :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have hBuild : output.Conn.build bRef bMut eRef eMut clientEstab ackPlan = ok (some ackBuilt) := by
    have hEqBuilt : output.Built.mk ackPlan
        (TcpEffect.buildFastHeader clientEstab.incarnation.agreed.stamps) 8192#u16 = ackBuilt := by
      rw [hE.stamps]; rfl
    rw [← hEqBuilt]
    refine (TcpEffect.build_effect bRef bMut eRef eMut _ _ _).mpr
      (.fast hWinField hNotFull (by rw [hE.stamps]; dsimp only [ackPlan]; rw [hCast0]; unfold TcpEffect.buildFastCap; decide))
  have hWrite : ∀ out : Slice U8, out.length = 20 →
      ∃ out' : Slice U8,
        output.Conn.write bRef bMut eRef eMut clientEstab ackBuilt out = ok (true, out') ∧
        out'.length = 20 ∧
        TcpSegmentRfc.tb out'.val =
          TcpProtoSpec.WireRoundTrip.encode
            (TcpSegmentRfc.netOf net) (loopbackAckSpec serverPort clientPort cliAck32 srvAck32) := by
    intro out hOutLen
    have hOutSliceLen : Slice.len out = 20#usize :=
      UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hOutLen)
    obtain ⟨⟨hdr, backHdr⟩, hIdxHdr, hHdrVal, hHdrLen, hBackHdr⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 20#usize } out
        (by simp [hOutLen]))
    have hBackId : ∀ s : Slice U8, s.length = 20 → backHdr s = s := by
      intro s hs
      have hLenS : s.val.length = 20 := hs
      have hLenOut : out.val.length = 20 := hOutLen
      apply Slice.ext; rw [hBackHdr s]
      rw [TcpSegmentRfc.setSlice_zero _ _ (by omega), List.drop_of_length_le (by omega), List.append_nil]
    obtain ⟨pc, hPc, hBaseSumVal⟩ := hE.txBaseSum
    have hPcBound : pc.val < 2 ^ 34 := by
      obtain ⟨pc0, hPc0, hLt⟩ := loopback_v4_pseudo_const
      rw [Result.ok_injective (hPc.symm.trans hPc0)]; exact hLt
    have h16 : (2 : Nat) ^ UScalarTy.U16.numBits = 2 ^ 16 := by decide
    have hCliP : clientPort.val < 2 ^ 16 := by have := clientPort.hBounds; rwa [h16] at this
    have hSrvP : serverPort.val < 2 ^ 16 := by have := serverPort.hBounds; rwa [h16] at this
    have hBaseBound : clientEstab.incarnation.tx_base_sum.val < 137438953472 := by omega
    have hMaxLenOk : fictionet_proto_tcp.segment.max_segment_len net = ok clientEstab.incarnation.tx_max_len := by
      rw [hE.txMaxLen]; rfl
    obtain ⟨sum0, hdr1, hBegEst, hHdr1Len0⟩ :=
      TcpLayerSegmentOut.begin_established_total clientEstab.incarnation.tx_base_sum
        clientEstab.incarnation.tx_max_len clientPort serverPort cliAck32 srvAck32
        arrive.ACK 8192#u16 none hdr 0#usize hBaseBound
        (by rw [hE.txMaxLen]; decide) (by simpa using hHdrLen)
        (by rw [hE.txMaxLen, hHdrLen]; decide)
    have hHdr1Len : hdr1.length = 20 := by rw [hHdr1Len0, hHdrLen]; rfl
    obtain ⟨_, hHdr1Val, hSumHolds⟩ :=
      TcpLayerSegmentOut.begin_established_spec net clientEstab.incarnation.tx_base_sum pc
        clientEstab.incarnation.tx_max_len clientPort serverPort cliAck32 srvAck32
        arrive.ACK 8192#u16 none hdr 0#usize sum0 hdr1 hPc hBaseSumVal hMaxLenOk hBegEst
    have hBack1 : backHdr hdr1 = hdr1 := hBackId hdr1 hHdr1Len
    obtain ⟨⟨hdrSeal, backSeal⟩, hIdxSeal, hSealVal, hSealLen, hBackSeal⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := 20#usize } hdr1
        (by simp [hHdr1Len]))
    have hSealEq : hdrSeal = hdr1 := by
      apply Slice.ext; rw [hSealVal]; simp [List.slice, hHdr1Len]
    obtain ⟨c, hcVal, hcEq⟩ := Library.ok_of_spec (CodecMeaning.value_holds _ _ hSumHolds)
    obtain ⟨sealed, hPut16, hSealedVal⟩ := Library.ok_of_spec
      (TcpSegmentRfc.put16_spec hdrSeal 16#usize c (by simp [hSealLen]))
    have hSealCall : fictionet_proto_tcp.segment.seal hdrSeal sum0 = ok sealed := by
      unfold fictionet_proto_tcp.segment.seal; rw [hcVal, Std.bind_ok]; exact hPut16
    have hSealedLen : sealed.length = 20 := by
      show sealed.val.length = 20; rw [hSealedVal]; simp [TcpSegmentRfc.wr, hSealLen]
    have hBackSealId : backSeal sealed = sealed := by
      have hLenSealed : sealed.val.length = 20 := hSealedLen
      have hLenHdr1 : hdr1.val.length = 20 := hHdr1Len
      apply Slice.ext; rw [hBackSeal sealed]
      rw [TcpSegmentRfc.setSlice_zero _ _ (by omega), List.drop_of_length_le (by omega), List.append_nil]
    have hEncBytes : TcpSegmentRfc.tb sealed.val =
        TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf net)
          (loopbackAckSpec serverPort clientPort cliAck32 srvAck32) := by
      have hHdr1Val' : hdr1.val =
          TcpSegmentRfc.hdrR (loopbackAckOutgoing serverPort clientPort cliAck32 srvAck32) [] 20 := by
        rw [hHdr1Val, hHdrLen]; rfl
      rw [hSealedVal, hSealEq, hHdr1Val', hcEq]
      have hEnc := TcpSegmentRfc.encode_eq net
        (loopbackAckOutgoing serverPort clientPort cliAck32 srvAck32) [] [] [] rfl
        (by simp [loopbackAckOutgoing, TcpLayerSegmentOut.estSummary])
        (by simp [loopbackAckOutgoing, TcpLayerSegmentOut.estSummary_optBytesR_none]) 20
        (by simp [loopbackAckOutgoing, TcpLayerSegmentOut.estSummary_optBytesR_none])
      simpa [loopbackAckSpec, TcpSegmentRfc.hdrR, hHdr1Val', hHdrLen] using hEnc
    have hWriteOk : output.Conn.write bRef bMut eRef eMut clientEstab ackBuilt out = ok (true, sealed) := by
      have hLenOk : (20#usize + UScalar.cast .Usize 0#u64 : Result Usize) = ok 20#usize := by
        rw [hCast0]; exact StackDifftest.usize_add_eq 20#usize 0#usize 20#usize rfl
      have hWriteText0 : TcpEffect.writeText ackBuilt = 0#usize := hCast0
      refine (TcpEffect.output_write_effect bRef bMut eRef eMut clientEstab ackBuilt out (true, sealed)).mpr ?_
      rw [← hBackSealId]
      exact .written hLenOk hOutSliceLen
        (.established hNotFull
          (.ack (by dsimp only [ackBuilt, ackPlan]; unfold arrive.ACK; decide)
            (by rw [hE.recvNext]; exact hSrvAckWire))
          (.off hE.stamps)
          hCliAckWire hIdxHdr
          (by rw [hE.ends, hWriteText0]; exact hBegEst))
        (by rw [hBack1]; exact .empty_text hWriteText0 hIdxSeal hSealCall)
    exact ⟨sealed, hWriteOk, hSealedLen, hEncBytes⟩
  have hAdd0 : (cliNext64 + 0#u64 : Result U64) = ok cliNext64 := by
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := cliNext64) (y := 0#u64) (by scalar_tac))
    rwa [show v = cliNext64 from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
  have hSynFin0 : TcpEffect.sentSynFin ackPlan = 0#u8 := by
    unfold TcpEffect.sentSynFin; dsimp only [ackPlan]; unfold arrive.ACK arrive.SYN arrive.FIN; decide
  have hRepFinF : TcpEffect.sentRepairsFin clientEstab ackPlan = false := by
    unfold TcpEffect.sentRepairsFin; dsimp only [ackPlan]
    rw [show decide ((0#u64 : U64) > 0#u64) = false by decide,
      show (arrive.ACK &&& arrive.FIN != 0#u8) = false by unfold arrive.ACK arrive.FIN; decide]
    simp
  let cleared : LoopbackTcpRow := { clientEstab with incarnation.wait_v6 := 0#u128 }
  let preOffered : LoopbackTcpRow :=
    TcpEffect.sentPreOffered cleared ackPlan cliNext64 cleared.flight
  have hShlWin : core.convert.num.FromU64U16.from 8192#u16 <<< preOffered.incarnation.agreed.receive_shift =
      ok 8192#u64 := by
    have hCast : core.convert.num.FromU64U16.from 8192#u16 = 8192#u64 :=
      UScalar.eq_of_val_eq (by change (UScalar.cast .U64 8192#u16).val = 8192; rw [UScalar.cast_val_eq]; decide)
    have hSh0 : preOffered.incarnation.agreed.receive_shift = 0#u8 := hE.receiveShift
    rw [hCast, hSh0]
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (UScalar.ShiftLeft_spec 8192#u64 0#u8 (UScalar.size .U64) (by decide) rfl)
    rwa [show v = 8192#u64 from UScalar.eq_of_val_eq (by
      have hSz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
      rw [hvv, hSz]; decide)] at hv
  have hAddEdge : preOffered.incarnation.recv.next + 8192#u64 = ok srvEdge64 := by
    change clientEstab.incarnation.recv.next + 8192#u64 = ok srvEdge64
    rw [hE.recvNext]
    have h8192 : (8192#u64 : U64).val = 8192 := rfl
    have hCyc : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    have hB : srvIss32.val < 2 ^ 32 := srvIss32.hBounds
    have hM : U64.max = 18446744073709551615 := by scalar_tac
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := srvNext64) (y := 8192#u64) (by omega))
    rwa [show v = srvEdge64 from UScalar.eq_of_val_eq (by omega)] at hv
  have hMaxEdge : seq.max64 preOffered.incarnation.recv.edge srvEdge64 = ok srvEdge64 := by
    change seq.max64 clientEstab.incarnation.recv.edge srvEdge64 = ok srvEdge64
    rw [hE.recvEdge]; unfold seq.max64; simp
  let self5 : LoopbackTcpRow :=
    { preOffered with incarnation := { preOffered.incarnation with
      recv := { preOffered.incarnation.recv with edge := srvEdge64 } } }
  have hOffered : arrive.Conn.offered bRef bMut eRef eMut preOffered 8192#u16 = ok self5 :=
    (TcpEffect.offered_effect bRef bMut eRef eMut _ _ _).mpr (.offered hShlWin hAddEdge hMaxEdge)
  have hAckTcF : TcpEffect.sentAckTimerChanged clientEstab false = false := by
    unfold TcpEffect.sentAckTimerChanged; rw [hE.timers]; unfold conn.Timers.NONE; simp
  have hNoRetrans : TcpEffect.sentNeedsRetrans clientEstab self5 ackPlan cliNext64 = false := by
    unfold TcpEffect.sentNeedsRetrans; dsimp only [ackPlan]; simp
  have hUnsent5 : conn.Conn.unsent bRef bMut eRef eMut self5 = ok 0#u64 := by
    unfold conn.Conn.unsent
    have hBuf0 : self5.send_buffer.len = 0#usize := hE.sendBufLen
    have hCastU64 : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    rw [hBuf0, TcpEffect.sub0_eq, Std.bind_ok, hCastU64, lift, Std.bind_ok, TcpEffect.sub0_eq]
    have hSat0 : core.num.U64.saturating_sub 0#u64
        (core.num.U64.saturating_sub self5.incarnation.send.next self5.incarnation.send.una) = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [Library.u64_saturating_sub_val]; have h0 : (0#u64 : U64).val = 0 := rfl; omega)
    rw [hSat0]
  have hNoPersist : TcpEffect.sentNeedsPersistArm self5 0#u64 = false :=
    TcpEffect.sentNeedsPersistArm_of_done (TcpEffect.finUnsent_none _ hE.sendFin)
  let self8 : LoopbackTcpRow :=
    { self5 with incarnation := { self5.incarnation with
      timers := { self5.incarnation.timers with persist := TcpEffect.sentPersistNoArm self5 0#u64 } } }
  have hP0Far : self5.incarnation.timers.persist = seq.FAR := by
    dsimp only [self5, preOffered, TcpEffect.sentPreOffered]; rw [hE.timers]; unfold conn.Timers.NONE; rfl
  have hPersFar : TcpEffect.sentPersistNoArm self5 0#u64 = seq.FAR := by
    unfold TcpEffect.sentPersistNoArm; simp [hP0Far]
  have hTc3F : TcpEffect.sentPersistNoArmChanged self5 0#u64 false = false := by
    unfold TcpEffect.sentPersistNoArmChanged; simp [hP0Far]
  let clientQuiet : LoopbackTcpRow := TcpEffect.sentFinalRow self8 false
  have hRetransRun : TcpEffect.SentRetransRun bRef bMut eRef eMut clientEstab self5 ackPlan
      cliNext64 0#u64 (TcpEffect.sentAckTimerChanged clientEstab false) self5 false := by
    rw [hAckTcF]; exact .skip hNoRetrans
  have hSent : output.Conn.sent bRef bMut eRef eMut clientEstab ackBuilt 0#u64 = ok clientQuiet := by
    refine (TcpEffect.sent_effect bRef bMut eRef eMut _ _ _ _).mpr ?_
    refine .mk
      (.skip (by intro h; rw [hE.sendMax] at h; exact lt_irrefl _ h.1))
      (.no_resend hE.resend)
      (.off (by unfold alive.Conn.idle_on; rw [hE.idle]))
      (by show TcpEffect.SentEndRun bRef bMut eRef eMut cleared ackPlan 20#usize
            (TcpEffect.sentRepairsFin clientEstab ackPlan) _ cleared cliNext64 cliNext64
          rw [hRepFinF]; exact .plain hSynFin0 hAdd0)
      (.skip rfl)
      .no_text
      (.ack (by dsimp only [ackBuilt, ackPlan]; unfold arrive.ACK; decide)
        (by rw [hSynFin0]; unfold arrive.SYN; decide) hOffered)
      hRetransRun
      (.skip (Or.inl hSynFin0))
      (.mk hUnsent5 (.no_arm hNoPersist) (.off rfl) (.unchanged hTc3F) (.no_unsent (by decide)))
  have hTimers8 : self8.incarnation.timers = conn.Timers.NONE := by
    change { self5.incarnation.timers with persist := TcpEffect.sentPersistNoArm self5 0#u64 } = conn.Timers.NONE
    rw [hPersFar]
    change (conn.Timers.mk clientEstab.incarnation.timers.retransmit seq.FAR
      clientEstab.incarnation.timers.time_wait seq.FAR
      clientEstab.incarnation.timers.idle clientEstab.incarnation.timers.wake) = conn.Timers.NONE
    rw [hE.timers]; unfold conn.Timers.NONE; rfl
  have hNextEq8 : self8.incarnation.send.next = cliNext64 := by
    change TcpEffect.sentNextSeq clientEstab ackPlan cliNext64 = cliNext64
    unfold TcpEffect.sentNextSeq; simp [ackPlan, hE.sendNext]
  have hMaxEq8 : self8.incarnation.send.max = cliNext64 := by
    change TcpEffect.sentMaxSeq clientEstab cliNext64 = cliNext64
    unfold TcpEffect.sentMaxSeq; simp [hE.sendMax]
  have hClearsOwes : TcpEffect.sentClearsOwes self8 false = true := by
    unfold TcpEffect.sentClearsOwes
    have hAckO : self8.incarnation.ack_owed = false := rfl
    have hNxtNe : self8.incarnation.send.next ≠ self8.incarnation.send.iss := by
      rw [hNextEq8]; change cliNext64 ≠ clientEstab.incarnation.send.iss; rw [hE.sendIss]
      intro h; have := congrArg UScalar.val h; omega
    have hRet0 : self8.flight.retry_end = 0#u64 := hE.retryEnd
    have hResNo : self8.incarnation.resend = .No := hE.resend
    have hKaNo : self8.incarnation.keep_alive_owed = .No := hE.keepAliveOwed
    have hRstN : self8.reset = .None := hE.reset
    have hFinU : TcpEffect.finUnsent self8 = false := by
      unfold TcpEffect.finUnsent
      have hFin : self8.incarnation.send.fin = .None := hE.sendFin
      rw [hFin]
    simp [hAckO, hNxtNe, hRet0, hResNo, hKaNo, hRstN, hFinU]
  have hQuietEq : clientQuiet = { self8 with owes := false } := by
    unfold clientQuiet TcpEffect.sentFinalRow; simp [hClearsOwes]
  refine ⟨srvAck32, clientQuiet, hSrvAckWire, hSrvAckVal, hPlan, hBuild, hWrite, hSent, ?_, by rw [hQuietEq]⟩
  rw [hQuietEq]
  exact {
    state := hE.state, ends := hE.ends, sendIss := hE.sendIss, sendUna := hE.sendUna,
    sendNext := hNextEq8, sendMax := hMaxEq8, sendFin := hE.sendFin, sendWindow := hE.sendWindow,
    recvIrs := hE.recvIrs, recvNext := hE.recvNext, recvEdge := rfl, recvFin := hE.recvFin,
    agreedEcn := hE.agreedEcn, ackOwed := rfl, owes := rfl,
    generation := hE.generation, owned := hE.owned, now := hE.now, timers := hTimers8, twAtFar := hE.twAtFar, reset := hE.reset,
    reportsPending := hE.reportsPending, recvBufLen := hE.recvBufLen, sendBufLen := hE.sendBufLen,
    sendBufOrigin := hE.sendBufOrigin, sendBufStorage := hE.sendBufStorage,
    recvBufStorage := hE.recvBufStorage, receiveShift := hE.receiveShift,
    sendMss := hE.sendMss, stamps := hE.stamps, initialWndSent := hE.initialWndSent,
    cwnd := hE.cwnd, rtoFloor := hE.rtoFloor, rtoCap := hE.rtoCap, keepAliveFar := hE.keepAliveFar, txBaseSum := hE.txBaseSum,
    txMaxLen := hE.txMaxLen,
    recvBufOrigin := hE.recvBufOrigin, emptyFlight := hE.emptyFlight, sackedLen := hE.sackedLen,
    coldSound := hE.coldSound, congestionWf := hE.congestionWf, congestionRecovery := hE.congestionRecovery,
    issFloor := hE.issFloor, issBelow := hE.issBelow, sendAckBound := hE.sendAckBound,
    recvEdgeValue := hE.recvEdgeValue, recvBound := hE.recvBound, sendShift := hE.sendShift,
    noTimerHold := by
      change clientEstab.incarnation.ecn.timer_hold = false
      rw [hE.ecn]
      unfold conn.EcnState.OFF
      rfl
    rttConfigDefault := hE.rttConfig
    rttConfig := by
      change (RttProofs.config clientEstab.incarnation.rtt_config).Valid
      rw [hE.rttConfig]
      exact loopback_rtt_default_valid
    rttBounded := hE.rttBounded,
    earlyLen := hE.earlyLen, initialWindow := hE.initialWindow, coldTxClear := hE.coldTxClear,
    idle := hE.idle, resend := hE.resend, retryEnd := hE.retryEnd,
    keepAliveOwed := hE.keepAliveOwed, settings := hE.settings }

/-- Project the original native bare ACK result. -/
theorem loopback_conn_ack_tx (clientEstab : LoopbackTcpRow)
    (serverPort clientPort : U16) (cliIss32 cliAck32 srvIss32 : U32)
    (cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 : U64)
    (hE : LoopbackClientEstabFields clientEstab serverPort clientPort
      cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64)
    (hCliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val)
    (hCliNextVal : cliNext64.val = cliIss64.val + 1)
    (hCliAckWire : seq.wire cliNext64 = ok cliAck32)
    (hSrvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val)
    (hSrvNextVal : srvNext64.val = srvIss64.val + 1)
    (hSrvEdgeVal : srvEdge64.val = srvNext64.val + 8192) :
    ∃ (srvAck32 : U32) (clientQuiet : LoopbackTcpRow),
      let ackPlan : output.Plan := { seq := cliNext64, text := 0#u64, flags := arrive.ACK }
      let ackBuilt : output.Built := { plan := ackPlan, header := 20#usize, window := 8192#u16 }
      seq.wire srvNext64 = ok srvAck32 ∧
      srvAck32.val = (srvIss32.val + 1) % 2 ^ 32 ∧
      output.Conn.plan bRef bMut eRef eMut clientEstab = ok (.Segment ackPlan) ∧
      output.Conn.build bRef bMut eRef eMut clientEstab ackPlan = ok (some ackBuilt) ∧
      (∀ out : Slice U8, out.length = 20 →
        ∃ out' : Slice U8,
          output.Conn.write bRef bMut eRef eMut clientEstab ackBuilt out = ok (true, out') ∧
          out'.length = 20 ∧
          TcpSegmentRfc.tb out'.val =
            TcpProtoSpec.WireRoundTrip.encode
              (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
              (loopbackAckSpec serverPort clientPort cliAck32 srvAck32)) ∧
      output.Conn.sent bRef bMut eRef eMut clientEstab ackBuilt 0#u64 = ok clientQuiet ∧
      LoopbackClientQuietEstabFields clientQuiet serverPort clientPort
        cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 := by
  obtain ⟨serverAck, client, wire, value, plan, build, write, sent, fields, _⟩ :=
    loopback_conn_ack_tx_and_mask clientEstab serverPort clientPort cliIss32 cliAck32 srvIss32
      cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 hE hCliIssVal hCliNextVal
      hCliAckWire hSrvIssVal hSrvNextVal hSrvEdgeVal
  exact ⟨serverAck, client, wire, value, plan, build, write, sent, fields⟩

#print axioms loopback_conn_ack_tx_and_mask
#print axioms loopbackAckOutgoing
#print axioms loopbackAckSpec
#print axioms loopbackAckIpSend
#print axioms LoopbackClientQuietEstabFields
#print axioms loopback_send_of_with_ack
#print axioms loopback_choose_len_two_turn1_pick1
#print axioms loopback_conn_ack_tx

end StackGlue.Poll
