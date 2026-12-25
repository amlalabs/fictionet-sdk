import TcpLayer.Top.Answers.NothingToSend
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow.OfferWindowRoom
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynTxFields
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Effect.Arrive.SynAcked
import TcpLayer.Effect.Arrive.OfferWindow
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Arrive.SampleKarn
import TcpLayer.Effect.Arrive.ObserveRtt
import TcpLayer.Effect.Arrive.SendMssFor
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

/-! Native loopback SYN-ACK ingress establishes client row 1 while preserving the other rows. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv
set_option autoImplicit false

namespace StackGlue.Poll
private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Field summary of client `row 1` in `Established` right after taking the
server's 32-byte loopback SYN-ACK at `now = 0` (before emitting the bare ACK). -/
structure LoopbackClientEstabFields (row : LoopbackTcpRow)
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
  ackOwed : row.incarnation.ack_owed = true
  owes : row.owes = true
  generation : row.generation = 2#u64
  owned : row.orphaned = false
  now : row.now = 0#u64
  timers : row.incarnation.timers = conn.Timers.NONE
  twAtFar : row.incarnation.tw_at_far = false
  idle : row.incarnation.idle = .Off
  karnActive : row.incarnation.karn.active = false
  stamps : row.incarnation.agreed.stamps = .Off
  scaling : row.incarnation.agreed.scaling = .On
  sack : row.incarnation.agreed.sack = .On
  agreedEcn : row.incarnation.agreed.ecn = .Off
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  receiveMss : row.incarnation.agreed.receive_mss = 1460#u64
  ecn : row.incarnation.ecn = conn.EcnState.OFF
  urgentActive : row.incarnation.send_cold.urgent_active = false
  recvBufStorage : row.recv_buffer.storage = loopbackTcpBuf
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
  sendBufLen : row.send_buffer.len = 0#usize
  sendBufOrigin : row.send_buffer.start = 0#usize
  sendBufStorage : row.send_buffer.storage = loopbackTcpBuf
  initialWndSent : row.incarnation.send_cold.iw_sent = 0#u64
  cwnd : row.incarnation.congestion.cwnd = 4380#u64
  rtoFloor : 1000 ≤ row.incarnation.rtt.rto.val
  rtoCap : row.incarnation.rtt.rto.val ≤ 60000
  keepAliveFar : row.incarnation.last_keep_alive = seq.FAR
  earlyLen : row.early.len = 0#usize
  retryEnd : row.flight.retry_end = 0#u64
  resend : row.incarnation.resend = .No
  keepAliveOwed : row.incarnation.keep_alive_owed = .No
  reset : row.reset = .None
  reportsPending : row.reports.pending = false
  initialWindow : (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val
  coldTxClear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  rttConfig : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  rttBounded : (RttProofs.tcp row.incarnation.rtt).Bounded
  settings : row.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 }
  changed : row.changed = true
  txBaseSum : ∃ pc : U64,
    fictionet_proto_tcp.segment.pseudo_const
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + clientPort.val + serverPort.val
  txMaxLen : row.incarnation.tx_max_len = 65515#usize
private theorem loopback_refresh_cold_mask_estab_cold_tx_zero (c c' : LoopbackTcpRow)
    (hRefr : conn.Conn.refresh_cold_mask bRef bMut eRef eMut c = ok c')
    (hRec : c.incarnation.congestion.recovery = .None)
    (hSet : c.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 })
    (hEcn : c.incarnation.ecn = conn.EcnState.OFF)
    (hAE : c.incarnation.agreed.ecn = .Off)
    (hStp : c.incarnation.agreed.stamps = .Off)
    (hStE : c.incarnation.state = .Established)
    (hW8 : c.incarnation.send.window = 8192#u64)
    (hSC : c.incarnation.send_cold = conn.SendCold.EMPTY)
    (hEar : c.early.len = 0#usize) :
    (c'.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
  rw [conn.Conn.refresh_cold_mask_eq] at hRefr
  simp [hRec, hSet, hEcn, hAE, hStp, hStE, hW8, hSC, hEar,
    conn.Settings.DEFAULT, conn.EcnState.OFF, conn.SendCold.EMPTY, lift] at hRefr
  obtain ⟨sh, hSh, hShSpec⟩ := Library.ok_of_spec
    (U8.ShiftLeft_IScalar_spec (x := UScalar.cast_fromBool .U8 _) (y := 1#i32) (by scalar_tac) (by scalar_tac))
  rw [hSh, Std.bind_ok] at hRefr
  have hEq := congrArg (fun r => r.incarnation.cold_mask) (Result.ok_injective hRefr)
  rw [← hEq]
  have hB0 : sh.val % 2 = 0 := by
    have hSz : U8.size = 256 := by scalar_tac
    have := hShSpec.1; rw [hSz, show (1#i32 : I32).toNat = 1 by decide, Nat.shiftLeft_eq] at this; omega
  have hM28 : (conn.COLD_DEFERRED ||| conn.COLD_IW ||| conn.COLD_LIMITED) = 28#u8 := by
    unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
  have hTx1 : conn.COLD_TX = 1#u8 := by unfold conn.COLD_TX; rfl
  rw [hM28, hTx1]
  apply UScalar.eq_of_val_eq
  change ((0 ||| sh.val) ||| (c.incarnation.cold_mask.val &&& 28)) &&& 1 = 0
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases k with
  | zero => simp [Nat.testBit_zero, hB0]
  | succ k => simp [Nat.testBit_succ]

private theorem loopback_send_mss_1460 (row : LoopbackTcpRow)
    (hRecv : row.incarnation.agreed.receive_mss = 1460#u64)
    (hPath : row.incarnation.send_cold.path_mss = seq.FAR)
    {mss : Option U16} {stamps : Option (U32 × U32)}
    (hMss : mss = some 1460#u16) (hStamps : stamps = none) :
    arrive.Conn.send_mss_for bRef bMut eRef eMut row mss stamps.isSome = ok 1460#u64 := by
  rw [TcpEffect.send_mss_for_eq, hMss, hStamps]
  unfold TcpEffect.sendMssFor TcpEffect.sendMssPeer TcpEffect.sendMssOptions
    TcpEffect.flooredSendMss TcpEffect.lesser
  dsimp only
  congr 1; apply UScalar.eq_of_val_eq
  rw [hPath, hRecv, TcpLayerScoreboard.sat_val]
  have hCast1460 : UScalar.cast .U64 (1460#u16 : U16) = 1460#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  simp only [hCast1460, Option.isSome, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  unfold seq.FAR core.num.U64.MAX U64.rMax conn.MIN_SEND_MSS
  decide

/-- Row-level bare-IP loopback SYN-ACK reception (`SynSent -> Established`),
reusable across both 2-row and 3-row socket tables. -/
theorem loopback_conn_syn_ack_rx_and_mask (clientRow : LoopbackTcpRow) (tcpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (cliIss32 cliAck32 srvIss32 : U32)
    (cliIss64 cliNext64 srvIss64 srvNext64 : U64)
    (hC : LoopbackClientSynSentAfterTxFields clientRow serverPort clientPort cliIss64 cliNext64)
    (hCliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val)
    (hCliNextVal : cliNext64.val = cliIss64.val + 1)
    (hCliAckVal : cliAck32.val = (cliIss32.val + 1) % 2 ^ 32)
    (hSrvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val)
    (hSrvNextVal : srvNext64.val = srvIss64.val + 1)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (synAckBytes : Slice U8)
    (hMss : decoded.options.mss = some 1460#u16)
    (hWs : decoded.options.window_scale = some 0#u8)
    (hSack : decoded.options.sack_permitted = .Yes)
    (hSegSeq : seg.seq = srvIss32)
    (hSegAck : seg.ack = cliAck32)
    (hSegFlags : seg.flags = (arrive.SYN ||| arrive.ACK))
    (hSegWin : seg.window = 8192#u16)
    (hSegText : seg.text = 0#usize)
    (hSegStamps : seg.stamps = none)
    (twFlag : Bool) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64),
      srvEdge64.val = srvNext64.val + 8192 ∧
      arrive_row_with_mtu bRef bMut eRef eMut clientRow tcpKey decoded seg synAckBytes
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
        false twFlag 0#u64 1500#u32 = ok (.None, clientEstab) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 ∧
      clientEstab.incarnation.cold_mask.val &&& 18 =
        clientRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  have hLift : seq.lift_seq cliIss64 cliAck32 = ok cliNext64 :=
    loopback_lift_seq_succ cliIss64 cliNext64 cliIss32 cliAck32 hCliIssVal hCliAckVal hCliNextVal
  have hIssLtNext : cliIss64 < cliNext64 := by change cliIss64.val < cliNext64.val; omega
  have hAckStatus : TcpEffect.SynSentAckStatus clientRow seg.flags seg.ack seg.stamps true := by
    have hDec : decide (clientRow.incarnation.send.una < cliNext64) = true := by
      rw [hC.sendUna]; simp [hIssLtNext]
    rw [← hDec]
    exact .ack
      (by rw [hSegFlags]; unfold arrive.SYN arrive.ACK; decide)
      (by rw [hC.sendUna, hSegAck]; exact hLift)
      (by rw [hC.sendIss]; exact hIssLtNext)
      (by rw [hC.sendMax])
      (by rw [hSegStamps]; unfold TcpEffect.echoesUnsent TcpEffect.echoesUnsentAt; split <;> rfl)
  have hSendMss : arrive.Conn.send_mss_for bRef bMut eRef eMut { clientRow with owes := true }
      decoded.options.mss seg.stamps.isSome = ok 1460#u64 :=
    loopback_send_mss_1460 { clientRow with owes := true } hC.receiveMss hC.pathMss hMss hSegStamps
  have hHeard : alive.Conn.heard bRef bMut eRef eMut { clientRow with owes := true }
      clientRow.now =
      ok { clientRow with
        owes := true
        incarnation := { clientRow.incarnation with last_keep_alive := seq.FAR } } :=
    TcpLayerHeard.heard_off_eq bRef bMut eRef eMut { clientRow with owes := true }
      clientRow.now hC.idle
  let self1 : LoopbackTcpRow :=
    { clientRow with
      owes := true
      incarnation := { clientRow.incarnation with last_keep_alive := seq.FAR } }
  have h32 : (2 : Nat) ^ UScalarTy.U32.numBits = 2 ^ 32 := by decide
  have h64 : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := by decide
  have hSrvB32 : srvIss32.val < 2 ^ 32 := by have := srvIss32.hBounds; rwa [h32] at this
  have hAddIrs : (seq.CYCLE + core.convert.num.FromU64U32.from seg.seq : Result U64) = ok srvIss64 := by
    rw [hSegSeq]
    have hCast : core.convert.num.FromU64U32.from srvIss32 = UScalar.cast .U64 srvIss32 := rfl
    rw [hCast]
    have hCyc : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    have hCV : (UScalar.cast .U64 srvIss32).val = srvIss32.val := by
      rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [h64]; omega)]
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
      (U64.add_spec (x := seq.CYCLE) (y := UScalar.cast .U64 srvIss32) (by
        have hM : U64.max = 18446744073709551615 := by scalar_tac
        omega))
    rwa [show v = srvIss64 from UScalar.eq_of_val_eq (by omega)] at hv
  have hAddNext : (srvIss64 + 1#u64 : Result U64) = ok srvNext64 := by
    have h1 : (1#u64 : U64).val = 1 := rfl
    have hCyc : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
      (U64.add_spec (x := srvIss64) (y := 1#u64) (by
        have hM : U64.max = 18446744073709551615 := by scalar_tac
        omega))
    rwa [show v = srvNext64 from UScalar.eq_of_val_eq (by omega)] at hv
  let agreeIn : LoopbackTcpRow := TcpEffect.synSentAgreeInput self1 srvIss64 srvNext64
  have hSendMssAg : arrive.Conn.send_mss_for bRef bMut eRef eMut
      (TcpEffect.agreeSendMssRow agreeIn 1460#u64 decoded.options.window_scale seg.stamps
        decoded.options.sack_permitted 0#u8 false)
      decoded.options.mss seg.stamps.isSome = ok 1460#u64 :=
    loopback_send_mss_1460
      (TcpEffect.agreeSendMssRow agreeIn 1460#u64 decoded.options.window_scale seg.stamps
        decoded.options.sack_permitted 0#u8 false)
      rfl hC.pathMss hMss hSegStamps
  obtain ⟨cgAgree, hCgAgree, hCgAgreeRec⟩ :=
    loopback_congestion_opened_ok 1460#u64 cliIss64
      (TcpEffect.agreeRepair decoded.options.sack_permitted) (by decide)
  have initialCwnd : cgAgree.cwnd = 4380#u64 := by
    have win : congestion.initial_window 1460#u64 = ok 4380#u64 := by
      unfold congestion.initial_window
      rw [ite_eq_right (by decide : ¬ (1460#u64 : U64) > 2190#u64),
        ite_eq_left (by decide : (1460#u64 : U64) > 1095#u64)]
      obtain ⟨value, run, number⟩ := Library.ok_of_spec
        (U64.mul_spec (x := 3#u64) (y := 1460#u64) (by scalar_tac))
      rwa [show value = 4380#u64 from UScalar.eq_of_val_eq (by simpa using number)] at run
    unfold congestion.Congestion.opened at hCgAgree
    obtain ⟨base, baseRun, result⟩ := Library.bind_ok_inv hCgAgree
    unfold congestion.Congestion.new at baseRun
    rw [win, Std.bind_ok] at baseRun
    obtain ⟨_, _, baseResult⟩ := Library.bind_ok_inv baseRun
    have baseWindow : base.cwnd = 4380#u64 :=
      congrArg congestion.Congestion.cwnd (Result.ok_injective baseResult).symm
    exact (congrArg congestion.Congestion.cwnd (Result.ok_injective result).symm).trans baseWindow
  let preAgree : LoopbackTcpRow :=
    TcpEffect.agreePreRefresh agreeIn 1460#u64 decoded.options.window_scale seg.stamps
      decoded.options.sack_permitted 0#u8 false 1460#u64 cgAgree
  obtain ⟨mAgree, hRefrAgree⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut preAgree
  let self2 : LoopbackTcpRow :=
    { preAgree with incarnation := { preAgree.incarnation with cold_mask := mAgree } }
  have hAgree : arrive.Conn.agree bRef bMut eRef eMut agreeIn decoded.options.mss
      decoded.options.window_scale seg.stamps decoded.options.sack_permitted 0#u8 = ok self2 := by
    refine (TcpEffect.agree_effect bRef bMut eRef eMut _ _ _ _ _ _ _).mpr ?_
    refine .agreed (by rw [TcpEffect.receive_mss_eq]; exact congrArg ok hC.receiveMss)
      (by rw [conn.Conn.syn_timestamp_offer_eq]
          dsimp only [TcpEffect.agreeOfferRow, agreeIn, TcpEffect.synSentAgreeInput, self1]
          rw [hC.activeTsMode, hC.settings]; unfold conn.Settings.DEFAULT; rfl)
      hSendMssAg
      (by change congestion.Congestion.opened 1460#u64 clientRow.incarnation.send.iss
            (TcpEffect.agreeRepair decoded.options.sack_permitted) = ok cgAgree
          rw [hC.sendIss]; exact hCgAgree)
      hRefrAgree
  have hAfterAgreeEq : TcpEffect.synSentAfterAgree self1 self2 true = self2 := by
    unfold TcpEffect.synSentAfterAgree; simp
  have hEcnInEq : TcpEffect.synSentEcnInput self2 seg.flags true = self2 := by
    unfold TcpEffect.synSentEcnInput
    have hEcnOff : self2.incarnation.ecn.enabled = .Off := by
      change clientRow.incarnation.ecn.enabled = .Off
      rw [hC.ecn]; unfold conn.EcnState.OFF; rfl
    rw [hEcnOff]; simp
  obtain ⟨m4, hRefr4⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut self2
  let self4 : LoopbackTcpRow :=
    { self2 with incarnation := { self2.incarnation with cold_mask := m4 } }
  have hHandshake : TcpEffect.SynSentHandshake bRef bMut eRef eMut clientRow
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      seg 0#u8 true self4 :=
    .intro hHeard hAddIrs hAddNext hAgree (by rw [hAfterAgreeEq, hEcnInEq]; exact hRefr4)
  let synAckedIn : LoopbackTcpRow := TcpEffect.synSentSynAckedInput self4 seg cliNext64
  obtain ⟨rtt1, hBeginData, hBeginEq⟩ := Library.ok_of_spec
    (RttProofs.tcp_begin_data_spec synAckedIn.incarnation.rtt)
  have hRtt1Bnd : (RttProofs.tcp rtt1).Bounded := by
    rw [hBeginEq]
    exact RttSpec.FiniteTcp.beginData_bounded _ hC.rttBounded
  let postBegin : LoopbackTcpRow :=
    { synAckedIn with incarnation := { synAckedIn.incarnation with rtt := rtt1 } }
  let roundedRow : LoopbackTcpRow := TcpEffect.rounded postBegin cliNext64 false
  let unkarnRow : LoopbackTcpRow := TcpEffect.unkarned roundedRow
  have hObsCfgValid : (RttProofs.config unkarnRow.incarnation.rtt_config).Valid := by
    change (RttProofs.config clientRow.incarnation.rtt_config).Valid
    rw [hC.rttConfig]; exact loopback_rtt_default_valid
  have hObsRttBnd : (RttProofs.tcp unkarnRow.incarnation.rtt).Bounded := hRtt1Bnd
  obtain ⟨rtt2, hObsRtt, hObsRttEq⟩ := Library.ok_of_spec
    (RttProofs.tcp_observe_spec unkarnRow.incarnation.rtt_config unkarnRow.incarnation.rtt
      (TcpEffect.karnSample roundedRow) hObsCfgValid hObsRttBnd)
  have hRtt2Bnd : (RttProofs.tcp rtt2).Bounded := by
    rw [hObsRttEq]
    have hRep : (RttProofs.sample (TcpEffect.karnSample roundedRow)).Representable := by
      simp only [RttProofs.sample, RttSpec.Tcp.Sample.Representable, RttSpec.clockLimit]
      constructor <;> scalar_tac
    exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config unkarnRow.incarnation.rtt_config, hObsCfgValid⟩
      _ _ hObsRttBnd hRep
  have hSub0 : (0#u64 - 0#u64 : Result U64) = ok 0#u64 := by
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.sub_spec (x := 0#u64) (y := 0#u64) (by scalar_tac))
    rwa [show v = 0#u64 from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
  let sampledRow : LoopbackTcpRow := TcpEffect.observed unkarnRow 0#u64 rtt2
  have hSampleOk : arrive.Conn.sample_from_ack bRef bMut eRef eMut postBegin
      seg.stamps synAckedIn.incarnation.send.una = ok sampledRow := by
    have hIssNext : postBegin.incarnation.send.iss + 1#u64 = ok cliNext64 := by
      change clientRow.incarnation.send.iss + 1#u64 = ok cliNext64; rw [hC.sendIss]
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := cliIss64) (y := 1#u64) (by scalar_tac))
      rwa [show v = cliNext64 from UScalar.eq_of_val_eq (by simpa [hCliNextVal] using hvv)] at hv
    have hPassFalse : decide (synAckedIn.incarnation.send.una > cliNext64) = false := by
      change decide (cliNext64 > cliNext64) = false; simp
    have hKarn : arrive.Conn.sample_karn bRef bMut eRef eMut (TcpEffect.rounded postBegin
        synAckedIn.incarnation.send.una (decide (synAckedIn.incarnation.send.una > cliNext64))) = ok (0#u64, sampledRow) := by
      rw [hPassFalse]
      refine (TcpEffect.sample_karn_effect bRef bMut eRef eMut roundedRow sampledRow 0#u64).mpr
        (.observed (by change ¬ (clientRow.now < clientRow.incarnation.karn.sent_at); rw [hC.now, hC.karnSentAt]; decide)
          ((TcpEffect.observe_rtt_effect bRef bMut eRef eMut unkarnRow sampledRow _ 0#u64).mpr
            (.run (by unfold TcpEffect.karnSample; change (clientRow.now - clientRow.incarnation.karn.sent_at : Result U64) = ok 0#u64; rw [hC.now, hC.karnSentAt]; exact hSub0) hObsRtt)))
    have hRun := (TcpEffect.sample_from_ack_effect bRef bMut eRef eMut postBegin _ seg.stamps
      synAckedIn.incarnation.send.una).mpr (.timed hIssNext hC.karnActive (by change clientRow.incarnation.karn.seq ≤ cliNext64; rw [hC.karnSeq]) hKarn)
    rw [hPassFalse] at hRun; exact hRun
  let preRefr5 : LoopbackTcpRow := TcpEffect.synAckedPreRefresh sampledRow
  obtain ⟨m5, hRefr5⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut preRefr5
  let afterRefr5 : LoopbackTcpRow :=
    { preRefr5 with incarnation := { preRefr5.incarnation with cold_mask := m5 } }
  have hSetRetFar : conn.Conn.set_retransmit bRef bMut eRef eMut afterRefr5 seq.FAR =
      ok { afterRefr5 with incarnation := { afterRefr5.incarnation with timers := conn.Timers.NONE } } := by
    have hTNone : ({ afterRefr5.incarnation.timers with retransmit := seq.FAR } : conn.Timers) =
        { conn.Timers.NONE with wake := afterRefr5.incarnation.timers.wake } := by
      change
        (conn.Timers.mk seq.FAR clientRow.incarnation.timers.persist
          clientRow.incarnation.timers.time_wait clientRow.incarnation.timers.ack
          clientRow.incarnation.timers.idle afterRefr5.incarnation.timers.wake) = _
      rw [hC.timersPersist, hC.timersTimeWait, hC.timersAck, hC.timersIdle]
      unfold conn.Timers.NONE; rfl
    have hWFar : TcpEffect.wakeOf { conn.Timers.NONE with wake := afterRefr5.incarnation.timers.wake } = seq.FAR := by
      apply UScalar.eq_of_val_eq
      rw [TcpEffect.wakeOf_val]; unfold conn.Timers.NONE; simp
    have hTimers : ({ ({ afterRefr5.incarnation.timers with retransmit := seq.FAR } : conn.Timers) with
        wake := TcpEffect.wakeOf { afterRefr5.incarnation.timers with retransmit := seq.FAR } } : conn.Timers) =
        conn.Timers.NONE := by
      rw [hTNone, hWFar]; unfold conn.Timers.NONE; rfl
    exact (conn.Conn.set_retransmit_eq bRef bMut eRef eMut afterRefr5 seq.FAR).trans
      (congrArg (fun t => ok { afterRefr5 with incarnation := { afterRefr5.incarnation with timers := t } }) hTimers)
  let self5 : LoopbackTcpRow :=
    { afterRefr5 with incarnation := { afterRefr5.incarnation with timers := conn.Timers.NONE } }
  have hSynAcked : arrive.Conn.syn_acked bRef bMut eRef eMut synAckedIn seg = ok self5 := by
    refine (TcpEffect.syn_acked_effect bRef bMut eRef eMut _ _ _).mpr ?_
    exact .drained hBeginData hSampleOk hRefr5
      (by change clientRow.incarnation.send.max ≤ cliNext64; rw [hC.sendMax])
      hSetRetFar
      (.off (by unfold alive.Conn.idle_on; change (match clientRow.incarnation.idle with | .Off => ok false | .On => ok true) = ok false; rw [hC.idle]))
  let preOffer : LoopbackTcpRow :=
    { self5 with incarnation := { self5.incarnation with ack_owed := true }, changed := true }
  obtain ⟨srvEdge64, hAddEdge, hSrvEdgeVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := srvNext64) (y := 8192#u64) (by
      have h8192 : (8192#u64 : U64).val = 8192 := rfl
      have hCyc : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
      have hB : srvIss32.val < 2 ^ 32 := srvIss32.hBounds
      have hM : U64.max = 18446744073709551615 := by scalar_tac
      omega))
  let clientEstab : LoopbackTcpRow :=
    { preOffer with incarnation := { preOffer.incarnation with
      recv := { preOffer.incarnation.recv with edge := srvEdge64 } } }
  have hWin8192 : conn.Conn.window_offered bRef bMut eRef eMut preOffer = ok 8192#u64 :=
    loopback_window_offered_8192_at_eq preOffer hC.recvBufStorage hC.recvBufLen rfl
      (by change srvNext64.val ≤ seq.CYCLE.val + 2 ^ 32 + 1
          have hB : srvIss32.val < 2 ^ 32 := srvIss32.hBounds; omega)
  have hShiftZero : preOffer.incarnation.agreed.receive_shift = 0#u8 := by
    change TcpEffect.agreeReceiveShift decoded.options.window_scale 0#u8 = 0#u8
    rw [hWs]; rfl
  have hOfferWin : arrive.Conn.offer_window bRef bMut eRef eMut preOffer = ok clientEstab := by
    have hShr0 : (8192#u64 >>> 0#u8 : Result U64) = ok 8192#u64 := by
      obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec (U64.ShiftRight_spec 8192#u64 0#u8 (by decide))
      rwa [show v = 8192#u64 from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hShl0 : (8192#u64 <<< 0#u8 : Result U64) = ok 8192#u64 := by
      obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
        (UScalar.ShiftLeft_spec 8192#u64 0#u8 (UScalar.size .U64) (by decide) rfl)
      rwa [show v = 8192#u64 from UScalar.eq_of_val_eq (by
        have hSz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
        rw [hvv, hSz]; decide)] at hv
    refine (TcpEffect.offer_window_effect bRef bMut eRef eMut _ _).mpr ?_
    refine .offered hWin8192 (by rw [hShiftZero]; exact hShr0)
      (by rw [TcpEffect.min64_eq])
      (by rw [hShiftZero]; exact hShl0) hAddEdge
      (by unfold seq.max64
          change (if srvNext64 < srvEdge64 then ok srvEdge64 else ok srvNext64) = ok srvEdge64
          have h8192 : (8192#u64 : U64).val = 8192 := rfl
          rw [ite_eq_left (by change srvNext64.val < srvEdge64.val; omega)])
  have hArriveSynSent : arrive.Conn.arrive_syn_sent bRef bMut eRef eMut clientRow
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      seg synAckBytes clientRow.incarnation.agreed.receive_shift = ok (.None, clientEstab) := by
    rw [hC.receiveShift]
    refine (TcpEffect.arrive_syn_sent_effect bRef bMut eRef eMut _ _ _ _ _ _ _ _).mpr ?_
    exact .established hAckStatus
      (by rw [hSegFlags]; unfold arrive.SYN arrive.ACK arrive.RST; decide)
      (by rw [hSegFlags]; unfold arrive.SYN arrive.ACK; decide)
      hSendMss (by decide) hHandshake
      (by change seq.lift_seq clientRow.incarnation.send.una seg.ack = ok cliNext64
          rw [hC.sendUna, hSegAck]; exact hLift)
      hSynAcked (TcpLayerAnswers.no_wait_row (row := self5) hC.sendBufLen (.of_none hC.sendFin)).symm hOfferWin
      (by rw [hSegFlags]; unfold arrive.SYN arrive.ACK arrive.URG; decide)
      hSegText
      (by rw [hSegFlags]; unfold arrive.SYN arrive.ACK arrive.FIN; decide)
  have hArriveRow : arrive_row_with_mtu bRef bMut eRef eMut clientRow tcpKey decoded seg synAckBytes
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
      false twFlag 0#u64 1500#u32 = ok (.None, clientEstab) := by
    rw [TcpEffect.arrive_row_with_mtu_eq]
    have hStep0 : (if (0#u64 : U64) > clientRow.now then ok 0#u64 else ok clientRow.now) = ok 0#u64 := by
      rw [hC.now, ite_eq_right (by decide : ¬ ((0#u64 : U64) > 0#u64))]
    have hNotR : seq.reached clientRow.incarnation.timers.wake 0#u64 = ok false := by
      rw [hC.timersWake]; unfold seq.reached; rfl
    have hRowEta : ({ clientRow with now := 0#u64 } : LoopbackTcpRow) = clientRow := by
      rw [← hC.now]
    rw [hStep0, Std.bind_ok, hNotR, Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
      Std.bind_ok, hRowEta, hC.state]
    dsimp only
    rw [show user.Conn.syn_unsent bRef bMut eRef eMut clientRow = ok false by
        unfold user.Conn.syn_unsent; rw [hC.state, hC.isn]; simp, Std.bind_ok,
      show arrive.has seg.flags arrive.ACK = ok true by
        rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl, Std.bind_ok,
      show arrive.has seg.flags arrive.RST = ok false by
        rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, arrive.RST, lift, Std.bind_ok]; rfl, Std.bind_ok,
      show arrive.has seg.flags arrive.SYN = ok true by
        rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl, Std.bind_ok]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    exact hArriveSynSent
  have hWinVal8192 : core.convert.num.FromU64U16.from seg.window = 8192#u64 := by
    rw [hSegWin]
    exact UScalar.eq_of_val_eq (by change (UScalar.cast .U64 8192#u16).val = 8192; rw [UScalar.cast_val_eq]; decide)
  have coldSound : ColdMaskSound clientEstab :=
    (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bRef bMut eRef eMut
      preRefr5 afterRefr5 hRefr5).2
  have reachedCongestion :
      clientEstab.incarnation.congestion.mss = 1460#u64 ∧
      clientEstab.incarnation.congestion.recover = cliIss64 ∧
      clientEstab.incarnation.congestion.recovery = .None := by
    dsimp only [clientEstab, preOffer, self5, afterRefr5, preRefr5, TcpEffect.synAckedPreRefresh,
      sampledRow, TcpEffect.observed, unkarnRow, TcpEffect.unkarned, roundedRow,
      TcpEffect.rounded, postBegin, synAckedIn, TcpEffect.synSentSynAckedInput,
      self4, self2, preAgree, TcpEffect.agreePreRefresh]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have agreement : TcpEffect.agreeCongestion agreeIn cgAgree 1460#u64 = cgAgree := by
      unfold TcpEffect.agreeCongestion TcpEffect.agreeKeepSingleCwnd
      change (if match clientRow.incarnation.state, clientRow.incarnation.congestion.recovery with
        | .SynSent, .Timeout => true | _, _ => false then _ else cgAgree) = cgAgree
      rw [hC.state, hC.congRecovery]
      rfl
    rw [agreement]
    obtain ⟨_, _, hOpened⟩ := TcpEffect.Congestion.opened_state hCgAgree
    rw [hOpened]
    exact ⟨rfl, rfl, rfl⟩
  have hColdZero : (clientEstab.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
    refine loopback_refresh_cold_mask_estab_cold_tx_zero preRefr5 afterRefr5 hRefr5 ?_
      hC.settings hC.ecn hC.agreedEcn (by change TcpEffect.agreeStamps false seg.stamps = .Off; rfl)
      rfl hWinVal8192 hC.sendCold hC.earlyLen
    dsimp only [preRefr5, TcpEffect.synAckedPreRefresh, sampledRow, TcpEffect.observed,
      unkarnRow, TcpEffect.unkarned, roundedRow, TcpEffect.rounded, postBegin, synAckedIn,
      TcpEffect.synSentSynAckedInput, self4, self2, preAgree, TcpEffect.agreePreRefresh]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold TcpEffect.agreeCongestion TcpEffect.agreeKeepSingleCwnd
    change (if match clientRow.incarnation.state, clientRow.incarnation.congestion.recovery with
        | .SynSent, .Timeout => true | _, _ => false then _ else cgAgree).recovery = .None
    rw [hC.state, hC.congRecovery]; exact hCgAgreeRec
  have reachedCwnd : clientEstab.incarnation.congestion.cwnd = 4380#u64 := by
    dsimp only [clientEstab, preOffer, self5, afterRefr5, preRefr5, TcpEffect.synAckedPreRefresh,
      sampledRow, TcpEffect.observed, unkarnRow, TcpEffect.unkarned, roundedRow,
      TcpEffect.rounded, postBegin, synAckedIn, TcpEffect.synSentSynAckedInput,
      self4, self2, preAgree, TcpEffect.agreePreRefresh]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold TcpEffect.agreeCongestion TcpEffect.agreeKeepSingleCwnd
    change (if match clientRow.incarnation.state, clientRow.incarnation.congestion.recovery with
      | .SynSent, .Timeout => true | _, _ => false then _ else cgAgree).cwnd = _
    rw [hC.state, hC.congRecovery]
    exact initialCwnd
  have rtoRange : 1000 ≤ rtt2.rto.val ∧ rtt2.rto.val ≤ 60000 := by
    have config : unkarnRow.incarnation.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 } := by
      change clientRow.incarnation.rtt_config = _
      rw [hC.rttConfig]
      unfold fictionet_core.rtt.TcpConfig.DEFAULT
      rfl
    have preRto : 1000 ≤ rtt1.rto.val ∧ rtt1.rto.val ≤ 60000 := by
      have value := congrArg (fun est : RttSpec.FiniteTcp.State => est.rto) hBeginEq
      change rtt1.rto.val = _ at value
      rw [value]
      change 1000 ≤ (if (RttProofs.tcp synAckedIn.incarnation.rtt).shortSynTimeout
        then 3000 else clientRow.incarnation.rtt.rto.val) ∧
        (if (RttProofs.tcp synAckedIn.incarnation.rtt).shortSynTimeout
          then 3000 else clientRow.incarnation.rtt.rto.val) ≤ 60000
      rw [hC.rttRto]
      split <;> decide
    exact TcpLayerTopHandshakeSynSentEstProcRow.observed_rto_range _ _ _ hObsCfgValid _
      config preRto.1 preRto.2 hObsRttEq
  have initialWindow : (clientEstab.incarnation.cold_mask.val &&& conn.COLD_IW.val) =
      conn.COLD_IW.val := by
    change (m5.val &&& conn.COLD_IW.val) = conn.COLD_IW.val
    rw [TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of bRef bMut eRef eMut preRefr5 m5 hRefr5]
    change (sampledRow.incarnation.cold_mask ||| conn.COLD_IW).val &&& conn.COLD_IW.val = conn.COLD_IW.val
    rw [UScalar.val_or]
    apply Nat.eq_of_testBit_eq
    intro bit
    rw [Nat.testBit_and, Nat.testBit_or]
    cases conn.COLD_IW.val.testBit bit <;> simp
  have hRxQuiet : coldRx preRefr5 = false := by
    unfold coldRx
    change ((((((((((clientRow.incarnation.send_cold.urgent_active ||
      (clientRow.incarnation.send_cold.prev_loss_end != 0#u64)) ||
      (match clientEstab.incarnation.congestion.recovery with | .Fast => true | _ => false)) ||
      (0 < clientRow.sacked.len.val)) ||
      (0 < clientRow.incarnation.send_cold.sack_dups.val)) || clientRow.reopen.from_tw) || false) ||
      clientRow.incarnation.ecn.timer_hold) ||
      (match clientRow.incarnation.agreed.ecn with | .On => true | .Off => false)) ||
      (match clientRow.settings.algorithm with | .Reno => false | .Cubic => true)) ||
      clientRow.incarnation.recv_cold.urgent_signaled) = false
    rw [hC.sendCold, reachedCongestion.2.2, hC.sackedLen, hC.reopenFromTw, hC.ecn,
      hC.agreedEcn, hC.settings, hC.recvUrgent]
    unfold conn.SendCold.EMPTY conn.EcnState.OFF conn.Settings.DEFAULT
    decide
  have preAgreeLimited := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of
    bRef bMut eRef eMut preAgree mAgree hRefrAgree
  have secondRefreshLimited := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of
    bRef bMut eRef eMut self2 m4 hRefr4
  change m4.val &&& conn.COLD_LIMITED.val = mAgree.val &&& conn.COLD_LIMITED.val at secondRefreshLimited
  have receivedMask :
      clientEstab.incarnation.cold_mask.val &&& 18 =
        clientRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
    obtain ⟨shift, shiftRun, run, _, _⟩ :=
      TcpLayerTopTimersTickRow.refresh_cold_mask_eval bRef bMut eRef eMut preRefr5
    have zeroShift : (UScalar.cast_fromBool .U8 false) <<< 1#i32 = ok 0#u8 := rfl
    rw [hRxQuiet, zeroShift] at shiftRun
    have shiftZero : shift = 0#u8 := (Result.ok_injective shiftRun).symm
    rw [shiftZero] at run
    have same := congrArg (fun r : LoopbackTcpRow => r.incarnation.cold_mask)
      (Result.ok_injective (hRefr5.symm.trans run))
    change m5 = ((UScalar.cast_fromBool .U8 (coldTx preRefr5) ||| 0#u8) |||
      (preRefr5.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))) at same
    change m5.val &&& 18 = _
    rw [same]
    simp only [UScalar.val_or, UScalar.val_and, Nat.and_or_distrib_right]
    have txBit : (UScalar.cast_fromBool .U8 (coldTx preRefr5)).val &&& 18 = 0 := by
      cases coldTx preRefr5 <;> decide
    have zeroBit : (0#u8 : U8).val &&& 18 = 0 := rfl
    rw [txBit, zeroBit, Nat.zero_or, Nat.zero_or, Nat.and_assoc]
    rw [show ((conn.COLD_DEFERRED.val ||| conn.COLD_IW.val) ||| conn.COLD_LIMITED.val) &&& 18 =
      conn.COLD_LIMITED.val by rw [conn.COLD_DEFERRED_val, conn.COLD_IW_val, conn.COLD_LIMITED_val]; decide]
    change (m4 ||| conn.COLD_IW).val &&& conn.COLD_LIMITED.val = _
    rw [UScalar.val_or, Nat.and_or_distrib_right,
      show conn.COLD_IW.val &&& conn.COLD_LIMITED.val = 0 by rw [conn.COLD_IW_val, conn.COLD_LIMITED_val]; decide,
      Nat.or_zero, secondRefreshLimited, preAgreeLimited]
    rfl
  have hSendNextEq : (if clientRow.incarnation.send.next < cliNext64 then cliNext64 else clientRow.incarnation.send.next) = cliNext64 := by
    rw [hC.sendNext, ite_eq_right (lt_irrefl _)]
  refine ⟨clientEstab, srvEdge64, hSrvEdgeVal, hArriveRow, {
    state := rfl, ends := hC.ends, sendIss := hC.sendIss, sendUna := rfl,
    sendNext := hSendNextEq, sendMax := hC.sendMax, sendFin := hC.sendFin,
    sendWindow := ⟨hWinVal8192, .first rfl (Nat.le_refl _)
      rfl rfl hCliNextVal hCliIssVal hWinVal8192⟩, recvIrs := rfl, recvNext := rfl, recvEdge := rfl, recvFin := hC.recvFin,
    ackOwed := rfl, owes := rfl, generation := hC.generation, owned := hC.owned, now := hC.now, timers := rfl, twAtFar := hC.twAtFar,
    idle := hC.idle, karnActive := rfl,
    stamps := by change TcpEffect.agreeStamps false seg.stamps = .Off; rfl
    scaling := by change TcpEffect.agreeScaling decoded.options.window_scale = .On; rw [hWs]; rfl
    sack := by change TcpEffect.agreeSack decoded.options.sack_permitted = .On; rw [hSack]; rfl
    agreedEcn := hC.agreedEcn
    sendShift := by change TcpEffect.agreeSendShift decoded.options.window_scale = 0#u8; rw [hWs]; unfold TcpEffect.agreeSendShift; decide
    receiveShift := hShiftZero, sendMss := rfl, receiveMss := rfl,
    ecn := hC.ecn, urgentActive := hC.urgentActive, recvBufStorage := hC.recvBufStorage,
    recvBufLen := hC.recvBufLen, sendBufLen := hC.sendBufLen,
    recvBufOrigin := hC.recvBufOrigin, emptyFlight := hC.emptyFlight, sackedLen := hC.sackedLen,
    coldSound := coldSound, congestionRecovery := reachedCongestion.2.2,
    congestionWf := by
      unfold CongestionWf
      rw [reachedCongestion.1, reachedCongestion.2.1, hCliIssVal, seq.LIMIT_val]
      have bound := cliIss32.hBounds
      change cliIss32.val < 2 ^ 32 at bound
      rw [seq.CYCLE_val]
      change 1460 ≤ 65535 ∧ 4294967296 ≤ 4294967296 + cliIss32.val ∧ _
      omega
    issFloor := by omega
    issBelow := by omega
    sendAckBound := by
      have bound := cliIss32.hBounds
      change cliIss32.val < 2 ^ 32 at bound
      rw [seq.CYCLE_val] at hCliIssVal
      rw [seq.LIMIT_val]
      omega
    recvEdgeValue := hSrvEdgeVal
    recvBound := by
      have bound := srvIss32.hBounds
      change srvIss32.val < 2 ^ 32 at bound
      rw [seq.CYCLE_val] at hSrvIssVal
      omega
    sendBufOrigin := hC.sendBufOrigin, sendBufStorage := hC.sendBufStorage,
    initialWndSent := by
      change clientRow.incarnation.send_cold.iw_sent = _
      rw [hC.sendCold]
      unfold conn.SendCold.EMPTY
      rfl
    cwnd := reachedCwnd, rtoFloor := rtoRange.1, rtoCap := rtoRange.2, keepAliveFar := rfl, earlyLen := hC.earlyLen,
    retryEnd := hC.retryEnd, resend := hC.resend, keepAliveOwed := hC.keepAliveOwed,
    reset := hC.reset, reportsPending := hC.reportsPending, initialWindow := initialWindow, coldTxClear := hColdZero,
    rttConfig := hC.rttConfig, rttBounded := hRtt2Bnd, settings := hC.settings, changed := rfl,
    txBaseSum := hC.txBaseSum, txMaxLen := hC.txMaxLen }, receivedMask⟩
theorem loopback_conn_syn_ack_rx (clientRow : LoopbackTcpRow) (tcpKey : Array U8 32#usize)
    (serverPort clientPort : U16) (cliIss32 cliAck32 srvIss32 : U32)
    (cliIss64 cliNext64 srvIss64 srvNext64 : U64)
    (hC : LoopbackClientSynSentAfterTxFields clientRow serverPort clientPort cliIss64 cliNext64)
    (hCliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val)
    (hCliNextVal : cliNext64.val = cliIss64.val + 1)
    (hCliAckVal : cliAck32.val = (cliIss32.val + 1) % 2 ^ 32)
    (hSrvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val)
    (hSrvNextVal : srvNext64.val = srvIss64.val + 1)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (synAckBytes : Slice U8)
    (hMss : decoded.options.mss = some 1460#u16)
    (hWs : decoded.options.window_scale = some 0#u8)
    (hSack : decoded.options.sack_permitted = .Yes)
    (hSegSeq : seg.seq = srvIss32)
    (hSegAck : seg.ack = cliAck32)
    (hSegFlags : seg.flags = (arrive.SYN ||| arrive.ACK))
    (hSegWin : seg.window = 8192#u16)
    (hSegText : seg.text = 0#usize)
    (hSegStamps : seg.stamps = none)
    (twFlag : Bool) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64),
      srvEdge64.val = srvNext64.val + 8192 ∧
      arrive_row_with_mtu bRef bMut eRef eMut clientRow tcpKey decoded seg synAckBytes
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
        false twFlag 0#u64 1500#u32 = ok (.None, clientEstab) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 := by
  obtain ⟨client, edge, edgeValue, arrived, fields, _⟩ :=
    loopback_conn_syn_ack_rx_and_mask clientRow tcpKey serverPort clientPort
      cliIss32 cliAck32 srvIss32 cliIss64 cliNext64 srvIss64 srvNext64 hC
      hCliIssVal hCliNextVal hCliAckVal hSrvIssVal hSrvNextVal decoded seg synAckBytes
      hMss hWs hSack hSegSeq hSegAck hSegFlags hSegWin hSegText hSegStamps twFlag
  exact ⟨client, edge, edgeValue, arrived, fields⟩

/-- Take the native SYN-ACK into the reached active client while preserving
the server row and any closed spare. -/
theorem bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask
    (host : AppVecTcpHost) (serverRow clientRow : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (tcpKey : Array U8 32#usize) (serverPort clientPort : U16) (hPortsNe : serverPort ≠ clientPort)
    (cliIss32 cliAck32 srvIss32 : U32) (cliIss64 cliNext64 srvIss64 srvNext64 : U64)
    (cliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val)
    (cliNextVal : cliNext64.val = cliIss64.val + 1)
    (cliAckVal : cliAck32.val = (cliIss32.val + 1) % 2 ^ 32)
    (srvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val)
    (srvNextVal : srvNext64.val = srvIss64.val + 1)
    (hHostRows : host.rows = loopbackSynTable serverRow clientRow extra)
    (hHostClk : host.clock = 0#u64) (hHostCookies : host.cookies = none) (hHostKey : host.key = tcpKey)
    (serverState : serverRow.incarnation.state = .SynReceived)
    (serverEnds : serverRow.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := serverPort, remote_port := clientPort })
    (hC : LoopbackClientSynSentAfterTxFields clientRow serverPort clientPort cliIss64 cliNext64)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32)) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool),
      srvEdge64.val = srvNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize,
          { host with
            rows := loopbackSynTable serverRow clientEstab extra
            advice_owed := adv }) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 ∧
      clientEstab.incarnation.cold_mask.val &&& 18 =
        clientRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  obtain ⟨decoded, seg, b13, hDec, hSrc, hDst, -, -, -, -, -,
      hMss, hWs, -, hSack, hSegOk, hSegSeq, hSegAck, hSegFlags, hSegWin, hSegText, hSegStamps,
      hB13, hB13Syn⟩ :=
    loopback_syn_ack_decode_and_seg serverPort clientPort srvIss32 cliAck32
      synAckBytes hLen32 hEnc
  have hClock : Tcp.step_clock vecTcpMemory host 0#u64 =
      ok (0#u64, host) :=
    loopback_step_clock_zero host hHostClk
  have hKeep : syn_ignored seg.flags .Taken net = ok false := by
    have hSr : ∀ (s : I32) (k : Nat) (r : U32), s.val = ↑k → k < 32 →
        (bareIpLoopbackCidr.address.val >>> k) = r.val → (bareIpLoopbackCidr.address >>> s) = ok r := by
      intro s k r hs hk hr
      obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
        (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := s) (by omega) (by omega))
      have hTo : IScalar.toNat s = k := by simp [IScalar.toNat, hs]
      rwa [show v = r from UScalar.eq_of_val_eq (by rw [hvv, hTo, hr])] at hv
    have hSr24 : (bareIpLoopbackCidr.address >>> 24#i32) = ok 192#u32 :=
      hSr 24#i32 24 192#u32 rfl (by decide) (by unfold bareIpLoopbackCidr; decide)
    have hSr28 : (bareIpLoopbackCidr.address >>> 28#i32) = ok 12#u32 :=
      hSr 28#i32 28 12#u32 rfl (by decide) (by unfold bareIpLoopbackCidr; decide)
    have hNotGrp : fictionet_core.endpoints.Address.is_group
        (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) = ok false := by
      unfold fictionet_core.endpoints.Address.is_group
      simp only [lift, Std.bind_ok, AddressOctets.u32_from_to, hSr28,
        show ¬ (12#u32 : U32) = 14#u32 by decide, ↓reduceIte]
      rw [show decide (bareIpLoopbackCidr.address = core.num.U32.MAX) = false by
        unfold bareIpLoopbackCidr core.num.U32.MAX U32.rMax; decide]
    rw [TcpEffect.syn_ignored_eq, hSegFlags,
      show arrive.has (arrive.SYN ||| arrive.ACK) arrive.SYN = ok true by
        simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl,
      Std.bind_ok, ite_eq_left rfl, TcpEffect.syn_ignored_at_eq]
    unfold net addresses_of syn_source_unspecified
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
      show fictionet_core.addresses.Address.v4 bareIpLoopbackCidr.address =
        ok (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) by
          simp [fictionet_core.addresses.Address.v4, lift],
      hSr24, show decide ((192#u32 : U32) = 0#u32) = false by decide]
    change (do let b2 ← fictionet_core.endpoints.Address.is_group _; let b3 ← fictionet_core.endpoints.Address.is_group _; ok ((false || b2) || b3)) = ok false
    rw [hNotGrp, Std.bind_ok, Std.bind_ok]; rfl
  have hFind : Tcp.find_for vecTcpMemory host net
      decoded.fields.source_port decoded.fields.destination_port = ok (some 1#usize) := by
    rw [hSrc, hDst]
    exact loopback_find_for_syn_ack_in_table host serverRow clientRow extra
      serverPort clientPort hHostRows hPortsNe
      serverState serverEnds hC.state hC.ends
  have hMut1 : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      host.rows 1#usize =
      ok (some clientRow, fun v =>
        alloc.vec.Vec.mk (host.rows.slice.set_opt 1#usize v)) := by
    rw [hHostRows, loopback_vec_row_mut]; cases extra <;> rfl
  let hostTicked : AppVecTcpHost :=
    { host with
      advice_owed := clientRow.incarnation.retrans.negative_advice_owed ||
        host.advice_owed }
  have hTick : Tcp.tick_row_for_take vecTcpMemory host 1#usize 0#u64 =
      ok (false, hostTicked) := by
    have hNotDue : ¬ ((clientRow.incarnation.timers.wake.val ≤ (0#u64 : U64).val ∧
        clientRow.incarnation.timers.wake.val < seq.FAR.val) ∨
        ((0#u64 : U64) = seq.FAR ∧ clientRow.incarnation.tw_at_far = true)) := by
      rw [hC.timersWake, hC.twAtFar]
      unfold seq.FAR core.num.U64.MAX U64.rMax; decide
    have hRowEta : ({ clientRow with now := 0#u64 } : LoopbackTcpRow) = clientRow := by
      rw [← hC.now]
    have hTickRun : TcpLayerTickRowForTake.TickRun bRef bMut eRef eMut
        clientRow 0#u64 clientRow := by
      unfold TcpLayerTickRowForTake.TickRun
      rw [ite_eq_right hNotDue, hC.now,
        ite_eq_right (by decide : ¬ ((0#u64 : U64) > 0#u64)), hRowEta]
    have hSpec := TcpLayerTickRowForTake.tick_row_for_take_spec (mem := vecTcpMemory)
      host 1#usize 0#u64 clientRow clientRow _ hMut1 hTickRun
    rw [hSpec]
    congr 1
    refine Prod.ext (by rw [hC.state]; rfl) ?_
    unfold TcpLayerTickRowForTake.raiseFlags
    rw [hC.reportsPending]
    have hBack1 : alloc.vec.Vec.mk
        (host.rows.slice.set_opt 1#usize (some clientRow)) =
        host.rows := by
      rw [hHostRows]; cases extra <;> rfl
    simp [hostTicked, hBack1]
  have hConfirm : cookie.Tcp.confirm_cookie vecTcpMemory hostTicked 1#usize net
      decoded seg .Taken 0#u64 1500#u32 = ok hostTicked := by
    unfold cookie.Tcp.confirm_cookie
    rw [show hostTicked.cookies = none from hHostCookies]; rfl
  have hHandoff : Tcp.time_wait_handoff vecTcpMemory hostTicked 1#usize net
      decoded.fields.source_port decoded.fields.destination_port seg decoded.options.mss 1500#u32 =
      ok (TcpEffect.rowSynOffer clientRow seg, none) :=
    TcpEffect.time_wait_handoff_non_tw_eq vecTcpMemory hostTicked 1#usize net _ _ _ _ _
      clientRow (by change (vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows 1#usize) = _; rw [hHostRows, loopback_vec_row]; cases extra <;> rfl)
      (by rw [hC.state]; intro h; cases h)
  have hView : vecTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref hostTicked.owed =
      ok hostTicked.owed.slice := rfl
  have hRoom : hostTicked.owed_len = Slice.len hostTicked.owed.slice →
      Tcp.row_would_owe_reset vecTcpMemory hostTicked 1#usize seg = ok false ∧
      Tcp.syn_would_owe_reset vecTcpMemory hostTicked 1#usize seg decoded.options.mss net 1500#u32 = ok false := by
    intro _
    have hRd1 : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        hostTicked.rows 1#usize = ok (some clientRow) := by
      change vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        host.rows 1#usize = _
      rw [hHostRows, loopback_vec_row]; cases extra <;> rfl
    have hNoRst : arrive.has seg.flags arrive.RST = ok false := by
      rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, arrive.RST, lift, Std.bind_ok]; rfl
    constructor
    · unfold Tcp.row_would_owe_reset
      rw [hRd1, Std.bind_ok]; dsimp only
      rw [hNoRst, Std.bind_ok, ite_eq_right (by decide : ¬ false = true), hC.state]
      dsimp only
      rw [show arrive.has seg.flags arrive.ACK = ok true by
          rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl,
        Std.bind_ok, ite_eq_left rfl, hC.sendUna, hSegAck,
        loopback_lift_seq_succ cliIss64 cliNext64 cliIss32 cliAck32
          cliIssVal cliAckVal cliNextVal, Std.bind_ok,
        hC.sendIss, ite_eq_right (by change ¬ (cliNext64.val ≤ cliIss64.val); have := cliNextVal; omega),
        hC.sendMax, ite_eq_right (by change ¬ (cliNext64.val > cliNext64.val); omega),
        hSegStamps]
      unfold arrive.Conn.echoes_unsent
      rw [conn.Conn.syn_timestamp_offer_eq, hC.activeTsMode, hC.settings]
      simp only [conn.Settings.DEFAULT, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    · unfold Tcp.syn_would_owe_reset
      rw [show arrive.has seg.flags arrive.SYN = ok true by
          rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl,
        Std.bind_ok, ite_eq_left rfl, hNoRst, Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        hRd1, Std.bind_ok]; dsimp only
      rw [hC.state]; dsimp only
      rw [show core.option.Option.is_some seg.stamps = seg.stamps.isSome from rfl,
        loopback_send_mss_1460 clientRow hC.receiveMss hC.pathMss hMss hSegStamps, Std.bind_ok]
      rfl
  have hMut1T : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      hostTicked.rows 1#usize =
      ok (some clientRow, fun v =>
        alloc.vec.Vec.mk (hostTicked.rows.slice.set_opt 1#usize v)) := hMut1
  obtain ⟨clientEstab, srvEdge64, hSrvEdgeVal, hArriveRow0, hEstabFields, receivedMask⟩ :=
    loopback_conn_syn_ack_rx_and_mask clientRow tcpKey serverPort clientPort
      cliIss32 cliAck32 srvIss32
      cliIss64 cliNext64 srvIss64 srvNext64
      hC cliIssVal cliNextVal cliAckVal
      srvIssVal srvNextVal
      decoded seg synAckBytes hMss hWs hSack hSegSeq hSegAck hSegFlags hSegWin hSegText hSegStamps
      (TcpEffect.rowSynOffer clientRow seg)
  have hArriveRow : arrive_row_with_mtu bRef bMut eRef eMut clientRow
      hostTicked.key decoded seg synAckBytes net
      decoded.fields.source_port decoded.fields.destination_port false
      (TcpEffect.rowSynOffer clientRow seg) 0#u64 1500#u32 = ok (.None, clientEstab) := by
    change arrive_row_with_mtu bRef bMut eRef eMut clientRow
      host.key decoded seg synAckBytes net _ _ _ _ _ _ = _
    rw [hHostKey, hSrc, hDst]; exact hArriveRow0
  have hTakeGen : Tcp.take_general_with_mtu vecTcpMemory host net synAckBytes
      .Taken false 0#u64 1500#u32 =
      ok (.Row 1#usize,
        { host with
          rows := loopbackSynTable serverRow clientEstab extra
          advice_owed := hostTicked.advice_owed }) := by
    have hEq := TcpLayerTakeGeneral.take_general_with_mtu_row_eq (mem := vecTcpMemory)
      host host hostTicked hostTicked
      net synAckBytes .Taken false 0#u64 0#u64 1500#u32 decoded seg 1#usize
      (TcpEffect.rowSynOffer clientRow seg) hostTicked.owed.slice
      clientRow clientEstab _ .None 0#u8 none 0#u32
      hClock hDec hSegOk hKeep hFind hTick hConfirm hHandoff hView hRoom hMut1T hArriveRow
      (.quiet (Or.inl rfl))
    refine hEq.trans (congrArg ok (congrArg (Prod.mk (Arrived.Row 1#usize)) ?_))
    unfold TcpLayerTakeGeneral.written
    rw [hEstabFields.reportsPending, ite_eq_right (by decide : ¬ false = true)]
    have hHTRows : hostTicked.rows = loopbackSynTable serverRow clientRow extra := hHostRows
    refine congrArg (fun r => { hostTicked with rows := r }) ?_
    rw [hHTRows]; cases extra <;> rfl
  have hTakeMtu : Tcp.take_with_mtu vecTcpMemory host net synAckBytes
      .Taken false 0#u64 1500#u32 =
      ok (.Row 1#usize,
        { host with
          rows := loopbackSynTable serverRow clientEstab extra
          advice_owed := hostTicked.advice_owed }) := by
    rw [TcpEffect.Tcp.take_with_mtu_eq]
    rw [ite_eq_right (by decide : ¬ (1500#u32 : U32) = 0#u32)]
    have hGe20 : Slice.len synAckBytes ≥ fictionet_proto_tcp.segment.FIXED_LEN := by
      unfold fictionet_proto_tcp.segment.FIXED_LEN
      change (20#usize : Usize).val ≤ synAckBytes.len.val
      rw [Slice.len_val, hLen32]; decide
    rw [ite_eq_left hGe20, hB13, Std.bind_ok]
    simp only [lift, Std.bind_ok]
    rw [ite_eq_right hB13Syn]
    exact hTakeGen
  exact ⟨clientEstab, srvEdge64, hostTicked.advice_owed, hSrvEdgeVal, hTakeMtu, hEstabFields, receivedMask⟩
theorem bare_ip_loopback_tcp_syn_ack_rx_in_table
    (host : AppVecTcpHost) (serverRow clientRow : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (tcpKey : Array U8 32#usize) (serverPort clientPort : U16) (hPortsNe : serverPort ≠ clientPort)
    (cliIss32 cliAck32 srvIss32 : U32) (cliIss64 cliNext64 srvIss64 srvNext64 : U64)
    (cliIssVal : cliIss64.val = seq.CYCLE.val + cliIss32.val)
    (cliNextVal : cliNext64.val = cliIss64.val + 1)
    (cliAckVal : cliAck32.val = (cliIss32.val + 1) % 2 ^ 32)
    (srvIssVal : srvIss64.val = seq.CYCLE.val + srvIss32.val)
    (srvNextVal : srvNext64.val = srvIss64.val + 1)
    (hHostRows : host.rows = loopbackSynTable serverRow clientRow extra)
    (hHostClk : host.clock = 0#u64) (hHostCookies : host.cookies = none) (hHostKey : host.key = tcpKey)
    (serverState : serverRow.incarnation.state = .SynReceived)
    (serverEnds : serverRow.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := serverPort, remote_port := clientPort })
    (hC : LoopbackClientSynSentAfterTxFields clientRow serverPort clientPort cliIss64 cliNext64)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32)) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool),
      srvEdge64.val = srvNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize,
          { host with
            rows := loopbackSynTable serverRow clientEstab extra
            advice_owed := adv }) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        cliIss64 cliNext64 srvIss64 srvNext64 srvEdge64 := by
  obtain ⟨client, edge, advice, edgeValue, take, fields, _⟩ :=
    bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask host serverRow clientRow extra tcpKey
      serverPort clientPort hPortsNe cliIss32 cliAck32 srvIss32 cliIss64 cliNext64 srvIss64 srvNext64
      cliIssVal cliNextVal cliAckVal srvIssVal srvNextVal hHostRows hHostClk hHostCookies hHostKey
      serverState serverEnds hC synAckBytes hLen32 hEnc
  exact ⟨client, edge, advice, edgeValue, take, fields⟩

theorem bare_ip_loopback_tcp_syn_ack_rx_and_mask
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort p2.synAckTx.srvIss32 p2.synAckTx.cliAck32)) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool),
      srvEdge64.val = p2.synAckTx.srvNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory p2.synAckTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize,
          { p2.synAckTx.hostAfter with
            rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab
            advice_owed := adv }) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64 ∧
      clientEstab.incarnation.cold_mask.val &&& 18 =
        p1.synTx.rowAfter.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  exact bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask p2.synAckTx.hostAfter p2.synAckTx.serverAfter
    p1.synTx.rowAfter none tcpKey serverPort clientPort hPortsNe
    p1.synTx.iss32 p2.synAckTx.cliAck32 p2.synAckTx.srvIss32
    p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64
    p1.synTx.issVal p1.synTx.nextVal p2.synAckTx.cliAckVal p2.synAckTx.srvIssVal p2.synAckTx.srvNextVal
    (by rw [p2.synAckTx.hostAfterEq]; rfl)
    (by rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostClock)
    (by rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostCookies)
    (by rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostKey)
    p2.synAckTx.afterState p2.synAckTx.afterEnds (loopback_syn_tx_row_after_fields opened p1.synTx)
    synAckBytes hLen32 hEnc
theorem bare_ip_loopback_tcp_syn_ack_rx
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (hPortsNe : serverPort ≠ clientPort)
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort p2.synAckTx.srvIss32 p2.synAckTx.cliAck32)) :
    ∃ (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool),
      srvEdge64.val = p2.synAckTx.srvNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory p2.synAckTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 1#usize,
          { p2.synAckTx.hostAfter with
            rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab
            advice_owed := adv }) ∧
      LoopbackClientEstabFields clientEstab serverPort clientPort
        p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64 := by
  obtain ⟨client, edge, advice, edgeValue, take, fields, _⟩ :=
    bare_ip_loopback_tcp_syn_ack_rx_and_mask hPortsNe p2 synAckBytes hLen32 hEnc
  exact ⟨client, edge, advice, edgeValue, take, fields⟩
#print axioms loopback_conn_syn_ack_rx_and_mask
#print axioms bare_ip_loopback_tcp_syn_ack_rx_in_table_and_mask
#print axioms bare_ip_loopback_tcp_syn_ack_rx_and_mask
#print axioms LoopbackClientEstabFields
#print axioms loopback_conn_syn_ack_rx
#print axioms bare_ip_loopback_tcp_syn_ack_rx
#print axioms bare_ip_loopback_tcp_syn_ack_rx_in_table
end StackGlue.Poll
