import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeHotMask
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeDecode
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.Tcp.EndsOf
import TcpLayer.Effect.Tcp.SynIgnored
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Effect.Arrive.ReceiveMss
import TcpLayer.Effect.Arrive.SendMssFor
import TcpLayer.Effect.Conn.SynTimestampOffer

/-! # Bare-IP loopback TCP SYN ingress: lookup and `Listen` -> `SynReceived`

Proves:
1. `loopback_find_for_syn`: concrete `Tcp.find_for` lookup picking the listening
   server row (`row 0`) when `serverPort ≠ clientPort`.
2. `LoopbackSynRcvdReadyFields` and `bare_ip_loopback_tcp_syn_rx`: concrete
   `Tcp.take_with_mtu` transition of server `row 0` from `Listen` to
   `SynReceived`, leaving client `row 1` untouched. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv
set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- `Tcp.find_for` selects the listening server row (`row 0`) for the client SYN
when `serverPort ≠ clientPort`. -/
theorem loopback_find_for_syn
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (hPortsNe : serverPort ≠ clientPort) :
    Tcp.find_for vecTcpMemory synTx.hostAfter
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort =
      ok (some 0#usize) := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  have hRows : synTx.hostAfter.rows = loopbackTwoTcpRows opened.listenRow synTx.rowAfter := by
    rw [synTx.hostAfterEq]
  have hListenLocalPort : opened.listenRow.incarnation.ends.local_port = serverPort := by
    obtain ⟨rowL0, hPass, hEq⟩ := opened.openPassiveRow
    rw [TcpEffect.open_passive_eq, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal,
      f.closedState] at hPass
    dsimp only at hPass
    rw [Std.bind_ok, TcpEffect.reset_settings_eq, Std.bind_ok] at hPass
    obtain ⟨_, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut
      (TcpEffect.passiveInitialState (TcpEffect.settingsReset { f.closedRow with orphaned := false }))
    rw [hm, Std.bind_ok, TcpEffect.listen_again_eq, Std.bind_ok] at hPass
    have hRow : rowL0 = _ := (Prod.mk.inj (Result.ok_injective hPass)).2.symm
    rw [hEq, hRow]; rfl
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) synTx.hostAfter net
    clientPort serverPort (some 0#usize)).mpr ?_
  refine ⟨2#usize, by rw [hRows]; exact loopback_row_count _ _, ?_⟩
  refine TcpLayerFindFor.Picks.listener (i := 0#usize) (by decide) ?_
    (fun j hj => by have : (0#usize : Usize).val = 0 := rfl; omega) ?_
  · refine Or.inr ⟨opened.listenRow, by rw [hRows, loopback_row_at]; rfl, ?_⟩
    rw [TcpEffect.matches_peer_eq, opened.serverState, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_left rfl, TcpEffect.matches_peer_early_eq, Std.bind_ok, ite_eq_left rfl,
      TcpEffect.bound_to_peer_eq, opened.serverBound, Std.bind_ok, hListenLocalPort]
    simp
  · intro j hj0 hj2
    have h0 : (0#usize : Usize).val = 0 := rfl
    have h1 : (1#usize : Usize).val = 1 := rfl
    have h2 : (2#usize : Usize).val = 2 := rfl
    have hj1 : j = 1#usize := UScalar.eq_of_val_eq (by omega)
    subst hj1
    refine Or.inr (Or.inr ⟨synTx.rowAfter, by rw [hRows, loopback_row_at]; rfl, ?_⟩)
    rw [TcpEffect.matches_peer_eq, synTx.afterState, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_left rfl, TcpEffect.matches_peer_early_eq, Std.bind_ok,
      ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
      ite_eq_right (by decide : ¬ false = true), synTx.afterEnds]
    have hNe : (clientPort != serverPort) = true := by
      simp [bne_iff_ne, Ne.symm hPortsNe]
    simp [hNe]

/-- Field summary of server `row 0` in `SynReceived` right after taking the
client's 32-byte loopback SYN at `now = 0`. -/
structure LoopbackSynRcvdReadyFields (row : LoopbackTcpRow)
    (serverPort clientPort : U16) (cliIss64 cliNext64 cliEdge64 : U64) : Prop where
  state : row.incarnation.state = .SynReceived
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := serverPort, remote_port := clientPort }
  isn : row.incarnation.isn = .Due
  owes : row.owes = true
  ackOwed : row.incarnation.ack_owed = false
  generation : row.generation = 1#u64
  owned : row.orphaned = false
  reset : row.reset = .None
  now : row.now = 0#u64
  timers : row.incarnation.timers = conn.Timers.NONE
  twAtFar : row.incarnation.tw_at_far = false
  reopenFromTw : row.reopen.from_tw = false
  resend : row.incarnation.resend = .No
  keepAliveOwed : row.incarnation.keep_alive_owed = .No
  flightRetryEnd : row.flight.retry_end = 0#u64
  idle : row.incarnation.idle = .Off
  karnActive : row.incarnation.karn.active = false
  stamps : row.incarnation.agreed.stamps = .Off
  scaling : row.incarnation.agreed.scaling = .On
  sack : row.incarnation.agreed.sack = .On
  agreedEcn : row.incarnation.agreed.ecn = .Off
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  receiveMss : row.incarnation.agreed.receive_mss = 1460#u64
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  ecn : row.incarnation.ecn = conn.EcnState.OFF
  synTimestamp : row.settings.offer_timestamps = false
  activeTsMode : row.incarnation.send_cold.active_ts_offer = .Current
  sendIss : row.incarnation.send.iss = seq.CYCLE
  sendUna : row.incarnation.send.una = seq.CYCLE
  sendNext : row.incarnation.send.next = seq.CYCLE
  sendMax : row.incarnation.send.max = seq.CYCLE
  sendFin : row.incarnation.send.fin = .None
  sendWindow : row.incarnation.send.window = 8192#u64
  urgentActive : row.incarnation.send_cold.urgent_active = false
  recovery : row.incarnation.congestion.recovery = .None
  sendBufLen : row.send_buffer.len = 0#usize
  recvBufStorage : row.recv_buffer.storage = loopbackTcpBuf
  recvBufStart : row.recv_buffer.start = 0#usize
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
    row.incarnation.tx_base_sum.val =
      pc.val + row.incarnation.ends.local_port.val + row.incarnation.ends.remote_port.val
  txMaxLen : fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network =
    ok row.incarnation.tx_max_len
  recvBufLen : row.recv_buffer.len = 0#usize
  recvFin : row.incarnation.recv.fin = false
  recvIrs : row.incarnation.recv.irs = cliIss64
  recvNext : row.incarnation.recv.next = cliNext64
  recvEdge : row.incarnation.recv.edge = cliEdge64
  rttRto : row.incarnation.rtt.rto = 1000#u128
  rttConfigDefault : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  coldTxClear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  reportsPending : row.reports.pending = false
  changed : row.changed = true
  nativeColdTx : TcpLayerTopInv.coldTx row = false
  nativeColdRx : TcpLayerTopInv.coldRx row = false
  r1Clear : row.incarnation.retrans.r1_advised = false
  cwnd : row.incarnation.congestion.cwnd.val = 4380
  sendBufStorage : row.send_buffer.storage = loopbackTcpBuf
  iwSentZero : row.incarnation.send_cold.iw_sent = 0#u64
private theorem loopback_armed_listen_timers (row : LoopbackTcpRow)
    (hSet : row.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 })
    (hT : row.incarnation.timers = conn.Timers.NONE) :
    (TcpEffect.armed (TcpEffect.startedRow row)).incarnation.timers = conn.Timers.NONE := by
  have hKa : TcpEffect.keepAliveAt (TcpEffect.startedRow row) = seq.FAR := by
    unfold TcpEffect.keepAliveAt TcpEffect.keepAliveDue TcpEffect.startedRow
    simp [hSet, conn.Settings.DEFAULT]
  have hUt : TcpEffect.userTimeoutAt (TcpEffect.startedRow row) = seq.FAR := by
    unfold TcpEffect.userTimeoutAt TcpEffect.startedRow
    simp [hSet, conn.Settings.DEFAULT]
  have hIdleAt : TcpEffect.idleAt (TcpEffect.startedRow row) = seq.FAR := by
    unfold TcpEffect.idleAt; rw [hKa, hUt]; unfold TcpEffect.lesser; simp
  show { row.incarnation.timers with
      idle := TcpEffect.idleAt (TcpEffect.startedRow row)
      wake := TcpEffect.wakeOf { row.incarnation.timers with
        idle := TcpEffect.idleAt (TcpEffect.startedRow row) } } = conn.Timers.NONE
  rw [hIdleAt, hT]
  unfold TcpEffect.wakeOf conn.Timers.NONE TcpEffect.lesser
  simp

/-- Storage initialized by the server's native receipt of the opening SYN. -/
structure LoopbackSynRcvdStorage (row : LoopbackTcpRow) : Prop where
  ring : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  flight : ∀ iss una top textBound,
    FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una top textBound
  sacked : ∀ lo hi, TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) row.sacked lo hi
  congestionMss : row.incarnation.congestion.mss.val ≤ 65535
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded

/-- Take the exact encoded client SYN when native lookup selects the
reached listener, preserving the other physical TCP rows. -/
theorem bare_ip_loopback_tcp_syn_rx_in_table_with_mask
    (host : AppVecTcpHost) (listenRow clientRow closedRow : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (serverPort clientPort : U16) (clientIss : U32)
    (hostRows : host.rows = loopbackSynTable listenRow clientRow extra)
    (hostClock : host.clock = 0#u64) (hostCookies : host.cookies = none)
    (findListener : Tcp.find_for vecTcpMemory host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort = ok (some 0#usize))
    (serverState : listenRow.incarnation.state = .Listen)
    (listenCall : ∃ rowL0,
      user.Conn.open_passive bRef bMut eRef eMut closedRow serverPort .Any 1#u64 =
        ok (.Ok (), rowL0) ∧
      listenRow = { rowL0 with settings := { rowL0.settings with ack_delay_ms := 10#u64 } })
    (closedState : closedRow.incarnation.state = .Closed)
    (closedRecvBuf : closedRow.recv_buffer.storage = loopbackTcpBuf)
    (closedSendBuf : closedRow.send_buffer.storage = loopbackTcpBuf)
    (closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (closedReset : closedRow.reset = .None) (closedResend : closedRow.incarnation.resend = .No)
    (closedPending : closedRow.reports.pending = false) (closedNow : closedRow.now = 0#u64)
    (hClosedUrg : closedRow.incarnation.send_cold.urgent_active = false)
    (hClosedKeepAlive : closedRow.incarnation.last_keep_alive = seq.FAR)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort clientIss)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + clientIss.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { host with
            rows := loopbackSynTable serverSynRcvd clientRow extra }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 ∧
      serverSynRcvd.early.len = 0#usize ∧ serverSynRcvd.incarnation.last_keep_alive = seq.FAR ∧
      LoopbackSynRcvdStorage serverSynRcvd ∧
      (closedRow.incarnation.cold_mask = 0#u8 → serverSynRcvd.incarnation.cold_mask.val &&& 19 = 0) := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  let ends : conn.Ends := { network := net, local_port := serverPort, remote_port := clientPort }
  obtain ⟨decoded, seg, b13, hDec, hSrc, hDst, -, -, -, -, -,
      hMss, hWs, -, hSack, hSegOk, hSegSeq, -, hSegFlags, hSegWin, -, hSegStamps,
      hB13, hB13Syn⟩ :=
    loopback_syn_decode_and_seg serverPort clientPort clientIss synBytes hLen32 hEnc
  have listenReadback :
      (listenRow.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 } ∧
      listenRow.recv_buffer.storage = loopbackTcpBuf ∧
      listenRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      listenRow.reset = .None ∧
      listenRow.incarnation.resend = .No ∧
      listenRow.incarnation.send_cold.urgent_active = false ∧
      listenRow.incarnation.timers = conn.Timers.NONE ∧
      listenRow.incarnation.tw_at_far = false ∧
      listenRow.reopen.from_tw = false ∧
      listenRow.incarnation.keep_alive_owed = .No ∧
      listenRow.reports.pending = false ∧
      listenRow.incarnation.retrans.negative_advice_owed = false ∧
      listenRow.now = 0#u64 ∧
      listenRow.incarnation.last_keep_alive = seq.FAR ∧
      listenRow.send_buffer.storage = loopbackTcpBuf) ∧
      listenRow.generation = 1#u64 ∧ listenRow.orphaned = false ∧
      (listenRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (closedRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) := by
    obtain ⟨rowL0, hPass, hEq⟩ := listenCall
    rw [TcpEffect.open_passive_eq, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal,
      closedState] at hPass
    dsimp only at hPass
    rw [Std.bind_ok, TcpEffect.reset_settings_eq, Std.bind_ok] at hPass
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut
      (TcpEffect.passiveInitialState (TcpEffect.settingsReset { closedRow with orphaned := false }))
    have hMask := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bRef bMut eRef eMut _ m hm
    rw [hm, Std.bind_ok, TcpEffect.listen_again_eq, Std.bind_ok] at hPass
    have hRow : rowL0 = _ := (Prod.mk.inj (Result.ok_injective hPass)).2.symm
    rw [hEq, hRow]
    refine ⟨⟨rfl, closedRecvBuf, closedNextRtt, closedReset, closedResend,
      hClosedUrg, rfl, rfl, rfl, rfl, closedPending,
      by unfold TcpEffect.passiveRow TcpEffect.passiveInitialState TcpEffect.settingsReset conn.RetransLimits.DEFAULT; rfl,
      closedNow, hClosedKeepAlive, closedSendBuf⟩, rfl, rfl, ?_⟩
    change ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_LIMITED.val) = _
    rw [UScalar.val_and, Nat.and_assoc]
    have limit : (~~~conn.COLD_DEFERRED : U8).val &&& conn.COLD_LIMITED.val =
        conn.COLD_LIMITED.val := by
      rw [conn.COLD_DEFERRED_eq, conn.COLD_LIMITED_eq]
      decide
    rw [limit]
    exact hMask
  obtain ⟨hListenFields, listenGeneration, listenOwned, listenLimited⟩ := listenReadback
  have hClock : Tcp.step_clock vecTcpMemory host 0#u64 = ok (0#u64, host) :=
    loopback_step_clock_zero host hostClock
  have hKeep : syn_ignored seg.flags .Taken net = ok false := by
    have hSr24 : (bareIpLoopbackCidr.address >>> 24#i32) = ok 192#u32 := by
      obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
        (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 24#i32) (by decide) (by decide))
      have hEq : v = 192#u32 := UScalar.eq_of_val_eq (by
        rw [hvv, show (24#i32 : I32).toNat = 24 by decide]; unfold bareIpLoopbackCidr; decide)
      rwa [hEq] at hv
    have hSr28 : (bareIpLoopbackCidr.address >>> 28#i32) = ok 12#u32 := by
      obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
        (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 28#i32) (by decide) (by decide))
      have hEq : v = 12#u32 := UScalar.eq_of_val_eq (by
        rw [hvv, show (28#i32 : I32).toNat = 28 by decide]; unfold bareIpLoopbackCidr; decide)
      rwa [hEq] at hv
    have hFromTo : core.num.U32.from_be_bytes (core.num.U32.to_be_bytes bareIpLoopbackCidr.address) =
        bareIpLoopbackCidr.address := AddressOctets.u32_from_to bareIpLoopbackCidr.address
    have hNotGrp : fictionet_core.endpoints.Address.is_group
        (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) = ok false := by
      unfold fictionet_core.endpoints.Address.is_group
      simp only [lift, Std.bind_ok, hFromTo, hSr28, show ¬ (12#u32 : U32) = 14#u32 by decide, ↓reduceIte]
      have hNeMax : decide (bareIpLoopbackCidr.address = core.num.U32.MAX) = false := by
        unfold bareIpLoopbackCidr core.num.U32.MAX U32.rMax; decide
      rw [hNeMax]
    rw [TcpEffect.syn_ignored_eq, hSegFlags]
    have hHasS : arrive.has arrive.SYN arrive.SYN = ok true := by
      simp only [arrive.has, arrive.SYN, lift, Std.bind_ok]; rfl
    rw [hHasS, Std.bind_ok, ite_eq_left rfl, TcpEffect.syn_ignored_at_eq]
    have hAddrV4 : fictionet_core.addresses.Address.v4 bareIpLoopbackCidr.address =
        ok (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address)) := by
      simp [fictionet_core.addresses.Address.v4, lift]
    unfold net addresses_of syn_source_unspecified
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hAddrV4, hSr24,
      show decide ((192#u32 : U32) = 0#u32) = false by decide]
    change (do
      let b2 ← fictionet_core.endpoints.Address.is_group (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address))
      let b3 ← fictionet_core.endpoints.Address.is_group (.V4 (core.num.U32.to_be_bytes bareIpLoopbackCidr.address))
      ok ((false || b2) || b3)) = ok false
    rw [hNotGrp, Std.bind_ok, Std.bind_ok]; rfl
  have hFind : Tcp.find_for vecTcpMemory host net
      decoded.fields.source_port decoded.fields.destination_port = ok (some 0#usize) := by
    rw [hSrc, hDst]
    exact findListener
  have hMut0 : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      host.rows 0#usize =
      ok (some listenRow,
        fun next => alloc.vec.Vec.mk ((loopbackSynTable listenRow clientRow extra).slice.set_opt 0#usize next)) := by
    rw [hostRows, loopback_vec_row_mut]; cases extra <;> rfl
  have hListenNowEta : ({ listenRow with now := 0#u64 } : LoopbackTcpRow) = listenRow := by
    have hn := hListenFields.2.2.2.2.2.2.2.2.2.2.2.2.1
    cases hR : listenRow; simp only [hR] at hn; cases hn; rfl
  have hTick : Tcp.tick_row_for_take vecTcpMemory host 0#usize 0#u64 =
      ok (false, host) := by
    have hNotDue : ¬ ((listenRow.incarnation.timers.wake.val ≤ (0#u64 : U64).val ∧
        listenRow.incarnation.timers.wake.val < seq.FAR.val) ∨
        ((0#u64 : U64) = seq.FAR ∧ listenRow.incarnation.tw_at_far = true)) := by
      rw [hListenFields.2.2.2.2.2.2.1, hListenFields.2.2.2.2.2.2.2.1]
      unfold conn.Timers.NONE seq.FAR core.num.U64.MAX U64.rMax
      decide
    have hTickRun : TcpLayerTickRowForTake.TickRun bRef bMut eRef eMut
        listenRow 0#u64 listenRow := by
      unfold TcpLayerTickRowForTake.TickRun
      rw [ite_eq_right hNotDue, hListenFields.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ite_eq_right (by decide : ¬ ((0#u64 : U64) > 0#u64)), hListenNowEta]
    have hSpec := TcpLayerTickRowForTake.tick_row_for_take_spec (mem := vecTcpMemory)
      host 0#usize 0#u64 listenRow listenRow _ hMut0 hTickRun
    rw [hSpec]
    congr 1
    refine Prod.ext (by rw [serverState]; rfl) ?_
    unfold TcpLayerTickRowForTake.raiseFlags
    rw [hListenFields.2.2.2.2.2.2.2.2.2.2.1, hListenFields.2.2.2.2.2.2.2.2.2.2.2.1]
    have hBack0 : alloc.vec.Vec.mk ((loopbackSynTable listenRow clientRow extra).slice.set_opt
        0#usize (some listenRow)) = host.rows := by
      rw [hostRows]; cases extra <;> rfl
    simp [hBack0]
  have hConfirm : cookie.Tcp.confirm_cookie vecTcpMemory host 0#usize net
      decoded seg .Taken 0#u64 1500#u32 = ok host := by
    unfold cookie.Tcp.confirm_cookie
    rw [hostCookies]; rfl
  have hHandoff : Tcp.time_wait_handoff vecTcpMemory host 0#usize net
      decoded.fields.source_port decoded.fields.destination_port seg decoded.options.mss 1500#u32 =
      ok (TcpEffect.rowSynOffer listenRow seg, none) :=
    TcpEffect.time_wait_handoff_non_tw_eq vecTcpMemory host 0#usize net _ _ _ _ _
      listenRow (by rw [hostRows, loopback_vec_row]; cases extra <;> rfl)
      (by rw [serverState]; intro h; cases h)
  have hView : vecTcpMemory.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref host.owed =
      ok host.owed.slice := rfl
  have hNoRst : arrive.has arrive.SYN arrive.RST = ok false := by simp only [arrive.has, arrive.SYN, arrive.RST, lift, Std.bind_ok]; rfl
  have hNoAck : arrive.has arrive.SYN arrive.ACK = ok false := by simp only [arrive.has, arrive.SYN, arrive.ACK, lift, Std.bind_ok]; rfl
  have hHasSyn : arrive.has arrive.SYN arrive.SYN = ok true := by simp only [arrive.has, arrive.SYN, lift, Std.bind_ok]; rfl
  have hNoFin : arrive.has arrive.SYN arrive.FIN = ok false := by simp only [arrive.has, arrive.SYN, arrive.FIN, lift, Std.bind_ok]; rfl
  have hDevMss : TcpEffect.deviceMss ends.network 1500#u32 = 1460#u64 := by
    change TcpEffect.deviceMss (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) 1500#u32 = 1460#u64
    unfold TcpEffect.deviceMss; decide
  have hRoom : host.owed_len = Slice.len host.owed.slice →
      Tcp.row_would_owe_reset vecTcpMemory host 0#usize seg = ok false ∧
      Tcp.syn_would_owe_reset vecTcpMemory host 0#usize seg decoded.options.mss net 1500#u32 = ok false := by
    intro _
    have hRd0 : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        host.rows 0#usize = ok (some listenRow) := by
      rw [hostRows, loopback_vec_row]; cases extra <;> rfl
    constructor
    · unfold Tcp.row_would_owe_reset
      rw [hRd0, Std.bind_ok]
      dsimp only
      rw [hSegFlags, hNoRst, Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        serverState]
      exact hNoAck
    · unfold Tcp.syn_would_owe_reset
      rw [hSegFlags, hHasSyn, Std.bind_ok, ite_eq_left rfl, hNoRst, Std.bind_ok,
        ite_eq_right (by decide : ¬ false = true), hRd0, Std.bind_ok]
      dsimp only
      rw [serverState, ite_eq_right (by decide : ¬ (1500#u32 : U32) = 0#u32),
        hNoFin, Std.bind_ok, ite_eq_right (by decide : ¬ false = true)]
      have hTsF : listenRow.settings.offer_timestamps = false := by
        rw [hListenFields.1]; unfold conn.Settings.DEFAULT; rfl
      rw [ite_eq_right (by simp [hTsF]), Std.bind_ok, TcpEffect.device_mss_eq]
      change (do let i ← ok (TcpEffect.deviceMss ends.network 1500#u32); ok (decide (i ≤ 0#u64))) = ok false
      rw [hDevMss, Std.bind_ok]; rfl
  obtain ⟨pseudo, hPseudo, hPseudoB⟩ := loopback_v4_pseudo_const
  have hLocU64 : (core.convert.num.FromU64U16.from ends.local_port).val = serverPort.val := by
    change (UScalar.cast .U64 serverPort).val = serverPort.val
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := serverPort.hBounds; scalar_tac)]
  have hRemU64 : (core.convert.num.FromU64U16.from ends.remote_port).val = clientPort.val := by
    change (UScalar.cast .U64 clientPort).val = clientPort.val
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := clientPort.hBounds; scalar_tac)]
  obtain ⟨withLocal, hAddLocal, hWithLocalV⟩ := Library.ok_of_spec
    (U64.add_spec (x := pseudo) (y := core.convert.num.FromU64U16.from ends.local_port)
      (by have := serverPort.hBounds; rw [hLocU64]; scalar_tac))
  obtain ⟨baseSum, hAddRemote, baseVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := withLocal) (y := core.convert.num.FromU64U16.from ends.remote_port)
      (by have := serverPort.hBounds; have := clientPort.hBounds; rw [hLocU64] at hWithLocalV; rw [hRemU64]; scalar_tac))
  have hMaxLen : fictionet_proto_tcp.segment.max_segment_len ends.network = ok 65515#usize := by
    unfold ends net fictionet_proto_tcp.segment.max_segment_len; rfl
  let sRow := TcpEffect.synRow listenRow ends baseSum 65515#usize 0#u64
  let seated := { sRow with incarnation := { sRow.incarnation with
    send := { sRow.incarnation.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE },
    congestion := { sRow.incarnation.congestion with recover := seq.CYCLE },
    isn := conn.Isn.Seated } }
  have hSeat0 : user.Conn.seat_iss bRef bMut eRef eMut sRow 0#u32 = ok seated := by
    unfold user.Conn.seat_iss
    have hCast0 : core.convert.num.FromU64U32.from 0#u32 = 0#u64 :=
      UScalar.eq_of_val_eq (by change (UScalar.cast .U64 0#u32).val = 0; rw [UScalar.cast_val_eq]; decide)
    have hCyc0 : (seq.CYCLE + 0#u64 : Result U64) = ok seq.CYCLE := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := seq.CYCLE) (y := 0#u64) (by unfold seq.CYCLE; scalar_tac))
      rwa [show v = seq.CYCLE from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    simp only [lift, Std.bind_ok, hCast0, hCyc0]
    have hUrgF : sRow.incarnation.send_cold.urgent_active = false := hListenFields.2.2.2.2.2.1
    rw [ite_eq_right (by simp [hUrgF])]
  let sacked0 := { seated.sacked with len := 0#usize, dropped := 0#u64 }
  let sendBuf0 := { seated.send_buffer with start := 0#usize, len := 0#usize }
  let recvBuf0 := { seated.recv_buffer with start := 0#usize, len := 0#usize }
  let early0 := { seated.early with len := 0#usize, dropped := 0#u64 }
  obtain ⟨clrFl, hClrFl, hClrFlRetry⟩ : ∃ cf, flight.Flight.clear seated.flight = ok cf ∧ cf.retry_end = 0#u64 := by
    rw [TcpEffect.flight_clear_eq]
    exact ⟨_, rfl, rfl⟩
  have hCap8192 : ring.Ring.capacity bRef bMut recvBuf0 = ok 8192#usize := by
    unfold ring.Ring.capacity
    have hAsRef : bRef.as_ref recvBuf0.storage = ok recvBuf0.storage.slice := rfl
    rw [hAsRef, Std.bind_ok]
    congr 1; apply UScalar.eq_of_val_eq; rw [Slice.len_val]
    change listenRow.recv_buffer.storage.slice.length = 8192
    rw [hListenFields.2.1]; exact loopback_tcp_buf_len
  have hShift0 : output.shift_for 8192#usize = ok 0#u8 := by
    rw [TcpEffect.shift_for_eq]; rfl
  have hRttNew : ∃ rtt, fictionet_core.rtt.Tcp.new seated.next_rtt_config = ok rtt ∧ rtt.rto = 1000#u128 := by
    have hCfg : seated.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT := hListenFields.2.2.1
    rw [hCfg]; unfold fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT
    simp only [lift, Std.bind_ok]
    refine ⟨_, rfl, UScalar.eq_of_val_eq (by
      change (UScalar.cast .U128 (1000#u64 : U64)).val = 1000; rw [UScalar.cast_val_eq]; decide)⟩
  obtain ⟨rtt0, hRtt0, hRtt0Rto⟩ := hRttNew
  obtain ⟨cg0, hCg0, _⟩ := loopback_congestion_opened_ok conn.DEFAULT_MSS_V4
    seated.incarnation.send.iss .Partial (by unfold conn.DEFAULT_MSS_V4; decide)
  let initRow := TcpEffect.initializedSendRow seated sacked0 sendBuf0 clrFl recvBuf0 early0 0#u8 rtt0 cg0
    (seated.incarnation.cold_mask &&& (~~~ conn.COLD_DEFERRED))
  let settled := { initRow with incarnation := { initRow.incarnation with idle := TcpLayerSettleIdle.idleOf initRow.settings } }
  let idled := TcpEffect.armed (TcpEffect.startedRow settled)
  obtain ⟨mStart, hRefrStart⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut idled
  let started := { idled with incarnation := { idled.incarnation with cold_mask := mStart } }
  have hStartSending : user.Conn.start_sending bRef bMut eRef eMut sRow = ok started :=
    (TcpEffect.start_sending_effect bRef bMut eRef eMut sRow started).mpr
      (.started hSeat0 (TcpEffect.runs_clear_eq eRef eMut seated.sacked) rfl hClrFl rfl
        (TcpEffect.runs_clear_eq eRef eMut seated.early) hCap8192 hShift0 hRtt0 hCg0
        (TcpLayerSettleIdle.settle_idle_eq bRef bMut eRef eMut initRow)
        (TcpEffect.start_idle_eq bRef bMut eRef eMut settled) hRefrStart)
  have hCapStarted : ring.Ring.capacity bRef bMut started.recv_buffer = ok 8192#usize := hCap8192
  have hSeqU64 : (core.convert.num.FromU64U32.from seg.seq).val = clientIss.val := by
    rw [hSegSeq]; change (UScalar.cast .U64 clientIss).val = clientIss.val
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := clientIss.hBounds; scalar_tac)]
  obtain ⟨cliIss64, hAddIrs, hCliIssVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq)
      (by have := clientIss.hBounds; rw [hSeqU64]; unfold seq.CYCLE; scalar_tac))
  obtain ⟨cliNext64, hAddNext, hCliNextVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := cliIss64) (y := 1#u64)
      (by have := clientIss.hBounds; rw [hSeqU64] at hCliIssVal; unfold seq.CYCLE at hCliIssVal; scalar_tac))
  have hCliIssEq : cliIss64.val = seq.CYCLE.val + clientIss.val := by rw [hCliIssVal, hSeqU64]
  have hCliNextEq : cliNext64.val = cliIss64.val + 1 := hCliNextVal
  let irsR := TcpEffect.irsRowMtu started (TcpEffect.deviceMss ends.network 1500#u32) cliIss64 cliNext64
  have hStSettings : started.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 } :=
    hListenFields.1
  have hTsOffer : conn.Conn.syn_timestamp_offer bRef bMut eRef eMut
      (TcpEffect.agreeOfferRow irsR 1460#u64 decoded.options.window_scale 0#u8) = ok false := by
    rw [conn.Conn.syn_timestamp_offer_eq]
    dsimp only [TcpEffect.agreeOfferRow, irsR, TcpEffect.irsRowMtu, started, idled,
      TcpEffect.armed, TcpEffect.startedRow, settled, initRow, TcpEffect.initializedSendRow]
    unfold conn.SendCold.EMPTY
    dsimp only
    change ok listenRow.settings.offer_timestamps = ok false
    rw [hListenFields.1]; unfold conn.Settings.DEFAULT; rfl
  have hSendMss : arrive.Conn.send_mss_for bRef bMut eRef eMut
      (TcpEffect.agreeSendMssRow irsR 1460#u64 decoded.options.window_scale seg.stamps
        decoded.options.sack_permitted 0#u8 false) decoded.options.mss seg.stamps.isSome =
      ok 1460#u64 := by
    rw [TcpEffect.send_mss_for_eq, hMss, hSegStamps]
    unfold TcpEffect.sendMssFor TcpEffect.sendMssPeer TcpEffect.sendMssOptions
      TcpEffect.flooredSendMss TcpEffect.lesser
    dsimp only
    congr 1; apply UScalar.eq_of_val_eq
    have hPath : (TcpEffect.agreeSendMssRow irsR 1460#u64 decoded.options.window_scale none
        decoded.options.sack_permitted 0#u8 false).incarnation.send_cold.path_mss = seq.FAR := by
      change conn.SendCold.EMPTY.path_mss = seq.FAR; unfold conn.SendCold.EMPTY; rfl
    have hRecv : (TcpEffect.agreeSendMssRow irsR 1460#u64 decoded.options.window_scale none
        decoded.options.sack_permitted 0#u8 false).incarnation.agreed.receive_mss = 1460#u64 := rfl
    rw [hPath, hRecv, TcpLayerScoreboard.sat_val]
    have hCast1460 : UScalar.cast .U64 (1460#u16 : U16) = 1460#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    simp only [hCast1460, Option.isSome, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    unfold seq.FAR core.num.U64.MAX U64.rMax conn.MIN_SEND_MSS
    decide
  have hIrsIss : irsR.incarnation.send.iss = seq.CYCLE := rfl
  obtain ⟨cgAgree, hCgAgree, hCgAgreeWf, _, _, _, hCgAgreeRec, _, _, hCwndOpen⟩ :=
    TcpLayerTopCloseArriveSpec.congestion_opened_ok 1460#u64 irsR.incarnation.send.iss
      (TcpEffect.agreeRepair decoded.options.sack_permitted) (by decide)
      (by rw [hIrsIss]) (by rw [hIrsIss, seq.LIMIT_val]; unfold seq.CYCLE; decide)
  let preAgree := TcpEffect.agreePreRefresh irsR 1460#u64 decoded.options.window_scale
    seg.stamps decoded.options.sack_permitted 0#u8 false 1460#u64 cgAgree
  obtain ⟨mAgree, hRefrAgree⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut preAgree
  let agreedRow := { preAgree with incarnation := { preAgree.incarnation with cold_mask := mAgree } }
  have hAgree : arrive.Conn.agree bRef bMut eRef eMut irsR decoded.options.mss
      decoded.options.window_scale seg.stamps decoded.options.sack_permitted 0#u8 = ok agreedRow :=
    (TcpEffect.agree_effect bRef bMut eRef eMut irsR _ _ _ _ _ agreedRow).mpr
      (.agreed (by rw [TcpEffect.receive_mss_eq]; exact congrArg ok hDevMss)
        hTsOffer hSendMss hCgAgree hRefrAgree)
  have hEce : arrive.has seg.flags arrive.ECE = ok false := by
    rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.ECE, lift, Std.bind_ok]; rfl
  have hCwr : arrive.has seg.flags arrive.CWR = ok false := by
    rw [hSegFlags]; simp only [arrive.has, arrive.SYN, arrive.CWR, lift, Std.bind_ok]; rfl
  have hSynAgreedEq : TcpEffect.synAgreed agreedRow false false = agreedRow.incarnation.agreed := by
    unfold TcpEffect.synAgreed; simp
  let preSynRcvd := TcpEffect.synReceivedRow agreedRow
    (TcpEffect.synAgreed agreedRow false false) (core.convert.num.FromU64U16.from seg.window)
  obtain ⟨mFinal, hRefrFinal⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut preSynRcvd
  let refrFinal := { preSynRcvd with incarnation := { preSynRcvd.incarnation with cold_mask := mFinal } }
  have hRoomFinal : conn.Conn.room bRef bMut eRef eMut refrFinal = ok 8192#u64 := by
    rw [conn.Conn.room_eq]
    have hRngRoom : ring.Ring.room bRef bMut refrFinal.recv_buffer = ok 8192#usize := by
      unfold ring.Ring.room
      have hAsRef : bRef.as_ref refrFinal.recv_buffer.storage = ok refrFinal.recv_buffer.storage.slice := rfl
      rw [hAsRef, Std.bind_ok]
      have hSLen : refrFinal.recv_buffer.storage.slice.len = 8192#usize := by
        apply UScalar.eq_of_val_eq; rw [Slice.len_val]
        change listenRow.recv_buffer.storage.slice.length = 8192
        rw [hListenFields.2.1]; exact loopback_tcp_buf_len
      rw [hSLen]
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by change 0 ≤ 8192; omega))
      rwa [show v = 8192#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    rw [hRngRoom, Std.bind_ok]
    congr 1; exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  obtain ⟨cliEdge64, hAddEdge, hCliEdgeVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := cliNext64) (y := 8192#u64)
      (by have := clientIss.hBounds; unfold seq.CYCLE at hCliIssEq; scalar_tac))
  let offeredRow := { refrFinal with
    incarnation := { refrFinal.incarnation with
      recv := { refrFinal.incarnation.recv with edge := cliEdge64 } } }
  have hOfferWin : arrive.Conn.offer_syn_window bRef bMut eRef eMut refrFinal = ok offeredRow := by
    unfold arrive.Conn.offer_syn_window
    rw [hRoomFinal, Std.bind_ok, TcpEffect.min64_eq]
    have hMin8192 : TcpEffect.lesser 8192#u64 65535#u64 = 8192#u64 := by
      unfold TcpEffect.lesser; decide
    rw [hMin8192, Std.bind_ok]
    change (do let i2 ← cliNext64 + 8192#u64; ok _) = ok offeredRow
    rw [hAddEdge, Std.bind_ok]
  let serverSynRcvd := { offeredRow with changed := true }
  have hAcceptSyn : user.Conn.accept_syn_with_mtu bRef bMut eRef eMut listenRow
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
      seg ends 0#u64 1500#u32 = ok serverSynRcvd :=
    (TcpEffect.accept_syn_with_mtu_effect bRef bMut eRef eMut _ _ _ _ _ _ _ _ _).mpr
      (.accepted hPseudo hAddLocal hAddRemote hMaxLen hStartSending hCapStarted hShift0
        hAddIrs hAddNext hAgree hEce hCwr hRefrFinal hOfferWin)
  have hAgreedEq : serverSynRcvd.incarnation.agreed = agreedRow.incarnation.agreed := hSynAgreedEq
  have hArriveRow : arrive_row_with_mtu bRef bMut eRef eMut listenRow host.key
      decoded seg synBytes net decoded.fields.source_port decoded.fields.destination_port
      false (TcpEffect.rowSynOffer listenRow seg) 0#u64 1500#u32 =
      ok (.None, serverSynRcvd) := by
    have hNotR : seq.reached listenRow.incarnation.timers.wake 0#u64 = ok false := by
      rw [hListenFields.2.2.2.2.2.2.1]
      unfold seq.reached conn.Timers.NONE seq.FAR core.num.U64.MAX U64.rMax
      rfl
    have hListenMtu : listen_with_mtu bRef bMut eRef eMut listenRow host.key
        decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted
        seg ends 0#u64 1500#u32 = ok (.None, serverSynRcvd) := by
      rw [TcpEffect.listen_with_mtu_eq]
      have hRstS : arrive.has seg.flags arrive.RST = ok false := by rw [hSegFlags]; exact hNoRst
      have hAckS : arrive.has seg.flags arrive.ACK = ok false := by rw [hSegFlags]; exact hNoAck
      have hSynS : arrive.has seg.flags arrive.SYN = ok true := by rw [hSegFlags]; exact hHasSyn
      have hFinS : arrive.has seg.flags arrive.FIN = ok false := by rw [hSegFlags]; exact hNoFin
      rw [hRstS, Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        hAckS, Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
        hSynS, Std.bind_ok, hFinS, Std.bind_ok, ite_eq_left (by decide),
        hAcceptSyn, Std.bind_ok]
      have hTsOff : serverSynRcvd.settings.offer_timestamps = false := by
        change started.settings.offer_timestamps = false
        rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl
      rw [ite_eq_right (by simp [hTsOff]), Std.bind_ok]
      have hMssNe0 : serverSynRcvd.incarnation.agreed.send_mss ≠ 0#u64 := by
        rw [hAgreedEq]; change (1460#u64 : U64) ≠ 0#u64; decide
      rw [ite_eq_right hMssNe0]
    rw [TcpEffect.arrive_row_with_mtu_eq]
    have hStep0 : (if (0#u64 : U64) > listenRow.now then ok 0#u64 else ok listenRow.now) =
        ok 0#u64 := by
      rw [hListenFields.2.2.2.2.2.2.2.2.2.2.2.2.1, ite_eq_right (by decide : ¬ ((0#u64 : U64) > 0#u64))]
    rw [hStep0, Std.bind_ok, hNotR, Std.bind_ok, ite_eq_right (by decide : ¬ false = true),
      Std.bind_ok, hListenNowEta, serverState]
    dsimp only
    rw [hSrc, hDst]
    have hEndsOf : ends_of net clientPort serverPort = ok ends := by
      rw [TcpEffect.ends_of_eq]
    rw [hEndsOf, Std.bind_ok, ite_eq_right (by decide : ¬ (1500#u32 : U32) = 0#u32)]
    exact hListenMtu
  have hTakeGen : Tcp.take_general_with_mtu vecTcpMemory host net synBytes .Taken false 0#u64 1500#u32 =
      ok (.Row 0#usize, { host with rows := loopbackSynTable serverSynRcvd clientRow extra }) := by
    have hEq := TcpLayerTakeGeneral.take_general_with_mtu_row_eq (mem := vecTcpMemory)
      host host host host
      net synBytes .Taken false 0#u64 0#u64 1500#u32 decoded seg 0#usize
      (TcpEffect.rowSynOffer listenRow seg) host.owed.slice
      listenRow serverSynRcvd _ .None 0#u8 none 0#u32
      hClock hDec hSegOk hKeep hFind hTick hConfirm hHandoff hView hRoom hMut0 hArriveRow
      (.quiet (Or.inl rfl))
    refine hEq.trans (congrArg ok (congrArg (Prod.mk (Arrived.Row 0#usize)) ?_))
    unfold TcpLayerTakeGeneral.written
    have hPendF : serverSynRcvd.reports.pending = false := hListenFields.2.2.2.2.2.2.2.2.2.2.1
    rw [hPendF, ite_eq_right (by decide : ¬ false = true)]
    have hBack : alloc.vec.Vec.mk ((loopbackSynTable listenRow clientRow extra).slice.set_opt
        0#usize (some serverSynRcvd)) = loopbackSynTable serverSynRcvd clientRow extra := by cases extra <;> rfl
    exact congrArg (fun r => { host with rows := r }) hBack
  have hTakeMtu : Tcp.take_with_mtu vecTcpMemory host net synBytes .Taken false 0#u64 1500#u32 =
      ok (.Row 0#usize, { host with rows := loopbackSynTable serverSynRcvd clientRow extra }) := by
    rw [TcpEffect.Tcp.take_with_mtu_eq]
    rw [ite_eq_right (by decide : ¬ (1500#u32 : U32) = 0#u32)]
    have hGe20 : Slice.len synBytes ≥ fictionet_proto_tcp.segment.FIXED_LEN := by
      unfold fictionet_proto_tcp.segment.FIXED_LEN
      change (20#usize : Usize).val ≤ synBytes.len.val
      rw [Slice.len_val, hLen32]; decide
    rw [ite_eq_left hGe20, hB13, Std.bind_ok]
    simp only [lift, Std.bind_ok]
    rw [ite_eq_right hB13Syn]
    exact hTakeGen
  have hIdleOff : TcpLayerSettleIdle.idleOf initRow.settings = .Off := by
    change TcpLayerSettleIdle.idleOf listenRow.settings = .Off
    rw [hListenFields.1]
    unfold TcpLayerSettleIdle.idleOf conn.Settings.DEFAULT
    have hAnd : (seq.FAR &&& seq.FAR) = seq.FAR :=
      UScalar.eq_of_val_eq (by change seq.FAR.val &&& seq.FAR.val = seq.FAR.val; simp)
    simp [hAnd]
  have hTimersNone : idled.incarnation.timers = conn.Timers.NONE :=
    loopback_armed_listen_timers settled hListenFields.1 rfl
  have hWin8192 : core.convert.num.FromU64U16.from seg.window = 8192#u64 := by
    rw [hSegWin]; exact UScalar.eq_of_val_eq (by change (UScalar.cast .U64 8192#u16).val = 8192; rw [UScalar.cast_val_eq]; decide)
  have hStEcn : started.incarnation.ecn = conn.EcnState.OFF := by
    change ({ conn.EcnState.OFF with enabled := listenRow.settings.offer_ecn } : conn.EcnState) = _
    rw [hListenFields.1]; unfold conn.Settings.DEFAULT conn.EcnState.OFF; rfl
  have hRecovery : serverSynRcvd.incarnation.congestion.recovery = .None := by
    change (TcpEffect.agreeCongestion irsR cgAgree 1460#u64).recovery = .None
    unfold TcpEffect.agreeCongestion TcpEffect.agreeKeepSingleCwnd
    change (if match listenRow.incarnation.state, cg0.recovery with
        | .SynSent, .Timeout => true | _, _ => false then _ else cgAgree).recovery = .None
    rw [serverState]; exact hCgAgreeRec
  have hColdZero : (refrFinal.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
    refine loopback_refresh_cold_mask_cold_tx_zero preSynRcvd refrFinal hRefrFinal hRecovery ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change started.settings.tos = _; rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl
    · change started.settings.hop_limit = _; rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl
    · change started.settings.algorithm = _; rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl
    · exact hStEcn
    · change (TcpEffect.synAgreed agreedRow false false).ecn = .Off
      rw [hSynAgreedEq]; rfl
    · change (TcpEffect.synAgreed agreedRow false false).stamps = .Off
      rw [hSynAgreedEq]; change TcpEffect.agreeStamps false seg.stamps = .Off
      unfold TcpEffect.agreeStamps; rfl
    · exact Or.inr ⟨rfl, by change core.convert.num.FromU64U16.from seg.window ≠ 0#u64; rw [hWin8192]; decide⟩
    · rfl
    · rfl
  have startedLimited : started.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
      listenRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
    rw [TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bRef bMut eRef eMut idled mStart hRefrStart]
    change ((listenRow.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_LIMITED.val) = _
    rw [UScalar.val_and, Nat.and_assoc]
    have mask : (~~~conn.COLD_DEFERRED : U8).val &&& conn.COLD_LIMITED.val = conn.COLD_LIMITED.val := by
      rw [conn.COLD_DEFERRED_eq, conn.COLD_LIMITED_eq]
      decide
    rw [mask]
  have agreedLimited : agreedRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
      listenRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
    change mAgree.val &&& conn.COLD_LIMITED.val = _
    rw [TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bRef bMut eRef eMut preAgree mAgree hRefrAgree]
    exact startedLimited
  have nativeRx : TcpLayerTopInv.coldRx preSynRcvd = false := by
    have noTearing : preSynRcvd.reopen.from_tw = false := hListenFields.2.2.2.2.2.2.2.2.1
    have nativeSettings : preSynRcvd.settings.algorithm = .Reno := by
      change started.settings.algorithm = _
      rw [hStSettings]
      unfold conn.Settings.DEFAULT
      rfl
    have nativeEcn : preSynRcvd.incarnation.agreed.ecn = .Off := by
      change (TcpEffect.synAgreed agreedRow false false).ecn = .Off
      exact congrArg conn.Agreed.ecn hSynAgreedEq
    unfold TcpLayerTopInv.coldRx
    change (conn.SendCold.EMPTY.urgent_active || (conn.SendCold.EMPTY.prev_loss_end != 0#u64) ||
      (match preSynRcvd.incarnation.congestion.recovery with | .Fast => true | _ => false) ||
      decide (0 < (0#usize : Usize).val) || preSynRcvd.reopen.from_tw || false ||
      preSynRcvd.incarnation.ecn.timer_hold ||
      (match preSynRcvd.incarnation.agreed.ecn with | .On => true | .Off => false) ||
      (match preSynRcvd.settings.algorithm with | .Reno => false | .Cubic => true) ||
      conn.RecvCold.EMPTY.urgent_signaled) = false
    have noHold : preSynRcvd.incarnation.ecn.timer_hold = false := by
      change started.incarnation.ecn.timer_hold = false
      rw [hStEcn]
      unfold conn.EcnState.OFF
      rfl
    rw [hRecovery, noTearing, noHold, nativeEcn, nativeSettings]
    simp [conn.SendCold.EMPTY, conn.RecvCold.EMPTY]
  have nativeTx : TcpLayerTopInv.coldTx preSynRcvd = false := by
    have actualSettings : preSynRcvd.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 } := hStSettings
    have actualWindow : preSynRcvd.incarnation.send.window = 8192#u64 := hWin8192
    have actualStamps : preSynRcvd.incarnation.agreed.stamps = .Off := by
      change (TcpEffect.synAgreed agreedRow false false).stamps = .Off
      rw [hSynAgreedEq]
      change TcpEffect.agreeStamps false seg.stamps = .Off
      unfold TcpEffect.agreeStamps
      rfl
    have nativeEcn : preSynRcvd.incarnation.agreed.ecn = .Off := by
      change (TcpEffect.synAgreed agreedRow false false).ecn = .Off
      exact congrArg conn.Agreed.ecn hSynAgreedEq
    have current : preSynRcvd.incarnation.state = .SynReceived := rfl
    have sendCold : preSynRcvd.incarnation.send_cold = conn.SendCold.EMPTY := rfl
    have earlyEmpty : preSynRcvd.early.len = 0#usize := rfl
    have nativeEcnState : preSynRcvd.incarnation.ecn = conn.EcnState.OFF := hStEcn
    have recovered : preSynRcvd.incarnation.congestion.recovery = .None := hRecovery
    unfold TcpLayerTopInv.coldTx
    simp [conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn, conn.Conn.congestion, actualSettings,
      actualWindow, actualStamps, nativeEcn, nativeEcnState, current, sendCold, earlyEmpty,
      recovered, conn.Settings.DEFAULT, conn.SendCold.EMPTY, conn.EcnState.OFF]
  have nativeHot (closed : closedRow.incarnation.cold_mask = 0#u8) :
      serverSynRcvd.incarnation.cold_mask.val &&& 19 = 0 := by
    refine loopback_refresh_hot_mask preSynRcvd refrFinal hRefrFinal nativeTx nativeRx ?_
    change mAgree.val &&& conn.COLD_LIMITED.val = _
    rw [agreedLimited, listenLimited, closed, conn.COLD_LIMITED_val]
    decide
  refine ⟨serverSynRcvd, cliIss64, cliNext64, cliEdge64, hCliIssEq, hCliNextEq, hCliEdgeVal, hTakeMtu, ?_, rfl, ?_, ?_, nativeHot⟩
  · exact {
      state := rfl
      ends := rfl
      isn := rfl
      owes := rfl
      ackOwed := rfl
      generation := listenGeneration
      owned := listenOwned
      reset := hListenFields.2.2.2.1
      now := rfl
      timers := hTimersNone
      twAtFar := hListenFields.2.2.2.2.2.2.2.1
      reopenFromTw := hListenFields.2.2.2.2.2.2.2.2.1
      resend := hListenFields.2.2.2.2.1
      keepAliveOwed := rfl
      flightRetryEnd := hClrFlRetry
      idle := hIdleOff
      karnActive := rfl
      stamps := by rw [hAgreedEq]; change TcpEffect.agreeStamps false seg.stamps = .Off; rfl
      scaling := by rw [hAgreedEq]; change TcpEffect.agreeScaling decoded.options.window_scale = .On; rw [hWs]; rfl
      sack := by rw [hAgreedEq]; change TcpEffect.agreeSack decoded.options.sack_permitted = .On; rw [hSack]; rfl
      agreedEcn := by rw [hAgreedEq]; rfl
      sendShift := by rw [hAgreedEq]; change TcpEffect.agreeSendShift decoded.options.window_scale = 0#u8; rw [hWs]; unfold TcpEffect.agreeSendShift; decide
      receiveShift := by rw [hAgreedEq]; change TcpEffect.agreeReceiveShift decoded.options.window_scale 0#u8 = 0#u8; rw [hWs]; rfl
      receiveMss := by rw [hAgreedEq]; rfl
      sendMss := by rw [hAgreedEq]; rfl
      ecn := hStEcn
      synTimestamp := by change started.settings.offer_timestamps = false; rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl
      activeTsMode := by change conn.SendCold.EMPTY.active_ts_offer = .Current; unfold conn.SendCold.EMPTY; rfl
      sendIss := rfl
      sendUna := rfl
      sendNext := rfl
      sendMax := rfl
      sendFin := rfl
      sendWindow := hWin8192
      urgentActive := by change conn.SendCold.EMPTY.urgent_active = false; unfold conn.SendCold.EMPTY; rfl
      recovery := hRecovery
      sendBufLen := rfl
      recvBufStorage := hListenFields.2.1
      recvBufStart := rfl
      txBaseSum := ⟨pseudo, hPseudo, by
        change baseSum.val = pseudo.val + serverPort.val + clientPort.val
        rw [baseVal, hWithLocalV, hLocU64, hRemU64]⟩
      txMaxLen := hMaxLen
      recvBufLen := rfl
      recvFin := rfl
      recvIrs := rfl
      recvNext := rfl
      recvEdge := rfl
      rttRto := hRtt0Rto
      rttConfigDefault := hListenFields.2.2.1
      coldTxClear := hColdZero
      reportsPending := hListenFields.2.2.2.2.2.2.2.2.2.2.1
      changed := rfl
      nativeColdTx := nativeTx
      nativeColdRx := nativeRx
      r1Clear := rfl
      cwnd := by
        change (TcpEffect.agreeCongestion irsR cgAgree 1460#u64).cwnd.val = 4380
        unfold TcpEffect.agreeCongestion TcpEffect.agreeKeepSingleCwnd
        change (if match listenRow.incarnation.state, cg0.recovery with
          | .SynSent, .Timeout => true | _, _ => false then _ else cgAgree).cwnd.val = 4380
        rw [serverState]
        change cgAgree.cwnd.val = 4380
        rw [hCwndOpen]
        rfl
      sendBufStorage := hListenFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      iwSentZero := by change conn.SendCold.EMPTY.iw_sent = _; unfold conn.SendCold.EMPTY; rfl }
  · change listenRow.incarnation.last_keep_alive = seq.FAR
    exact hListenFields.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hCfg : seated.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT := hListenFields.2.2.1
    have hCfgValid : (RttProofs.config fictionet_core.rtt.TcpConfig.DEFAULT).Valid := by
      simp [RttProofs.config, fictionet_core.rtt.TcpConfig.DEFAULT, RttSpec.Tcp.Config.Valid]
    have hCfgFits : (RttProofs.config fictionet_core.rtt.TcpConfig.DEFAULT).Representable := by
      simp [RttProofs.config, fictionet_core.rtt.TcpConfig.DEFAULT,
        RttSpec.Tcp.Config.Representable, RttSpec.clockLimit]
    have hRttBound : (RttProofs.tcp rtt0).Bounded := by
      have hSpec := RttProofs.tcp_new_spec _ hCfgValid
      rw [hCfg] at hRtt0
      rw [hRtt0] at hSpec
      obtain ⟨v, hv, hvEq⟩ := Library.ok_of_spec hSpec
      cases Result.ok_injective hv
      rw [hvEq]
      exact RttSpec.FiniteTcp.initial_bounded _ hCfgFits
    refine ⟨?_, ?_, ?_, ?_, ?_, hRttBound⟩
    · change RingWf (bufLaw vecTcpStorageLaws) sendBuf0
      unfold RingWf
      have hBuf : sendBuf0.storage = loopbackTcpBuf := hListenFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hCap : ((bufLaw vecTcpStorageLaws).view sendBuf0.storage).length = 8192 := by
        have hView : (bufLaw vecTcpStorageLaws).view sendBuf0.storage = sendBuf0.storage.slice :=
          (Result.ok_injective ((bufLaw vecTcpStorageLaws).as_ref sendBuf0.storage)).symm
        rw [hView, hBuf]; exact loopback_tcp_buf_len
      rw [hCap]
      change 8192 ≤ Usize.max / 2 ∧ 0 ≤ 8192 ∧ (8192 > 0 → 0 < 8192) ∧
        (8192 = 0 → 0 = 0 ∧ 0 = 0)
      scalar_tac
    · intro iss una top textBound
      change FlightWf (runsLaw vecTcpStorageLaws) clrFl iss una top textBound
      rw [TcpEffect.flight_clear_eq] at hClrFl
      rw [← Result.ok_injective hClrFl]
      exact FlightWf.of_clear (runsLaw vecTcpStorageLaws) seated.flight iss una top textBound
    · intro lo hi
      change TcpLayerSackInv.RunsInv (runsLaw vecTcpStorageLaws) sacked0 lo hi
      exact TcpLayerSackInv.runs_clear_inv (runsLaw vecTcpStorageLaws) seated.sacked sacked0 lo hi
        (TcpEffect.runs_clear_eq eRef eMut seated.sacked)
    · change (TcpEffect.agreeCongestion irsR cgAgree 1460#u64).mss.val ≤ 65535
      unfold TcpEffect.agreeCongestion
      split <;> exact hCgAgreeWf.1
    · change (RttProofs.config seated.next_rtt_config).Valid
      rwa [hCfg]

theorem bare_ip_loopback_tcp_syn_rx_in_table
    (host : AppVecTcpHost) (listenRow clientRow closedRow : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (serverPort clientPort : U16) (clientIss : U32)
    (hostRows : host.rows = loopbackSynTable listenRow clientRow extra)
    (hostClock : host.clock = 0#u64) (hostCookies : host.cookies = none)
    (findListener : Tcp.find_for vecTcpMemory host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort = ok (some 0#usize))
    (serverState : listenRow.incarnation.state = .Listen)
    (listenCall : ∃ rowL0,
      user.Conn.open_passive bRef bMut eRef eMut closedRow serverPort .Any 1#u64 =
        ok (.Ok (), rowL0) ∧
      listenRow = { rowL0 with settings := { rowL0.settings with ack_delay_ms := 10#u64 } })
    (closedState : closedRow.incarnation.state = .Closed)
    (closedRecvBuf : closedRow.recv_buffer.storage = loopbackTcpBuf)
    (closedSendBuf : closedRow.send_buffer.storage = loopbackTcpBuf)
    (closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (closedReset : closedRow.reset = .None) (closedResend : closedRow.incarnation.resend = .No)
    (closedPending : closedRow.reports.pending = false) (closedNow : closedRow.now = 0#u64)
    (hClosedUrg : closedRow.incarnation.send_cold.urgent_active = false)
    (hClosedKeepAlive : closedRow.incarnation.last_keep_alive = seq.FAR)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort clientIss)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + clientIss.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { host with
            rows := loopbackSynTable serverSynRcvd clientRow extra }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 ∧
      serverSynRcvd.early.len = 0#usize ∧ serverSynRcvd.incarnation.last_keep_alive = seq.FAR ∧
      LoopbackSynRcvdStorage serverSynRcvd := by
  obtain ⟨row, iss, next, edge, hIss, hNext, hEdge, take, ready, early, keep, storage, _⟩ :=
    bare_ip_loopback_tcp_syn_rx_in_table_with_mask host listenRow clientRow closedRow extra
      serverPort clientPort clientIss hostRows hostClock hostCookies findListener serverState listenCall
      closedState closedRecvBuf closedSendBuf closedNextRtt closedReset closedResend closedPending
      closedNow hClosedUrg hClosedKeepAlive synBytes hLen32 hEnc
  exact ⟨row, iss, next, edge, hIss, hNext, hEdge, take, ready, early, keep, storage⟩

/-- Native client SYN reception in the original two-slot loopback fixture. -/
theorem bare_ip_loopback_tcp_syn_rx_with_storage
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (hPortsNe : serverPort ≠ clientPort)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort synTx.iss32)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + synTx.iss32.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory synTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { synTx.hostAfter with
            rows := loopbackTwoTcpRows serverSynRcvd synTx.rowAfter }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 ∧
      serverSynRcvd.early.len = 0#usize ∧ serverSynRcvd.incarnation.last_keep_alive = seq.FAR ∧
      LoopbackSynRcvdStorage serverSynRcvd := by
  obtain ⟨_, urgent, _, keepAlive⟩ := loopback_fixture_tcp_extra_with_keep_alive f
  exact bare_ip_loopback_tcp_syn_rx_in_table synTx.hostAfter opened.listenRow synTx.rowAfter f.closedRow
    none serverPort clientPort synTx.iss32 (by rw [synTx.hostAfterEq]; rfl)
    (by rw [synTx.hostAfterEq]; exact opened.hostClock)
    (by rw [synTx.hostAfterEq]; exact opened.hostCookies)
    (loopback_find_for_syn opened synTx hPortsNe) opened.serverState opened.openPassiveRow
    f.closedState f.closedRecvBuf f.closedSendBuf f.closedNextRtt f.closedReset f.closedResend
    f.closedPending f.closedNow urgent keepAlive synBytes hLen32 hEnc
theorem bare_ip_loopback_tcp_syn_rx_with_ack_guards
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (hPortsNe : serverPort ≠ clientPort)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort synTx.iss32)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + synTx.iss32.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory synTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { synTx.hostAfter with
            rows := loopbackTwoTcpRows serverSynRcvd synTx.rowAfter }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 ∧
      serverSynRcvd.early.len = 0#usize ∧ serverSynRcvd.incarnation.last_keep_alive = seq.FAR := by
  obtain ⟨row, iss, next, edge, hIss, hNext, hEdge, hTake, hReady, hEarly, hKeep, _⟩ :=
    bare_ip_loopback_tcp_syn_rx_with_storage opened synTx hPortsNe synBytes hLen32 hEnc
  exact ⟨row, iss, next, edge, hIss, hNext, hEdge, hTake, hReady, hEarly, hKeep⟩

/-- Concrete TCP SYN arrival on the loopback host after the first poll: `Tcp.take_with_mtu`
delivers the 32-byte client SYN to server `row 0`, transitioning it from `Listen`
to `SynReceived` and leaving client `row 1` untouched. -/
theorem bare_ip_loopback_tcp_syn_rx
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened)
    (hPortsNe : serverPort ≠ clientPort)
    (synBytes : Slice U8) (hLen32 : synBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort synTx.iss32)) :
    ∃ (serverSynRcvd : LoopbackTcpRow) (cliIss64 cliNext64 cliEdge64 : U64),
      cliIss64.val = seq.CYCLE.val + synTx.iss32.val ∧
      cliNext64.val = cliIss64.val + 1 ∧
      cliEdge64.val = cliNext64.val + 8192 ∧
      Tcp.take_with_mtu vecTcpMemory synTx.hostAfter
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synBytes
        .Taken false 0#u64 1500#u32 =
        ok (.Row 0#usize,
          { synTx.hostAfter with
            rows := loopbackTwoTcpRows serverSynRcvd synTx.rowAfter }) ∧
      LoopbackSynRcvdReadyFields serverSynRcvd serverPort clientPort cliIss64 cliNext64 cliEdge64 := by
  obtain ⟨row, iss, next, edge, hIss, hNext, hEdge, hTake, hReady, _, _⟩ :=
    bare_ip_loopback_tcp_syn_rx_with_ack_guards opened synTx hPortsNe synBytes hLen32 hEnc
  exact ⟨row, iss, next, edge, hIss, hNext, hEdge, hTake, hReady⟩

#print axioms bare_ip_loopback_tcp_syn_rx_in_table
#print axioms bare_ip_loopback_tcp_syn_rx_with_storage
#print axioms bare_ip_loopback_tcp_syn_rx_with_ack_guards

#print axioms loopback_find_for_syn
#print axioms bare_ip_loopback_tcp_syn_rx
end StackGlue.Poll
