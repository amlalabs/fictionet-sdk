import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePollOps
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.WindowField
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.StartIdle

/-! # Bare-IP loopback TCP SYN row invariants and wire descriptions

Provides the concrete TCP SYN wire specification, helper lemmas on the listening
and active-open rows produced by `bare_ip_loopback_tcp_opened_state`, the
8192-byte window and outgoing-header lemmas, and the quiet-row step lemma used
by `Tcp.prepare`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : _root_.Ip.Calls.IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- A loopback poll runs at time 0, so planning a row at time 0 keeps the row's clock. -/
theorem loopback_clock_kept {row : U64} (start : row = 0#u64) :
    (if (0#u64 : U64) > row then ok 0#u64 else ok row : Result U64) = ok row := by
  rw [start, ite_self]

/-- Outgoing TCP SYN header emitted by the active client over `192.0.2.1`
(MTU 1500, 8192-byte receive buffer). -/
def loopbackSynOutgoing (serverPort clientPort : U16) (iss32 : U32) :
    fictionet_proto_tcp.segment.Outgoing :=
  { source_port := clientPort
    destination_port := serverPort
    sequence := iss32
    acknowledgment := 0#u32
    flags := arrive.SYN
    window := 8192#u16
    urgent := 0#u16
    options :=
      { mss := some 1460#u16
        window_scale := some 0#u8
        timestamps := none
        sack_permitted := .Yes
        sack := Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
        sack_len := 0#u8 } }

/-- RFC TCP segment corresponding to `loopbackSynOutgoing`. -/
def loopbackSynSpec (serverPort clientPort : U16) (iss32 : U32) : TcpProtoSpec.Segment :=
  TcpSegmentRfc.segOf (loopbackSynOutgoing serverPort clientPort iss32) [] []

/-- IPv4 send request emitted by `Tcp.prepare` for the 32-byte loopback SYN. -/
def loopbackSynIpSend : fictionet_interface_datagrams.IpSend U32 Unit :=
  { source := .V4 loopbackIpv4Octets
    destination := .V4 loopbackIpv4Octets
    protocol := PROTOCOL
    tos := 0#u8
    hop_limit := none
    df_mode := .Want
    options := ()
    payload := 32#u32
    receiver_limit := none
    initializing := false }

theorem loopback_syn_header_len (serverPort clientPort : U16) (iss32 : U32) :
    fictionet_proto_tcp.segment.header_len
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      (loopbackSynOutgoing serverPort clientPort iss32) 0#usize 0#usize = ok (some 32#usize) := by
  obtain ⟨r, hr, hspec⟩ := Library.ok_of_spec
    (TcpSegmentRfc.header_len_spec (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      (loopbackSynOutgoing serverPort clientPort iss32) 0#usize 0#usize)
  have hHl : TcpSegmentRfc.HlOut (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      (loopbackSynOutgoing serverPort clientPort iss32) 0 0 (some 32#usize) := by
    refine ⟨by simp [loopbackSynOutgoing], ?_, ?_, ?_⟩
    · simp [loopbackSynOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
        TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
    · simp [loopbackSynOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
        TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
    · simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  cases r with
  | none => exact absurd hHl (fun h => TcpSegmentRfc.hl_none_some hspec h)
  | some n =>
    have hEq : n = 32#usize := UScalar.eq_of_val_eq (TcpSegmentRfc.hl_some_unique hspec hHl)
    rwa [hEq] at hr

theorem loopback_seq_wire_of_cycle_add (iss32 : U32) (start : U64)
    (hVal : start.val = seq.CYCLE.val + iss32.val) :
    seq.wire start = ok iss32 := by
  rw [TcpEffect.wire_eq]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq]
  have hand : (start &&& 4294967295#u64).val = start.val &&& (4294967295#u64).val := rfl
  have hm : (4294967295#u64).val = 2 ^ 32 - 1 := by decide
  have hcyc : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
  have hlt : iss32.val < 2 ^ 32 := iss32.hBounds
  simp only [UScalarTy.numBits]
  rw [hand, hm, Nat.and_two_pow_sub_one_eq_mod, hVal, hcyc, Nat.add_mod_left,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem loopback_tcp_buf_len : loopbackTcpBuf.slice.length = 8192 := by
  unfold loopbackTcpBuf
  change (Slice.from (List.replicate 8192 0#u8) _).val.length = 8192
  rw [Slice.from_val, List.length_replicate]

theorem loopback_listen_row_quiet_fields_from_open
    (closedRow listenRow : LoopbackTcpRow) (serverPort : U16)
    (closedState : closedRow.incarnation.state = .Closed)
    (closedOwes : closedRow.owes = false) (closedReset : closedRow.reset = .None)
    (closedNow : closedRow.now = 0#u64)
    (openedRow : ∃ rowL0,
      user.Conn.open_passive bRef bMut eRef eMut closedRow serverPort .Any 1#u64 =
        ok (.Ok (), rowL0) ∧
      listenRow = { rowL0 with settings := { rowL0.settings with ack_delay_ms := 10#u64 } }) :
    listenRow.incarnation.timers.wake = seq.FAR ∧
    listenRow.incarnation.tw_at_far = false ∧
    listenRow.owes = false ∧
    listenRow.reset = .None ∧
    listenRow.now = 0#u64 := by
  obtain ⟨rowL0, hPass, hEq⟩ := openedRow
  rw [TcpEffect.open_passive_eq, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal,
    closedState] at hPass
  dsimp only at hPass
  rw [Std.bind_ok, TcpEffect.reset_settings_eq, Std.bind_ok] at hPass
  obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq bRef bMut eRef eMut
    (TcpEffect.passiveInitialState (TcpEffect.settingsReset { closedRow with orphaned := false }))
  rw [hm, Std.bind_ok, TcpEffect.listen_again_eq, Std.bind_ok] at hPass
  have hRow : rowL0 = _ := (Prod.mk.inj (Result.ok_injective hPass)).2.symm
  rw [hEq, hRow]
  refine ⟨?_, rfl, closedOwes, ⟨closedReset, closedNow⟩⟩
  change conn.Timers.NONE.wake = seq.FAR
  rw [conn.Timers.NONE_eq]

theorem loopback_listen_row_quiet_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    opened.listenRow.incarnation.timers.wake = seq.FAR ∧
    opened.listenRow.incarnation.tw_at_far = false ∧
    opened.listenRow.owes = false ∧
    opened.listenRow.reset = .None ∧
    opened.listenRow.now = 0#u64 :=
  loopback_listen_row_quiet_fields_from_open f.closedRow opened.listenRow serverPort
    f.closedState f.closedOwes f.closedReset f.closedNow opened.openPassiveRow

/-- Field summary of the newly opened active client row before its first SYN is emitted. -/
structure LoopbackSynSentReadyFields (row : LoopbackTcpRow) (serverPort clientPort : U16) : Prop where
  state : row.incarnation.state = .SynSent
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := clientPort, remote_port := serverPort }
  isn : row.incarnation.isn = .Due
  owes : row.owes = true
  ackOwed : row.incarnation.ack_owed = false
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
  scaling : row.incarnation.agreed.scaling = .Off
  sack : row.incarnation.agreed.sack = .Off
  agreedEcn : row.incarnation.agreed.ecn = .Off
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  receiveMss : row.incarnation.agreed.receive_mss = 1460#u64
  ecn : row.incarnation.ecn = conn.EcnState.OFF
  synTimestamp : row.settings.offer_timestamps = false
  activeTsMode : row.incarnation.send_cold.active_ts_offer = .Current
  sendIss : row.incarnation.send.iss = seq.CYCLE
  sendUna : row.incarnation.send.una = seq.CYCLE
  sendNext : row.incarnation.send.next = seq.CYCLE
  sendMax : row.incarnation.send.max = seq.CYCLE
  sendFin : row.incarnation.send.fin = .None
  urgentActive : row.incarnation.send_cold.urgent_active = false
  sendBufLen : row.send_buffer.len = 0#usize
  recvBufStorage : row.recv_buffer.storage = loopbackTcpBuf
  recvBufLen : row.recv_buffer.len = 0#usize
  recvNext : row.incarnation.recv.next = seq.CYCLE
  recvEdge : row.incarnation.recv.edge = seq.CYCLE
  recvFin : row.incarnation.recv.fin = false
  rttRto : row.incarnation.rtt.rto = 1000#u128
  coldTxClear : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  reportsPending : row.reports.pending = false

theorem loopback_armed_default_timers (row : LoopbackTcpRow)
    (hSet : row.settings = conn.Settings.DEFAULT)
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

theorem loopback_refresh_cold_mask_cold_tx_zero (c c' : LoopbackTcpRow)
    (hRefr : conn.Conn.refresh_cold_mask bRef bMut eRef eMut c = ok c')
    (hRec : c.incarnation.congestion.recovery = .None)
    (hTos : c.settings.tos = 0#u8)
    (hHop : c.settings.hop_limit = none)
    (hAlg : c.settings.algorithm = .Reno)
    (hEcn : c.incarnation.ecn = conn.EcnState.OFF)
    (hAEcn : c.incarnation.agreed.ecn = .Off)
    (hStamps : c.incarnation.agreed.stamps = .Off)
    (hState : c.incarnation.state = .SynSent ∨
      (c.incarnation.state = .SynReceived ∧ c.incarnation.send.window ≠ 0#u64))
    (hSCold : c.incarnation.send_cold = conn.SendCold.EMPTY)
    (hEarly : c.early.len = 0#usize) (hSacked : c.sacked.len = 0#usize) :
    (c'.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
  rw [conn.Conn.refresh_cold_mask_eq] at hRefr
  rcases hState with hS | ⟨hS, hW⟩
  · simp [hRec, hTos, hHop, hAlg, hEcn, hAEcn, hStamps, hS, hSCold, hEarly, hSacked,
      conn.EcnState.OFF, conn.SendCold.EMPTY, lift] at hRefr
    obtain ⟨sh, hSh, hShSpec⟩ := Library.ok_of_spec
      (U8.ShiftLeft_IScalar_spec (x := UScalar.cast_fromBool .U8 _) (y := 1#i32)
        (by scalar_tac) (by scalar_tac))
    rw [hSh, Std.bind_ok] at hRefr
    have hEq := Result.ok_injective hRefr
    rw [← hEq]
    change ((0#u8 ||| sh ||| (c.incarnation.cold_mask &&&
      (conn.COLD_DEFERRED ||| conn.COLD_IW ||| conn.COLD_LIMITED))) &&& conn.COLD_TX) = 0#u8
    have hShBit0 : (sh &&& 1#u8) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      have hV := hShSpec.1
      change sh.val &&& 1 = 0
      rw [Nat.and_one_is_mod, hV]
      have hSz : U8.size = 256 := by scalar_tac
      rw [hSz, show (1#i32 : I32).toNat = 1 by decide, Nat.shiftLeft_eq]
      omega
    have hMaskVal : (conn.COLD_DEFERRED ||| conn.COLD_IW ||| conn.COLD_LIMITED) = 28#u8 := by
      unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
    have hTxVal : conn.COLD_TX = 1#u8 := by unfold conn.COLD_TX; rfl
    rw [hMaskVal, hTxVal]
    apply UScalar.eq_of_val_eq
    have hB0 : sh.val % 2 = 0 := by
      have := congrArg UScalar.val hShBit0
      change sh.val &&& 1 = 0 at this
      rwa [Nat.and_one_is_mod] at this
    change ((0 ||| sh.val) ||| (c.incarnation.cold_mask.val &&& 28)) &&& 1 = 0
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases k with
    | zero =>
      have hSh0 : sh.val.testBit 0 = false := by
        rw [Nat.testBit_zero]; simp [hB0]
      simp [hSh0]
    | succ k => simp [Nat.testBit_succ]
  · simp [hRec, hTos, hHop, hAlg, hEcn, hAEcn, hStamps, hS, hSCold, hEarly, hSacked, hW,
      conn.EcnState.OFF, conn.SendCold.EMPTY, lift] at hRefr
    obtain ⟨sh, hSh, hShSpec⟩ := Library.ok_of_spec
      (U8.ShiftLeft_IScalar_spec (x := UScalar.cast_fromBool .U8 _) (y := 1#i32)
        (by scalar_tac) (by scalar_tac))
    rw [hSh, Std.bind_ok] at hRefr
    have hEq := Result.ok_injective hRefr
    rw [← hEq]
    change ((0#u8 ||| sh ||| (c.incarnation.cold_mask &&&
      (conn.COLD_DEFERRED ||| conn.COLD_IW ||| conn.COLD_LIMITED))) &&& conn.COLD_TX) = 0#u8
    have hShBit0 : (sh &&& 1#u8) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      have hV := hShSpec.1
      change sh.val &&& 1 = 0
      rw [Nat.and_one_is_mod, hV]
      have hSz : U8.size = 256 := by scalar_tac
      rw [hSz, show (1#i32 : I32).toNat = 1 by decide, Nat.shiftLeft_eq]
      omega
    have hMaskVal : (conn.COLD_DEFERRED ||| conn.COLD_IW ||| conn.COLD_LIMITED) = 28#u8 := by
      unfold conn.COLD_DEFERRED conn.COLD_IW conn.COLD_LIMITED; decide
    have hTxVal : conn.COLD_TX = 1#u8 := by unfold conn.COLD_TX; rfl
    rw [hMaskVal, hTxVal]
    apply UScalar.eq_of_val_eq
    have hB0 : sh.val % 2 = 0 := by
      have := congrArg UScalar.val hShBit0
      change sh.val &&& 1 = 0 at this
      rwa [Nat.and_one_is_mod] at this
    change ((0 ||| sh.val) ||| (c.incarnation.cold_mask.val &&& 28)) &&& 1 = 0
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases k with
    | zero =>
      have hSh0 : sh.val.testBit 0 = false := by
        rw [Nat.testBit_zero]; simp [hB0]
      simp [hSh0]
    | succ k => simp [Nat.testBit_succ]

structure LoopbackClientSynAckRowReady (row : LoopbackTcpRow) : Prop where
  now : row.now = 0#u64
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  receiveMss : row.incarnation.agreed.receive_mss = 1460#u64
  pathMss : row.incarnation.send_cold.path_mss = seq.FAR
  recvBufLen : row.recv_buffer.len = 0#usize
  sendFin : row.incarnation.send.fin = .None
  sendBufLen : row.send_buffer.len = 0#usize
  rttValid : (RttProofs.config row.rtt_config).Valid
  rttBounded : (RttProofs.tcp row.rtt).Bounded

theorem loopback_syn_sent_row_ready_fields_from_open
    (closedRow synSentRow : LoopbackTcpRow) (serverPort clientPort : U16)
    (closedRecvBuf : closedRow.recv_buffer.storage = loopbackTcpBuf)
    (closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (closedReset : closedRow.reset = .None) (closedResend : closedRow.incarnation.resend = .No)
    (clientState : synSentRow.incarnation.state = .SynSent)
    (clientEnds : synSentRow.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := clientPort, remote_port := serverPort })
    (clientIsnDue : synSentRow.incarnation.isn = .Due)
    (clientOwes : synSentRow.owes = true)
    (clientIss : synSentRow.incarnation.send.iss = seq.CYCLE)
    (clientNext : synSentRow.incarnation.send.next = seq.CYCLE)
    (openedRow : ∃ rowC0,
      user.Conn.open_active_with_mtu bRef bMut eRef eMut closedRow
        { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
          local_port := clientPort, remote_port := serverPort }
        0#u64 2#u64 1500#u32 = ok (.Ok (), rowC0) ∧
      synSentRow = { rowC0 with settings := { rowC0.settings with ack_delay_ms := 10#u64 } }) :
    LoopbackSynSentReadyFields synSentRow serverPort clientPort ∧
      LoopbackClientSynAckRowReady synSentRow := by
  obtain ⟨rowC0, hAct, hEq⟩ := openedRow
  have hRun := TcpEffect.open_active_with_mtu_to_run bRef bMut eRef eMut hAct
  cases hRun with
  | @opened _ started refrRow _ _ _ _ cgAct _ hRst _ _ _ _ hStart hCong hRefr =>
    rw [TcpEffect.reset_settings_eq] at hRst
    obtain rfl := Result.ok_injective hRst
    have hStartRun := TcpEffect.start_sending_to_run bRef bMut eRef eMut hStart
    cases hStartRun with
    | @started seated sacked0 early0 sendBuffer recvBuffer clearedFlight cap shift rtt cg0 settled idled _
        hSeat hClrSk hClrTx hClrFl hClrRx hClrEa hCap hShift hRtt _ hSettle hIdle hRefr0 =>
      obtain ⟨m0, hStartEq⟩ := TcpLayerTier1.refresh_cold_mask_result bRef bMut eRef eMut _ _ hRefr0
      rw [TcpEffect.start_idle_eq] at hIdle
      have hIdleEq : idled = TcpEffect.armed (TcpEffect.startedRow settled) :=
        (Result.ok_injective hIdle).symm
      rw [TcpLayerSettleIdle.settle_idle_eq] at hSettle
      have hSettleEq : settled = _ := (Result.ok_injective hSettle).symm
      have hSeatedFields :
          seated.recv_buffer.storage = loopbackTcpBuf ∧
          seated.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
          seated.settings = conn.Settings.DEFAULT ∧
          seated.reset = conn.Reset.None ∧
          seated.now = 0#u64 ∧
          seated.incarnation.resend = .No ∧
          seated.incarnation.send.una = seated.incarnation.send.iss ∧
          seated.incarnation.send.max = seated.incarnation.send.iss := by
        unfold user.Conn.seat_iss at hSeat
        obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
        split at hSeat
        · obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
          obtain rfl := Result.ok_injective (by simpa [lift] using hSeat)
          exact ⟨closedRecvBuf, closedNextRtt, rfl, closedReset, rfl, closedResend, rfl, rfl⟩
        · obtain rfl := Result.ok_injective hSeat
          exact ⟨closedRecvBuf, closedNextRtt, rfl, closedReset, rfl, closedResend, rfl, rfl⟩
      have hRxClrEq : ∀ (r : ring.Ring (alloc.vec.Vec U8)),
          ring.Ring.clear bRef bMut r = ok { r with start := 0#usize, len := 0#usize } := fun _ => rfl
      rw [hRxClrEq] at hClrRx; obtain rfl := Result.ok_injective hClrRx
      rw [hRxClrEq] at hClrTx; obtain rfl := Result.ok_injective hClrTx
      rw [TcpEffect.runs_clear_eq] at hClrEa; obtain rfl := Result.ok_injective hClrEa
      have hRecStorage : seated.recv_buffer.storage = loopbackTcpBuf := hSeatedFields.1
      have hCapEq : cap = 8192#usize := by
        unfold ring.Ring.capacity at hCap
        have hAsRef : bRef.as_ref seated.recv_buffer.storage = ok seated.recv_buffer.storage.slice := rfl
        rw [hAsRef, Std.bind_ok] at hCap
        have hCapV := Result.ok_injective hCap
        rw [← hCapV]
        apply UScalar.eq_of_val_eq
        rw [Slice.len_val, hRecStorage]
        exact loopback_tcp_buf_len
      rw [hCapEq] at hShift
      have hShift0 : shift = 0#u8 := by
        rw [TcpEffect.shift_for_eq] at hShift
        rw [← Result.ok_injective hShift]; unfold TcpEffect.shiftForValue; decide
      have hRttRto : rtt.rto = 1000#u128 := by
        rw [hSeatedFields.2.1] at hRtt
        unfold fictionet_core.rtt.Tcp.new at hRtt
        simp only [lift, Std.bind_ok] at hRtt
        rw [← Result.ok_injective hRtt]
        unfold fictionet_core.rtt.TcpConfig.DEFAULT
        exact UScalar.eq_of_val_eq (by scalar_tac)
      have hCongRec : cgAct.recovery = congestion.Recovery.None := by
        unfold congestion.Congestion.opened at hCong
        obtain ⟨w, hw, hCong⟩ := Library.bind_ok_inv hCong
        rw [← Result.ok_injective hCong]
        unfold congestion.Congestion.new at hw
        obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
        obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
        rw [← Result.ok_injective hw]
      have hStSettings : started.settings = conn.Settings.DEFAULT := by
        rw [hStartEq, hIdleEq, hSettleEq]; exact hSeatedFields.2.2.1
      have hStEcn : started.incarnation.ecn = conn.EcnState.OFF := by
        rw [hStartEq, hIdleEq, hSettleEq]
        change ({ conn.EcnState.OFF with enabled := seated.settings.offer_ecn } : conn.EcnState) = _
        rw [hSeatedFields.2.2.1]; unfold conn.Settings.DEFAULT conn.EcnState.OFF; rfl
      have hStEarly : started.early.len = 0#usize := by rw [hStartEq, hIdleEq, hSettleEq]; rfl
      have hStSendCold : started.incarnation.send_cold = conn.SendCold.EMPTY := by
        rw [hStartEq, hIdleEq, hSettleEq]; rfl
      have hColdZero : (refrRow.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 :=
        loopback_refresh_cold_mask_cold_tx_zero _ refrRow hRefr hCongRec
          (by change started.settings.tos = _; rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl)
          (by change started.settings.hop_limit = _; rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl)
          (by change started.settings.algorithm = _; rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl)
          (by change started.incarnation.ecn = _; exact hStEcn)
          (by change started.incarnation.agreed.ecn = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl)
          (by change started.incarnation.agreed.stamps = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl)
          (Or.inl rfl)
          (by change started.incarnation.send_cold = _; exact hStSendCold)
          (by change started.early.len = _; exact hStEarly)
          (by
            change started.sacked.len = _
            rw [hStartEq, hIdleEq, hSettleEq]
            change sacked0.len = _
            rw [TcpEffect.runs_clear_eq] at hClrSk
            obtain rfl := Result.ok_injective hClrSk
            rfl)
      obtain ⟨_, hRefrEq⟩ := TcpLayerTier1.refresh_cold_mask_result bRef bMut eRef eMut _ _ hRefr
      have hSeatedIss : seated.incarnation.send.iss = seq.CYCLE := by
        have hIss := clientIss
        rw [hEq] at hIss
        change refrRow.incarnation.send.iss = seq.CYCLE at hIss
        rw [hRefrEq] at hIss
        change started.incarnation.send.iss = seq.CYCLE at hIss
        rw [hStartEq, hIdleEq, hSettleEq] at hIss
        exact hIss
      have hIdleOff : TcpLayerSettleIdle.idleOf seated.settings = .Off := by
        rw [hSeatedFields.2.2.1]
        unfold TcpLayerSettleIdle.idleOf conn.Settings.DEFAULT
        have hAnd : (seq.FAR &&& seq.FAR) = seq.FAR :=
          UScalar.eq_of_val_eq (by change seq.FAR.val &&& seq.FAR.val = seq.FAR.val; simp)
        simp [hAnd]
      have hTimersNone : idled.incarnation.timers = conn.Timers.NONE := by
        rw [hIdleEq]
        exact loopback_armed_default_timers settled (by rw [hSettleEq]; exact hSeatedFields.2.2.1)
          (by rw [hSettleEq]; rfl)
      have hDevMss : TcpEffect.deviceMss
          (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) 1500#u32 = 1460#u64 := by
        unfold TcpEffect.deviceMss; decide
      rw [hEq]
      refine ⟨{
        state := by rw [← hEq]; exact clientState
        ends := by rw [← hEq]; exact clientEnds
        isn := by rw [← hEq]; exact clientIsnDue
        owes := by rw [← hEq]; exact clientOwes
        ackOwed := by rw [hRefrEq]; change started.incarnation.ack_owed = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        reset := by rw [hRefrEq]; change started.reset = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hSeatedFields.2.2.2.1
        now := by rw [hRefrEq]; change started.now = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hSeatedFields.2.2.2.2.1
        timers := by rw [hRefrEq]; change started.incarnation.timers = _; rw [hStartEq]; exact hTimersNone
        twAtFar := by rw [hRefrEq]
        reopenFromTw := by rw [hRefrEq]
        resend := by rw [hRefrEq]; change started.incarnation.resend = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hSeatedFields.2.2.2.2.2.1
        keepAliveOwed := by rw [hRefrEq]; change started.incarnation.keep_alive_owed = _; rw [hStartEq, hIdleEq, hSettleEq]
        flightRetryEnd := by
          rw [hRefrEq]; change started.flight.retry_end = _; rw [hStartEq, hIdleEq, hSettleEq]
          change clearedFlight.retry_end = 0#u64
          unfold flight.Flight.clear at hClrFl
          obtain ⟨_, _, hClrFl⟩ := Library.bind_ok_inv hClrFl
          obtain ⟨_, _, hClrFl⟩ := Library.bind_ok_inv hClrFl
          obtain ⟨s2, hs2, hClrFl⟩ := Library.bind_ok_inv hClrFl
          rw [← Result.ok_injective hClrFl]
          unfold flight.Flight.cancel_retry at hs2
          rw [← Result.ok_injective hs2]
        idle := by rw [hRefrEq]; change started.incarnation.idle = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hIdleOff
        karnActive := by rw [hRefrEq]; change started.incarnation.karn.active = _; rw [hStartEq, hIdleEq, hSettleEq]; exact congrArg conn.KarnRtt.active conn.KarnRtt.OFF_eq
        stamps := by rw [hRefrEq]; change started.incarnation.agreed.stamps = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        scaling := by rw [hRefrEq]; change started.incarnation.agreed.scaling = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        sack := by rw [hRefrEq]; change started.incarnation.agreed.sack = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        agreedEcn := by rw [hRefrEq]; change started.incarnation.agreed.ecn = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        receiveShift := by rw [hRefrEq]; change started.incarnation.agreed.receive_shift = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hShift0
        receiveMss := by rw [hRefrEq]; exact hDevMss
        ecn := by rw [hRefrEq]; exact hStEcn
        synTimestamp := by rw [hRefrEq]; change started.settings.offer_timestamps = _; rw [hStSettings]; unfold conn.Settings.DEFAULT; rfl
        activeTsMode := by rw [hRefrEq]; change started.incarnation.send_cold.active_ts_offer = _; rw [hStSendCold]; unfold conn.SendCold.EMPTY; rfl
        sendIss := by rw [← hEq]; exact clientIss
        sendUna := by rw [hRefrEq]; change started.incarnation.send.una = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hSeatedFields.2.2.2.2.2.2.1.trans hSeatedIss
        sendNext := by rw [← hEq]; exact clientNext
        sendMax := by rw [hRefrEq]; change started.incarnation.send.max = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hSeatedFields.2.2.2.2.2.2.2.trans hSeatedIss
        sendFin := by rw [hRefrEq]; change started.incarnation.send.fin = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        urgentActive := by rw [hRefrEq]; change started.incarnation.send_cold.urgent_active = _; rw [hStSendCold]; unfold conn.SendCold.EMPTY; rfl
        sendBufLen := by rw [hRefrEq]; change started.send_buffer.len = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        recvBufStorage := by rw [hRefrEq]; change started.recv_buffer.storage = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hRecStorage
        recvBufLen := by rw [hRefrEq]; change started.recv_buffer.len = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        recvNext := by rw [hRefrEq]
        recvEdge := by rw [hRefrEq]
        recvFin := by
          rw [hRefrEq]
          change started.incarnation.recv.fin = false
          rw [hStartEq, hIdleEq, hSettleEq]
          rfl
        rttRto := by rw [hRefrEq]; change started.incarnation.rtt.rto = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hRttRto
        coldTxClear := hColdZero
        reportsPending := by rw [hRefrEq] }, ?_⟩
      have cfgValid : (RttProofs.config fictionet_core.rtt.TcpConfig.DEFAULT).Valid := by
        simp [RttProofs.config, fictionet_core.rtt.TcpConfig.DEFAULT, RttSpec.Tcp.Config.Valid]
      have cfgFits : (RttProofs.config fictionet_core.rtt.TcpConfig.DEFAULT).Representable := by
        simp [RttProofs.config, fictionet_core.rtt.TcpConfig.DEFAULT,
          RttSpec.Tcp.Config.Representable, RttSpec.clockLimit]
      have rttInitial := RttProofs.tcp_new_spec _ cfgValid
      rw [hSeatedFields.2.1] at hRtt
      rw [hRtt] at rttInitial
      have rttBound : (RttProofs.tcp rtt).Bounded := by
        have initial : RttProofs.tcp rtt =
            RttSpec.FiniteTcp.initial ⟨RttProofs.config fictionet_core.rtt.TcpConfig.DEFAULT, cfgValid⟩ := by
          obtain ⟨v, hv, h⟩ := Library.ok_of_spec rttInitial
          cases Result.ok_injective hv
          exact h
        rw [initial]
        exact RttSpec.FiniteTcp.initial_bounded _ cfgFits
      rw [hRefrEq]
      refine ⟨?_, ?_, hDevMss, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change started.now = _
        rw [hStartEq, hIdleEq, hSettleEq]; exact hSeatedFields.2.2.2.2.1
      · change started.incarnation.agreed.receive_shift = _
        rw [hStartEq, hIdleEq, hSettleEq]; exact hShift0
      · change started.incarnation.send_cold.path_mss = _
        rw [hStSendCold]; unfold conn.SendCold.EMPTY; rfl
      · change started.recv_buffer.len = _
        rw [hStartEq, hIdleEq, hSettleEq]; rfl
      · change started.incarnation.send.fin = _
        rw [hStartEq, hIdleEq, hSettleEq]; rfl
      · change started.send_buffer.len = _
        rw [hStartEq, hIdleEq, hSettleEq]; rfl
      · change (RttProofs.config started.rtt_config).Valid
        rw [hStartEq, hIdleEq, hSettleEq]
        change (RttProofs.config seated.next_rtt_config).Valid
        rwa [hSeatedFields.2.1]
      · change (RttProofs.tcp started.rtt).Bounded
        rw [hStartEq, hIdleEq, hSettleEq]
        exact rttBound

theorem loopback_syn_sent_row_ready_fields_with_receive
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    LoopbackSynSentReadyFields opened.synSentRow serverPort clientPort ∧
      LoopbackClientSynAckRowReady opened.synSentRow :=
  loopback_syn_sent_row_ready_fields_from_open f.closedRow opened.synSentRow serverPort clientPort
    f.closedRecvBuf f.closedNextRtt f.closedReset f.closedResend opened.clientState
    opened.clientEnds opened.clientIsnDue opened.clientOwes opened.clientIss opened.clientNext
    opened.openActiveRow

theorem loopback_syn_sent_row_ready_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    LoopbackSynSentReadyFields opened.synSentRow serverPort clientPort :=
  (loopback_syn_sent_row_ready_fields_with_receive opened).1

theorem loopback_syn_row_window_8192 (row : LoopbackTcpRow) (flags : U8)
    (hSyn : (flags &&& arrive.SYN) ≠ 0#u8)
    (hBuf : row.recv_buffer.storage = loopbackTcpBuf)
    (hLen : row.recv_buffer.len = 0#usize)
    (hNext : row.incarnation.recv.next = row.incarnation.recv.edge)
    (hEdgeLim : row.incarnation.recv.edge.val ≤ seq.CYCLE.val + 2 ^ 32 + 1) :
    output.Conn.window_field bRef bMut eRef eMut row flags = ok 8192#u16 := by
  have hWin : conn.Conn.window_offered bRef bMut eRef eMut row = ok 8192#u64 := by
    have hAsRef : bRef.as_ref row.recv_buffer.storage = ok row.recv_buffer.storage.slice := rfl
    have hSLen : row.recv_buffer.storage.slice.len = 8192#usize := by
      apply UScalar.eq_of_val_eq; rw [Slice.len_val, hBuf]; exact loopback_tcp_buf_len
    have hCap8192 : ring.Ring.capacity bRef bMut row.recv_buffer = ok 8192#usize := by
      unfold ring.Ring.capacity; rw [hAsRef, Std.bind_ok, hSLen]
    have hRoom8192 : ring.Ring.room bRef bMut row.recv_buffer = ok 8192#usize := by
      unfold ring.Ring.room; rw [hAsRef, Std.bind_ok, hSLen, hLen]
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by scalar_tac))
      rwa [show v = 8192#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    simp only [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq, conn.Conn.room_eq,
      conn.Conn.update_step_eq, TcpEffect.sub0_eq, Std.bind_ok, hRoom8192, hCap8192, hNext]
    have hSat0 : core.num.U64.saturating_sub row.incarnation.recv.edge row.incarnation.recv.edge =
        0#u64 := UScalar.eq_of_val_eq (by simp [TcpLayerScoreboard.sat_val])
    rw [hSat0]
    have hCast : UScalar.cast .U64 8192#usize = 8192#u64 := UScalar.eq_of_val_eq (by scalar_tac)
    rw [hCast]
    have hNotEq : ¬ ((8192#u64 : U64) = 0#u64) := by decide
    simp only [hNotEq, ↓reduceIte]
    have hHalf : core.num.Usize.div_ceil 8192#usize 2#usize = ok 4096#usize := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (core.num.Usize.div_ceil.spec 8192#usize 2#usize (by decide))
      rwa [show v = 4096#usize from UScalar.eq_of_val_eq (by rw [hvv]; decide)] at hv
    rw [hHalf, Std.bind_ok]
    have hCastH : UScalar.cast .U64 4096#usize = 4096#u64 := UScalar.eq_of_val_eq (by scalar_tac)
    simp only [lift, Std.bind_ok, hCastH]
    obtain ⟨step, hStep, hStepVal⟩ := TcpEffect.min64_exists 4096#u64 row.incarnation.agreed.send_mss
    have hStepBound : step.val ≤ 4096 := by
      rw [hStepVal]; exact Nat.min_le_left _ _
    obtain ⟨sum, hSum, hSumVal⟩ := Library.ok_of_spec
      (U64.add_spec (x := 0#u64) (y := step) (by scalar_tac))
    have hSumLe : sum ≤ 8192#u64 := by scalar_tac
    rw [hStep, Std.bind_ok, hSum, Std.bind_ok]
    simp only [hSumLe, ↓reduceIte]
    obtain ⟨sh, hSh, hShVal⟩ := Library.ok_of_spec
      (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 31#i32) (by scalar_tac) (by scalar_tac))
    have hS : sh.val = 2147483648 := by
      have hSz : U64.size = 18446744073709551616 := by scalar_tac
      have := hShVal.1; rw [hSz] at this; simpa using this
    obtain ⟨lim, hLim, hLimVal⟩ := Library.ok_of_spec
      (U64.sub_spec (x := seq.LIMIT) (y := sh) (by
        have hL : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
        omega))
    have hNotNear : ¬ (row.incarnation.recv.edge ≥ lim) := by
      have hL : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      have hC : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
      scalar_tac
    rw [hSh, Std.bind_ok, hLim, Std.bind_ok]
    simp [hNotNear]
  refine (TcpEffect.window_field_effect bRef bMut eRef eMut row flags 8192#u16).mpr ?_
  have hCast16 : UScalar.cast .U16 8192#u64 = 8192#u16 := UScalar.eq_of_val_eq (by scalar_tac)
  rw [← hCast16]
  exact .syn hSyn hWin (by rw [TcpEffect.min64_eq]; congr 1)

theorem loopback_syn_row_outgoing (row : LoopbackTcpRow) (serverPort clientPort : U16)
    (iss32 : U32) (start : U64)
    (hEnds : row.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
        local_port := clientPort, remote_port := serverPort })
    (hStamps : row.incarnation.agreed.stamps = .Off)
    (hEcnOn : row.incarnation.agreed.ecn = .Off)
    (hEcnEn : row.incarnation.ecn.enabled = .Off)
    (hUrg : row.incarnation.send_cold.urgent_active = false)
    (hTsOff : row.settings.offer_timestamps = false)
    (hActTs : row.incarnation.send_cold.active_ts_offer = .Current)
    (hShift : row.incarnation.agreed.receive_shift = 0#u8)
    (hMss : row.incarnation.agreed.receive_mss = 1460#u64)
    (hWire : seq.wire start = ok iss32) :
    output.Conn.outgoing bRef bMut eRef eMut row
      { seq := start, text := 0#u64, flags := arrive.SYN } 8192#u16 =
      ok (loopbackSynOutgoing serverPort clientPort iss32) := by
  have hOpts : output.Conn.options bRef bMut eRef eMut row arrive.SYN false =
      ok (loopbackSynOutgoing serverPort clientPort iss32).options := by
    have hSynTs : conn.Conn.syn_timestamp_offer bRef bMut eRef eMut row = ok false := by
      unfold conn.Conn.syn_timestamp_offer; rw [hTsOff, hActTs]
    have hBase : TcpEffect.OptionsBase bRef bMut eRef eMut row arrive.SYN TcpEffect.optionsAbsent :=
      .no_timestamps hSynTs (by simp [TcpEffect.optionsStampsOn, hStamps])
    refine (TcpEffect.options_effect bRef bMut eRef eMut row arrive.SYN false _).mpr ?_
    have hRun := TcpEffect.OptionsRun.syn (has_text := false) (by unfold arrive.SYN; decide) hBase
    convert hRun using 1
    simp [loopbackSynOutgoing, TcpEffect.optionsAbsent, TcpEffect.optionsSynWindowScale,
      TcpEffect.optionsSynSackPermitted, TcpEffect.optionsSynOnly, arrive.SYN, arrive.ACK, hShift, hMss]
    exact UScalar.eq_of_val_eq (by scalar_tac)
  refine (TcpEffect.outgoing_effect bRef bMut eRef eMut row _ 8192#u16 _).mpr ?_
  have hBaseFlags : TcpEffect.outgoingBaseFlags row { seq := start, text := 0#u64, flags := arrive.SYN } =
      arrive.SYN := by
    simp [TcpEffect.outgoingBaseFlags, TcpEffect.outgoingEcnEnabled, hEcnEn,
      TcpEffect.outgoingEcnOn, hEcnOn, arrive.SYN, arrive.ACK]
  have hRun := TcpEffect.OutgoingRun.mk (iR := bRef) (iM := bMut) (eR := eRef) (eM := eMut)
    (self := row) (plan := { seq := start, text := 0#u64, flags := arrive.SYN }) (window := 8192#u16)
    (.no_ack (by simp [arrive.SYN, arrive.ACK]; decide))
    (.off (by simp [TcpEffect.outgoingUrgentCond, hUrg]))
    hWire
    (by simpa [show ¬ ((0#u64 : U64) > 0#u64) by decide] using hOpts)
  convert hRun using 1
  simp [loopbackSynOutgoing, hEnds, hBaseFlags]

theorem loopback_tcp_row_prepare_quiet_at (host : AppVecTcpHost) (row : LoopbackTcpRow)
    (idx : Usize) (read : host.rows.slice.val[idx.val]? = some row)
    (restore : alloc.vec.Vec.mk (host.rows.slice.set_opt idx (some row)) = host.rows)
    (hClk : host.clock = 0#u64) (hWake : row.incarnation.timers.wake > 0#u64)
    (hOwes : row.owes = false) :
    Tcp.offer vecTcpMemory host idx 0#u64 = ok (none, host) := by
  rw [TcpEffect.Tcp.offer_eq, loopback_vec_row_mut, Std.bind_ok, Std.uncurry_apply_pair, read]
  by_cases active : TcpLayerTier1.offerWakeActive row = true
  · simp only [active, ↓reduceIte, hClk, show ¬ ((0#u64 : U64) < 0#u64) by decide, Std.bind_ok,
      show ¬ (row.incarnation.timers.wake ≤ 0#u64) by scalar_tac, hOwes, Bool.false_eq_true]
    rw [restore]
    cases host
    simp_all
  · have idle : TcpLayerTier1.offerWakeActive row = false := Bool.eq_false_iff.mpr active
    simp only [idle, Bool.false_eq_true, ↓reduceIte, hOwes]
    rw [restore]

theorem loopback_tcp_row_prepare_quiet (host : AppVecTcpHost) (r0 r1 : LoopbackTcpRow) (idx : Usize)
    (hRows : host.rows = loopbackTwoTcpRows r0 r1)
    (hClk : host.clock = 0#u64)
    (hIdx : idx = 0#usize ∨ idx = 1#usize)
    (hWake : (if idx = 0#usize then r0 else r1).incarnation.timers.wake > 0#u64)
    (hTw : (if idx = 0#usize then r0 else r1).incarnation.tw_at_far = false)
    (hOwes : (if idx = 0#usize then r0 else r1).owes = false) :
    Tcp.offer vecTcpMemory host idx 0#u64 = ok (none, host) := by
  have _ := hTw
  have read : host.rows.slice.val[idx.val]? = some (if idx = 0#usize then r0 else r1) := by
    rw [hRows]
    rcases hIdx with rfl | rfl <;> rfl
  have restore : alloc.vec.Vec.mk (host.rows.slice.set_opt idx (some (if idx = 0#usize then r0 else r1))) =
      host.rows := by
    rw [hRows]
    rcases hIdx with rfl | rfl <;> rfl
  exact loopback_tcp_row_prepare_quiet_at host _ idx read restore hClk hWake hOwes

theorem loopback_send_of_with_syn :
    send_of_with (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      32#usize 0#u8 none = ok loopbackSynIpSend := by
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
  have hLen32 : fictionet_interface_datagrams.length 32#usize = ok 32#u32 := by
    unfold fictionet_interface_datagrams.length
    rw [hU32Max,
      show lift (UScalar.cast .Usize 4294967295#u32) = ok (UScalar.cast .Usize 4294967295#u32) from rfl,
      Std.bind_ok, ite_eq_right (by intro hGt; scalar_tac)]
    congr 1; exact UScalar.eq_of_val_eq (by scalar_tac)
  rw [hAddr, Std.bind_ok, Std.bind_ok, Std.bind_ok, Std.uncurry_apply_pair, hLen32, Std.bind_ok]
  rfl

#print axioms loopbackSynOutgoing
#print axioms loopbackSynSpec
#print axioms loopbackSynIpSend
#print axioms loopback_syn_header_len
#print axioms loopback_syn_sent_row_ready_fields
#print axioms loopback_syn_sent_row_ready_fields_with_receive
#print axioms loopback_syn_row_window_8192
#print axioms loopback_syn_row_outgoing
#print axioms loopback_tcp_row_prepare_quiet
#print axioms loopback_send_of_with_syn

end StackGlue.Poll
