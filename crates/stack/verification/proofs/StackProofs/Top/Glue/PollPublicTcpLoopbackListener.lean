import StackProofs.Top.Glue.PollPublicTcpLoopbackRing
import StackProofs.Top.Glue.PollPublicTcpLoopbackAnswersAtOnce
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynTx
import TcpLayer.Effect.Ring.Reset
import TcpLayer.Effect.Tcp.TickRowForTake

/-! # The loopback listener that a SYN finds

Its row as the open left it, its timers, which have nothing to do, and the SYN that it takes at once. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- What the tick reads of a listening row that has nothing to do. -/
structure LoopbackListening (row : LoopbackTcpRow) : Prop where
  state : row.incarnation.state = .Listen
  wake : row.incarnation.timers = conn.Timers.NONE
  twAtFar : row.incarnation.tw_at_far = false
  now : row.now = 0#u64
  pending : row.reports.pending = false
  advice : row.incarnation.retrans.negative_advice_owed = false

/-- Its clock stands at zero. -/
theorem LoopbackListening.at_zero {row : LoopbackTcpRow} (listening : LoopbackListening row) :
    ({ row with now := 0#u64 } : LoopbackTcpRow) = row := by
  rw [← listening.now]

section Open

variable {closedRow listenRow : LoopbackTcpRow} {serverPort : U16}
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
include listenCall closedState closedRecvBuf closedSendBuf closedNextRtt closedReset closedResend closedPending closedNow
  hClosedUrg hClosedKeepAlive

/-- A passive open of a closed row leaves these fields. -/
theorem loopback_listen_row_readback :
    (listenRow.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 } ∧
    LoopbackRing listenRow.recv_buffer ∧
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
    LoopbackRing listenRow.send_buffer) ∧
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
  rw [hm, Std.bind_ok, TcpEffect.ring_reset_eq _ _ ((bufLaw vecTcpStorageLaws).as_ref _), Std.bind_ok,
    TcpEffect.ring_reset_eq _ _ ((bufLaw vecTcpStorageLaws).as_ref _), Std.bind_ok, TcpEffect.listen_again_eq, Std.bind_ok] at hPass
  have hRow : rowL0 = _ := (Prod.mk.inj (Result.ok_injective hPass)).2.symm
  rw [hEq, hRow]
  refine ⟨⟨rfl, .of_reset closedRecvBuf, closedNextRtt, closedReset, closedResend,
    hClosedUrg, rfl, rfl, rfl, rfl, closedPending,
    by unfold TcpEffect.passiveRow TcpEffect.passiveInitialState TcpEffect.settingsReset conn.RetransLimits.DEFAULT; rfl,
    closedNow, hClosedKeepAlive, .of_reset closedSendBuf⟩, rfl, rfl, ?_⟩
  change ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_LIMITED.val) = _
  rw [UScalar.val_and, Nat.and_assoc]
  have limit : (~~~conn.COLD_DEFERRED : U8).val &&& conn.COLD_LIMITED.val =
      conn.COLD_LIMITED.val := by
    rw [conn.COLD_DEFERRED_eq, conn.COLD_LIMITED_eq]
    decide
  rw [limit]
  exact hMask

/-- A passive open leaves a listener that has nothing to do. -/
theorem LoopbackListening.of_open (state : listenRow.incarnation.state = .Listen) : LoopbackListening listenRow := by
  obtain ⟨⟨-, -, -, -, -, -, wake, twAtFar, -, -, pending, advice, now, -⟩, -⟩ :=
    loopback_listen_row_readback listenCall closedState closedRecvBuf closedSendBuf closedNextRtt closedReset
      closedResend closedPending closedNow hClosedUrg hClosedKeepAlive
  exact { state, wake, twAtFar, now, pending, advice }

end Open

/-- At time zero the tick leaves the listener and the host as they are. -/
theorem LoopbackListening.tick {host : AppVecTcpHost} {listenRow clientRow : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow} (listening : LoopbackListening listenRow)
    (hostRows : host.rows = loopbackSynTable listenRow clientRow extra) :
    Tcp.tick_row_for_take vecTcpMemory host 0#usize 0#u64 = ok (false, host) := by
  have hMut0 : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      host.rows 0#usize =
      ok (some listenRow,
        fun next => alloc.vec.Vec.mk ((loopbackSynTable listenRow clientRow extra).slice.set_opt 0#usize next)) := by
    rw [hostRows, loopback_vec_row_mut]; cases extra <;> rfl
  have hNotDue : ¬ ((listenRow.incarnation.timers.wake.val ≤ (0#u64 : U64).val ∧
      listenRow.incarnation.timers.wake.val < seq.FAR.val) ∨
      ((0#u64 : U64) = seq.FAR ∧ listenRow.incarnation.tw_at_far = true)) := by
    rw [listening.wake, listening.twAtFar]
    unfold conn.Timers.NONE seq.FAR core.num.U64.MAX U64.rMax
    decide
  have hTickRun : TcpLayerTickRowForTake.TickRun bRef bMut eRef eMut
      listenRow 0#u64 listenRow := by
    unfold TcpLayerTickRowForTake.TickRun
    rw [ite_eq_right hNotDue, listening.now,
      ite_eq_right (by decide : ¬ ((0#u64 : U64) > 0#u64)), listening.at_zero]
  have hSpec := TcpLayerTickRowForTake.tick_row_for_take_spec (mem := vecTcpMemory)
    host 0#usize 0#u64 listenRow listenRow _ hMut0 hTickRun
  rw [hSpec]
  congr 1
  refine Prod.ext (by rw [listening.state]; rfl) ?_
  unfold TcpLayerTickRowForTake.raiseFlags
  rw [listening.pending, listening.advice]
  have hBack0 : alloc.vec.Vec.mk ((loopbackSynTable listenRow clientRow extra).slice.set_opt
      0#usize (some listenRow)) = host.rows := by
    rw [hostRows]; cases extra <;> rfl
  simp [hBack0]

/-- With no reset on any row and none in the queue, the listener takes the SYN at once. -/
theorem LoopbackListening.answersAtOnce {host : AppVecTcpHost} {listenRow clientRow : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow} {serverPort clientPort : U16} {iss : U32} {bytes : Slice U8}
    (listening : LoopbackListening listenRow) (hostRows : host.rows = loopbackSynTable listenRow clientRow extra)
    (clock : host.clock = 0#u64) (owed : host.owed_len = 0#usize)
    (found : Tcp.find_for vecTcpMemory host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort = ok (some 0#usize))
    (listenReset : listenRow.reset = .None) (clientReset : clientRow.reset = .None)
    (spareReset : ∀ spare, extra = some spare → spare.reset = .None) (length : bytes.length = 32)
    (encoding : TcpSegmentRfc.tb bytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort iss)) : AnswersAtOnce host bytes := by
  change TcpProtoSpec.HostCalls.tcpOcts bytes.val = _ at encoding
  obtain ⟨asks, asked, opens⟩ := TcpLayerTopHandshakeSpecs.asks_to_open_spec bytes
  obtain rfl : asks = true := opens.mpr ⟨by rw [length]; decide, by
    rw [encoding, encode_flags, show (loopbackSynSpec serverPort clientPort iss).header.flags = .ofNat arrive.SYN.val from rfl]
    decide +kernel⟩
  refine .inr ⟨by simp only [Tcp.may_open, asked, Std.bind_ok, ↓reduceIte], ?_⟩
  obtain ⟨source, destination, ports, from_, to_⟩ :=
    TcpLayerTopHandshakeSpecs.portsOf_spec (bytes := bytes) (by omega)
  obtain ⟨sent, taken⟩ := encode_ports _ (loopbackSynSpec serverPort clientPort iss)
  rw [← encoding] at sent taken
  obtain rfl : source = clientPort := (TcpLayerDispatch.u16_ofNat_inj _ _).mp (from_.trans sent)
  obtain rfl : destination = serverPort := (TcpLayerDispatch.u16_ofNat_inj _ _).mp (to_.trans taken)
  have first : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows 0#usize =
      ok (some listenRow) := by
    rw [hostRows, loopback_vec_row]; cases extra <;> rfl
  have one := TcpLayerFlow.oneConnection_of_find_for vecTcpStorageLaws.rows (loopback_vec_count _) found fun i at_ answer => by
    cases at_
    obtain ⟨row, read, four, -⟩ := TcpLayerFlow.conn_row_of_answers answer
    cases Library.ok_inj (first.symm.trans read)
    change HasFourTuple listenRow.incarnation.state at four
    rw [listening.state] at four
    exact four
  refine TcpEffect.resets_before_answer_quiet ports (loopback_step_clock_zero host clock)
    (TcpLayerFlow.rowFor_of_find_for vecTcpStorageLaws.rows one (loopback_vec_count _) found)
    (listening.tick hostRows) rfl (fun ends => by simp only [TcpEffect.opensAt, asked, Std.bind_ok, ↓reduceIte]; rfl)
    (loopback_vec_count _) (fun i => ?_) rfl (by rw [owed]; exact Nat.zero_le _)
  refine ⟨_, loopback_vec_row _ _, fun row at_ => ?_⟩
  have member := List.mem_of_getElem? at_
  rw [hostRows] at member
  cases extra with
  | none =>
    obtain rfl | rfl : row = listenRow ∨ row = clientRow := by
      change row ∈ [listenRow, clientRow] at member
      simpa using member
    exacts [listenReset, clientReset]
  | some spare =>
    obtain rfl | rfl | rfl : row = listenRow ∨ row = clientRow ∨ row = spare := by
      change row ∈ [listenRow, clientRow, spare] at member
      simpa using member
    exacts [listenReset, clientReset, spareReset _ rfl]

end StackGlue.Poll
