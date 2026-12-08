import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.TimersNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopFrame (Fld Obs Part appendOwn_agreed appendOwn_start)
open TcpLayerTopHandshakeSynRecvEndNextResumed (restoredRow)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwNoRoom

/-! # Phase 3 (close): a fresh SYN on a TIME-WAIT row with no send room

RFC 9293 §3.10.7.4 and RFC 6191 §2: a fresh SYN may reopen a TIME-WAIT
connection. When the MSS the SYN names leaves no room for data (after the
timestamp option), the Rust reopens tentatively and at once restores the
TIME-WAIT row (`arrive.Conn.restore_time_wait`) and queues the reset
`arrive.reset_for` on the host (`owe_with_ts`). The record's log gains the
arrival (`RxAction.replyRst`, `TcpLayerTopCloseArriveReopen.zero_room_reopen_observation`)
and the reset (`CallsEv.connRstOwe`).

`rowMatchesInc_noRoom`: the restored row matches the record's log after both,
through the frame (`TcpLayerTopFrame.rowMatchesInc_frame`): the arrival is of
class `RxQuiet`, the reset of class `TxQuiet`, and the restore changes only the
two empty byte buffers' starts, the receive run discard boundary, the heard and
keep-alive start times, the R1 advice, the ECN timer hold and the unanswered
probes (`restoreParts`).
-/

/-- The row parts the TIME-WAIT restore may change: the starts of the two empty
buffers, the heard and keep-alive start times, the R1 advice, and the ECN timer
hold and the unanswered probes the tick before the arrival may lower. -/
def restoreParts : List Part :=
  [.sendBuffer, .recvBuffer, .recvEarly, .lastHeard, .keepAliveFrom, .retransState,
    .ecnState, .probesUnanswered]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- What an eligible TIME-WAIT row has (`timeWaitSynScope`): no ACK owed or
timed, and all four buffers empty. -/
theorem canReopen_facts {B E : Type} {row : conn.Conn B E} {seg : arrive.Seg}
    (can : canReopenTw row seg = true) :
    row.ack_owed = false ∧ row.timers.ack = seq.FAR ∧ row.recv_buffer.len = 0#usize ∧
      row.send_buffer.len = 0#usize ∧ row.early.len = 0#usize ∧ row.sacked.len = 0#usize := by
  have scope := (Bool.and_eq_true_iff.mp can).1
  simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at scope
  obtain ⟨⟨⟨⟨⟨⟨⟨_, ⟨owed, timer⟩⟩, recv⟩, send⟩, early⟩, sacked⟩, _⟩, _⟩ := scope
  exact ⟨owed, timer, recv, send, early, sacked⟩

theorem and_eq_far_iff (a b : U64) :
    (a &&& b) = seq.FAR ↔ a = seq.FAR ∧ b = seq.FAR := by
  have hfar : seq.FAR.bv = BitVec.allOnes 64 := by
    simp [seq.FAR_eq, core.num.U64.MAX]; decide
  constructor
  · intro h
    have hbv : (a.bv &&& b.bv) = seq.FAR.bv := congrArg UScalar.bv h
    rw [hfar] at hbv
    have ha : a.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.1
    have hb : b.bv = BitVec.allOnes 64 := by
      ext i
      have hi := congrArg (fun x => x[i]) hbv
      simp only [BitVec.getElem_and, BitVec.getElem_allOnes, Bool.and_eq_true] at hi
      rw [BitVec.getElem_allOnes]; exact hi.2
    exact ⟨UScalar.eq_of_val_eq (congrArg BitVec.toNat (ha.trans hfar.symm)),
      UScalar.eq_of_val_eq (congrArg BitVec.toNat (hb.trans hfar.symm))⟩
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    show seq.FAR.bv &&& seq.FAR.bv = seq.FAR.bv
    simp

end

section host
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue TcpLayerTopFrameHostRows
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime TcpLayerTopDataGeneralProcEvs
open TcpLayerTopHandshakeConnRstStep (rstInc ackDeadlines_snoc_rst)
open TcpLayerTopHandshakeSynRecvRstRfc (rstTx)
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row c : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

/-- The restored TIME-WAIT row `c` against the row `row` the arrival found, as the
changed-slot clauses read it. -/
structure RestoreRow {Bf Rn : Type} (row c : conn.Conn Bf Rn) : Prop where
  state : c.state = .TimeWait
  generation : c.generation = row.generation
  bound : c.bound = row.bound
  cold : ColdMaskSound c
  reset : c.reset = row.reset
  reports : c.reports = row.reports
  settings : c.settings = row.settings
  send : c.send = row.send
  recv : c.recv = row.recv
  agreed : c.agreed = row.agreed
  ends : c.ends = row.ends
  send_cold : c.send_cold = row.send_cold
  congestion : c.congestion = row.congestion
  reduced_until : c.ecn.reduced_until = row.ecn.reduced_until
  rtt : c.rtt = row.rtt
  idle : c.idle = row.idle
  send_buffer : c.send_buffer = { row.send_buffer with start := 0#usize, len := 0#usize }
  recv_buffer : c.recv_buffer = { row.recv_buffer with start := 0#usize, len := 0#usize }
  send_len : row.send_buffer.len = 0#usize
  recv_len : row.recv_buffer.len = 0#usize
  early : c.early = { row.early with len := 0#usize, dropped := 0#u64 }
  sacked : c.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 }
  r2 : c.retrans.r2_syn_ms = row.retrans.r2_syn_ms
  una_since : c.retrans.una_since = row.retrans.una_since
  probe_since : c.retrans.probe_since = row.retrans.probe_since
  probe_at : c.retrans.probe_at = row.retrans.probe_at
  outstanding_since : c.outstanding_since = row.outstanding_since
  challenge : c.challenge.count.val ≤ c.settings.challenge_limit.val
  cc : c.cc = row.cc
  tx_base_sum : c.tx_base_sum = row.tx_base_sum
  isn : c.incarnation.isn = row.incarnation.isn
  tx_max_len : c.tx_max_len = row.tx_max_len
  rtt_config : c.rtt_config = row.rtt_config
  next_rtt_config : c.next_rtt_config = row.next_rtt_config
  now_le : row.now.val ≤ c.now.val
  heard : c.last_heard = c.now
  keep_alive_from : c.keep_alive_from = c.now
  from_tw : c.reopen.from_tw = false
  retransmit : c.timers.retransmit = seq.FAR
  persist : c.timers.persist = seq.FAR
  ack : c.timers.ack = seq.FAR
  idle_timer : c.timers.idle = seq.FAR
  keep_alive_at : c.keep_alive_at = seq.FAR
  user_timeout_at : c.user_timeout_at = seq.FAR
  time_wait : c.timers.time_wait = row.timers.time_wait
  wake : c.timers.wake = row.timers.time_wait
  tw_at_far : c.tw_at_far = row.tw_at_far
  keep_alive_owed : c.keep_alive_owed = conn.KeepAlive.No
  owes : c.owes = true
  ack_owed0 : row.ack_owed = false
  ack0 : row.timers.ack = seq.FAR
  deferred0 : (c.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  cold_lim : (c.cold_mask.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val)
  advice : c.retrans.negative_advice_owed = true → row.retrans.negative_advice_owed = true

/-- The restored TIME-WAIT row's `RestoreRow` facts, from the tick's `TwPreserved`, the
tentative reopen's `ReopenNativeFacts`, the restore's cold mask, and what the row
before the arrival had. -/
theorem restoreRow_of {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {row live tentative : conn.Conn B E} {now1 : U64} {mask : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lw live tentative decoded seg live.ends now1)
    (sound : ColdMaskSound { TcpLayerTopTimersTickRto.timeWaitRestoreRow tentative live.incarnation with
      incarnation.cold_mask := mask })
    (deferred : (mask.val &&& conn.COLD_DEFERRED.val) =
      (tentative.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (limited : (mask.val &&& conn.COLD_LIMITED.val) = (live.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val))
    (can : canReopenTw row seg = true)
    (idle : row.idle = conn.Idle.Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR))
    (now : row.now.val ≤ now1.val)
    (kao0 : row.keep_alive_owed = conn.KeepAlive.No) :
    RestoreRow row (restoredRow tentative live.incarnation mask) := by
  obtain ⟨owed0, ack0, recv0, send0, -, -⟩ := canReopen_facts can
  have hNONE : conn.Timers.NONE.retransmit = seq.FAR ∧ conn.Timers.NONE.persist = seq.FAR ∧
      conn.Timers.NONE.ack = seq.FAR ∧ conn.Timers.NONE.idle = seq.FAR := by
    rewrite [conn.Timers.NONE_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have settings : tentative.settings = row.settings := facts.settings.trans pres.settings
  refine
    { state := rfl
      generation := facts.generation.trans pres.generation
      bound := facts.bound.trans pres.bound
      cold := sound
      reset := facts.reset.trans pres.reset
      reports := facts.reports.trans pres.reports
      settings := settings
      send := pres.send
      recv := pres.recv
      agreed := pres.agreed
      ends := pres.ends
      send_cold := pres.send_cold
      congestion := pres.congestion
      reduced_until := pres.ecn_red
      rtt := pres.rtt
      idle := ?_
      send_buffer := ?_
      recv_buffer := ?_
      send_len := send0
      recv_len := recv0
      early := ?_
      sacked := ?_
      r2 := congrArg (fun r => r.r2_syn_ms) pres.retrans
      una_since := congrArg (fun r => r.una_since) pres.retrans
      probe_since := congrArg (fun r => r.probe_since) pres.retrans
      probe_at := congrArg (fun r => r.probe_at) pres.retrans
      outstanding_since := pres.outstanding_since
      challenge := ?_
      cc := pres.cc
      tx_base_sum := pres.tx_base_sum
      isn := pres.isn
      tx_max_len := pres.tx_max_len
      rtt_config := pres.rtt_config
      next_rtt_config := facts.next_rtt_config.trans pres.next_rtt_config
      now_le := by show row.now.val ≤ tentative.now.val; rw [facts.now_eq]; exact now
      heard := rfl
      keep_alive_from := rfl
      from_tw := rfl
      retransmit := hNONE.1
      persist := hNONE.2.1
      ack := hNONE.2.2.1
      idle_timer := hNONE.2.2.2
      keep_alive_at := rfl
      user_timeout_at := rfl
      time_wait := pres.time_wait
      wake := pres.time_wait
      tw_at_far := pres.tw_at_far
      keep_alive_owed := pres.probe_clear kao0
      owes := facts.owes
      ack_owed0 := owed0
      ack0 := ack0
      deferred0 := deferred.trans facts.cold_def0
      cold_lim := limited.trans pres.cold_limited
      advice := fun h => by
        change tentative.retrans.negative_advice_owed = true at h
        rw [facts.neg_adv] at h; cases h }
  · show (if (tentative.settings.keep_alive_ms &&& tentative.settings.user_timeout_ms) = seq.FAR
      then conn.Idle.Off else conn.Idle.On) = row.idle
    rw [settings]
    by_cases far : (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR
    · simp only [far, ↓reduceIte]; exact (idle.mpr ((and_eq_far_iff _ _).mp far)).symm
    · simp only [far, ↓reduceIte]
      cases hI : row.idle
      · exact absurd ((and_eq_far_iff _ _).mpr (idle.mp hI)) far
      · rfl
  · show { tentative.send_buffer with start := 0#usize, len := 0#usize } = _
    rw [facts.send_buffer, pres.send_buffer]
  · show { tentative.recv_buffer with start := 0#usize, len := 0#usize } = _
    rw [facts.recv_buffer, pres.recv_buffer]
  · show { tentative.early with len := 0#usize, dropped := 0#u64 } =
      { row.early with len := 0#usize, dropped := 0#u64 }
    rw [facts.recv_early, pres.early]
  · show { tentative.sacked with len := 0#usize, dropped := 0#u64 } =
      { row.sacked with len := 0#usize, dropped := 0#u64 }
    rw [facts.sacked, pres.sacked]
  · show (if live.incarnation.challenge.count > tentative.settings.challenge_limit
        then tentative.settings.challenge_limit else live.incarnation.challenge.count).val ≤
      tentative.settings.challenge_limit.val
    split_ifs with hgt
    · exact Nat.le_refl _
    · exact Nat.le_of_not_lt hgt

/-- `ChangedNotBefore` for the restored TIME-WAIT row: every timer but the
TIME-WAIT one is off, and the TIME-WAIT deadline and its anchor are the row's. -/
theorem changedNotBefore_restore
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row c init inc inc2)
    (hNB : NotBeforeInv mem laws s cs l)
    (hst : row.state = .TimeWait) (cst : c.state = .TimeWait)
    (rtx : c.timers.retransmit = seq.FAR) (persist : c.timers.persist = seq.FAR)
    (ack : c.timers.ack = seq.FAR) (idleT : c.timers.idle = seq.FAR)
    (kaAt : c.keep_alive_at = seq.FAR) (utAt : c.user_timeout_at = seq.FAR)
    (tw : c.timers.time_wait = row.timers.time_wait) (wake : c.timers.wake = row.timers.time_wait)
    (twFar : c.tw_at_far = row.tw_at_far)
    (kao : c.keep_alive_owed = conn.KeepAlive.No)
    (rttConfig : c.rtt_config = row.rtt_config)
    (anchor : TcpProtoSpec.twAnchor inc2.agreed inc2.proto = TcpProtoSpec.twAnchor inc.agreed inc.proto) :
    ChangedNotBefore mem laws s' cs' (l ++ evs) at_ c inc2 where
  rto_floor := fun _ hne0 => absurd rtx hne0
  persist_floor := fun _ hne0 => absurd persist hne0
  persist_at_una := fun _ hne0 => absurd persist hne0
  time_wait_exact := fun _ _ => by
    have hlive : row.state ≠ .Closed := by rw [hst]; intro h; cases h
    have h0 := hNB.time_wait_exact at_ row inc (active_before H hlive) hst
    rw [tw, twFar, anchor]
    exact h0
  time_wait_only := fun h => absurd cst h.1
  user_timeout_valid := fun h => absurd utAt h
  idle_positive_and_eligible := fun h => absurd idleT h
  idle_deadlines_exact := by
    have hkd : keepAliveDeadline c = seq.FAR.val := by unfold keepAliveDeadline; simp [cst]
    have hut : userTimeoutDeadline c = seq.FAR.val := by unfold userTimeoutDeadline; simp [cst]
    refine ⟨by rw [idleT, kaAt, utAt, Nat.min_self], fun _ => kao, fun _ => ⟨kaAt, utAt, kao⟩,
      fun _ => ⟨by rw [kaAt, hkd], by rw [utAt, hut]⟩, KaOwedDue.of_no kao⟩
  rtt_min_floor := by rw [rttConfig]; exact hNB.rtt_min_floor at_ row H.slot
  timers_wake_eq := by
    have hle : row.timers.time_wait.val ≤ seq.FAR.val := by
      have hb := row.timers.time_wait.hBounds
      have hfar : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      change row.timers.time_wait.val < 2 ^ 64 at hb
      omega
    rw [wake, rtx, ack, tw, persist, idleT]
    omega

/-- `ChangedDue` for the restored TIME-WAIT row: it owes (the queued reset), and the
row before owed no ACK, ran no ACK timer, and the new log adds no ACK obligation. -/
theorem changedDue_restore
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row c init inc inc2)
    (hDue : DueInv mem laws s cs l)
    (hst : row.state = .TimeWait)
    (owes : c.owes = true)
    (owed0 : row.ack_owed = false) (ack0 : row.timers.ack = seq.FAR)
    (hack : NoNewAck inc inc2)
    (hsnd : sndState inc2.agreed inc2.proto = sndState inc.agreed inc.proto)
    (hunamax : row.send.una = row.send.max) (eSend : c.send = row.send) :
    ChangedDue mem laws s' cs' (l ++ evs) at_ c inc2 where
  owed_conn_replies := fun _ _ => Or.inl owes
  active_open_syn_due := fun _ _ _ => Or.inl (Or.inl owes)
  ack_deadline_armed := fun idx rx hact hidx hneeds hno_ack => by
    have hlive : row.state ≠ .Closed := by rw [hst]; intro h; cases h
    obtain ⟨hidx0, hneeds0, hno0⟩ := hack idx rx hidx hneeds hno_ack
    obtain ⟨_, _, _, hdisj⟩ :=
      hDue.ack_deadline_armed at_ row inc idx rx (active_before H hlive) hidx0 hneeds0 hno0
    rcases hdisj with ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨ht, _⟩
    · rw [owed0] at ha; cases ha
    · rw [owed0] at ha; cases ha
    · exact absurd ack0 ht
  unacked_rto_armed := fun t0 _ heo => by
    have hlive : row.state ≠ .Closed := by rw [hst]; intro h; cases h
    rw [earliestOutstanding_congr hsnd] at heo
    have hlt := (hDue.unacked_rto_armed at_ row inc t0 (active_before H hlive) heo).1
    rw [hunamax] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  unacked_retransmit_armed := fun _ hlt => by
    rw [eSend, hunamax] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  zwp_armed := fun _ _ _ _ => ⟨fun _ => Or.inl (Or.inl owes), fun _ => Or.inl (Or.inl owes)⟩
  fin_queued_progress := fun _ _ => Or.inl (Or.inl owes)
  fin_queued_ready := fun _ _ _ _ _ => Or.inl owes
  unsent_progress := fun _ _ _ _ _ => Or.inl (Or.inl owes)
  pending_reset_tracked := fun _ => owes

/-- A ring with its start and length reset to 0 is well formed on the same storage. -/
theorem ringWf_reset {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (wf : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨half, _, _, _⟩ := wf
  exact ⟨half, by simp, fun pos => by simpa using pos, fun _ => by simp⟩

end host

/-- `TcpLayerTopCloseArriveTwRfc.timeWait_silent_timestamp` for any receive but
`process`: such a receive keeps the recorded timestamp and can only age its validity. -/
theorem timeWait_np_timestamp {a : Agreed} {p : List Event} {x : Rx} {c : TsConn}
    (np : x.d.action ≠ .process) (read : tsState a p = some c)
    (allowed : InvalidateOk a p x)
    (past : c.st.tsRecentValid = false → tsIdleLimitMs < x.t - c.lastRecordMs) :
    ∃ after, tsState a (p ++ [.received x]) = some after ∧
      after.st.tsRecent = c.st.tsRecent ∧
      after.st.lastAckSent = c.st.lastAckSent ∧
      after.lastRecordMs = c.lastRecordMs ∧
      (after.st.tsRecentValid = false → tsIdleLimitMs < x.t - after.lastRecordMs) := by
  have append : tsState a (p ++ [.received x]) = (rxEffect a (some c) p x).2 := by
    unfold tsState at read ⊢
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, read]
    rfl
  rw [append]
  have notProcess : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr np
  unfold rxEffect
  simp only [notProcess, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases peer : (peerSyn p).isNone = true
  · simp only [peer, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, past⟩
  · simp only [peer, ↓reduceIte]
    cases stamps : tsOkNow a p
    · simp only [stamps, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, rfl, rfl, past⟩
    · simp only [stamps, ↓reduceIte]
      cases invalid : x.d.invalidate
      · simp only [invalid, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, rfl, rfl, rfl, past⟩
      · simp only [invalid, ↓reduceIte]
        refine ⟨_, rfl, rfl, rfl, rfl, fun _ => ?_⟩
        unfold InvalidateOk at allowed
        rw [read] at allowed
        by_cases enabled : (a.pawsEnabled && tsOkNow a p && !x.seg.header.flags.rst) = true
        · simp only [enabled, ↓reduceIte] at allowed
          exact allowed.2 invalid
        · simp [enabled, invalid] at allowed

/-- After the TIME-WAIT state, a reset sent keeps `twAnchor`. -/
theorem twAnchor_snoc_sent_tw {a : Agreed} {p : List Event} (tx : Tx)
    (tw : timeWait a p = true) : twAnchor a (p ++ [.sent tx]) = twAnchor a p := by
  unfold twAnchor
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [tw]

end TcpLayerTopCloseArriveTwNoRoom

namespace TcpLayerTopRowsInvPlusClose

open TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseArriveTwNoRoom
open TcpLayerTopHandshakeConnRstStep (rstInc)

section TwNoRoom
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Row records across the TIME-WAIT no-room restore

Moved unchanged from `TcpLayerTopRowsInvPlusClose` (same namespace), so the no-room finisher
below can name its records step. -/

/-- Field equalities and bounds on `restoredRow tentative live.incarnation mask` needed by
`RowRecords` beyond `RestoreRow`. -/
theorem restoredRow_reads_fields {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row live tentative : conn.Conn B E} {now1 : U64} {mask : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (pres : TwPreserved row live now1)
    (_facts : ReopenNativeFacts lwB live tentative decoded seg live.ends now1) :
    let c := TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow tentative live.incarnation mask
    c.retrans.first_handoff = row.retrans.first_handoff ∧
    c.retrans.probe_seen = row.retrans.probe_seen ∧
    c.probe_answered = row.probe_answered ∧
    c.ecn.ece_owed = row.ecn.ece_owed ∧
    c.karn = row.karn ∧
    c.challenge.window_ms = row.challenge.window_ms ∧
    c.challenge.count.val ≤ row.challenge.count.val ∧
    (live.probes_unanswered = 0#u8 → c.probes_unanswered = 0#u8) ∧
    (row.incarnation.last_send.val ≤ live.incarnation.last_send.val →
      row.incarnation.last_send.val ≤ c.incarnation.last_send.val) := by
  dsimp only [TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow,
    TcpLayerTopTimersTickRto.timeWaitRestoreRow]
  refine ⟨congrArg (·.first_handoff) pres.retrans, congrArg (·.probe_seen) pres.retrans,
    pres.probe_answered, pres.ecn_ece, pres.karn,
    congrArg (·.window_ms) pres.challenge, ?_, id, id⟩
  show (if live.incarnation.challenge.count > tentative.settings.challenge_limit
      then tentative.settings.challenge_limit else live.incarnation.challenge.count).val ≤
    row.challenge.count.val
  have hcnt : live.incarnation.challenge.count.val = row.challenge.count.val :=
    congrArg (fun ch => ch.count.val) pres.challenge
  by_cases hgt : live.incarnation.challenge.count > tentative.settings.challenge_limit
  · have hlt : tentative.settings.challenge_limit.val < live.incarnation.challenge.count.val := hgt
    simp only [hgt, ↓reduceIte]
    omega
  · simp only [hgt, ↓reduceIte]
    omega

/-- `entries (rstInc inc x m tx more).log` expands to `entries inc.log ++ [.received x m, .sent tx more]`. -/
theorem rstInc_entries (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    entries (rstInc inc x m tx more).log = entries inc.log ++ [.received x m, .sent tx more] := by
  unfold rstInc TcpLayerTopRecoverable.extendLast
  show entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.sent tx more)])) =
    entries (inc.carried ++ inc.own) ++ [.received x m, .sent tx more]
  rw [← List.append_assoc, closeEntries_snoc_entry,
    ← List.append_assoc, closeEntries_snoc_entry, List.append_assoc]
  rfl

/-- `(rstInc inc x m tx more).proto` expands to `(inc.proto ++ [.received x]) ++ [.sent tx]`. -/
theorem rstInc_proto (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) :
    (rstInc inc x m tx more).proto = (inc.proto ++ [.received x]) ++ [.sent tx] := by
  change proj (entries (rstInc inc x m tx more).log) = _
  have hsplit : entries (rstInc inc x m tx more).log =
      (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [rstInc_entries]; simp
  rw [hsplit, proj_snoc_sent, proj_snoc_received]
  rfl

/-- `RowRecovery` preserved across `RestoreRow row c` and `rstInc inc x m tx more`
(`TIME-WAIT` no-room `<RST>` reply). -/
theorem rowRecovery_tw_noRoom {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowRecovery row inc)
    (oldHandoff : row.state = .TimeWait → row.retrans.first_handoff = .None)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (fastUna : TcpLayerTopRowReads.FastUnaLe row)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (htx_rst : tx.seg.header.flags.rst = true) (hkarn : c.karn = row.karn) :
    RowRecovery c (rstInc inc x m tx more) := by
  let inc2 := rstInc inc x m tx more
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hag : inc2.agreed = inc.agreed := rfl
  have hent12 : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [rstInc_entries]; simp
  have hsnd_rx : sndState inc.agreed (proj (entries inc.log) ++ [.received x]) =
      sndState inc.agreed (proj (entries inc.log)) :=
    TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess inc.agreed (proj (entries inc.log)) x hx_ne
  have hidle_p : (sndState inc.agreed (proj (entries inc.log))).una =
      (sndState inc.agreed (proj (entries inc.log))).nxt := by
    change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
    rw [hu, hnxt, huna_max]
  have hu_rx : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      (sndState inc.agreed (proj (entries inc.log))).una := by
    rw [hsnd_rx]
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false :=
    acksNew_false_of_una_eq inc.agreed _ x hu_rx
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false :=
    isDuplicateAck_false_of_idle inc.agreed _ x hidle_p
  have hnot_syn : tx.seg.isSyn = false := by simp [Segment.isSyn, htx_syn]
  have flight0 : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
    simp [earliestOutstanding, hidle_p]
  refine
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [R.send, huna_max]))
    { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle_append
        (es := [.received x m, .sent tx more]) hag (rstInc_entries inc x m tx more)
        (by simp) flight0 ((old.handoff_sync h4t huna_max).2 (oldHandoff htw))
        (Nat.le_of_eq (by rw [R.send, huna_max])) (by rw [hhandoff]; exact oldHandoff htw)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_tw R.state
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_tw R.state
      newreno_sync := fun _ hsyn => by
        rw [R.send] at hsyn
        have hnre1 : newRenoRecoveryEnd inc.agreed (entries inc.log ++ [.received x m]) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]; simp
        have hnre2 : newRenoRecoveryEnd inc2.agreed (entries inc2.log) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [hag, hent12, newRenoRecoveryEnd_snoc_sent, hnot_syn, Bool.and_false]
          simp [hnre1]
        rw [hnre2, R.congestion, R.send]
        exact old.newreno_sync h4t hsyn
      limited_sync := fun _ _ hep hdup => by
        have hlim : limitedSent inc2.agreed (entries inc2.log) =
            limitedSent inc.agreed (entries inc.log) := by
          rw [hag, hent12, limitedSent_snoc_sent_empty _ _ tx more htx_data,
            limitedSent_snoc_received_old inc.agreed _ x m hno_ack]
        have hlep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          rwa [hag, hent12, lossEpisode_fst_snoc_sent,
            lossEpisode_fst_snoc_received_old inc.agreed _ x m hno_ack] at hep
        have hda : dupAcks inc.agreed (entries inc.log) < 3 := by
          rwa [hag, hent12, dupAcks_snoc_sent,
            dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu_rx] at hdup
        rw [hlim, R.send_cold]
        exact old.limited_sync h4t hest hlep hda
      rto_sync := fun _ hsyn rp hrp => by
        rw [R.send] at hsyn
        have hrto2 : rtoRecoveryPoint inc2.agreed (entries inc2.log) =
            rtoRecoveryPoint inc.agreed (entries inc.log) := by
          rw [hag, hent12, rtoRecoveryPoint_snoc_sent, rtoRecoveryPoint_snoc_received, hno_ack]
          cases rtoRecoveryPoint inc.agreed (entries inc.log) <;> simp
        rw [hrto2] at hrp
        rw [R.congestion, R.send]
        exact old.rto_sync h4t hsyn rp hrp
      handoff_sync := fun _ _ => by
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hfh' : c.retrans.first_handoff = .None := hhandoff.trans hfh0
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.handoff_sync h4t huna_max).2 hfh0
        have hdef2 : deferredRtoOrigin inc2.agreed (entries inc2.log) = none := by
          rw [hag, hent12, deferredRtoOrigin_snoc_sent]
          exact deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p) hdef0
        rw [hfh']
        exact ⟨(fun h => by cases h), fun _ => hdef2⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [R.state]; exact conn.State.noConfusion)
      karn_unsampled := karnUnsampled_frame_rst (es := [Entry.received x m, Entry.sent tx more])
        old.karn_unsampled (fun _ => h4t)
        (by rw [R.agreed]) (fun _ => hkarn) (Nat.le_of_eq (by rw [R.send]))
        (Nat.le_of_eq (by rw [R.send])) hag (by rw [hent12]; simp)
        (fun e he z m' h' => by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with rfl | rfl
          · cases h'
          · cases h'; exact htx_rst)
      spec_round := by
        intro _ _ _ fast
        rw [R.congestion] at fast
        exact (TcpLayerTopRowRecovery.not_fast_of_idle_row old fastUna h4t hiss_max
          (congrArg UScalar.val huna_max) fast).elim
      fast_gate := TcpLayerTopRowRecovery.FastGate.of_kept_not_fast old.fast_gate (fun _ => h4t)
        (by rw [R.state, htw]) (by rw [R.send]) (by rw [R.send]) (by rw [R.congestion])
        (by rw [R.congestion]) (by rw [R.agreed])
        (fun hl => hl.of_bit (by rw [R.send_cold]) R.cold_lim)
        (by
          rw [R.congestion]
          exact TcpLayerTopRowRecovery.not_fast_of_idle_row old fastUna h4t hiss_max
            (congrArg UScalar.val huna_max))
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by
        rw [hag, hent12, dupAcks_snoc_sent,
          dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu_rx]
        exact old.dup_idle h4t huna_max)
      resent_sync := ResentSync.of_idle (Nat.le_of_eq (by rw [R.send, huna_max]))
        (by rw [R.send_cold, R.send]; exact (old.resent_sync h4t).2.1)
        (by rw [R.send_cold, R.send]; exact (old.resent_sync h4t).2.2.1)
        (by
          rw [hag, hent12, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent]
          dsimp only
          rw [timerResentPosition_snoc_received_bit _ _ _ _ _ hno_ack]
          exact old.resent_sync.bit_off h4t (Nat.le_of_eq (by rw [huna_max])))
        (by rw [R.congestion]; exact old.resent_sync.not_timeout h4t (Nat.le_of_eq (by rw [huna_max])))
      rto_est_sync := rtoEst_of_same old.rto_est_sync (fun _ => h4t) R.rtt
        (by rw [hag, rstInc_entries, rtoAfter_estimate_append _ _ _ _
              (fun e he => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with rfl | rfl <;> exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)])
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by
          rw [hent12, lastTextSendAt_snoc_sent_empty _ tx more htx_data,
            lastTextSendAt_snoc_received] at ht0
          exact ht0))
      deferred_origin := fun _ =>
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hdef1 : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) = none :=
          deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
            ((old.handoff_sync h4t huna_max).2 hfh0)
        DeferredOriginRowInv.of_timeWait
          R.state
          (hhandoff.trans hfh0)
          (by
            rw [hag, hent12]
            exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
              (TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
                (old.deferred_origin h4t).syn_prefix_sync hdef1)
              (by rw [deferredRtoOrigin_snoc_sent]; exact hdef1))
          ((old.deferred_origin h4t).idle_probe_far.of_send (fun _ => h4t) R.send hhandoff
            R.probe_since)
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [R.send, huna_max] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [hhandoff, oldHandoff htw] at hd; cases hd }

/-- `RowReads` preserved across `RestoreRow row c` and `rstInc inc x m tx more`
(`TIME-WAIT` no-room `<RST>` reply). -/
theorem rowReads_tw_noRoom {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowReads row inc)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (huna_max : row.send.una = row.send.max)
    (hnt : row.congestion.recovery ≠ .Timeout) :
    RowReads c (rstInc inc x m tx more) := by
  let inc2 := rstInc inc x m tx more
  have hst_eq : c.state = row.state := R.state.trans htw.symm
  have hag : inc2.agreed = inc.agreed := rfl
  have hent : entries inc2.log = entries inc.log ++ [.received x m, .sent tx more] :=
    rstInc_entries inc x m tx more
  have hproto : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] :=
    rstInc_proto inc x m tx more
  have hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark inc2.proto = true := by
    intro hm
    have hm1 : TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = TcpProtoSpec.ecnMayMark inc.proto :=
      (TcpLayerTopDataArriveRfcCore.ecn_observers_snoc_nonProcess inc.agreed inc.proto x hx_ne hnc).2.1
    rw [hproto]
    refine ecnMayMark_append (inc.proto ++ [.received x]) [.sent tx] ?_
      (fun e he => ⟨tx, List.mem_singleton.mp he⟩) (hm1.trans hm)
    intro y hy
    simp [txs, Event.tx?] at hy
    subst hy
    simp [Segment.isSyn, htx_syn]
  have hchal_base := challengeSync_of_append (row := row)
    (row' := { c with incarnation.challenge := row.challenge })
    (es := [.received x m, .sent tx more])
    old.challenge_sync hst_eq R.now_le rfl
  -- The row stays in TIME-WAIT: only the clauses TIME-WAIT leaves to prove.
  refine RowReads.of_states [.TimeWait] (state_mem_single (hst_eq.trans htw)) ?_
  states_rest
  case fin_past_iss =>
    exact finPastIss_of_send old.fin_past_iss (fun f => hst_eq ▸ f) R.send
  case closing_tw_early =>
    -- the restore empties the out-of-order runs
    exact fun _ => (congrArg (·.len) R.early).trans rfl
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (fun t => hnt (by rw [← R.congestion]; exact t))
  case fast_una_le =>
    exact fastUnaLe_of_same old.fast_una_le hst_eq R.congestion (by rw [R.send])
  case cwnd_le_largest =>
    exact cwndLeLargest_of_same old.cwnd_le_largest hst_eq R.congestion
  case cwnd_floor =>
    exact TcpLayerTopRowReads.cwndFloor_of_same old.cwnd_floor hst_eq R.congestion
      (congrArg (·.una) R.send) (congrArg (·.iss) R.send) R.probe_at
  case mss_pos =>
    exact mssPos_of_same old.mss_pos hst_eq R.congestion
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_same old.fast_recover_lt_ru hst_eq R.agreed R.congestion
      R.reduced_until
  case ka_off_probes =>
    exact kaOffProbes_of_zero hprobes0
  case tw_probes_zero =>
    exact twProbesZero_of_zero hprobes0
  case ecn_off_quiet =>
    exact ecnOffQuiet_of_same old.ecn_off_quiet hst_eq
      (by rw [R.agreed]) hece
  case ecn_may_mark =>
    exact ecnMayMark_of_mono old.ecn_may_mark hst_eq
      (by rw [R.agreed])
      (fun _ => ecnMayMarkReady_of_not_synRecv (by rw [htw]; exact conn.State.noConfusion)) hmay
  case tw_no_handoff =>
    exact twNoHandoff_of_same old.tw_no_handoff hst_eq hhandoff
  case challenge_sync =>
    exact fun four => by
      obtain ⟨hw, hc⟩ := hchal_base four
      refine ⟨by rw [hchal_win]; exact hw, fun rb k => ?_⟩
      rw [hag, hent, hchal_win]
      exact Nat.le_trans hchal_cnt (hc rb k)
  case probe_sync =>
    exact probeSync_of_same old.probe_sync hst_eq hprobe_seen hprobe_ans
      (by rw [hag, hproto, effProbeAny_snoc_sent_nonProbe _ _ tx
            (isEffProbe_false_of_empty _ _ tx.seg htx_data),
            effProbeAny_snoc_received])
  case shift_off =>
    exact shiftOff_of_same old.shift_off hst_eq
      (by rw [R.agreed]) (by rw [R.agreed])
  case rto_armed =>
    exact rtoArmed_of_una_eq_max (by rw [R.send]; exact huna_max)

end TwNoRoom
end TcpLayerTopRowsInvPlusClose
