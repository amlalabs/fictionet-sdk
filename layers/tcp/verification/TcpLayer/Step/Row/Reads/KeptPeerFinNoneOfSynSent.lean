import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowReads

section
variable {Bf Rn : Type}

/-! ## `syn_unseen` and `synack_head` -/

/-- TIME-WAIT reads neither. -/
theorem synUnseen_of_tw {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) :
    row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row :=
  fun ntw => absurd h ntw

/-- TIME-WAIT reads no owed <SYN,ACK>. -/
theorem synackHead_of_tw {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.state = .TimeWait) :
    HasFourTuple row.state → row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckOwedHead inc :=
  fun _ ntw => absurd h ntw

/-- A step that keeps the state and appends no arrival to the log. -/
theorem synackHead_of_noRx {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc)
    (state : row'.state = row.state) (agreed : inc'.agreed = inc.agreed)
    (es : List TcpProtoSpec.Event) (proto : inc'.proto = inc.proto ++ es)
    (hes : ∀ e ∈ es, e.rx? = none) :
    HasFourTuple row'.state → row'.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc' := by
  intro four ntw
  unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
  rw [agreed, proto]
  exact TcpLayerTopRowSynUnacked.head_append_noRx inc.proto es hes (old (state ▸ four) (state ▸ ntw))

theorem synAckAck_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : SynAckAckOwed row inc := synAckAck_of_state (by
  rintro (st | st | st) <;> exact h (by rw [st]; trivial))

/-- A row in one of the given states, none of them SYN-RECEIVED, FIN-WAIT-1 or CLOSING. -/
theorem notSynUnacked_of_ne {st : conn.State} (h1 : st ≠ .SynReceived) (h2 : st ≠ .FinWait1)
    (h3 : st ≠ .Closing) : ¬ SynUnackedState st := by
  rintro (e | e | e)
  · exact h1 e
  · exact h2 e
  · exact h3 e

/-- A log that owes no <SYN,ACK>. -/
theorem synAckAck_of_notMem {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : Reply.synAck ∉ owedReplies inc.agreed inc.proto) : SynAckAckOwed row inc :=
  fun _ _ hm => absurd hm h

/-- A step that keeps the state, the projected log, the send sequence and the
owed ACK. -/
theorem synAckAck_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (agreed : inc'.agreed = inc.agreed) (proto : inc'.proto = inc.proto)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row'.ack_owed = row.ack_owed) (una : row'.send.una = row.send.una) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_mono old (fun h => state ▸ h) (fun h => by rw [← una, ← iss]; exact h)
    (fun h => by rw [agreed, proto] at h; exact h)
    (fun h => by rw [max, iss, ack]; exact h)

/-- A step whose log owes a <SYN,ACK> only where the old log did, that keeps
the state, the send sequence and the owed ACK. -/
theorem synAckAck_of_owed {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
      Reply.synAck ∈ owedReplies inc.agreed inc.proto)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row'.ack_owed = row.ack_owed) (una : row'.send.una = row.send.una) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_mono old (fun h => state ▸ h) (fun h => by rw [← una, ← iss]; exact h) owed
    (fun h => by rw [max, iss, ack]; exact h)

/-- A step that appends no arrival to the log, keeps the state and the send
sequence, and clears no owed ACK. -/
theorem synAckAck_of_noRx {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (agreed : inc'.agreed = inc.agreed)
    (es : List TcpProtoSpec.Event) (proto : inc'.proto = inc.proto ++ es)
    (hes : ∀ e ∈ es, e.rx? = none)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row.ack_owed = true → row'.ack_owed = true) (una : row'.send.una = row.send.una) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_step old state
    (fun h => by
      rw [agreed, proto] at h
      exact TcpLayerTopRowSynUnacked.mem_append_noRx _ _ hes h) max iss ack una

/-- A log whose last segment we sent is no reset and that took no arrival after
it owes no <SYN,ACK> (the segment answered the head). -/
theorem synAckAck_of_sent {row : conn.Conn Bf Rn} {inc : Inc Msg} {p : List TcpProtoSpec.Event}
    {x : TcpProtoSpec.Tx} (es : List TcpProtoSpec.Event)
    (proto : inc.proto = p ++ [.sent x] ++ es) (hes : ∀ e ∈ es, e.rx? = none)
    (hrst : x.seg.header.flags.rst = false)
    (head : TcpLayerTopRowSynUnacked.SynAckHeadLog inc.agreed p) : SynAckAckOwed row inc :=
  synAckAck_of_notMem (by
    rw [proto]
    exact fun h => TcpLayerTopRowSynUnacked.notMem_snoc_sent hrst head
      (TcpLayerTopRowSynUnacked.mem_append_noRx _ _ hes h))

theorem seatReads_of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : ¬ HasFourTuple row.state) :
    SeatReads row inc :=
  seatReads_of_state ⟨fun st => h (by rw [st]; trivial), fun st => h (by rw [st]; trivial)⟩

/-- A step that keeps the state and only clears the hold. -/
theorem synRecvUnheld_of_mono {row row' : conn.Conn Bf Rn} (old : SynRecvUnheld row)
    (state : row'.state = row.state)
    (hold : row'.ecn.timer_hold = true → row.ecn.timer_hold = true) :
    SynRecvUnheld row' := fun st => by
  cases h : row'.ecn.timer_hold
  · rfl
  · have := old (state ▸ st); rw [hold h] at this; cases this

theorem isnDuePassive_of_not_four {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    IsnDuePassive row :=
  isnDuePassive_of_state fun st => h (by rw [st]; trivial)

/-- The ISS seated or the SYN gone on the row a step leaves (`plan_row` seats an
unsent ISS before planning), as `seatReads_of_armed`. -/
theorem isnDuePassive_of_armed {row row' : conn.Conn Bf Rn}
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (isn : row'.isn = row.isn)
    (seated : row.isn = .Due → row.state = .SynReceived → row.send.max ≠ row.send.iss) :
    IsnDuePassive row' := by
  intro st hm due
  rw [state] at st
  rw [max, iss] at hm
  rw [isn] at due
  exact absurd hm (seated due st)

/-! ## `rto_armed` -/

theorem rtoArmed_of_not_four {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    RtoArmed row := fun four => absurd four h

/-- A row under an ECN timer hold. -/
theorem rtoArmed_of_hold {row : conn.Conn Bf Rn} (h : row.ecn.timer_hold = true) :
    RtoArmed row := fun _ hold _ => by rw [h] at hold; cases hold

/-- A row whose retransmission timer is armed. -/
theorem rtoArmed_of_armed {row : conn.Conn Bf Rn} (h : row.timers.retransmit ≠ seq.FAR) :
    RtoArmed row := fun _ _ _ => Or.inl h

/-- `rtoArmed_of_same` for steps that keep the send sequence, the ECN state, the
timers and the RTT estimator. -/
theorem rtoArmed_of_frame {row row' : conn.Conn Bf Rn} (old : RtoArmed row)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (ecn : row'.ecn = row.ecn) (timers : row'.timers = row.timers)
    (rtt : row'.rtt = row.rtt) (clock : row.now.val ≤ row'.now.val) : RtoArmed row' :=
  rtoArmed_of_same old state (by rw [ecn]) (by rw [send]) (by rw [send]) (by rw [timers])
    (by rw [rtt]) clock

/-! ## `shift_off` -/

theorem shiftOff_of_not_four {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    ShiftOff row := fun four => absurd four h

theorem shiftOff_of_zero {row : conn.Conn Bf Rn} (h : row.agreed.send_shift.val = 0) :
    ShiftOff row := fun _ _ _ => h

theorem shiftOff_of_synSent {row : conn.Conn Bf Rn} (h : row.state = .SynSent) :
    ShiftOff row := fun _ ns => absurd h ns

theorem closingNoText_of_empty {row : conn.Conn Bf Rn} (h : row.send_buffer.len = 0#usize) :
    ClosingNoText row := fun _ _ => h

/-- The producer at an arrival: the new row is CLOSING at SND.UNA = ISS only if
the old row was FIN-WAIT-1 or CLOSING at SND.UNA = ISS (`arrive_fin` moves
FIN-WAIT-1 to CLOSING; SND.UNA only rises), and the arrival does not grow the
send buffer. The old FIN-WAIT-1 row's empty buffer is
`RowMatchesInc.syn_unacked_no_text`. -/
theorem closingNoText_of_arrive {row row' : conn.Conn Bf Rn} (old : ClosingNoText row)
    (finWait1 : row.state = .FinWait1 → row.send.una = row.send.iss →
      row.send_buffer.len = 0#usize)
    (enter : row'.state = .Closing → row'.send.una = row'.send.iss →
      (row.state = .FinWait1 ∨ row.state = .Closing) ∧ row.send.una = row.send.iss)
    (len : row'.send_buffer.len.val ≤ row.send_buffer.len.val) : ClosingNoText row' := by
  intro st hu
  obtain ⟨hst, hu0⟩ := enter st hu
  have h : row.send_buffer.len = 0#usize := by
    rcases hst with hst | hst
    · exact finWait1 hst hu0
    · exact old hst hu0
  have h0 : row.send_buffer.len.val = 0 := by rw [h]; rfl
  exact UScalar.eq_of_val_eq (show row'.send_buffer.len.val = 0 by omega)

/-! ## `recv_fin_state` -/

/-- A row neither in CLOSE-WAIT nor in FIN-WAIT-1. -/
theorem recvFinState_of_state {row : conn.Conn Bf Rn} (cw : row.state ≠ .CloseWait)
    (fw1 : row.state ≠ .FinWait1) : RecvFinState row :=
  ⟨fun st => absurd st cw, fun st => absurd st fw1⟩

/-! ## `fin_past_iss` -/

/-- A row without a four-tuple. -/
theorem finPastIss_of_state {row : conn.Conn Bf Rn} (h : ¬ HasFourTuple row.state) :
    FinPastIss row :=
  fun four => absurd four h

/-- A step that keeps the state, the send state, the congestion state and the ECN state. -/
theorem issGuard_of_send {row row' : conn.Conn Bf Rn} (old : IssGuard row)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (cong : row'.congestion = row.congestion) (ecn : row'.ecn = row.ecn) : IssGuard row' :=
  issGuard_of_same old state (by rw [send]) (by rw [send]) (by rw [ecn]) cong (by rw [send])
    (by rw [send]) (by rw [ecn])

/-- A SYN-SENT row: `SynSentFresh` has no fast recovery. -/
theorem fastUnaLe_of_synSent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state = .SynSent → SynSentFresh row inc) (st : row.state = .SynSent) :
    FastUnaLe row :=
  fastUnaLe_of_not_fast (h st).not_fast

/-- A SYN-RECEIVED row: `SynRecvCong` has no fast recovery. -/
theorem fastUnaLe_of_synRecv {row : conn.Conn Bf Rn} (h : SynRecvFresh row)
    (st : row.state = .SynReceived) : FastUnaLe row :=
  fastUnaLe_of_not_fast (h st).not_fast

/-- A row past its ISS. -/
theorem synSentTimeoutCwnd_of_past {row : conn.Conn Bf Rn} (h : row.send.una ≠ row.send.iss) :
    SynSentTimeoutCwnd row :=
  fun _ _ hu => absurd hu h

/-- A step that keeps the state, the congestion state, ISS and the probe position and moves
SND.UNA forward, below `FAR`. -/
theorem cwndFloor_of_una_up {row row' : conn.Conn Bf Rn} (old : CwndFloor row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (iss : row'.send.iss = row.send.iss)
    (probe : row'.retrans.probe_at = row.retrans.probe_at)
    (le : row.send.una.val ≤ row'.send.una.val) (far : row'.send.una.val < seq.FAR.val) :
    CwndFloor row' := by
  intro h
  obtain ⟨ss, cw, ord⟩ := old (state ▸ h)
  refine ⟨by rw [cong]; exact ss, fun hc => ?_, probeOrd_of_una_up ord iss probe le⟩
  rw [cong]
  apply cw
  rcases hc with hc | hc
  · left; rw [cong] at hc; exact hc
  · have hv := congrArg UScalar.val hc
    rw [probe] at hv
    rcases ord with o | ⟨-, o⟩
    · rw [o] at hv; rw [← hv] at far; exact absurd far (Nat.lt_irrefl _)
    · right
      have e : row'.send.una.val = row.send.una.val := by omega
      rw [← probe, hc]; exact UScalar.eq_of_val_eq e

/-- A row with nothing sent past SND.NXT and nothing owed again. -/
theorem timeoutResendCursor_of_caught_up {row : conn.Conn Bf Rn}
    (resend : row.incarnation.resend = .No) (caught : row.send.max.val ≤ row.send.next.val) :
    TimeoutResendCursor row :=
  fun _ _ => ⟨resend, fun lt => absurd lt (Nat.not_lt.mpr caught)⟩

/-- A row with ECN off. -/
theorem fastRecoverLtRu_of_off {row : conn.Conn Bf Rn} (h : row.agreed.ecn ≠ conn.Ecn.On) :
    FastRecoverLtRu row :=
  fun _ on _ => absurd on h

/-- A row with `recover` below `reduced_until`. -/
theorem fastRecoverLtRu_of_lt {row : conn.Conn Bf Rn}
    (h : row.congestion.recover.val < row.ecn.reduced_until.val) : FastRecoverLtRu row :=
  fun _ _ _ => h

/-- A SYN-SENT row: `SynSentFresh` has no fast recovery. -/
theorem fastRecoverLtRu_of_synSent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state = .SynSent → SynSentFresh row inc) (st : row.state = .SynSent) :
    FastRecoverLtRu row :=
  fastRecoverLtRu_of_not_fast (h st).not_fast

/-- A SYN-RECEIVED row: `SynRecvCong` has no fast recovery. -/
theorem fastRecoverLtRu_of_synRecv {row : conn.Conn Bf Rn} (h : SynRecvFresh row)
    (st : row.state = .SynReceived) : FastRecoverLtRu row :=
  fastRecoverLtRu_of_not_fast (h st).not_fast

/-! ## `fw1_syn_cong` -/

theorem fw1SynCong_of_not_fw1 {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .FinWait1) (h' : row.state ≠ .Closing) : Fw1SynCong row inc :=
  fun st => (st.elim h h').elim

/-- A step that keeps the state, SND.UNA, ISS, SMSS, the send MSS and the
previous loss end, and leaves a window of at most one SMSS outside fast recovery
(the RTO, `congestion.timeout`). -/
theorem fw1SynCong_of_one {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (state : row'.state = row.state)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (mss : row'.congestion.mss = row.congestion.mss)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (recovery : row'.congestion.recovery ≠ .Fast)
    (le : row'.congestion.cwnd.val ≤ row'.congestion.mss.val) : Fw1SynCong row' inc' := by
  intro st hu
  obtain ⟨h, -⟩ := old (by rw [← state]; exact st) (by rw [← una, ← iss]; exact hu)
  exact ⟨⟨by rw [mss, sendMss]; exact h.mss_eq, recovery, by rw [prevLoss]; exact h.prev_loss_zero,
    Nat.le_trans le (le_initialWindow _)⟩, fun _ => le⟩

/-- The peer's FIN on a FIN-WAIT-1 row (FIN-WAIT-1 -> CLOSING, RFC 9293 section
3.10.7.4 eighth check): at SND.UNA' = ISS the ACK did not advance (SND.UNA only
grows, so SND.UNA = ISS), the congestion state, the send MSS, the previous loss end,
ISS and SND.NXT are kept (no duplicate ACK at SND.UNA = ISS, RFC 5681 section 2), and
the log's SYNs and lost-SYN verdict are kept (`synLost_snoc_received`). -/
theorem fw1SynCong_to_closing {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (st : row.state = .FinWait1)
    (keep : row'.send.una = row'.send.iss →
      row.send.una = row.send.iss ∧ row'.send.iss = row.send.iss ∧
        row'.congestion = row.congestion ∧ row'.agreed.send_mss = row.agreed.send_mss ∧
        row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end ∧
        row'.send.next = row.send.next)
    (lost : synLost inc'.proto = synLost inc.proto)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) :
    Fw1SynCong row' inc' := by
  intro _ hu
  obtain ⟨hu0, iss, cong, sendMss, prevLoss, next⟩ := keep hu
  obtain ⟨h, hl⟩ := old (Or.inl st) hu0
  refine ⟨⟨by rw [cong, sendMss]; exact h.mss_eq, by rw [cong]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [cong]; exact h.iw_cap⟩, fun l => ?_⟩
  rw [cong]
  rw [lost, hours, next, iss] at l
  exact hl l

/-! ## `synrecv_max` -/

theorem synRecvMaxLe_of_not_synRecv {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    SynRecvMaxLe row := fun st => absurd st h

/-! ## `awaited_open` -/

theorem awaitedOpen_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : AwaitedOpen row inc := fun st => absurd st h

/-- A count that only drops to zero, or stays, keeps `ka_off_probes`. -/
theorem kaOffProbes_of_zero_or_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = 0#u8 ∨ row'.probes_unanswered = row.probes_unanswered) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 := by
  rcases probes with zero | same
  · exact kaOffProbes_of_zero zero
  · exact kaOffProbes_of_same old state ka same

theorem twProbesZero_of_not_tw {row' : conn.Conn Bf Rn} (state : row'.state ≠ .TimeWait) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 :=
  fun tw => absurd tw state

/-- A count that only drops to zero, or stays, keeps `tw_probes_zero`. -/
theorem twProbesZero_of_zero_or_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state)
    (probes : row'.probes_unanswered = 0#u8 ∨ row'.probes_unanswered = row.probes_unanswered) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 := by
  rcases probes with zero | same
  · exact twProbesZero_of_zero zero
  · exact twProbesZero_of_same old state same

/-- An ECN-Echo raised only by a CE mark taken with ECN agreed keeps
`ecn_off_quiet`. -/
theorem ecnOffQuiet_of_or {row row' : conn.Conn Bf Rn} {b : Bool}
    (old : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (ece : row'.ecn.ece_owed = (row.ecn.ece_owed || b))
    (marked : b = true → row.agreed.ecn = conn.Ecn.On) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false := by
  intro four off
  rw [state] at four
  rw [ecn] at off
  rw [ece, old four off, Bool.false_or]
  cases hb : b
  · rfl
  · rw [marked hb] at off; cases off

theorem ecnMayMark_of_off {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (off : row'.agreed.ecn = conn.Ecn.Off) :
    HasFourTuple row'.state → row'.state ≠ .SynSent → EcnMayMarkReady row' → row'.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc'.proto = true := by
  intro _ _ _ on
  rw [off] at on; cases on

theorem twNoHandoff_of_not_tw {row' : conn.Conn Bf Rn} (state : row'.state ≠ .TimeWait) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None :=
  fun tw => absurd tw state

/-! ## The whole record -/

/-! ## `syn_sent` -/

/-- A row outside SYN-SENT has nothing to keep. -/
theorem synSent_of_not_synSent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynSent) : row.state = .SynSent → SynSentFresh row inc :=
  fun st => absurd st h

/-- An empty receive window `[RCV.NXT, edge)` keeps no FIN (OPEN: both are `seq.CYCLE`). -/
theorem noKeptFin_of_empty {row : conn.Conn Bf Rn}
    (h : row.recv.edge.val ≤ row.recv.next.val) :
    ¬ (row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
      row.recv_cold.early_fin.val < row.recv.edge.val) := by
  intro ⟨_, _⟩
  omega

/-- A step that keeps the ISS, SND.MAX, SND.NXT and the recovery state keeps
`rewound_timeout`. -/
theorem rewoundTimeout_of_same {row row' : conn.Conn Bf Rn}
    (iss : row'.send.iss = row.send.iss) (max : row'.send.max = row.send.max)
    (next : row'.send.next = row.send.next)
    (recovery : row'.congestion.recovery = row.congestion.recovery) :
    (row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
        row.congestion.recovery = .Timeout) →
      row'.send.iss.val < row'.send.max.val → row'.send.next = row'.send.iss →
        row'.congestion.recovery = .Timeout := by
  intro h
  rw [iss, max, next, recovery]; exact h

/-- A row whose SND.NXT is past the ISS has nothing to keep. -/
theorem rewoundTimeout_of_next_ne {row : conn.Conn Bf Rn}
    (next : row.send.next ≠ row.send.iss) :
    row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
      row.congestion.recovery = .Timeout :=
  fun _ h => absurd h next

/-- A row whose SYN is not out has nothing to keep. -/
theorem rewoundTimeout_of_unsent {row : conn.Conn Bf Rn}
    (unsent : row.send.max.val ≤ row.send.iss.val) :
    row.send.iss.val < row.send.max.val → row.send.next = row.send.iss →
      row.congestion.recovery = .Timeout :=
  fun h _ => absurd h (Nat.not_lt.mpr unsent)

/-- A SYN,ACK among the peer's SYNs (the crossing step that counts it). -/
theorem crossingTaken_of_synAck {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : (peerSyns inc.proto).any (·.isSynAck) = true) : CrossingTaken row inc :=
  fun _ _ _ => h

theorem crossingAwaited_of_passive {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : passiveOpen inc.proto = true) : CrossingAwaited row inc := fun _ act => by
  rw [h] at act; cases act

theorem awaitedSyns_of_passive {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : passiveOpen inc.proto = true) : AwaitedSyns row inc := fun _ act => by
  rw [h] at act; cases act

theorem awaitedFresh_of_passive {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : passiveOpen inc.proto = true) : AwaitedFresh row inc := fun _ act => by
  rw [h] at act; cases act

/-! ## `awaited_quiet` -/

theorem awaitedQuiet_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : AwaitedQuiet row inc := fun st => absurd st h

theorem awaitedQuiet_of_passive {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : passiveOpen inc.proto = true) : AwaitedQuiet row inc := fun _ act => by
  rw [h] at act; cases act

/-- `no_kept_fin` gives no kept peer FIN (`keptPeerFin = none`). -/
theorem keptPeerFin_none_of_synSent {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : SynSentFresh row inc) : keptPeerFin row = none := by
  rw [keptPeerFin_none_iff]
  exact fun ⟨_, k⟩ => h.no_kept_fin k

end

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.synAckAck_of_same
#print axioms TcpLayerTopRowReads.synAckAck_of_owed
#print axioms TcpLayerTopRowReads.synAckAck_of_noRx
#print axioms TcpLayerTopRowReads.synAckAck_of_sent
#print axioms TcpLayerTopRowReads.seatReads_of_not_four
#print axioms TcpLayerTopRowReads.noKeptFin_of_empty
#print axioms TcpLayerTopRowReads.keptPeerFin_none_of_synSent
#print axioms TcpLayerTopRowReads.synRecvMaxLe_of_not_synRecv
#print axioms TcpLayerTopRowReads.synUnseen_of_tw
#print axioms TcpLayerTopRowReads.synackHead_of_tw
#print axioms TcpLayerTopRowReads.synackHead_of_noRx
#print axioms TcpLayerTopRowReads.closingNoText_of_empty
#print axioms TcpLayerTopRowReads.closingNoText_of_arrive
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_past
