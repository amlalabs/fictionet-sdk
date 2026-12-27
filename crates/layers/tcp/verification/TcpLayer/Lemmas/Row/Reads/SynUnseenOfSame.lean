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
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowReads

section
variable {Bf Rn : Type}

/-- A row with no probe seen: OPEN, `accept_syn`, the TIME-WAIT reopen. -/
theorem synUnseen_of_probe_false {row : conn.Conn Bf Rn} (h : row.retrans.probe_seen = false) :
    row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row :=
  fun _ => TcpLayerTopRowSynUnacked.unseen_of_probe_false h

/-- A step that keeps the state, ISS, SND.UNA and the probe mark. -/
theorem synUnseen_of_same {row row' : conn.Conn Bf Rn}
    (old : row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row)
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una)
    (probe : row'.retrans.probe_seen = row.retrans.probe_seen) :
    row'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen row' :=
  fun ntw => TcpLayerTopRowSynUnacked.unseen_of_same (old (state ▸ ntw)) state iss una probe

theorem synAckAck_of_tw {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.state = .TimeWait) :
    SynAckAckOwed row inc := synAckAck_of_state (by
  rintro (st | st | st) <;> rw [st] at h <;> cases h)

/-- A step that owes a <SYN,ACK> only where the old log did and keeps the
disjunct. -/
theorem synAckAck_of_mono {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc)
    (st : SynUnackedState row'.state → SynUnackedState row.state)
    (una : row'.send.una = row'.send.iss → row.send.una = row.send.iss)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
      Reply.synAck ∈ owedReplies inc.agreed inc.proto)
    (first : row'.send_cold.first_syn_ack = .Owed → row.send_cold.first_syn_ack = .Owed)
    (keep : row.send.max = row.send.iss ∨ row.ack_owed = true →
      row'.send.max = row'.send.iss ∨ row'.ack_owed = true)
    (retry : SynUnackedState row'.state → row'.send.una = row'.send.iss →
      row'.send.max ≠ row'.send.iss → row'.send_cold.first_syn_ack = .Gone →
      row'.state = .SynReceived → row'.ack_owed = true →
      ∃ n, Reply.ack n ∈ owedReplies inc'.agreed inc'.proto) :
    SynAckAckOwed row' inc' := fun hst hu =>
  ⟨fun hm marker => keep ((old (st hst) (una hu)).1 (owed hm) (first marker)), retry hst hu⟩

/-- A step that keeps the state and the send sequence, owes a <SYN,ACK> only
where the old log did, and clears no owed ACK. -/
theorem synAckAck_of_step {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (state : row'.state = row.state)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
      Reply.synAck ∈ owedReplies inc.agreed inc.proto)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row.ack_owed = true → row'.ack_owed = true) (una : row'.send.una = row.send.una)
    (first : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack)
    (ordinary : row.state = .SynReceived → row.send.max ≠ row.send.iss → row'.ack_owed = true →
      (∃ n, Reply.ack n ∈ owedReplies inc'.agreed inc'.proto) ∨
      (row.ack_owed = true ∧ ∀ n, Reply.ack n ∈ owedReplies inc.agreed inc.proto →
        Reply.ack n ∈ owedReplies inc'.agreed inc'.proto)) :
    SynAckAckOwed row' inc' := by
  apply synAckAck_of_mono old (fun h => state ▸ h) (fun h => by rw [← una, ← iss]; exact h)
    owed (fun h => first ▸ h) (fun h => h.imp (fun hm => max.trans (hm.trans iss.symm)) ack)
  intro st hu past gone received flag
  have beforePast : row.send.max ≠ row.send.iss := fun same => past (max.trans (same.trans iss.symm))
  have beforeState := state.symm.trans received
  rcases ordinary beforeState beforePast flag with newDebt | ⟨before, kept⟩
  · exact newDebt
  · have initial : row.send.una = row.send.iss := una.symm.trans (hu.trans iss)
    obtain ⟨n, member⟩ := (old (state ▸ st) initial).2
      beforePast (first ▸ gone) beforeState before
    exact ⟨n, kept n member⟩

/-- A timer that keeps the reply queue cannot create an ordinary ACK while the
handshake is open. The native timer effect gives the only other possible source. -/
theorem synAckAck_of_timer {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynAckAckOwed row inc) (quiet : SynTimersQuiet row)
    (state : row'.state = row.state)
    (queue : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (ack : row.ack_owed = true → row'.ack_owed = true) (una : row'.send.una = row.send.una)
    (first : row'.send_cold.first_syn_ack = row.send_cold.first_syn_ack)
    (origin : row'.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) :
    SynAckAckOwed row' inc' :=
  synAckAck_of_step old state (fun member => queue ▸ member) max iss ack una first
    (fun received _ flag => .inr ⟨(origin flag).resolve_right
      (fun armed => armed (quiet (.inr received)).1), fun _ member => queue.symm ▸ member⟩)

/-- A row with no ECN reduction recorded (`EcnState::OFF`) and no first-segment
handoff pending (`start_sending`), on a log with no reduction. -/
theorem seatReads_of_zero {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.ecn.reduced_until = 0#u64)
    (handoff : row.retrans.first_handoff = .None) (hold : row.ecn.timer_hold = false)
    (log : lastReductionOffset inc.agreed (entries inc.log) = none)
    (cw : row.congestion.mss.val < row.congestion.cwnd.val) : SeatReads row inc := by
  have hc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  refine seatReads_of_lt ?_ handoff hold log cw
  rw [h, hc]
  simp

/-- Appending entries that record no reduction keeps a log with no reduction. -/
theorem lastReductionOffset_append_noRed {M : Type} (a : Agreed) (tr : List (Entry M)) :
    ∀ (es : List (Entry M)), lastReductionOffset a tr = none → (∀ e ∈ es, NoRedEntry e) →
      lastReductionOffset a (tr ++ es) = none := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro h _; rw [List.append_nil]; exact h
  | append_singleton es e ih =>
    intro h hq
    have h0 := ih h (fun x hx => hq x (List.mem_append_left _ hx))
    have he : NoRedEntry e := hq e (List.mem_append_right _ (List.mem_singleton_self e))
    rw [← List.append_assoc, lro_snoc_other a _ e he, h0]

/-- A step that keeps the state, the send sequence, the ECN reduction, the ISS
choice and the first-segment handoff, that keeps a window above one SMSS on a
row still to seat its ISS (`cw`), and that sets no ECN timer hold and records
no reduction where the old row had none (`rest`). -/
theorem seatReads_of_same_guarded {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SeatReads row inc)
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (reduced : row'.ecn.reduced_until = row.ecn.reduced_until)
    (isn : row'.isn = row.isn)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (cw : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → row.congestion.mss.val < row.congestion.cwnd.val →
      row'.congestion.mss.val < row'.congestion.cwnd.val)
    (rest : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → row.ecn.timer_hold = false →
      lastReductionOffset inc.agreed (entries inc.log) = none →
      row'.ecn.timer_hold = false ∧ lastReductionOffset inc'.agreed (entries inc'.log) = none) :
    SeatReads row' inc' := by
  intro st hm due
  rw [state] at st
  rw [max, iss] at hm
  rw [isn] at due
  rw [reduced, handoff]
  obtain ⟨h1, h2, h3, h4, h5⟩ := old st hm due
  obtain ⟨r3, r4⟩ := rest st hm due h3 h4
  exact ⟨h1, h2, r3, r4, cw st hm due h5⟩

/-- `seatReads_of_same_guarded` for a step that keeps a window above one SMSS on
every row. -/
theorem seatReads_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} (old : SeatReads row inc)
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (reduced : row'.ecn.reduced_until = row.ecn.reduced_until)
    (isn : row'.isn = row.isn)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (cw : row.congestion.mss.val < row.congestion.cwnd.val →
      row'.congestion.mss.val < row'.congestion.cwnd.val)
    (rest : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → row.ecn.timer_hold = false →
      lastReductionOffset inc.agreed (entries inc.log) = none →
      row'.ecn.timer_hold = false ∧ lastReductionOffset inc'.agreed (entries inc'.log) = none) :
    SeatReads row' inc' :=
  seatReads_of_same_guarded old state max iss reduced isn handoff (fun _ _ _ => cw) rest

/-- `seatReads_of_same_guarded` for a step that appends to the log entries that
record no reduction. -/
theorem seatReads_of_append_guarded {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SeatReads row inc)
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (reduced : row'.ecn.reduced_until = row.ecn.reduced_until)
    (isn : row'.isn = row.isn)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (cw : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → row.congestion.mss.val < row.congestion.cwnd.val →
      row'.congestion.mss.val < row'.congestion.cwnd.val)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (agreed : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → ∀ e ∈ es, NoRedEntry e) : SeatReads row' inc' :=
  seatReads_of_same_guarded old state max iss reduced isn handoff cw (fun st hm due h0 h => ⟨by rw [hold]; exact h0, by
    rw [agreed, log]; exact lastReductionOffset_append_noRed _ _ es h (quiet st hm due)⟩)

/-- `seatReads_of_same` for a step that appends to the log entries that record
no reduction. -/
theorem seatReads_of_append {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} (old : SeatReads row inc)
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (reduced : row'.ecn.reduced_until = row.ecn.reduced_until)
    (isn : row'.isn = row.isn)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (cw : row.congestion.mss.val < row.congestion.cwnd.val →
      row'.congestion.mss.val < row'.congestion.cwnd.val)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (agreed : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : (row.state = .SynSent ∨ row.state = .SynReceived) → row.send.max = row.send.iss →
      row.isn = .Due → ∀ e ∈ es, NoRedEntry e) : SeatReads row' inc' :=
  seatReads_of_append_guarded old state max iss reduced isn handoff (fun _ _ _ => cw) hold agreed
    es log quiet

/-- The handoff armed on the segment `prepare` just built: the row's ISS is
seated or its SYN has gone (`plan_row` seats an unsent ISS before planning), so
the new handoff is on no row still to seat its ISS. -/
theorem seatReads_of_armed {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (isn : row'.isn = row.isn)
    (seated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
      row.send.max ≠ row.send.iss) : SeatReads row' inc := by
  intro st hm due
  rw [state] at st
  rw [max, iss] at hm
  rw [isn] at due
  exact absurd hm (seated due st)

/-- A step that keeps the fields the clause reads. -/
theorem isnDuePassive_of_same {row row' : conn.Conn Bf Rn} (old : IsnDuePassive row)
    (state : row'.state = row.state)
    (max : row'.send.max = row.send.max) (iss : row'.send.iss = row.send.iss)
    (isn : row'.isn = row.isn) (opened : row'.opened = row.opened)
    (fromTw : row'.reopen.from_tw = row.reopen.from_tw) : IsnDuePassive row' := by
  intro st hm due
  rw [state] at st
  rw [max, iss] at hm
  rw [isn] at due
  rw [opened, fromTw]
  exact old st hm due

/-- The deadline `min (now + rto) FAR` of `now.saturating_add(rto)`, read as a value. -/
theorem rtoArmed_of_deadline_val {row : conn.Conn Bf Rn}
    (h : row.timers.retransmit.val = min (row.now.val + row.rtt.rto.val) seq.FAR.val) :
    RtoArmed row :=
  rtoArmed_of_deadline (fun far => by
    rw [far] at h
    rw [h]
    exact Nat.min_le_left _ _)

/-- A step that keeps the state, the hold, SND.UNA, SND.MAX, the retransmission
timer and the RTO, and does not move the clock back. -/
theorem rtoArmed_of_same {row row' : conn.Conn Bf Rn} (old : RtoArmed row)
    (state : row'.state = row.state)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (rto : row'.rtt.rto = row.rtt.rto)
    (clock : row.now.val ≤ row'.now.val) : RtoArmed row' :=
  rtoArmed_of_mono old state (fun h => by rw [← hold]; exact h)
    (fun h => by rw [una, max] at h; exact h)
    (rtoDisj_of_same retransmit rto clock)

/-- A step that keeps the agreed options and the state keeps `shift_off`. -/
theorem shiftOff_of_agreed {row row' : conn.Conn Bf Rn} (old : ShiftOff row)
    (state : row'.state = row.state) (agreed : row'.agreed = row.agreed) : ShiftOff row' :=
  shiftOff_of_same old state (by rw [agreed]) (by rw [agreed])

/-- A step that keeps the state, SND.UNA, ISS and the send buffer's length keeps
`closing_no_text`. -/
theorem closingNoText_of_same {row row' : conn.Conn Bf Rn} (old : ClosingNoText row)
    (state : row'.state = row.state) (una : row'.send.una = row.send.una)
    (iss : row'.send.iss = row.send.iss)
    (len : row'.send_buffer.len = row.send_buffer.len) : ClosingNoText row' :=
  closingNoText_of_mono old state una iss (by rw [len])

/-- A step that keeps the state, both MSS values, the recovery flag, the
previous loss end, the window and the kept FIN keeps `syn_recv_fresh`. -/
theorem synRecvFresh_of_same {row row' : conn.Conn Bf Rn} (old : SynRecvFresh row)
    (state : row'.state = row.state)
    (mss : row'.congestion.mss = row.congestion.mss)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (recoverIss : (row.isn ≠ conn.Isn.Due ∨ row.send.iss.val < row.send.max.val →
        row.congestion.recover = row.send.iss) →
      row'.isn ≠ conn.Isn.Due ∨ row'.send.iss.val < row'.send.max.val →
        row'.congestion.recover = row'.send.iss) :
    SynRecvFresh row' := by
  intro st
  have h := old (state ▸ st)
  exact ⟨by rw [mss, sendMss]; exact h.mss_eq, by rw [recovery]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [cwnd, mss]; exact h.iw_cap,
    by rw [earlyFin]; exact h.early_far, recoverIss h.recover_iss⟩

/-- A step that keeps the state, the congestion state, the agreed options, the
previous loss end and the kept FIN keeps `syn_recv_fresh`. -/
theorem synRecvFresh_of_kept {row row' : conn.Conn Bf Rn} (old : SynRecvFresh row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (agreed : row'.agreed = row.agreed)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (earlyFin : row'.recv_cold.early_fin = row.recv_cold.early_fin)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (isn : row'.isn = row.isn) :
    SynRecvFresh row' :=
  synRecvFresh_of_same old state (by rw [cong]) (by rw [agreed]) (by rw [cong]) prevLoss
    (by rw [cong]) earlyFin (fun h hd => by
      rw [isn, iss, smax] at hd; rw [cong, iss]; exact h hd)

/-- A step that keeps the state, the ISS, SND.MAX and the SYN,ACKs sent, and
leaves a window of at most one SMSS (the RTO of the SYN,ACK,
`congestion.timeout`). -/
theorem synRecvLost_of_le {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynRecvLost row inc) (state : row'.state = row.state)
    (iss : row'.send.iss = row.send.iss) (max : row'.send.max = row.send.max)
    (syns : (ourSyns inc'.proto).any (·.isSynAck) = (ourSyns inc.proto).any (·.isSynAck))
    (h : row'.state = .SynReceived →
      row'.congestion.cwnd.val ≤ row'.congestion.mss.val) : SynRecvLost row' inc' := by
  intro st
  refine ⟨fun ha => ?_, fun _ => h st⟩
  rw [iss, max]
  rw [syns] at ha
  exact (old (state ▸ st)).1 ha

/-- A step that keeps the state, the window, SMSS, SND.MAX and the
ISS, and whose log shows a lost SYN or a SYN,ACK sent only when the old one
did. -/
theorem synRecvLost_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynRecvLost row inc) (state : row'.state = row.state)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (mss : row'.congestion.mss = row.congestion.mss)
    (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max)
    (lost : synLost inc'.proto = synLost inc.proto)
    (syns : (ourSyns inc'.proto).any (·.isSynAck) = (ourSyns inc.proto).any (·.isSynAck)) :
    SynRecvLost row' inc' := by
  intro st
  have h0 := old (state ▸ st)
  refine ⟨fun ha => ?_, fun hl => ?_⟩
  · rw [iss, max]
    rw [syns] at ha
    exact h0.1 ha
  · rw [cwnd, mss]
    rw [lost] at hl
    exact h0.2 hl

/-- `synRecvLost_of_same` for a step that leaves the log's SYNs and received
segments as they were. -/
theorem synRecvLost_of_log {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : SynRecvLost row inc) (state : row'.state = row.state)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (mss : row'.congestion.mss = row.congestion.mss)
    (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) (hrx : rxs inc'.proto = rxs inc.proto) :
    SynRecvLost row' inc' :=
  synRecvLost_of_same old state cwnd mss iss max (synLost_congr hours hrx) (by rw [hours])

/-- A row that has sent no SYN,ACK and shows no lost SYN: the SYN-RECEIVED row
LISTEN's SYN and the TIME-WAIT reopen leave. -/
theorem synRecvLost_of_fresh {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (syns : (ourSyns inc.proto).any (·.isSynAck) = false) (lost : synLost inc.proto = false) :
    SynRecvLost row inc := by
  intro _
  refine ⟨fun ha => (by rw [syns] at ha; cases ha), fun hl => ?_⟩
  rw [lost] at hl
  cases hl

/-- A step that keeps the FIN, ISS and SND.MAX. -/
theorem finPastIss_of_same {row row' : conn.Conn Bf Rn} (old : FinPastIss row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (fin : row'.send.fin = row.send.fin) (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max) :
    FinPastIss row' :=
  finPastIss_of_le old four fin iss (by rw [max])

/-- A step that keeps the send state. -/
theorem finPastIss_of_send {row row' : conn.Conn Bf Rn} (old : FinPastIss row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (send : row'.send = row.send) : FinPastIss row' :=
  finPastIss_of_same old four (by rw [send]) (by rw [send]) (by rw [send])

/-! ## `iss_guard` -/

/-- A row outside SYN-SENT, SYN-RECEIVED, FIN-WAIT-1 and CLOSING. -/
theorem issGuard_of_state {row : conn.Conn Bf Rn} (h1 : row.state ≠ .SynSent)
    (h2 : row.state ≠ .SynReceived) (h3 : row.state ≠ .FinWait1) (h4 : row.state ≠ .Closing) :
    IssGuard row := by
  intro st
  rcases st with st | st | st | st
  exacts [absurd st h1, absurd st h2, absurd st h3, absurd st h4]

/-- A row past its ISS. -/
theorem issGuard_of_past {row : conn.Conn Bf Rn} (h : row.send.una ≠ row.send.iss) :
    IssGuard row :=
  fun _ hu => absurd hu h

/-- A row with no hold, the reduction marker at or past the data end, and, before the
SYN has gone, past ISS + 1. -/
theorem issGuard_of_marker {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (red : (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val)
    (wait : (row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing) → row.send.una = row.send.iss → row.send.max = row.send.iss →
      row.congestion.cwnd.val ≤ row.congestion.mss.val →
      (core.num.U64.saturating_add row.send.iss 1#u64).val ≤ row.ecn.reduced_until.val) :
    IssGuard row :=
  fun st hu => ⟨hold, fun _ => red, wait st hu⟩

/-- A row with something outstanding, no hold and the reduction marker at or past SND.MAX
(an RTO, `retransmit_timeout`: `reduced_until := SND.MAX`). -/
theorem issGuard_of_max {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (red : row.send.max.val ≤ row.ecn.reduced_until.val)
    (out : row.send.una.val < row.send.max.val) : IssGuard row :=
  issGuard_of_marker hold (Nat.le_trans (TcpLayerTier1.eceDataEnd_le_max row.send) red)
    (fun _ hu hm _ => absurd out (by rw [hu, hm]; exact Nat.lt_irrefl _))

/-- A row with no hold and the marker a waiting first segment's RTO writes
(`backoff_waiting_first`, its `syn` being SND.UNA = ISS). -/
theorem issGuard_of_waitingFirst {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (hru : row.ecn.reduced_until = TcpLayerTier1.waitingFirstReducedUntil row.send
      (decide (row.send.una = row.send.iss))) : IssGuard row := by
  intro _ hu
  refine ⟨hold, fun _ => ?_, fun hm _ => ?_⟩
  · rw [hru]
    exact Nat.le_trans (TcpLayerTier1.eceDataEnd_le_max row.send) (max_le_waitingFirst _ _)
  · rw [hru]
    unfold TcpLayerTier1.waitingFirstReducedUntil
    simp [hu, hm]

/-- A row with no hold and the initial window of a positive SMSS. -/
theorem issGuard_of_iw {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (pos : 0 < row.congestion.mss.val)
    (iw : row.congestion.cwnd.val = initialWindow row.congestion.mss.val) : IssGuard row :=
  fun _ _ => ⟨hold, fun h => absurd h (Nat.not_le.mpr (iw ▸ lt_initialWindow pos)),
    fun _ h => absurd h (Nat.not_le.mpr (iw ▸ lt_initialWindow pos))⟩

/-- A step that keeps the state, the send state, the ECN hold and marker and the
SMSS, and either keeps the window or restarts it at the initial window of a
positive SMSS (RFC 5681 section 4.1). -/
theorem issGuard_of_restart {row row' : conn.Conn Bf Rn} (old : IssGuard row) (pos : MssPos row)
    (hst : row'.state = row.state) (hsend : row'.send = row.send)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hru : row'.ecn.reduced_until = row.ecn.reduced_until)
    (hmss : row'.congestion.mss = row.congestion.mss)
    (hcw : row'.congestion.cwnd.val = row.congestion.cwnd.val ∨
      row'.congestion.cwnd.val = initialWindow row.congestion.mss.val) : IssGuard row' := by
  intro hs hu
  rw [hst] at hs
  rw [hsend] at hu
  obtain ⟨hold, cut, wait⟩ := old hs hu
  have hp : 0 < row.congestion.mss.val :=
    pos (by rcases hs with h1 | h1 | h1 | h1 <;> rw [h1] <;> exact trivial)
  refine ⟨hhold.trans hold, fun hle => ?_, fun hm hle => ?_⟩
  · rcases hcw with h | h
    · rw [hsend, hru]
      exact cut (by rw [← h, ← hmss]; exact hle)
    · exact absurd hle (Nat.not_le.mpr (by rw [h, hmss]; exact lt_initialWindow hp))
  · rcases hcw with h | h
    · rw [hsend, hru]
      exact wait (by rw [← hsend]; exact hm) (by rw [← h, ← hmss]; exact hle)
    · exact absurd hle (Nat.not_le.mpr (by rw [h, hmss]; exact lt_initialWindow hp))

/-- A row with no hold and a window above one SMSS. -/
theorem issGuard_of_wide {row : conn.Conn Bf Rn} (hold : row.ecn.timer_hold = false)
    (wide : row.congestion.mss.val < row.congestion.cwnd.val) : IssGuard row :=
  fun _ _ => ⟨hold, fun h => absurd h (Nat.not_le.mpr wide), fun _ h => absurd h (Nat.not_le.mpr wide)⟩

/-- A step that keeps what the clause reads. -/
theorem issGuard_of_same {row row' : conn.Conn Bf Rn} (old : IssGuard row)
    (state : row'.state = row.state) (una : row'.send.una = row.send.una)
    (iss : row'.send.iss = row.send.iss) (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (cong : row'.congestion = row.congestion) (max : row'.send.max = row.send.max)
    (fin : row'.send.fin = row.send.fin)
    (red : row'.ecn.reduced_until = row.ecn.reduced_until) : IssGuard row' := by
  intro st hu
  rw [state] at st
  rw [una, iss] at hu
  obtain ⟨h1, h2, h3⟩ := old st hu
  refine ⟨by rw [hold]; exact h1, fun hc => ?_, fun hm hc => ?_⟩
  · rw [cong] at hc
    rw [red, TcpLayerTier1.eceDataEnd_val_congr fin max]
    exact h2 hc
  · rw [cong] at hc
    rw [red, iss]
    exact h3 (by rw [← max, ← iss]; exact hm) hc

/-- A step that keeps what the clause reads, except that it clears the hold. -/
theorem issGuard_of_clear {row row' : conn.Conn Bf Rn} (old : IssGuard row)
    (state : row'.state = row.state) (una : row'.send.una = row.send.una)
    (iss : row'.send.iss = row.send.iss) (hold : row'.ecn.timer_hold = false)
    (cong : row'.congestion = row.congestion) (max : row'.send.max = row.send.max)
    (fin : row'.send.fin = row.send.fin)
    (red : row'.ecn.reduced_until = row.ecn.reduced_until) : IssGuard row' := by
  intro st hu
  rw [state] at st
  rw [una, iss] at hu
  refine ⟨hold, fun hc => ?_, fun hm hc => ?_⟩
  · rw [cong] at hc
    rw [red, TcpLayerTier1.eceDataEnd_val_congr fin max]
    exact (old st hu).2.1 hc
  · rw [cong] at hc
    rw [red, iss]
    exact (old st hu).2.2 (by rw [← max, ← iss]; exact hm) hc

/-- TIME-WAIT reads nothing of the clause. -/
theorem issGuard_of_tw {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) : IssGuard row :=
  issGuard_of_state (by rw [h]; exact conn.State.noConfusion) (by rw [h]; exact conn.State.noConfusion)
    (by rw [h]; exact conn.State.noConfusion) (by rw [h]; exact conn.State.noConfusion)

/-- A step that keeps the state, the congestion state and SND.UNA. -/
theorem fastUnaLe_of_same {row row' : conn.Conn Bf Rn} (old : FastUnaLe row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (una : row'.send.una = row.send.una) : FastUnaLe row' :=
  fastUnaLe_of_kept old state (by rw [cong]) (by rw [cong]) una

/-! ## `cwnd_floor` -/

/-- A row with ssthresh at least SMSS, cwnd too outside fast recovery or at the probe, and the
probe position not past SND.UNA. -/
theorem cwndFloor_of_bounds {row : conn.Conn Bf Rn}
    (ss : row.congestion.mss.val ≤ row.congestion.ssthresh.val)
    (cw : row.congestion.recovery ≠ .Fast ∨ row.retrans.probe_at = row.send.una →
      row.congestion.mss.val ≤ row.congestion.cwnd.val)
    (ord : row.retrans.probe_at = seq.FAR ∨
      row.send.iss.val < row.send.una.val ∧ row.retrans.probe_at.val ≤ row.send.una.val) :
    CwndFloor row :=
  fun _ => ⟨ss, cw, ord⟩

/-- A step that keeps SMSS, cwnd, ssthresh, the recovery phase, SND.UNA and the probe position. -/
theorem cwndFloor_of_kept {row row' : conn.Conn Bf Rn} (old : CwndFloor row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (mss : row'.congestion.mss = row.congestion.mss)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (ssthresh : row'.congestion.ssthresh = row.congestion.ssthresh)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (probe : row'.retrans.probe_at = row.retrans.probe_at) : CwndFloor row' := by
  intro h
  rw [mss, cwnd, ssthresh, recovery, una, iss, probe]
  exact old (four h)

/-- A step that keeps the state, the congestion state, SND.UNA and the probe position. -/
theorem cwndFloor_of_same {row row' : conn.Conn Bf Rn} (old : CwndFloor row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (probe : row'.retrans.probe_at = row.retrans.probe_at) : CwndFloor row' :=
  cwndFloor_of_kept old (fun h => state ▸ h) (by rw [cong]) (by rw [cong]) (by rw [cong])
    (by rw [cong]) una iss probe

/-- A step that keeps the state's four-tuple, the recovery phase, SND.UNA, SND.NXT, SND.MAX,
the resend owed, `rxt` and `timer_resent`. -/
theorem timeoutResendCursor_of_kept {row row' : conn.Conn Bf Rn} (old : TimeoutResendCursor row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (una : row'.send.una = row.send.una) (next : row'.send.next = row.send.next)
    (max : row'.send.max = row.send.max)
    (iss : row'.send.iss = row.send.iss)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (rxt : row'.send_cold.rxt = row.send_cold.rxt)
    (resentRun : row'.send_cold.timer_resent = row.send_cold.timer_resent) :
    TimeoutResendCursor row' := by
  intro hf t
  rw [recovery] at t
  rw [una, next, max, iss, show row'.resend = row.resend from resend, rxt, resentRun]
  exact old (four hf) t

/-- A step that keeps the state, the congestion state, the send sequence, the resend owed,
`rxt` and `timer_resent`. -/
theorem timeoutResendCursor_of_same {row row' : conn.Conn Bf Rn} (old : TimeoutResendCursor row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (send : row'.send = row.send) (resend : row'.incarnation.resend = row.incarnation.resend)
    (rxt : row'.send_cold.rxt = row.send_cold.rxt)
    (resentRun : row'.send_cold.timer_resent = row.send_cold.timer_resent) :
    TimeoutResendCursor row' :=
  timeoutResendCursor_of_kept old (fun f => state ▸ f) (by rw [cong]) (by rw [send])
    (by rw [send]) (by rw [send]) (by rw [send]) resend rxt resentRun

/-- Before our SYN is acknowledged a row in timeout recovery owes no resend, so a step that keeps the resend
owed gives the cursor, with SND.NXT at the SYN or past it while below SND.MAX. -/
theorem timeoutResendCursor_of_unacked {row row' : conn.Conn Bf Rn} (old : TimeoutResendCursor row)
    (four : HasFourTuple row.state) (unacked : row.send.una = row.send.iss) (unacked' : row'.send.una = row'.send.iss)
    (resend : row'.incarnation.resend = row.incarnation.resend)
    (recovery : row'.congestion.recovery = .Timeout → row.congestion.recovery = .Timeout)
    (next : row'.send.next.val < row'.send.max.val → row'.send.next.val ≤ row'.send.una.val + 1) :
    TimeoutResendCursor row' :=
  fun _ t => ⟨.inl (resend.trans ((old four (recovery t)).1.resolve_right fun first => first.2.2 unacked)),
    fun acked => absurd unacked' acked, fun below => (next below).trans (Nat.le_max_left _ _)⟩

/-- A step that keeps the state, the Agreed, the congestion state and `reduced_until`. -/
theorem fastRecoverLtRu_of_same {row row' : conn.Conn Bf Rn} (old : FastRecoverLtRu row)
    (state : row'.state = row.state) (agreed : row'.agreed = row.agreed)
    (cong : row'.congestion = row.congestion)
    (ru : row'.ecn.reduced_until = row.ecn.reduced_until) : FastRecoverLtRu row' :=
  fastRecoverLtRu_of_kept old state (by rw [agreed]) (by rw [cong]) (by rw [cong]) ru

/-- A step that keeps the state and the congestion state. -/
theorem cwndLeLargest_of_same {row row' : conn.Conn Bf Rn} (old : CwndLeLargest row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion) :
    CwndLeLargest row' :=
  cwndLeLargest_of_kept old state (by rw [cong]) (by rw [cong])

/-- A step that keeps the state, SND.UNA, ISS, both MSS values, the
recovery flag, the previous loss end and the window, and whose log shows a lost
SYN or a SYN,ACK sent only when the old one did. -/
theorem fw1SynCong_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (state : row'.state = row.state)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (mss : row'.congestion.mss = row.congestion.mss)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (lost : synLost inc'.proto = synLost inc.proto) :
    Fw1SynCong row' inc' := by
  intro st hu
  obtain ⟨h, hl⟩ := old (by rw [← state]; exact st) (by rw [← una, ← iss]; exact hu)
  refine ⟨⟨by rw [mss, sendMss]; exact h.mss_eq, by rw [recovery]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [cwnd, mss]; exact h.iw_cap⟩, fun l => ?_⟩
  rw [cwnd, mss]
  rw [lost] at l
  exact hl l

/-- `fw1SynCong_of_same` for a step that keeps the congestion state and whose
log keeps its SYNs and received segments. -/
theorem fw1SynCong_of_kept {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (state : row'.state = row.state)
    (cong : row'.congestion = row.congestion)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) (hrx : rxs inc'.proto = rxs inc.proto) :
    Fw1SynCong row' inc' :=
  fw1SynCong_of_same old state una iss (by rw [cong]) sendMss (by rw [cong]) prevLoss
    (by rw [cong]) (synLost_congr hours hrx)

/-- A step that keeps the state, SND.UNA, ISS, SND.NXT, SMSS, the send MSS, the
recovery flag and the previous loss end, does not raise the window, and leaves
it at most one SMSS when it was (the ECN-Echo cut of `handle_ece`, RFC 3168
section 6.1.2), with the log's SYNs and received segments kept. -/
theorem fw1SynCong_of_cut {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : Fw1SynCong row inc) (state : row'.state = row.state)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss)
    (mss : row'.congestion.mss = row.congestion.mss)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (cwnd : row'.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (small : row.congestion.cwnd.val ≤ row.congestion.mss.val →
      row'.congestion.cwnd.val ≤ row'.congestion.mss.val)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) (hrx : rxs inc'.proto = rxs inc.proto) :
    Fw1SynCong row' inc' := by
  intro st hu
  obtain ⟨h, hl⟩ := old (by rw [← state]; exact st) (by rw [← una, ← iss]; exact hu)
  refine ⟨⟨by rw [mss, sendMss]; exact h.mss_eq, by rw [recovery]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [mss]; exact Nat.le_trans cwnd h.iw_cap⟩,
    fun l => small (hl ?_)⟩
  rw [synLost_congr hours hrx] at l
  exact l

/-- CLOSE in SYN-RECEIVED: the FIN-WAIT-1 row keeps the congestion state and the
log's SYNs of the SYN-RECEIVED row, which reads `syn_recv_fresh` and
`syn_recv_lost`. -/
theorem fw1SynCong_of_synRecv {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (fresh : SynRecvFresh row) (lost : SynRecvLost row inc) (st0 : row.state = .SynReceived)
    (cong : row'.congestion = row.congestion)
    (sendMss : row'.agreed.send_mss = row.agreed.send_mss)
    (prevLoss : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (hours : ourSyns inc'.proto = ourSyns inc.proto) (hrx : rxs inc'.proto = rxs inc.proto) :
    Fw1SynCong row' inc' := by
  intro _ _
  have h := fresh st0
  have hl := (lost st0).2
  refine ⟨⟨by rw [cong, sendMss]; exact h.mss_eq, by rw [cong]; exact h.not_fast,
    by rw [prevLoss]; exact h.prev_loss_zero, by rw [cong]; exact h.iw_cap⟩, fun l => ?_⟩
  rw [cong]
  rw [synLost_congr hours hrx] at l
  exact hl l

/-- A step that keeps the state, the marker, the scaling flag and the send
shift, and whose log keeps the crossing's log facts. -/
theorem awaitedOpen_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : AwaitedOpen row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (scaling : row'.agreed.scaling = row.agreed.scaling)
    (shift : row'.agreed.send_shift = row.agreed.send_shift)
    (keep : AwaitedLogOk inc.proto → AwaitedLogOk inc'.proto) : AwaitedOpen row' inc' := by
  intro st aw
  obtain ⟨hlog, hshift⟩ := old (state ▸ st) (marker ▸ aw)
  refine ⟨keep hlog, fun off => ?_⟩
  rw [shift]
  exact hshift (scaling ▸ off)

/-- A step that keeps the state, the peer's FIN and the delayed-ACK timer and
does not clear the ACK owed keeps `fin_ack_owed`. -/
theorem finAckOwed_of_same {row row' : conn.Conn Bf Rn} (old : FinAckOwed row)
    (state : row'.state = row.state)
    (fin : row'.recv.fin = row.recv.fin) (ack : row'.timers.ack = row.timers.ack)
    (owed : row.ack_owed = true → row'.ack_owed = true) : FinAckOwed row' := by
  intro four ntw
  exact finAckOwed_of_mono old (by rw [← state]; exact four) (fun h => ntw (state.trans h)) fin ack
    owed four ntw

/-! ## `challenge_sync` -/

/-- `challenge_sync` after log entries are appended, for a row that keeps its state
and challenge window and whose clock does not go back. -/
theorem challengeSync_of_append {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {M : Type}
    {a : TcpProtoSpec.Agreed} {tr es : List (TcpProtoSpec.Entry M)}
    (old : HasFourTuple row.state →
      row.challenge.window_ms.val ≤ row.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) a tr
          row.challenge.window_ms.val)
    (state : row'.state = row.state) (clock : row.now.val ≤ row'.now.val)
    (same : row'.challenge = row.challenge) :
    HasFourTuple row'.state →
      row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) a (tr ++ es)
          row'.challenge.window_ms.val := by
  intro four
  rw [state] at four
  obtain ⟨window, count⟩ := old four
  rw [same]
  exact ⟨Nat.le_trans window clock, fun rb key =>
    Nat.le_trans (count rb key) (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ es _)⟩

/-! ## `awaited_fresh` -/

theorem awaitedFresh_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : AwaitedFresh row inc := fun st => absurd st h

/-- A step that keeps the state, the marker, the Timestamps option and offer,
Last.ACK.sent, RCV.NXT, IRS and the timestamp byte count, does not move the
clock back, and keeps what the log says of data sent, timestamp state and our
SYNs. -/
theorem awaitedFresh_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : AwaitedFresh row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (stamps : row'.agreed.stamps = row.agreed.stamps)
    (offer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (lastAck : row'.last_ack_sent = row.last_ack_sent)
    (recvNext : row'.recv.next = row.recv.next) (recvIrs : row'.recv.irs = row.recv.irs)
    (tsBytes : row'.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (tsBytesAt : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (clock : row.now.val ≤ row'.now.val)
    (passive : passiveOpen inc'.proto = passiveOpen inc.proto)
    (bytes : ∀ t, bytesSent inc'.proto t = bytesSent inc.proto t)
    (ts : tsState inc'.agreed inc'.proto = tsState inc.agreed inc.proto)
    (ours : ourSyns inc'.proto = ourSyns inc.proto) : AwaitedFresh row' inc' := by
  intro st act aw off on
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := old (state ▸ st) (passive ▸ act) (marker ▸ aw)
    (stamps ▸ off) (offer ▸ on)
  refine ⟨by rw [lastAck, recvNext]; exact h1, by rw [recvNext, recvIrs]; exact h2,
    fun t => by rw [bytes]; exact h3 t, by rw [tsBytes]; exact h4, ?_, by rw [ts]; exact h6,
    by rw [ours]; exact h7⟩
  rw [tsBytesAt]; omega

/-- A step that keeps the state, the marker, the open's side, the owed ECN-Echo
and whether the log sent ECT. -/
theorem awaitedQuiet_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : AwaitedQuiet row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (passive : passiveOpen inc'.proto = passiveOpen inc.proto)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed)
    (ect : ectEver inc'.proto = ectEver inc.proto) : AwaitedQuiet row' inc' := by
  intro st
  obtain ⟨noEct, noEcho⟩ := old (state ▸ st)
  exact ⟨ect.trans noEct, fun act aw => ece.trans (noEcho (passive ▸ act) (marker ▸ aw))⟩

end

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.synAckAck_of_mono
#print axioms TcpLayerTopRowReads.synAckAck_of_timer
#print axioms TcpLayerTopRowReads.synAckAck_of_step
#print axioms TcpLayerTopRowReads.seatReads_of_same
#print axioms TcpLayerTopRowReads.seatReads_of_armed
#print axioms TcpLayerTopRowReads.isnDuePassive_of_same
#print axioms TcpLayerTopRowReads.synRecvFresh_of_same
#print axioms TcpLayerTopRowReads.synRecvFresh_of_kept
#print axioms TcpLayerTopRowReads.rtoArmed_of_same
#print axioms TcpLayerTopRowReads.rtoArmed_of_deadline_val
#print axioms TcpLayerTopRowReads.awaitedOpen_of_same
#print axioms TcpLayerTopRowReads.awaitedFresh_of_same
#print axioms TcpLayerTopRowReads.finAckOwed_of_same
#print axioms TcpLayerTopRowReads.synUnseen_of_probe_false
#print axioms TcpLayerTopRowReads.synUnseen_of_same
#print axioms TcpLayerTopRowReads.closingNoText_of_same
