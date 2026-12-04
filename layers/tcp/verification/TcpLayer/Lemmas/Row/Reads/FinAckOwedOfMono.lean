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
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowReads

/-- An actively opened SYN-RECEIVED row awaiting the crossing SYN,ACK whose SYN
offered Timestamps that the peer's SYN left off (so they are off on the row):
Last.ACK.sent = RCV.NXT = IRS + 1 (the crossing SYN's text is not taken, RFC
9293 section 3.10.7.3), no data sent, the timestamp byte count of the send
side unset, no timestamp state on the log (RFC 7323 section 3.2: the peer's
SYN had no TSopt), and some SYN of ours carried the TSopt: our initial SYN.
Not every SYN of ours: the SYN,ACKs we sent carry no TSopt, since a SYN,ACK
carries one only if the SYN it answers did (RFC 7323 section 3.2). -/
def AwaitedFresh {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → passiveOpen inc.proto = false →
    row.incarnation.send_cold.crossing = .Awaited →
    row.agreed.stamps = .Off → TcpLayerUser.connSynTimestampOffer row = true →
    row.last_ack_sent = row.recv.next ∧ row.recv.next.val = row.recv.irs.val + 1 ∧
    (∀ t, bytesSent inc.proto t = 0) ∧ row.send_cold.ts_bytes.val < 2147483648 ∧
    row.send_cold.ts_bytes_at.val ≤ row.now.val ∧ tsState inc.agreed inc.proto = none ∧
    (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true

/-- A CLOSING or TIME-WAIT row holds no out-of-order runs: `arrive_fin` clears them when it takes
the peer's FIN (RFC 9293 section 3.10.7.4, eighth check), CLOSING and TIME-WAIT take no text
(seventh check: the FIN has been received), and the ACK of our FIN moves CLOSING to TIME-WAIT
without touching them. So no segment of such a row carries SACK blocks (`sack_blocks_cap`). -/
def ClosingTwEarly {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .Closing ∨ row.state = .TimeWait → row.early.len = 0#usize

/-- RFC 5681 section 3.1: "if the SYN or SYN/ACK is lost, the initial window
used by a sender after a correctly transmitted SYN MUST be one segment". A
SYN-RECEIVED row whose log shows a lost SYN or SYN,ACK (`synLost`) has a
window of at most one SMSS, and so has a row about to send its SYN,ACK again
(SND.NXT = ISS with a SYN,ACK already sent): a SYN,ACK goes only at SND.NXT =
ISS (`plan_syn_received`), and after the first one only the RTO of the
SYN,ACK pulls SND.NXT back to ISS, setting the window to one SMSS
(`congestion.timeout`). A crossing SYN on a SYN-SENT row whose SYN was resent
opens the window at one SMSS (`agree`, `RowRecovery.syn_resent_timeout`).
A SYN,ACK sent has moved SND.MAX past the ISS. -/
def SynRecvLost {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived →
    ((ourSyns inc.proto).any (·.isSynAck) = true → row.send.iss.val < row.send.max.val) ∧
    ((synLost inc.proto = true ∨
      (row.send.next = row.send.iss ∧ (ourSyns inc.proto).any (·.isSynAck) = true)) →
      row.congestion.cwnd.val ≤ row.congestion.mss.val)

/-- A FIN-WAIT-1 or CLOSING row whose SYN is unacknowledged (SND.UNA = ISS, a CLOSE in
SYN-RECEIVED, then the peer's FIN) keeps the congestion state of SYN-RECEIVED (`SynUnackedCong`) and,
when its log shows a lost SYN or SYN,ACK or it is about to send its SYN,ACK
again, a window of one SMSS (RFC 5681 section 3.1, as `SynRecvLost`). CLOSE
leaves the congestion state; a duplicate ACK needs SND.UNA > ISS (`arrive.rs`,
RFC 5681 section 2), so fast recovery does not start and no previous loss window
opens; the RTO sets one SMSS; a Packet Too Big lowers SMSS and the window
together (`lowered_before_data` at SND.UNA = ISS, `icmp.rs`). -/
def Fw1SynCong {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  (row.state = .FinWait1 ∨ row.state = .Closing) → row.send.una = row.send.iss →
    SynUnackedCong row ∧
    ((synLost inc.proto = true ∨
      (row.send.next = row.send.iss ∧ (ourSyns inc.proto).any (·.isSynAck) = true)) →
      row.congestion.cwnd.val ≤ row.congestion.mss.val)

/-- In SYN-RECEIVED, FIN-WAIT-1 and CLOSING with our SYN unacknowledged
(SND.UNA = ISS), a <SYN,ACK> the log owes on a row whose SYN has gone is owed
with an ACK. The arrivals that demand a <SYN,ACK>
are LISTEN's SYN and the reopen SYN, which leave SND.MAX = ISS
(`start_sending`), and SYN-SENT's crossing SYN, which sets `ack_owed` (RFC 9293
section 3.10.7.3, fourth check). The first segment sent after the demand
answers it (`owedStep`), and every `ack_owed := false` either sends a segment
or leaves the four-tuple states (`to_listen`, `close_row`). -/
def SynAckAckOwed {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  SynUnackedState row.state → row.send.una = row.send.iss →
    Reply.synAck ∈ owedReplies inc.agreed inc.proto →
    row.send.max = row.send.iss ∨ row.ack_owed = true

/-- The first <SYN,ACK> after a crossing SYN (`send_cold.first_syn_ack`, which `plan_row` exempts
from R2: RFC 9293 section 3.10.7.3, R2 counts transmissions of the same segment). In SYN-RECEIVED,
FIN-WAIT-1 and CLOSING with our SYN gone and unacknowledged (ISS = SND.UNA < SND.MAX), a
<SYN,ACK> the log owes answers the crossing SYN taken in SYN-SENT (the only arrival that demands
one after our SYN went), so the row has it `Owed`; and while it is `Owed` the row is past
SYN-SENT, and in those states with our SYN unacknowledged no <SYN,ACK> of ours has gone. The
crossing SYN sets it (`arrive_syn_sent`), any segment sent answers the owed <SYN,ACK>
(`owedStep`), a sent <SYN,ACK> clears it (`Conn::sent`), and every new incarnation starts with it
`Gone` (`start_sending`). -/
def FirstSynAckOwed {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
    (SynUnackedState row.state → row.send.una = row.send.iss →
      row.send.iss.val < row.send.max.val → Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      row.send_cold.first_syn_ack = conn.FirstSynAck.Owed) ∧
    (row.send_cold.first_syn_ack = conn.FirstSynAck.Owed → row.state ≠ .SynSent ∧
      (SynUnackedState row.state → row.send.una = row.send.iss →
        (ourSyns inc.proto).any (·.isSynAck) = false))

/-- The values read when choosing the ISS for an unsent SYN. The first handoff
can be armed only after the ISS is seated. A timeout on the deferred SYN can
then record an ECN reduction at the SYN's sequence position. While the ISS is
still to be seated no segment has gone out, so no retransmission timer has run,
no loss was detected and no ECN-Echo was processed: no ECN timer hold is set
(`handle_ece` sets it, src/arrive.rs) and the log `inc` holds no reduction
(RFC 3168 section 6.1.2; `lastReductionOffset = none`). -/
def SeatReads {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  (row.state = .SynSent ∨ row.state = .SynReceived) →
    row.send.max = row.send.iss →
    row.isn = .Due →
    row.ecn.reduced_until.val < seq.CYCLE.val ∧ row.retrans.first_handoff = .None ∧
      row.ecn.timer_hold = false ∧ lastReductionOffset inc.agreed (entries inc.log) = none ∧
        row.congestion.mss.val < row.congestion.cwnd.val

/-- A SYN-RECEIVED row whose ISS is still to be chosen (`isn = Due`, its first
SYN not sent) was opened passively: by `accept_syn` (`opened = Passive`) or by
the TIME-WAIT reopen (`from_tw`), so its peer SYN is passive
(`RowMatchesInc.syn_recv_passive`). `start_sending` sets `Due` (`accept_syn`,
the reopen, and connect, in SYN-SENT); a SYN-SENT row seats its ISS before it
takes a bare SYN (lib.rs `seat_syn_iss` before `arrive_syn_sent`), so an
actively opened SYN-RECEIVED row is never `Due`. -/
def IsnDuePassive {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived →
    row.send.max = row.send.iss →
    row.isn = .Due →
    row.opened = conn.Opened.Passive ∨ row.reopen.from_tw = true

/-- While our SYN is unacknowledged (SND.UNA = ISS, in SYN-SENT, SYN-RECEIVED,
FIN-WAIT-1 or CLOSING) no ECN timer hold is set, and a window of at most one SMSS
has its reduction marker at the data end. `handle_ece` (arrive.rs) runs before
`advance_una` and sets the hold only when cwnd <= SMSS and the data end passes
`reduced_until`; an RTO that cuts cwnd to one SMSS sets `reduced_until := SND.MAX`
(`retransmit_timeout`, output.rs), `backoff_waiting_first` sets it to ISS + 1 or
SND.MAX, an ECE cut sets it to the data end, `lowered_before_data` keeps cwnd above
SMSS when it was, and no data goes before the SYN is acknowledged. Before the
SYN has gone (SND.UNA = SND.MAX = ISS) a window of at most one SMSS has its marker
past the SYN, at ISS + 1: only `backoff_waiting_first` writes the marker then (ISS + 1,
its `syn` being SND.UNA = ISS), the full RTO and every ACK need something sent, and a
crossing SYN that opens the window at one SMSS follows such a timeout. -/
def IssGuard {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
      row.state = .Closing) →
    row.send.una = row.send.iss →
    row.ecn.timer_hold = false ∧
      (row.congestion.cwnd.val ≤ row.congestion.mss.val →
        (TcpLayerTier1.eceDataEnd row.send).val ≤ row.ecn.reduced_until.val) ∧
      (row.send.max = row.send.iss → row.congestion.cwnd.val ≤ row.congestion.mss.val →
        (core.num.U64.saturating_add row.send.iss 1#u64).val ≤ row.ecn.reduced_until.val)

/-- ssthresh is at least one SMSS, and so is cwnd outside fast recovery (RFC 3168 section
6.1.2: "the value of the congestion window is bounded below by a value of one MSS"; RFC 5681
section 3.1 equation 4: ssthresh = max(FlightSize / 2, 2 * SMSS)). cwnd starts at the initial
window or one SMSS, a timeout sets it to SMSS, growth only raises it, an ECN-Echo cut takes it
to at least SMSS (`handle_ece`), and every exit from fast recovery leaves it at ssthresh or at
least SMSS (`recovery_ack`, the ECN-Echo full-ACK exit); ssthresh is set to at least 2 SMSS
(`loss_threshold`, `cubic_ssthresh`) or lowered only to such a value or to cwnd outside fast
recovery; a path MTU cut only lowers SMSS. In fast recovery cwnd may deflate below SMSS
(RFC 6582 section 3.2 step 3), but not while SND.UNA is still where a persist probe went before
fast recovery began (`probe_at`, set only with nothing outstanding): no partial ACK has come, so
cwnd is still at least the window fast recovery began with, and a timeout of that probe alone,
which ends fast recovery keeping cwnd, leaves it at least SMSS. A probe goes only once our SYN is
acknowledged (no text before), so until then the position is unset (`FAR`). -/
def CwndFloor {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state →
    row.congestion.mss.val ≤ row.congestion.ssthresh.val ∧
    (row.congestion.recovery ≠ .Fast ∨ row.retrans.probe_at = row.send.una →
      row.congestion.mss.val ≤ row.congestion.cwnd.val) ∧
    (row.retrans.probe_at = seq.FAR ∨
      row.send.iss.val < row.send.una.val ∧ row.retrans.probe_at.val ≤ row.send.una.val)

section
variable {Bf Rn : Type}

/-- A step that keeps the state and the projected log. -/
theorem synackHead_of_log {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc)
    (state : row'.state = row.state) (agreed : inc'.agreed = inc.agreed)
    (proto : inc'.proto = inc.proto) :
    HasFourTuple row'.state → row'.state ≠ .TimeWait →
      TcpLayerTopRowSynUnacked.SynAckOwedHead inc' :=
  fun four ntw =>
    TcpLayerTopRowSynUnacked.owedHead_of_log (old (state ▸ four) (state ▸ ntw)) agreed proto

/-! ## `synack_ack` and `seat_reads` -/

/-- A row outside SYN-RECEIVED, FIN-WAIT-1 and CLOSING. -/
theorem synAckAck_of_state {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ SynUnackedState row.state) : SynAckAckOwed row inc := fun st => absurd st h

/-- A row whose SYN has been acknowledged. -/
theorem synAckAck_of_acked {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.una ≠ row.send.iss) : SynAckAckOwed row inc := fun _ hu => absurd hu h

/-- A row whose SYN has not gone (`start_sending`: LISTEN's SYN, the reopen SYN). -/
theorem synAckAck_of_max {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max = row.send.iss) : SynAckAckOwed row inc := fun _ _ _ => Or.inl h

/-- A row that owes an ACK (the crossing SYN). -/
theorem synAckAck_of_ack {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.ack_owed = true) : SynAckAckOwed row inc := fun _ _ _ => Or.inr h

theorem seatReads_of_lt {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.ecn.reduced_until.val < seq.CYCLE.val)
    (handoff : row.retrans.first_handoff = .None) (hold : row.ecn.timer_hold = false)
    (log : lastReductionOffset inc.agreed (entries inc.log) = none)
    (cw : row.congestion.mss.val < row.congestion.cwnd.val) : SeatReads row inc :=
  fun _ _ _ => ⟨h, handoff, hold, log, cw⟩

theorem seatReads_of_tw {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.state = .TimeWait) :
    SeatReads row inc := fun st => by rcases st with st | st <;> rw [st] at h <;> cases h

theorem seatReads_of_sent {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.send.max ≠ row.send.iss) :
    SeatReads row inc := fun _ hm => absurd hm h

theorem seatReads_of_state {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) : SeatReads row inc := by
  intro st _
  rcases st with st | st
  · exact absurd st h.1
  · exact absurd st h.2

/-! ## `syn_recv_unheld` -/

theorem synRecvUnheld_of_state {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    SynRecvUnheld row := fun st => absurd st h

/-- A step that keeps the state and the hold. -/
theorem synRecvUnheld_of_same {row row' : conn.Conn Bf Rn} (old : SynRecvUnheld row)
    (state : row'.state = row.state) (hold : row'.ecn.timer_hold = row.ecn.timer_hold) :
    SynRecvUnheld row' := fun st => by
  rw [hold]; exact old (state ▸ st)

/-! ## `syn_timers_quiet` -/

theorem synTimersQuiet_of_state {row : conn.Conn Bf Rn}
    (h : row.state ≠ .SynSent ∧ row.state ≠ .SynReceived) : SynTimersQuiet row :=
  fun st => by rcases st with st | st; exact absurd st h.1; exact absurd st h.2

theorem synTimersQuiet_of_vals {row : conn.Conn Bf Rn} (ack : row.timers.ack = seq.FAR)
    (persist : row.timers.persist = seq.FAR) (probes : row.probes_unanswered = 0#u8) :
    SynTimersQuiet row := fun _ => ⟨ack, persist, probes⟩

/-- A step that keeps the state, the delayed-ACK and persist deadlines and the probes. -/
theorem synTimersQuiet_of_same {row row' : conn.Conn Bf Rn} (old : SynTimersQuiet row)
    (state : row'.state = row.state) (ack : row'.timers.ack = row.timers.ack)
    (persist : row'.timers.persist = row.timers.persist)
    (probes : row'.probes_unanswered = row.probes_unanswered) : SynTimersQuiet row' := fun st => by
  rw [ack, persist, probes]; exact old (state ▸ st)

/-! ## `isn_due_passive` -/

theorem isnDuePassive_of_tw {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) :
    IsnDuePassive row := fun st => by rw [st] at h; cases h

theorem isnDuePassive_of_sent {row : conn.Conn Bf Rn} (h : row.send.max ≠ row.send.iss) :
    IsnDuePassive row := fun _ hm => absurd hm h

theorem isnDuePassive_of_state {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    IsnDuePassive row := fun st => absurd st h

/-- A row whose ISS is seated. -/
theorem isnDuePassive_of_seated {row : conn.Conn Bf Rn} (h : row.isn = .Seated) :
    IsnDuePassive row := fun _ _ due => by rw [h] at due; cases due

/-- A passively opened row. -/
theorem isnDuePassive_of_passive {row : conn.Conn Bf Rn} (h : row.opened = conn.Opened.Passive) :
    IsnDuePassive row := fun _ _ _ => Or.inl h

/-- A row reopened from TIME-WAIT. -/
theorem isnDuePassive_of_reopened {row : conn.Conn Bf Rn} (h : row.reopen.from_tw = true) :
    IsnDuePassive row := fun _ _ _ => Or.inr h

/-- A row with nothing outstanding: SND.MAX ≤ SND.UNA. -/
theorem rtoArmed_of_idle {row : conn.Conn Bf Rn}
    (h : row.send.max.val ≤ row.send.una.val) : RtoArmed row :=
  fun _ _ lt => absurd (Nat.lt_of_lt_of_le lt h) (Nat.lt_irrefl _)

/-- A row with SND.UNA = SND.MAX. -/
theorem rtoArmed_of_una_eq_max {row : conn.Conn Bf Rn}
    (h : row.send.una = row.send.max) : RtoArmed row :=
  rtoArmed_of_idle (Nat.le_of_eq (congrArg UScalar.val h.symm))

/-- A row whose retransmission deadline is `now.saturating_add(rto)`: the timer
is armed, or it saturated at FAR with FAR ≤ now + rto. -/
theorem rtoArmed_of_deadline {row : conn.Conn Bf Rn}
    (h : row.timers.retransmit = seq.FAR → seq.FAR.val ≤ row.now.val + row.rtt.rto.val) :
    RtoArmed row := fun _ _ _ => by
  by_cases far : row.timers.retransmit = seq.FAR
  · exact Or.inr ((h far).trans (Nat.add_le_add_left (Nat.le_max_right _ _) _))
  · exact Or.inl far

/-- A step that keeps the state, holds the timer only where the old row held it,
has data outstanding only where the old row had, and keeps the disjunct. -/
theorem rtoArmed_of_mono {row row' : conn.Conn Bf Rn} (old : RtoArmed row)
    (state : row'.state = row.state)
    (hold : row'.ecn.timer_hold = false → row.ecn.timer_hold = false)
    (out : row'.send.una.val < row'.send.max.val → row.send.una.val < row.send.max.val)
    (keep : (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) →
      row'.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ row'.now.val + max 1000 row'.rtt.rto.val) : RtoArmed row' :=
  fun four h lt => keep (old (state ▸ four) (hold h) (out lt))

/-- A step that keeps the state, the scaling flag and the send shift keeps
`shift_off`. -/
theorem shiftOff_of_same {row row' : conn.Conn Bf Rn} (old : ShiftOff row)
    (state : row'.state = row.state)
    (scaling : row'.agreed.scaling = row.agreed.scaling)
    (shift : row'.agreed.send_shift = row.agreed.send_shift) : ShiftOff row' := by
  intro f ns off
  rw [shift]
  rw [state] at f ns
  exact old f ns (scaling.symm.trans off)

/-- A step that keeps the state, SND.UNA and ISS and does not grow the send
buffer keeps `closing_no_text`. -/
theorem closingNoText_of_mono {row row' : conn.Conn Bf Rn} (old : ClosingNoText row)
    (state : row'.state = row.state) (una : row'.send.una = row.send.una)
    (iss : row'.send.iss = row.send.iss)
    (len : row'.send_buffer.len.val ≤ row.send_buffer.len.val) : ClosingNoText row' := by
  intro st hu
  have h := old (state ▸ st) (by rw [← una, ← iss]; exact hu)
  have h0 : row.send_buffer.len.val = 0 := by rw [h]; rfl
  exact UScalar.eq_of_val_eq (show row'.send_buffer.len.val = 0 by omega)

/-- A congestion state whose cwnd is at most the initial window of an SMSS of at
most 65535 octets and whose ssthresh is at most the largest window. -/
theorem cwndLeLargest_of_iw {row : conn.Conn Bf Rn}
    (cw : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val)
    (mss : row.congestion.mss.val ≤ 65535) (ss : row.congestion.ssthresh.val ≤ 1073725440) :
    CwndLeLargest row := by
  intro _
  have := initialWindow_le_four row.congestion.mss.val
  exact ⟨by omega, ss⟩

theorem synRecvLost_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : SynRecvLost row inc := fun st => absurd st h

/-- A step that keeps the state and `recv.fin`. -/
theorem recvFinState_of_same {row row' : conn.Conn Bf Rn} (old : RecvFinState row)
    (state : row'.state = row.state) (fin : row'.recv.fin = row.recv.fin) :
    RecvFinState row' :=
  ⟨fun st => fin.trans (old.1 (state ▸ st)), fun st => fin.trans (old.2 (state ▸ st))⟩

/-- A row whose FIN is not sent (none, or queued). -/
theorem finPastIss_of_not_sent {row : conn.Conn Bf Rn}
    (h : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at') : FinPastIss row :=
  fun _ at' hs => absurd hs (h at')

/-- A step that keeps the FIN and ISS and does not lower SND.MAX. -/
theorem finPastIss_of_le {row row' : conn.Conn Bf Rn} (old : FinPastIss row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (fin : row'.send.fin = row.send.fin) (iss : row'.send.iss = row.send.iss)
    (max : row.send.max.val ≤ row'.send.max.val) :
    FinPastIss row' := by
  intro h4 at' hs
  rw [iss]
  obtain ⟨h1, h2⟩ := old (four h4) at' (fin.symm.trans hs)
  exact ⟨h1, Nat.lt_of_lt_of_le h2 max⟩

/-! ## `fast_una_le` -/

/-- A row outside fast recovery. -/
theorem fastUnaLe_of_not_fast {row : conn.Conn Bf Rn} (h : row.congestion.recovery ≠ .Fast) :
    FastUnaLe row :=
  fun _ fast => absurd fast h

/-- A row with SND.UNA at most `recover`. -/
theorem fastUnaLe_of_le {row : conn.Conn Bf Rn}
    (h : row.send.una.val ≤ row.congestion.recover.val) : FastUnaLe row :=
  fun _ _ => h

/-- A step that keeps the state, the recovery phase, `recover` and SND.UNA. -/
theorem fastUnaLe_of_kept {row row' : conn.Conn Bf Rn} (old : FastUnaLe row)
    (state : row'.state = row.state)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (una : row'.send.una = row.send.una) : FastUnaLe row' := by
  intro four fast
  rw [una, recover]
  exact old (state ▸ four) (recovery ▸ fast)

/-! ## `syn_sent_timeout` -/

/-- A row outside SYN-SENT. -/
theorem synSentTimeoutCwnd_of_not {row : conn.Conn Bf Rn} (h : row.state ≠ .SynSent) :
    SynSentTimeoutCwnd row :=
  fun st => absurd st h

/-- A row not in timeout recovery. -/
theorem synSentTimeoutCwnd_of_not_timeout {row : conn.Conn Bf Rn}
    (h : row.congestion.recovery ≠ .Timeout) : SynSentTimeoutCwnd row :=
  fun _ hr _ => absurd hr h

/-- A row with cwnd at most one SMSS. -/
theorem synSentTimeoutCwnd_of_le {row : conn.Conn Bf Rn}
    (h : row.congestion.cwnd.val ≤ row.congestion.mss.val) : SynSentTimeoutCwnd row :=
  fun _ _ _ => h

/-- A step that keeps the state, the congestion state, SND.UNA and the ISS. -/
theorem synSentTimeoutCwnd_of_same {row row' : conn.Conn Bf Rn} (old : SynSentTimeoutCwnd row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion)
    (una : row'.send.una = row.send.una) (iss : row'.send.iss = row.send.iss) :
    SynSentTimeoutCwnd row' := by
  intro st hr hu
  rw [cong] at hr ⊢
  rw [una, iss] at hu
  exact old (state ▸ st) hr hu

/-! ## `mss_pos` -/

/-- A row with a positive SMSS. -/
theorem mssPos_of_pos {row : conn.Conn Bf Rn} (h : 0 < row.congestion.mss.val) : MssPos row :=
  fun _ => h

/-- A step that keeps SMSS and does not give a row without a four-tuple one. -/
theorem mssPos_of_kept {row row' : conn.Conn Bf Rn} (old : MssPos row)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (mss : row'.congestion.mss = row.congestion.mss) : MssPos row' := by
  intro h
  rw [mss]
  exact old (four h)

/-- A step that keeps the state and the congestion state. -/
theorem mssPos_of_same {row row' : conn.Conn Bf Rn} (old : MssPos row)
    (state : row'.state = row.state) (cong : row'.congestion = row.congestion) : MssPos row' :=
  mssPos_of_kept old (fun h => state ▸ h) (by rw [cong])

/-! ## `timer_resend_cursor` -/

/-- A row outside timeout recovery. -/
theorem timeoutResendCursor_of_not_timeout {row : conn.Conn Bf Rn}
    (h : row.congestion.recovery ≠ .Timeout) : TimeoutResendCursor row :=
  fun _ t => absurd t h

/-! ## `fast_recover_lt_ru` -/

/-- A row outside fast recovery. -/
theorem fastRecoverLtRu_of_not_fast {row : conn.Conn Bf Rn}
    (h : row.congestion.recovery ≠ .Fast) : FastRecoverLtRu row :=
  fun _ _ fast => absurd fast h

/-- A step that keeps the state, the agreed ECN, the recovery phase, `recover` and
`reduced_until`. -/
theorem fastRecoverLtRu_of_kept {row row' : conn.Conn Bf Rn} (old : FastRecoverLtRu row)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (recover : row'.congestion.recover = row.congestion.recover)
    (ru : row'.ecn.reduced_until = row.ecn.reduced_until) : FastRecoverLtRu row' := by
  intro four on fast
  rw [recover, ru]
  exact old (state ▸ four) (ecn ▸ on) (recovery ▸ fast)

/-! ## `cwnd_le_largest` -/

/-- A row with cwnd and ssthresh within the largest window. -/
theorem cwndLeLargest_of_le {row : conn.Conn Bf Rn}
    (cw : row.congestion.cwnd.val ≤ 1073725440) (ss : row.congestion.ssthresh.val ≤ 1073725440) :
    CwndLeLargest row :=
  fun _ => ⟨cw, ss⟩

/-- A step that keeps the state, cwnd and ssthresh. -/
theorem cwndLeLargest_of_kept {row row' : conn.Conn Bf Rn} (old : CwndLeLargest row)
    (state : row'.state = row.state)
    (cwnd : row'.congestion.cwnd = row.congestion.cwnd)
    (ssthresh : row'.congestion.ssthresh = row.congestion.ssthresh) : CwndLeLargest row' := by
  intro four
  rw [cwnd, ssthresh]
  exact old (state ▸ four)

/-- A step that keeps the state and ssthresh and does not raise cwnd. -/
theorem cwndLeLargest_of_lower {row row' : conn.Conn Bf Rn} (old : CwndLeLargest row)
    (state : row'.state = row.state)
    (cwnd : row'.congestion.cwnd.val ≤ row.congestion.cwnd.val)
    (ssthresh : row'.congestion.ssthresh = row.congestion.ssthresh) : CwndLeLargest row' := by
  intro four
  obtain ⟨h1, h2⟩ := old (state ▸ four)
  rw [ssthresh]
  exact ⟨Nat.le_trans cwnd h1, h2⟩

theorem fw1SynCong_of_past {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.una ≠ row.send.iss) : Fw1SynCong row inc := fun _ hu => absurd hu h

/-- A step that keeps the state and ISS and does not raise SND.MAX keeps `synrecv_max`. -/
theorem synRecvMaxLe_of_mono {row row' : conn.Conn Bf Rn} (old : SynRecvMaxLe row)
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (smax : row'.send.max.val ≤ row.send.max.val) : SynRecvMaxLe row' := by
  intro st
  have h := old (state ▸ st)
  rw [iss]
  omega

/-- A step that keeps the state, ISS and SND.MAX keeps `synrecv_max`. -/
theorem synRecvMaxLe_of_same {row row' : conn.Conn Bf Rn} (old : SynRecvMaxLe row)
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (smax : row'.send.max = row.send.max) : SynRecvMaxLe row' :=
  synRecvMaxLe_of_mono old state iss (by rw [smax])

theorem awaitedOpen_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : AwaitedOpen row inc :=
  fun _ aw => absurd aw h

/-! ## `fin_ack_owed` -/

theorem finAckOwed_of_tw {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) : FinAckOwed row :=
  fun _ ntw => absurd h ntw

theorem finAckOwed_of_far {row : conn.Conn Bf Rn} (h : row.timers.ack = seq.FAR) :
    FinAckOwed row :=
  fun _ _ _ run => absurd h run

theorem finAckOwed_of_owed {row : conn.Conn Bf Rn} (h : row.ack_owed = true) : FinAckOwed row :=
  fun _ _ _ _ => h

theorem finAckOwed_of_not_fin {row : conn.Conn Bf Rn} (h : row.recv.fin = false) :
    FinAckOwed row :=
  fun _ _ fin => by rw [h] at fin; cases fin

/-- A step from a row with a four-tuple outside TIME-WAIT that keeps the peer's
FIN and the delayed-ACK timer and does not clear the ACK owed keeps
`fin_ack_owed`. -/
theorem finAckOwed_of_mono {row row' : conn.Conn Bf Rn} (old : FinAckOwed row)
    (four : HasFourTuple row.state) (ntw : row.state ≠ .TimeWait)
    (fin : row'.recv.fin = row.recv.fin) (ack : row'.timers.ack = row.timers.ack)
    (owed : row.ack_owed = true → row'.ack_owed = true) : FinAckOwed row' := by
  intro _ _ hfin hrun
  rw [fin] at hfin
  rw [ack] at hrun
  exact owed (old four ntw hfin hrun)

/-! ## `ka_off_probes` and `tw_probes_zero` -/

theorem kaOffProbes_of_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.keep_alive_ms = seq.FAR → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (ka : row'.keep_alive_ms = row.keep_alive_ms)
    (probes : row'.probes_unanswered = row.probes_unanswered) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 := by
  intro four off
  rw [state] at four
  rw [ka] at off
  rw [probes]
  exact old four off

/-! ## `ecn_off_quiet` -/

theorem ecnOffQuiet_of_same {row row' : conn.Conn Bf Rn}
    (old : HasFourTuple row.state → row.agreed.ecn = conn.Ecn.Off → row.ecn.ece_owed = false)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (ece : row'.ecn.ece_owed = row.ecn.ece_owed) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false := by
  intro four off
  rw [state] at four
  rw [ecn] at off
  rw [ece]
  exact old four off

theorem ecnMayMark_of_mono {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : HasFourTuple row.state → row.state ≠ .SynSent → EcnMayMarkReady row → row.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc.proto = true)
    (state : row'.state = row.state) (ecn : row'.agreed.ecn = row.agreed.ecn)
    (ready : EcnMayMarkReady row' → EcnMayMarkReady row)
    (mono : TcpProtoSpec.ecnMayMark inc.proto = true → TcpProtoSpec.ecnMayMark inc'.proto = true) :
    HasFourTuple row'.state → row'.state ≠ .SynSent → EcnMayMarkReady row' → row'.agreed.ecn = conn.Ecn.On →
      TcpProtoSpec.ecnMayMark inc'.proto = true := by
  intro four syn markReady on
  rw [state] at four syn
  rw [ecn] at on
  exact mono (old four syn (ready markReady) on)

/-- A fresh challenge counter (count zero) at a window start no later than the
clock. -/
theorem challengeSync_of_zero {row' : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry Msg)}
    (window : row'.challenge.window_ms.val ≤ row'.now.val) (count : row'.challenge.count = 0#u32) :
    HasFourTuple row'.state → row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) a tr
          row'.challenge.window_ms.val := by
  intro _
  refine ⟨window, fun _ _ => ?_⟩
  rw [count]
  exact Nat.zero_le _

/-! ## `crossing_taken` -/

theorem crossingTaken_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : CrossingTaken row inc := fun st => absurd st h

/-- A row with no initial SYN sent has no crossing SYN,ACK to count. -/
theorem crossingTaken_of_no_initialSyn {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : (ourSyns inc.proto).any (·.isInitialSyn) = false) : CrossingTaken row inc :=
  fun _ sent => by rw [h] at sent; cases sent

/-- The marker awaits the first crossing SYN,ACK (SYN-SENT to SYN-RECEIVED on a bare SYN). -/
theorem crossingTaken_of_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing = .Awaited) : CrossingTaken row inc :=
  fun _ _ ne => absurd h ne

/-- A step that keeps the state and the marker, and whose log keeps the initial SYN send and
every SYN,ACK of the peer (accept_ack, listen, restore). -/
theorem crossingTaken_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : CrossingTaken row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (initial : (ourSyns inc'.proto).any (·.isInitialSyn) = (ourSyns inc.proto).any (·.isInitialSyn))
    (syns : (peerSyns inc.proto).any (·.isSynAck) = true →
      (peerSyns inc'.proto).any (·.isSynAck) = true) : CrossingTaken row' inc' :=
  fun st sent ne => syns (old (state ▸ st) (initial ▸ sent) (marker ▸ ne))

/-- The marker not awaiting (Settled after the crossing SYN,ACK, or Arrived). -/
theorem crossingAwaited_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : CrossingAwaited row inc :=
  fun _ _ aw => absurd aw h

/-- No SYN,ACK and no crossing ACK in the log (the bare SYN that sets the marker). -/
theorem crossingAwaited_of_none {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (syns : (peerSyns inc.proto).any (·.isSynAck) = false)
    (ack : crossingAckSeen inc.proto = false) : CrossingAwaited row inc :=
  fun _ _ _ => ⟨syns, ack⟩

/-- A step that keeps the state and the marker, and whose log adds no peer SYN,ACK and no
crossing ACK while the marker awaits. -/
theorem crossingAwaited_of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (old : CrossingAwaited row inc) (state : row'.state = row.state)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing)
    (passive : passiveOpen inc'.proto = passiveOpen inc.proto)
    (keep : (peerSyns inc.proto).any (·.isSynAck) = false ∧ crossingAckSeen inc.proto = false →
      (peerSyns inc'.proto).any (·.isSynAck) = false ∧ crossingAckSeen inc'.proto = false) :
    CrossingAwaited row' inc' :=
  fun st act aw => keep (old (state ▸ st) (passive ▸ act) (marker ▸ aw))

/-- A step that keeps the state, the reopened marker and the crossing marker. -/
theorem reopenedSettled_of_same {row row' : conn.Conn Bf Rn} (old : ReopenedSettled row)
    (state : row'.state = row.state) (fromTw : row'.reopen.from_tw = row.reopen.from_tw)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing) :
    ReopenedSettled row' := by
  intro st ftw
  rw [marker]
  exact old (state ▸ st) (fromTw ▸ ftw)

theorem awaitedFresh_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : AwaitedFresh row inc :=
  fun _ _ aw => absurd aw h

theorem awaitedQuiet_of_not_awaited {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : AwaitedQuiet row inc :=
  fun _ _ aw => absurd aw h

/-- A step that keeps the state, the send sequence and the receive window edges keeps
`unsent_wnd`. -/
theorem unsentWnd_of_same {row row' : conn.Conn Bf Rn} (old : UnsentWnd row)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (next : row'.recv.next = row.recv.next) (edge : row'.recv.edge = row.recv.edge) :
    UnsentWnd row' := by
  intro st hmax
  rw [send] at hmax
  rw [next, edge]
  exact old (state ▸ st) hmax

/-- A step that keeps the state, the send sequence and the crossing marker keeps
`unsent_crossing`. -/
theorem unsentCrossing_of_same {row row' : conn.Conn Bf Rn} (old : UnsentCrossing row)
    (state : row'.state = row.state) (send : row'.send = row.send)
    (marker : row'.incarnation.send_cold.crossing = row.incarnation.send_cold.crossing) :
    UnsentCrossing row' := by
  intro st hmax
  rw [send] at hmax
  rw [marker]
  exact old (state ▸ st) hmax

/-- A row that is not SYN-RECEIVED, or has sent its SYN,ACK, has the two unsent
clauses. -/
theorem unsent_of_not {row : conn.Conn Bf Rn}
    (h : row.state ≠ .SynReceived ∨ row.send.max ≠ row.send.iss) :
    UnsentWnd row ∧ UnsentCrossing row := by
  refine ⟨fun st hmax => ?_, fun st hmax => ?_⟩ <;>
    rcases h with h | h <;> first | exact absurd st h | exact absurd hmax h

/-- The producer at the step that makes a SYN-RECEIVED row with nothing sent
(`start_sending`, then `offer_syn_window`): an unscaled window and no awaited
crossing. -/
theorem unsent_of_fields {row : conn.Conn Bf Rn}
    (wnd : row.recv.edge.val - row.recv.next.val ≤ 65535)
    (marker : row.incarnation.send_cold.crossing ≠ .Awaited) :
    UnsentWnd row ∧ UnsentCrossing row :=
  ⟨fun _ _ => wnd, fun _ _ => marker⟩

end

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.recvFinState_of_same
#print axioms TcpLayerTopRowReads.fastUnaLe_of_kept
#print axioms TcpLayerTopRowReads.synRecvUnheld_of_same
#print axioms TcpLayerTopRowReads.rtoArmed_of_mono
#print axioms TcpLayerTopRowReads.unsentWnd_of_same
#print axioms TcpLayerTopRowReads.unsentCrossing_of_same
#print axioms TcpLayerTopRowReads.unsent_of_not
#print axioms TcpLayerTopRowReads.unsent_of_fields
#print axioms TcpLayerTopRowReads.crossingTaken_of_same
#print axioms TcpLayerTopRowReads.crossingAwaited_of_same
#print axioms TcpLayerTopRowReads.reopenedSettled_of_same
#print axioms TcpLayerTopRowReads.finAckOwed_of_tw
#print axioms TcpLayerTopRowReads.finAckOwed_of_far
#print axioms TcpLayerTopRowReads.finAckOwed_of_owed
#print axioms TcpLayerTopRowReads.finAckOwed_of_not_fin
#print axioms TcpLayerTopRowReads.finAckOwed_of_mono
#print axioms TcpLayerTopRowReads.synRecvMaxLe_of_mono
#print axioms TcpLayerTopRowReads.synRecvMaxLe_of_same
#print axioms TcpLayerTopRowReads.synackHead_of_log
#print axioms TcpLayerTopRowReads.closingNoText_of_mono
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_not
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_not_timeout
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_le
#print axioms TcpLayerTopRowReads.synSentTimeoutCwnd_of_same
#print axioms TcpLayerTopRowReads.mssPos_of_pos
#print axioms TcpLayerTopRowReads.mssPos_of_kept
#print axioms TcpLayerTopRowReads.mssPos_of_same
