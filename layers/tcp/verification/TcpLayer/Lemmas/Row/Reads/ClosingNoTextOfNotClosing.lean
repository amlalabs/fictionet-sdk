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
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowReads

/-- A SYN-RECEIVED row that sent an initial SYN and whose crossing marker is no
longer `Awaited` has counted the peer's crossing SYN,ACK (RFC 9293 section 3.5).
An active OPEN can receive the peer's SYN before sending its own initial SYN. -/
def CrossingTaken {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → (ourSyns inc.proto).any (·.isInitialSyn) = true →
    row.incarnation.send_cold.crossing ≠ .Awaited → (peerSyns inc.proto).any (·.isSynAck) = true

/-- The converse: an actively opened SYN-RECEIVED row whose crossing marker is `Awaited`
has no SYN,ACK among the peer's SYNs and has seen no crossing ACK. -/
def CrossingAwaited {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → passiveOpen inc.proto = false →
    row.incarnation.send_cold.crossing = .Awaited →
      (peerSyns inc.proto).any (·.isSynAck) = false ∧ crossingAckSeen inc.proto = false

/-- A SYN-RECEIVED row that has not sent its SYN,ACK offers an unscaled receive window
(`offer_syn_window`; RFC 7323 section 2.2: the window of a SYN is never scaled). -/
def UnsentWnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.send.max = row.send.iss →
    row.recv.edge.val - row.recv.next.val ≤ 65535

/-- A SYN-RECEIVED row that has not sent its SYN,ACK is not awaiting a crossing
SYN,ACK: the marker is set only once our SYN has gone (`ISS < SND.MAX`), and
`start_sending` clears it. -/
def UnsentCrossing {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.send.max = row.send.iss →
    row.incarnation.send_cold.crossing ≠ .Awaited

/-- The peer's first processed initial SYN carries the row's IRS. -/
def PeerSynIrs {Bf Rn : Type} (row : conn.Conn Bf Rn) (p : List Event) : Prop :=
  ∀ theirs : Rx, (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = some theirs →
    theirs.seg.header.seq = UInt32.ofNat row.recv.irs.val

/-- A SYN-RECEIVED row reopened from TIME-WAIT awaits no crossing SYN,ACK (RFC 9293
section 3.6.1, RFC 6191: the reopen takes a bare SYN; only SYN-SENT marks `Awaited`). -/
def ReopenedSettled {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.reopen.from_tw = true → row.incarnation.send_cold.crossing ≠ .Awaited

/-- Outside TIME-WAIT, a row that took the peer's FIN and has its delayed-ACK
timer running owes the ACK (RFC 9293 section 3.10.7.4, eighth check: the FIN is
acknowledged). Natively `arrive_fin` sets `ack_owed`; the timer is armed only by
`text_taken_delayed`; every `ack_owed := false` (the ACK sent, `to_listen`,
`close_row`, the reset of a reused row) also stops the timer. -/
def FinAckOwed {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.state ≠ .TimeWait → row.recv.fin = true →
    row.timers.ack ≠ seq.FAR → row.ack_owed = true

/-- An actively opened SYN-RECEIVED row awaiting the crossing SYN,ACK owes no
ECN-Echo and its log has sent no ECT: it has sent only its SYN and SYN,ACKs
(RFC 3168 section 6.1.2: ECT only on data), and it owes ECN-Echo only after
taking CE-marked data, which it does from ESTABLISHED on. The crossing SYN,ACK
reads it where a non-ECN-setup SYN,ACK turns ECN off (RFC 3168 section 6.1.1). -/
def AwaitedQuiet {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → passiveOpen inc.proto = false →
    row.incarnation.send_cold.crossing = .Awaited →
    row.ecn.ece_owed = false ∧ ectEver inc.proto = false

/-- A SYN-RECEIVED row has sent at most its SYN,ACK: SND.MAX <= ISS + 1 (RFC 9293
section 3.10.7.4: in SYN-RECEIVED only the SYN,ACK occupies sequence space; data and
a FIN wait for ESTABLISHED or leave SYN-RECEIVED). -/
def SynRecvMaxLe {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.send.max.val ≤ row.send.iss.val + 1

/-- The log of a crossing that awaits the peer's SYN,ACK: an active OPEN,
only initial SYNs processed, and our initial SYN sent first. -/
def AwaitedLogOk (p : List Event) : Prop :=
  passiveOpen p = false ∧ (∀ r ∈ rxs p, r.d.action = .process → r.seg.isInitialSyn = true) ∧
    (∀ s, (ourSyns p).head? = some s → s.isInitialSyn = true) ∧
    (ourSyns p).any (·.isInitialSyn) = true

/-- A SYN-RECEIVED row awaiting the crossing SYN,ACK is of an active open: the
marker is set only at SYN-SENT's bare-SYN crossing (RFC 9293 section 3.10.7.3,
fourth check), after our initial SYN went and before any segment was
processed, and the peer's SYN processed then is initial; in SYN-RECEIVED only
an acceptable ACK is processed, and it moves the row on (section 3.10.7.4,
fifth check). The agreement at the crossing sets the send shift with the
scaling flag (RFC 7323 section 2.2: no Window Scale option, no shift), and
only the crossing SYN,ACK, which leaves `Awaited`, changes them after. -/
def AwaitedOpen {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  row.state = .SynReceived → row.incarnation.send_cold.crossing = .Awaited →
    AwaitedLogOk inc.proto ∧ (row.agreed.scaling = .Off → row.agreed.send_shift.val = 0)

/-- A row past SYN-SENT without window scaling has send shift zero (RFC 7323
section 2.2: with no Window Scale option on both SYNs the shift is zero). Every
native write sets the two together: `agree` (on with the peer's shift, or off
with zero), `crossing_syn_ack` (on with the peer's shift), the reset of a reused
row and `Incarnation::EMPTY` (off with zero); the restore of a saved incarnation
puts back a pair that held. -/
def ShiftOff {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.state ≠ .SynSent →
    row.agreed.scaling = .Off → row.agreed.send_shift.val = 0

/-- A CLOSING row whose SYN is not yet acknowledged has no text queued (RFC
9293 section 3.10.4, CLOSE in SYN-RECEIVED: the FIN goes only when no data is
pending; SEND is refused after CLOSE). -/
def ClosingNoText {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .Closing → row.send.una = row.send.iss → row.send_buffer.len = 0#usize

/-- The congestion state of a SYN-RECEIVED row before the ACK of its SYN,ACK:
the congestion SMSS is the effective send MSS, no fast recovery and no previous
loss window. `agree` (the peer's SYN) and `accept_syn` open the congestion state
with the send MSS, and the two later writes in SYN-RECEIVED lower both together
(`path_mtu`, `icmp.rs`; `crossing_syn_ack`, `arrive.rs`). Only fast recovery
opens a previous loss window (RFC 6582 section 4), and in SYN-RECEIVED an ACK at
or below SND.UNA is answered with a reset (RFC 9293 section 3.10.7.4), so no
duplicate ACK is counted and fast recovery never starts. -/
structure SynRecvCong {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  mss_eq : row.congestion.mss = row.agreed.send_mss
  not_fast : row.congestion.recovery ≠ .Fast
  prev_loss_zero : row.send_cold.prev_loss_end = 0#u64
  /-- RFC 5681 section 3.1: the window a SYN-RECEIVED row opens with is at
  most the initial window of its SMSS (`agree`, `accept_syn`); an RTO sets
  one SMSS and `lowered_before_data` keeps the cap when SMSS falls. -/
  iw_cap : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val
  /-- No FIN is kept ahead of RCV.NXT: only `hold_fin` (`arrive_text`, after
  the ACK of the SYN,ACK has moved the row out of SYN-RECEIVED) writes
  `early_fin` other than FAR. `accept_syn` and `agree` leave it FAR (a
  LISTEN <SYN,FIN> keeps no FIN: `accept_syn` ignores it), the TIME-WAIT
  reopen clears `recv_cold`, and the crossing SYN keeps SYN-SENT's FAR. -/
  early_far : row.recv_cold.early_fin = seq.FAR
  /-- RFC 6582 section 3.2 step 1 ("recover is set to the initial send sequence number"):
  once the ISS is seated and until the SYN,ACK goes (SND.MAX = ISS), `recover` is the ISS.
  `seat_iss` sets both, the crossing SYN keeps SYN-SENT's, the TIME-WAIT reopen opens the
  congestion state at its ISS, and a retransmission timeout with nothing outstanding backs
  off without writing `recover`. -/
  recover_unsent : row.send.max = row.send.iss → row.isn ≠ conn.Isn.Due →
    row.congestion.recover = row.send.iss

/-- `SynRecvCong` of every SYN-RECEIVED row. -/
def SynRecvFresh {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → SynRecvCong row

/-- The four congestion facts of a row whose SYN is unacknowledged, as
`SynRecvCong` has them: SMSS is the send MSS, no fast recovery, no previous loss
window and a window within the initial window (RFC 5681 section 3.1). -/
structure SynUnackedCong {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  mss_eq : row.congestion.mss = row.agreed.send_mss
  not_fast : row.congestion.recovery ≠ .Fast
  prev_loss_zero : row.send_cold.prev_loss_end = 0#u64
  iw_cap : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val

/-- A SYN-RECEIVED row must have used its local SYN sequence number before ECN marking. -/
def EcnMayMarkReady {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.send.iss.val < row.send.max.val

theorem ecnMayMarkReady_of_not_synRecv {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (state : row.state ≠ .SynReceived) : EcnMayMarkReady row :=
  fun syn => (state syn).elim

theorem ecnMayMarkReady_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (state : row'.state = row.state) (iss : row'.send.iss = row.send.iss)
    (max : row'.send.max = row.send.max) :
    EcnMayMarkReady row' → EcnMayMarkReady row := by
  unfold EcnMayMarkReady
  rw [state, iss, max]
  exact id

/-- The states past SYN-SENT in which our SYN can be unacknowledged. -/
def SynUnackedState (st : conn.State) : Prop :=
  st = .SynReceived ∨ st = .FinWait1 ∨ st = .Closing

/-- A SYN-RECEIVED row holds no new data for an ECN timer (RFC 3168 section 6.1.2):
only `handle_ece` sets the hold, in `accept_ack` (src/arrive.rs), which a SYN-RECEIVED
row reaches only after `ack_of_syn` has moved it out of SYN-RECEIVED; `accept_syn`
opens LISTEN's row with the hold clear, the TIME-WAIT reopen clears the ECN state,
and SYN-SENT never holds (`SynSentFresh.hold_clear`). -/
def SynRecvUnheld {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynReceived → row.ecn.timer_hold = false

/-- A row whose SYN or SYN,ACK handshake is open runs no delayed-ACK or persist timer and has
no keep-alive probe unanswered: `start_sending` (`connect`, `accept_syn`) stops every timer and
`start_idle` zeroes the probes; only `text_taken_delayed` arms the delayed ACK (ESTABLISHED and
the FIN-WAITs), `arm_persist` runs only for a `Planned::Held` plan (never in SYN-SENT or
SYN-RECEIVED), `Conn::sent` arms persist only at SND.NXT = SND.UNA, where these states send
their SYN or SYN,ACK, `expire` arms it only once the SYN is acknowledged, and `idle_sent`
counts a probe only below SND.NXT, where these states send nothing (src/output.rs). -/
def SynTimersQuiet {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynSent ∨ row.state = .SynReceived →
    row.timers.ack = seq.FAR ∧ row.timers.persist = seq.FAR ∧ row.probes_unanswered = 0#u8

/-- Outside an ECN timer hold, a four-tuple row with data outstanding has its
retransmission timer armed, or a clock at which arming the timer saturates at
FAR (`now.saturating_add(rto)`, with the RTO floor of 1 s). -/
def RtoArmed {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.ecn.timer_hold = false →
    row.send.una.val < row.send.max.val →
    row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val

/-- CLOSE-WAIT is entered only by taking the peer's FIN (`arrive_fin`, which sets
`recv.fin` in the same call), and FIN-WAIT-1 leaves on the peer's FIN (RFC 9293
section 3.10.7.4, eighth check). -/
abbrev RecvFinState {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (row.state = .CloseWait → row.recv.fin = true) ∧ (row.state = .FinWait1 → row.recv.fin = false)

/-- Our `<FIN>`, once sent, lies past ISS: the SYN takes ISS (RFC 9293 section 3.3.1), and
`sent` (output.rs:1368) writes `Fin::Sent(plan.seq + plan.text)` only for a FIN plan, which
never carries the SYN and goes at SND.NXT > ISS (`plan_syn_received`, `plan_open`: a plan at
SND.NXT = ISS is the SYN's), or again at the FIN's own position (`plan_resend`). -/
abbrev FinPastIss {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
    row.send.iss.val < at'.val ∧ at'.val < row.send.max.val

/-- In fast recovery SND.UNA is at most `recover` (RFC 6582 section 3.2): fast
recovery starts with `recover` at SND.MAX - 1 and SND.UNA below SND.MAX
(`enter_fast_recovery`, `enter_sack_recovery`, arrive.rs), and an ACK past
`recover` leaves it (`recovery_ack`, congestion.rs; the ECN-Echo branch of
`advance_una`, arrive.rs). -/
def FastUnaLe {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.congestion.recovery = .Fast →
    row.send.una.val ≤ row.congestion.recover.val

/-- In fast recovery with ECN on, `recover` is below `reduced_until`: an entry to fast
recovery sets `recover` to SND.MAX - 1 and, with ECN on, `reduced_until` to SND.MAX
(`enter_sack_recovery` and the third duplicate ACK, arrive.rs); while fast recovery
lasts `handle_ece` does not cut (its guard holds, SND.UNA <= `recover` <
`reduced_until`), and the steps that set `reduced_until` otherwise (RTO, zero-window
probe timeout) leave fast recovery. -/
def FastRecoverLtRu {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.agreed.ecn = conn.Ecn.On → row.congestion.recovery = .Fast →
    row.congestion.recover.val < row.ecn.reduced_until.val

/-- In timeout recovery nothing else is owed again, and SND.NXT, while below SND.MAX, is at
most the end of the timer's contiguous resend from SND.UNA (RFC 5681 section 3.1, RFC 6298
section 5): the retransmission timeout pulls SND.NXT back to SND.UNA (to the ISS in SYN-SENT)
and owes nothing (`backoff`, output.rs), each send from SND.NXT in timeout recovery moves
`timer_resent_end` with it (`sent`), a refused send moves SND.NXT to SND.MAX
(`refused_after_sent`), a resend owed again only enters or follows fast recovery, and any ACK
of new data ends timeout recovery (`open_ack`, congestion.rs). -/
def TimeoutResendCursor {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → row.congestion.recovery = .Timeout →
    row.incarnation.resend = .No ∧ (row.send.next.val < row.send.max.val →
      row.send.next.val ≤ max row.send.una.val row.send_cold.timer_resent_end.val)

/-- cwnd and ssthresh are at most the largest advertised window, 65535 * 2^14
octets (`LARGEST_WINDOW`, congestion.rs): every raise of cwnd is capped there
(`open_ack`, `recovery_ack`, `duplicate_ack`, the CUBIC steps), ssthresh starts
there (`Congestion::new`) and is otherwise half a flight or a fraction of cwnd,
and cwnd := ssthresh keeps the bound (Linux `snd_cwnd_clamp`). -/
def CwndLeLargest {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state →
    row.congestion.cwnd.val ≤ 1073725440 ∧ row.congestion.ssthresh.val ≤ 1073725440

/-- In SYN-SENT a retransmission timeout of our SYN leaves cwnd at most one SMSS
(RFC 5681 section 3.1: "if the SYN or SYN/ACK is lost, the initial window used by
a sender after a correctly transmitted SYN MUST be one segment"): `timeout` and
`cubic_timeout` (congestion.rs) set cwnd := mss and recovery := Timeout, and in
SYN-SENT no ACK grows cwnd. Stated at SND.UNA = ISS, where `IssGuard` reads it and where a
path MTU cut keeps a window of one SMSS (`PathMtuWindow`). -/
def SynSentTimeoutCwnd {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.state = .SynSent → row.congestion.recovery = .Timeout → row.send.una = row.send.iss →
    row.congestion.cwnd.val ≤ row.congestion.mss.val

/-- SMSS is positive on every row with a four-tuple (RFC 9293 section 3.7.1: a SYN or
SYN,ACK leaving Eff.snd.MSS = 0, no room for text, is answered with a reset: LISTEN,
TIME-WAIT reopen, SYN-SENT and the crossed SYN,ACK (`crossing_syn_ack_no_send_room`);
OPEN starts at the default MSS; a path MTU cut keeps it positive). -/
def MssPos {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  HasFourTuple row.state → 0 < row.congestion.mss.val

section
variable {Bf Rn : Type}

theorem four_of_timeWait {row : conn.Conn Bf Rn} (h : row.state = .TimeWait) :
    HasFourTuple row.state := by
  rw [h]; trivial

/-- The owed list of the row's log, read off the log alone. -/
theorem synackHead_of_head {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowSynUnacked.SynAckOwedHead inc) :
    HasFourTuple row.state → row.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckOwedHead inc :=
  fun _ _ => h

/-- The delayed-ACK timer step owes the ACK when it fires and keeps it
otherwise: it clears no owed ACK. -/
theorem tickAck_mono {row row1 : conn.Conn Bf Rn} {now at' origAck : U64} {a' origOwed : Bool}
    (horigOwed : origOwed = row.ack_owed)
    (hack_s : if origAck.val ≤ now.val ∧ origAck.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = origOwed ∧ at' = origAck)
    (hrow1_owed : row1.ack_owed = a') : row.ack_owed = true → row1.ack_owed = true := by
  intro h
  rw [hrow1_owed]
  split at hack_s
  · exact hack_s.1
  · rw [hack_s.1, horigOwed]
    exact h

/-- Entries that record no reduction for `lastReductionOffset` (RFC 3168
section 6.1.2): no `cwndReduced`, timeout, loss or congestion record. -/
def NoRedEntry {M : Type} : Entry M → Prop
  | .wire (.cwndReduced _) => False
  | .timerExpired _ => False
  | .lossDetected _ _ => False
  | .congestion _ _ => False
  | _ => True

theorem noRed_nil {M : Type} : ∀ x ∈ ([] : List (Entry M)), NoRedEntry x :=
  fun _ h => absurd h (List.not_mem_nil)

theorem noRed_cons {M : Type} {e : Entry M} {es : List (Entry M)} (h : NoRedEntry e)
    (t : ∀ x ∈ es, NoRedEntry x) : ∀ x ∈ e :: es, NoRedEntry x := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact t x hx

theorem synRecvUnheld_of_clear {row : conn.Conn Bf Rn} (h : row.ecn.timer_hold = false) :
    SynRecvUnheld row := fun _ => h

/-- The disjunct kept by a step that keeps the retransmission timer and the RTO
and does not move the clock back. -/
theorem rtoDisj_of_same {row row' : conn.Conn Bf Rn}
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (rto : row'.rtt.rto = row.rtt.rto) (clock : row.now.val ≤ row'.now.val)
    (d : row.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ row.now.val + max 1000 row.rtt.rto.val) :
    row'.timers.retransmit ≠ seq.FAR ∨
      seq.FAR.val ≤ row'.now.val + max 1000 row'.rtt.rto.val := by
  rw [retransmit, rto]
  rcases d with d | d
  · exact Or.inl d
  · exact Or.inr (d.trans (Nat.add_le_add_right clock _))

/-! ## `closing_no_text` -/

theorem closingNoText_of_not_closing {row : conn.Conn Bf Rn} (h : row.state ≠ .Closing) :
    ClosingNoText row := fun st => absurd st h

/-! ## `syn_recv_fresh` -/

theorem synRecvFresh_of_not_synRecv {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    SynRecvFresh row := fun st => absurd st h

theorem synRecvFresh_of_cong {row : conn.Conn Bf Rn} (h : SynRecvCong row) :
    SynRecvFresh row := fun _ => h

/-- One SMSS is within the initial window of that SMSS (RFC 5681 section 3.1:
IW is at least two segments). -/
theorem le_initialWindow (m : Nat) : m ≤ initialWindow m := by
  unfold initialWindow initialWindowSegments
  split
  · omega
  · split <;> omega

/-- The initial window of a positive SMSS holds more than one segment (RFC 5681 section 3.1). -/
theorem lt_initialWindow {m : Nat} (h : 0 < m) : m < initialWindow m := by
  unfold initialWindow initialWindowSegments
  split
  · omega
  · split <;> omega

/-- The initial window is at most four segments (RFC 5681 section 3.1). -/
theorem initialWindow_le_four (m : Nat) : initialWindow m ≤ 4 * m := by
  unfold initialWindow initialWindowSegments
  split
  · omega
  · split <;> omega

/-! ## `syn_recv_lost` -/

/-- `synLost` reads only the SYNs we sent and the received segments. -/
theorem synLost_congr {p q : List Event} (hours : ourSyns q = ourSyns p)
    (hrx : rxs q = rxs p) : synLost q = synLost p := by
  unfold synLost
  rw [hours, hrx]

/-- A received segment that is not processed, or carries no SYN, leaves
`synLost` (RFC 5681 section 3.1) as it was. -/
theorem synLost_snoc_received (p : List Event) (x : Rx)
    (h : (x.d.action == .process && x.seg.header.flags.syn) = false) :
    synLost (p ++ [.received x]) = synLost p := by
  have h1 : (x.d.action == .process && x.seg.isInitialSyn) = false := by
    cases ha : (x.d.action == .process)
    · rfl
    · rw [ha, Bool.true_and] at h
      simp [Segment.isInitialSyn, h]
  have h2 : (x.d.action == .process && x.seg.isSynAck) = false := by
    cases ha : (x.d.action == .process)
    · rfl
    · rw [ha, Bool.true_and] at h
      simp [Segment.isSynAck, h]
  have hours : ourSyns (p ++ [.received x]) = ourSyns p := by
    simp [ourSyns, txs, List.filterMap_append, Event.tx?]
  have hrx : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  unfold synLost
  rw [hours, hrx, List.filter_append, List.filter_append]
  simp [h1, h2]

/-- A sent segment without SYN leaves `synLost` as it was. -/
theorem synLost_snoc_sent (p : List Event) (t : Tx) (h : t.seg.header.flags.syn = false) :
    synLost (p ++ [.sent t]) = synLost p := by
  apply synLost_congr
  · simp [ourSyns, txs, List.filterMap_append, Event.tx?, Segment.isSyn, h]
  · simp [rxs, List.filterMap_append, Event.rx?]

/-- A sent segment that is no initial SYN shows a lost SYN only when the log
already did, or when a SYN,ACK had already been sent (the new one is its
retransmission). -/
theorem synLost_snoc_sent_cases (p : List Event) (t : Tx)
    (hinit : t.seg.isInitialSyn = false) (h : synLost (p ++ [.sent t]) = true) :
    synLost p = true ∨ (ourSyns p).any (·.isSynAck) = true := by
  have hrx : rxs (p ++ [.sent t]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  have hours : ourSyns (p ++ [.sent t]) = ourSyns p ++ ([t.seg].filter (·.isSyn)) := by
    simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append]
    rfl
  have h0 : ([t.seg].filter (·.isSyn)).filter (·.isInitialSyn) = [] := by
    simp only [List.filter_cons, List.filter_nil]
    split <;> simp [hinit]
  have h1 : (([t.seg].filter (·.isSyn)).filter (·.isSynAck)).length ≤ 1 := by
    simp only [List.filter_cons, List.filter_nil]
    split
    · simp only [List.filter_cons, List.filter_nil]
      split <;> simp
    · simp
  unfold synLost at h
  rw [hrx, hours, List.filter_append, List.filter_append, h0, List.append_nil] at h
  by_cases hany : (ourSyns p).any (·.isSynAck) = true
  · exact Or.inr hany
  · left
    have hz : (ourSyns p).filter (·.isSynAck) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs hsa
      exact hany (List.any_eq_true.mpr ⟨s, hs, hsa⟩)
    rw [hz, List.nil_append] at h
    unfold synLost
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exfalso
      omega
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- The log of a single received segment shows no lost SYN. -/
theorem synLost_single (x : Rx) : synLost [.received x] = false := by
  unfold synLost
  change (decide (1 < (([] : List Segment).filter (·.isInitialSyn)).length) ||
    decide (1 < (([] : List Segment).filter (·.isSynAck)).length) ||
    decide (1 < ([x].filter fun r => r.d.action == .process && r.seg.isInitialSyn).length) ||
    decide (1 < ([x].filter fun r => r.d.action == .process && r.seg.isSynAck).length)) = false
  simp only [List.filter_nil, List.filter_cons, List.length_nil]
  split <;> split <;> simp

/-- A row that took the peer's FIN, outside FIN-WAIT-1. -/
theorem recvFinState_of_fin {row : conn.Conn Bf Rn} (fin : row.recv.fin = true)
    (fw1 : row.state ≠ .FinWait1) : RecvFinState row :=
  ⟨fun _ => fin, fun st => absurd st fw1⟩

/-- A row that has not taken the peer's FIN, outside CLOSE-WAIT. -/
theorem recvFinState_of_not_fin {row : conn.Conn Bf Rn} (fin : row.recv.fin = false)
    (cw : row.state ≠ .CloseWait) : RecvFinState row :=
  ⟨fun st => absurd st cw, fun _ => fin⟩

/-- SND.MAX is at most the marker a waiting first segment's RTO writes (`backoff_waiting_first`). -/
theorem max_le_waitingFirst (send : conn.Sending) (syn : Bool) :
    send.max.val ≤ (TcpLayerTier1.waitingFirstReducedUntil send syn).val := by
  unfold TcpLayerTier1.waitingFirstReducedUntil
  split
  · split
    · rename_i h
      rw [h, core.num.U64.saturating_add_val_eq]
      have hb : send.iss.val ≤ UScalar.max .U64 := by scalar_tac
      have h1 : (1#u64).val = 1 := rfl
      omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The probe-position clause after SND.UNA moves forward with ISS and the position kept. -/
theorem probeOrd_of_una_up {row row' : conn.Conn Bf Rn}
    (ord : row.retrans.probe_at = seq.FAR ∨
      row.send.iss.val < row.send.una.val ∧ row.retrans.probe_at.val ≤ row.send.una.val)
    (iss : row'.send.iss = row.send.iss) (probe : row'.retrans.probe_at = row.retrans.probe_at)
    (le : row.send.una.val ≤ row'.send.una.val) :
    row'.retrans.probe_at = seq.FAR ∨
      row'.send.iss.val < row'.send.una.val ∧ row'.retrans.probe_at.val ≤ row'.send.una.val := by
  rw [iss, probe]
  rcases ord with o | ⟨o1, o2⟩
  · exact Or.inl o
  · exact Or.inr ⟨Nat.lt_of_lt_of_le o1 le, Nat.le_trans o2 le⟩

theorem synRecvMaxLe_of_le {row : conn.Conn Bf Rn}
    (h : row.send.max.val ≤ row.send.iss.val + 1) : SynRecvMaxLe row := fun _ => h

/-- A log with the same arrivals and transmissions. -/
theorem awaitedLogOk_of_eq {p p' : List Event} (rx : rxs p' = rxs p) (tx : txs p' = txs p)
    (h : AwaitedLogOk p) : AwaitedLogOk p' := by
  have os : ourSyns p' = ourSyns p := by unfold ourSyns; rw [tx]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold passiveOpen peerSyn
    rw [rx]
    exact h.1
  · rw [rx]; exact h.2.1
  · rw [os]; exact h.2.2.1
  · rw [os]; exact h.2.2.2

/-- Appending events whose processed arrivals are initial SYNs keeps the
crossing's log facts: our initial SYN stays sent and first. -/
theorem awaitedLogOk_append {p : List Event} (q : List Event)
    (hq : ∀ r ∈ rxs q, r.d.action = .process → r.seg.isInitialSyn = true)
    (h : AwaitedLogOk p) : AwaitedLogOk (p ++ q) := by
  obtain ⟨hpass, hproc, hfirst, hsent⟩ := h
  have os : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
    unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
  have ne : ourSyns p ≠ [] := by
    intro e
    rw [e] at hsent
    cases hsent
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hp : peerSyn p with
    | none => simp [passiveOpen, hp] at hpass
    | some peer =>
      have kept : peerSyn (p ++ q) = some peer := by
        unfold peerSyn at hp ⊢
        rw [show rxs (p ++ q) = rxs p ++ rxs q by simp [rxs, List.filterMap_append],
          List.find?_append, hp]
        rfl
      simpa only [passiveOpen, kept, hp] using hpass
  · intro r hr hp
    have hr' : r ∈ rxs p ++ rxs q := by
      unfold rxs at hr ⊢; rw [← List.filterMap_append]; exact hr
    rcases List.mem_append.mp hr' with hr | hr
    · exact hproc r hr hp
    · exact hq r hr hp
  · intro s hs
    rw [os] at hs
    obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil ne
    rw [e, List.cons_append, List.head?_cons] at hs
    exact hfirst s (by rw [e, List.head?_cons]; exact hs)
  · rw [os, List.any_append, hsent, Bool.true_or]

theorem kaOffProbes_of_zero {row' : conn.Conn Bf Rn} (probes : row'.probes_unanswered = 0#u8) :
    HasFourTuple row'.state → row'.keep_alive_ms = seq.FAR → row'.probes_unanswered = 0#u8 :=
  fun _ _ => probes

theorem twProbesZero_of_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.probes_unanswered = 0#u8)
    (state : row'.state = row.state) (probes : row'.probes_unanswered = row.probes_unanswered) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 := by
  intro tw
  rw [state] at tw
  rw [probes]
  exact old tw

theorem twProbesZero_of_zero {row' : conn.Conn Bf Rn} (probes : row'.probes_unanswered = 0#u8) :
    row'.state = .TimeWait → row'.probes_unanswered = 0#u8 :=
  fun _ => probes

theorem ecnOffQuiet_of_clear {row' : conn.Conn Bf Rn} (ece : row'.ecn.ece_owed = false) :
    HasFourTuple row'.state → row'.agreed.ecn = conn.Ecn.Off → row'.ecn.ece_owed = false :=
  fun _ _ => ece

/-! ## `ecn_may_mark` -/

private theorem any_filterMap_or {α : Type} (o1 o2 o1' o2' : Option α) (f : α → Bool)
    (h : ([o1, o2].filterMap id).any f = true) :
    ([o1.or o1', o2.or o2'].filterMap id).any f = true := by
  cases o1 <;> cases o2 <;> cases o1' <;> cases o2' <;> simp_all

theorem peerSyns_any_append (p es : List Event) (f : Segment → Bool)
    (h : (peerSyns p).any f = true) : (peerSyns (p ++ es)).any f = true := by
  unfold peerSyns at h ⊢
  dsimp only at h ⊢
  have hr : rxs (p ++ es) = rxs p ++ rxs es := by simp [rxs, List.filterMap_append]
  have hw : withPrefix (p ++ es) = withPrefix p ++ withPrefixAux p es := by
    simpa [withPrefix] using TcpProtoSpec.Progress.withPrefixAux_append_list [] p es
  rw [hr, hw, List.find?_append, List.findSome?_append, Option.map_or]
  exact any_filterMap_or _ _ _ _ f h

private theorem peerSyns_snoc_sent' (p : List Event) (x : Tx) :
    peerSyns (p ++ [.sent x]) = peerSyns p := by
  unfold peerSyns
  have hr : rxs (p ++ [.sent x]) = rxs p := by simp [rxs, List.filterMap_append, Event.rx?]
  rw [hr, TcpProtoSpec.Progress.withPrefix_append]
  have hfs : ∀ (f : List Event × Event → Option Segment), f (p, Event.sent x) = none →
      (withPrefix p ++ [(p, Event.sent x)]).findSome? f = (withPrefix p).findSome? f := fun f hf => by
    rw [List.findSome?_append]
    cases (withPrefix p).findSome? f <;> simp [hf]
  dsimp only
  rw [hfs _ rfl]

/-- Segments sent with no SYN keep `ecnMayMark`. Only sent events: a received
non-ECN-setup SYN would rule marking out (RFC 3168 section 6.1.1). -/
theorem ecnMayMark_append (p es : List Event) (noSyn : ∀ x ∈ txs es, x.seg.isSyn = false)
    (sentOnly : ∀ e ∈ es, ∃ t, e = .sent t)
    (h : ecnMayMark p = true) : ecnMayMark (p ++ es) = true := by
  induction es generalizing p with
  | nil => simpa using h
  | cons e es ih =>
    obtain ⟨t, rfl⟩ := sentOnly _ (List.mem_cons_self ..)
    have ht : t.seg.isSyn = false := noSyn t (by simp [txs, Event.tx?])
    have h1 : ecnMayMark (p ++ [.sent t]) = true := by
      unfold ecnMayMark at h ⊢
      have htx : txs (p ++ [.sent t]) = txs p ++ [t] := by
        simp [txs, List.filterMap_append, Event.tx?]
      have hn : t.seg.isNonEcnSetup = false := by simp [Segment.isNonEcnSetup, ht]
      have hsyn : t.seg.header.flags.syn = false := ht
      have he : t.seg.isEcnSetup = false := by
        simp [Segment.isEcnSetup, Segment.isEcnSetupSyn, Segment.isEcnSetupSynAck,
          Segment.isInitialSyn, Segment.isSynAck, hsyn]
      rw [peerSyns_snoc_sent', htx, List.any_append, List.any_append]
      simp only [List.any_cons, List.any_nil, hn, he, Bool.or_false]
      exact h
    have e2 : p ++ Event.sent t :: es = (p ++ [.sent t]) ++ es := by simp
    rw [e2]
    refine ih (p ++ [.sent t]) (fun x hx => noSyn x ?_) (fun e he => sentOnly e (List.mem_cons_of_mem _ he)) h1
    simp only [txs, List.filterMap_cons, Event.tx?] at hx ⊢
    exact List.mem_cons_of_mem _ hx

/-! ## `tw_no_handoff` -/

theorem twNoHandoff_of_same {row row' : conn.Conn Bf Rn}
    (old : row.state = .TimeWait → row.retrans.first_handoff = conn.FirstHandoff.None)
    (state : row'.state = row.state) (handoff : row'.retrans.first_handoff = row.retrans.first_handoff) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None := by
  intro tw
  rw [state] at tw
  rw [handoff]
  exact old tw

theorem twNoHandoff_of_none {row' : conn.Conn Bf Rn}
    (handoff : row'.retrans.first_handoff = conn.FirstHandoff.None) :
    row'.state = .TimeWait → row'.retrans.first_handoff = conn.FirstHandoff.None :=
  fun _ => handoff

/-- No FIN marker (`early_fin = FAR`, the largest `u64`) keeps no FIN. -/
theorem noKeptFin_of_far {row : conn.Conn Bf Rn} (h : row.recv_cold.early_fin = seq.FAR) :
    ¬ (row.recv.next.val ≤ row.recv_cold.early_fin.val ∧
      row.recv_cold.early_fin.val < row.recv.edge.val) := by
  intro ⟨_, hi⟩
  have e := row.recv.edge.hBounds
  have far : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  rw [h, far] at hi
  simp only [UScalarTy.numBits] at e
  omega

/-- A step that keeps `recover` and the ISS keeps `recover_iss`. -/
theorem recoverIss_of_same {row row' : conn.Conn Bf Rn}
    (recover : row'.congestion.recover = row.congestion.recover)
    (iss : row'.send.iss = row.send.iss) :
    row.congestion.recover = row.send.iss → row'.congestion.recover = row'.send.iss := by
  intro h
  rw [recover, iss]; exact h

/-- A step that keeps the ISS, SND.MAX and the first-segment handoff keeps
`handoff_sent`. -/
theorem handoffSent_of_same {row row' : conn.Conn Bf Rn}
    (iss : row'.send.iss = row.send.iss) (max : row'.send.max = row.send.max)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff) :
    (row.send.iss.val < row.send.max.val → row.retrans.first_handoff = .None) →
      row'.send.iss.val < row'.send.max.val → row'.retrans.first_handoff = .None := by
  intro h
  rw [iss, max, handoff]; exact h
/-- With no initial SYN sent, the crossing tests cannot identify a crossing SYN,ACK. -/
theorem crossingSynAck_false_of_no_initialSyn {p : List Event} (x : Rx)
    (h : (ourSyns p).any (·.isInitialSyn) = false) : crossingSynAck p x = false := by
  apply crossingSynAck_false_of_tests
  have absent : (txs p).find? (·.seg.isInitialSyn) = none := by
    rw [List.find?_eq_none]
    intro t ht initial
    have member : t.seg ∈ ourSyns p := by
      simp only [Segment.isInitialSyn, Bool.and_eq_true] at initial
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, initial.1⟩
    have sent : (ourSyns p).any (·.isInitialSyn) = true :=
      List.any_eq_true.mpr ⟨t.seg, member, initial⟩
    rw [h] at sent
    cases sent
  unfold crossingSynAckTests
  rw [absent]

theorem crossingAwaited_of_not_synRecv {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.state ≠ .SynReceived) : CrossingAwaited row inc := fun st => absurd st h

/-- The peer's SYN read against a row with the same IRS and a log with the same arrivals. -/
theorem peerSynIrs_of_same {row row' : conn.Conn Bf Rn} {p p' : List Event}
    (old : PeerSynIrs row p) (irs : row'.recv.irs = row.recv.irs) (rx : rxs p' = rxs p) :
    PeerSynIrs row' p' := by
  intro theirs h
  rw [rx] at h
  rw [irs]
  exact old theirs h

theorem reopenedSettled_of_not_synRecv {row : conn.Conn Bf Rn} (h : row.state ≠ .SynReceived) :
    ReopenedSettled row := fun st => absurd st h

theorem reopenedSettled_of_not_from_tw {row : conn.Conn Bf Rn} (h : row.reopen.from_tw = false) :
    ReopenedSettled row := fun _ ftw => by rw [h] at ftw; cases ftw

theorem reopenedSettled_of_not_awaited {row : conn.Conn Bf Rn}
    (h : row.incarnation.send_cold.crossing ≠ .Awaited) : ReopenedSettled row := fun _ _ => h

end

end TcpLayerTopRowReads

#print axioms TcpLayerTopRowReads.awaitedLogOk_of_eq
#print axioms TcpLayerTopRowReads.awaitedLogOk_append
#print axioms TcpLayerTopRowReads.noKeptFin_of_far
#print axioms TcpLayerTopRowReads.recoverIss_of_same
#print axioms TcpLayerTopRowReads.handoffSent_of_same
#print axioms TcpLayerTopRowReads.crossingSynAck_false_of_no_initialSyn
#print axioms TcpLayerTopRowReads.ecnMayMark_append
#print axioms TcpLayerTopRowReads.peerSynIrs_of_same
#print axioms TcpLayerTopRowReads.synRecvMaxLe_of_le
#print axioms TcpLayerTopRowReads.synackHead_of_head
#print axioms TcpLayerTopRowReads.closingNoText_of_not_closing
