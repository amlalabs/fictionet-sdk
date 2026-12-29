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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Scoreboard

/-! # The frame theorem for `RowRecovery` (`TcpLayerTopRowRecoveryFrame`)

`RowRecovery` reads a few parts of the row (`RPart`) and its incarnation's log.
Each field (`RFld`) names the row parts it reads (`RFld.reads`) and is carried,
for the same log, by a row that keeps those parts (`RFld.row_frame`, proved once
per field).

A step takes a row `row` with its record `RowRecovery row inc` to a row `row'`
and an incarnation `inc'`. It states:

* `changed`: the row parts it may change; every other part is kept
  (`RPart.Same`);
* `logKept`: the fields whose log reading it keeps (`RFld.LogKept`: the field
  holds against `inc'` for every row it holds for against `inc`).

`rowRecovery_frame` then gives the new record from the old one and a proof of
only the touched fields: those that read a changed part or are not in
`logKept` (`RFld.Touched`).

Use: `refine rowRecovery_frame h [parts] hparts [fields] hlogKept ?_`, then
`intro f hf; cases f <;> simp [RFld.Touched, RFld.reads] at hf ⊢`, which leaves
one goal per touched field.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- A part of a row read by some field of `RowRecovery`. -/
inductive RPart where
  | state | sendIss | sendUna | sendNext | sendMax | sendFin | sendWindow
  | recover | recovery | limitedSent | retryClock | handoff | stamps | karn | rtt
  | lastSend | timerRetransmit | timerHold | probeSince | largestFlight | resentEnd
  | repair | sackAgreed | resend | limitedCredit | epBudget | epSent | epPartial | limitedBit
  | epRoundUntil | epLastSeq
  | rxt | four | r1Advised | reportSwitch | probeAnswered
  | sendBufLen | iwBit | iwSent | cwnd | mss | ntw | pathRetry
  deriving DecidableEq, Repr

/-- `row'` keeps part `p` of `row`. -/
def RPart.Same {Bf Rn : Type} : RPart → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop
  | .state, r, r' => r'.state = r.state
  | .sendIss, r, r' => r'.send.iss = r.send.iss
  | .sendUna, r, r' => r'.send.una = r.send.una
  | .sendNext, r, r' => r'.send.next = r.send.next
  | .sendMax, r, r' => r'.send.max = r.send.max
  | .sendFin, r, r' => r'.send.fin = r.send.fin
  | .sendWindow, r, r' => r'.send.window = r.send.window
  | .recover, r, r' => r'.congestion.recover = r.congestion.recover
  | .recovery, r, r' => r'.congestion.recovery = r.congestion.recovery
  | .limitedSent, r, r' => r'.send_cold.limited_sent = r.send_cold.limited_sent
  | .retryClock, r, r' =>
    r'.retrans.retry_since = r.retrans.retry_since ∧
      r'.retrans.retransmissions = r.retrans.retransmissions
  | .handoff, r, r' => r'.retrans.first_handoff = r.retrans.first_handoff
  | .stamps, r, r' => r'.agreed.stamps = r.agreed.stamps
  | .karn, r, r' => r'.karn = r.karn
  | .rtt, r, r' => r'.rtt = r.rtt
  | .lastSend, r, r' => r'.incarnation.last_send = r.incarnation.last_send
  | .timerRetransmit, r, r' => r'.timers.retransmit = r.timers.retransmit
  | .timerHold, r, r' => r'.ecn.timer_hold = r.ecn.timer_hold ∧ r'.ecn.hold_end = r.ecn.hold_end
  | .probeSince, r, r' => r'.retrans.probe_since = r.retrans.probe_since
  | .largestFlight, r, r' =>
    r'.send_cold.largest_flight_segment = r.send_cold.largest_flight_segment
  | .resentEnd, r, r' => r'.send_cold.timer_resent = r.send_cold.timer_resent
  | .repair, r, r' => r'.congestion.repair = r.congestion.repair
  | .sackAgreed, r, r' => r'.agreed.sack = r.agreed.sack
  | .resend, r, r' => r'.incarnation.resend = r.incarnation.resend
  | .limitedCredit, r, r' => r'.send_cold.limited_credit = r.send_cold.limited_credit
  | .epBudget, r, r' => r'.send_cold.ep_seg_budget = r.send_cold.ep_seg_budget
  | .epSent, r, r' => r'.send_cold.ep_seg_sent = r.send_cold.ep_seg_sent
  | .epPartial, r, r' => r'.send_cold.ep_partial = r.send_cold.ep_partial
  | .epRoundUntil, r, r' => r'.send_cold.ep_round_until = r.send_cold.ep_round_until
  | .epLastSeq, r, r' => r'.send_cold.ep_last_seq = r.send_cold.ep_last_seq
  | .limitedBit, r, r' =>
    (r'.cold_mask.val &&& conn.COLD_LIMITED.val) = (r.cold_mask.val &&& conn.COLD_LIMITED.val)
  | .rxt, r, r' => r'.send_cold.rxt = r.send_cold.rxt
  | .four, r, r' => HasFourTuple r'.state → HasFourTuple r.state
  | .ntw, r, r' => r'.state ≠ .TimeWait → r.state ≠ .TimeWait
  | .sendBufLen, r, r' => r'.send_buffer.len = r.send_buffer.len
  | .iwBit, r, r' => (r'.cold_mask.val &&& conn.COLD_IW.val) = (r.cold_mask.val &&& conn.COLD_IW.val)
  | .iwSent, r, r' => r'.send_cold.iw_sent = r.send_cold.iw_sent
  | .cwnd, r, r' => r'.congestion.cwnd = r.congestion.cwnd
  | .mss, r, r' => r'.congestion.mss = r.congestion.mss
  | .r1Advised, r, r' => r'.retrans.r1_advised = r.retrans.r1_advised
  | .reportSwitch, r, r' => r'.settings.reports = r.settings.reports
  | .probeAnswered, r, r' => r'.probe_answered = r.probe_answered
  | .pathRetry, r, r' => TcpEffect.FlightRetryFields r.flight r'.flight

/-- A field of `RowRecovery`. -/
inductive RFld where
  | newreno_sync | limited_sync | retrans_origin_sync | rto_sync | handoff_sync
  | syn_resent_timeout | karn_unsampled | rto_est_sync | last_send_sync | deferred_origin
  | una_since_far | flight_cover | resent_sync | dup_idle | fast_gate | go_back | go_back_pending
  | rxt_high | lost_owed | spec_round | r1
  | iw_count | lt_credit | recover_cover | timer_start | hold_start
  deriving DecidableEq, Repr

section
variable {Bf Rn : Type}

/-- Every field. -/
def RFld.all : List RFld :=
  [.newreno_sync, .limited_sync, .retrans_origin_sync, .rto_sync, .handoff_sync,
    .syn_resent_timeout, .karn_unsampled, .rto_est_sync, .last_send_sync, .deferred_origin,
    .una_since_far, .flight_cover, .resent_sync, .dup_idle, .fast_gate, .go_back,
    .go_back_pending, .rxt_high, .lost_owed, .spec_round, .r1, .iw_count, .lt_credit,
    .recover_cover, .timer_start, .hold_start]

/-- The statement of field `f` for `row` against `inc`. -/
def RFld.holds : RFld → conn.Conn Bf Rn → Inc Msg → Prop
  | .newreno_sync, row, inc => HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    (∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      e = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      row.send.una.val ≤ row.congestion.recover.val + 1 ∧
      (row.congestion.recover.val + 1 ≤ row.send.max.val ∨
        (row.send.una.val = row.send.max.val ∧ row.congestion.recover.val = row.send.una.val ∧
          row.congestion.recovery ≠ .Fast))) ∧
    (newRenoRecoveryEnd inc.agreed (entries inc.log) = none →
      row.congestion.recover.val + 1 < row.send.una.val)
  | .limited_sync, row, inc => HasFourTuple row.state → established inc.agreed inc.proto = true →
    (lossEpisode inc.agreed (entries inc.log)).1 = none →
    dupAcks inc.agreed (entries inc.log) < 3 →
    limitedSent inc.agreed (entries inc.log) ≤ row.send_cold.limited_sent.val
  | .retrans_origin_sync, row, inc => HasFourTuple row.state →
    row.send.una.val < row.send.max.val →
    earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
    ordinaryRtoStallSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) =
      some row.retrans.retry_since.val ∧
    row.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
        U8.max
  | .rto_sync, row, inc => HasFourTuple row.state → row.send.iss.val < row.send.max.val →
    ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (row.congestion.recover.val + 1) ∧
      row.send.una.val ≤ row.congestion.recover.val ∧
      row.congestion.recover.val + 1 ≤ row.send.max.val
  | .handoff_sync, row, inc => HasFourTuple row.state → row.send.una = row.send.max →
    (row.retrans.first_handoff = .Deferred →
      ∃ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o ∧
        o.seq = UInt32.ofNat row.send.una.val ∧ o.time = row.retrans.retry_since.val ∧
        earliestRtoPosition inc.agreed (entries inc.log) = some (UInt32.ofNat row.send.una.val) ∧
        row.retrans.retransmissions.val =
          min (retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
            U8.max) ∧
    (row.retrans.first_handoff = .None → deferredRtoOrigin inc.agreed (entries inc.log) = none)
  | .syn_resent_timeout, row, inc => row.state = .SynSent →
    1 < ((ourSyns inc.proto).filter (·.isInitialSyn)).length →
    row.congestion.recovery = .Timeout
  | .karn_unsampled, row, inc => KarnUnsampled row inc
  | .rto_est_sync, row, inc => RtoEst row inc
  | .last_send_sync, row, inc => LastSendLe row inc
  | .deferred_origin, row, inc => HasFourTuple row.state → DeferredOriginRowInv row inc
  | .una_since_far, row, _ => UnaSinceFar row
  | .flight_cover, row, inc => FlightCover row inc
  | .resent_sync, row, inc => ResentSync row inc
  | .dup_idle, row, inc => DupIdle row inc
  | .fast_gate, row, inc => FastGate row inc
  | .go_back, row, inc => GoBackCover row inc
  | .go_back_pending, row, inc => GoBackPending row inc
  | .rxt_high, row, inc => RxtHigh row inc
  | .lost_owed, row, _ => LostFast row
  | .spec_round, row, inc => SpecRound row inc
  | .iw_count, row, inc => TcpLayerTopRowIwCount.IwCount row inc
  | .lt_credit, row, inc => TcpLayerTopRowIwCount.LtCredit row inc
  | .r1, row, inc => R1Row row inc
  | .recover_cover, row, inc => RecoverCover row inc
  | .timer_start, row, inc => TimerStart row inc
  | .hold_start, row, inc => HoldStart row inc

/-- The row parts field `f` reads. -/
def RFld.reads : RFld → List RPart
  | .newreno_sync => [.state, .sendIss, .sendUna, .sendMax, .recover, .recovery]
  | .limited_sync => [.state, .limitedSent]
  | .retrans_origin_sync => [.state, .sendUna, .sendMax, .retryClock]
  | .rto_sync => [.state, .sendIss, .sendUna, .sendMax, .recover]
  | .handoff_sync => [.state, .sendUna, .sendMax, .handoff, .retryClock]
  | .syn_resent_timeout => [.state, .recovery]
  | .karn_unsampled => [.state, .stamps, .karn, .sendUna, .sendMax]
  | .rto_est_sync => [.state, .rtt]
  | .last_send_sync => [.state, .lastSend]
  | .deferred_origin => [.state, .sendIss, .sendUna, .sendMax, .sendWindow, .handoff,
      .timerRetransmit, .timerHold, .probeSince]
  | .una_since_far => [.state, .sendUna, .sendMax, .handoff, .retryClock, .timerRetransmit]
  | .flight_cover => [.state, .sendIss, .sendUna, .sendMax, .sendFin, .largestFlight]
  | .resent_sync => [.state, .sendIss, .sendUna, .sendMax, .resentEnd, .recovery]
  | .dup_idle => [.state, .sendUna, .sendMax]
  | .fast_gate => [.state, .sendNext, .sendMax, .recover, .recovery, .repair, .sackAgreed,
      .resend, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit]
  | .go_back => [.state, .sendUna, .sendNext, .sendMax]
  | .go_back_pending => [.state, .sendIss, .sendUna, .sendNext, .sendMax]
  | .rxt_high => [.four, .sendUna, .sendMax, .sendFin, .rxt]
  | .lost_owed => [.four, .sendUna, .sendMax, .resend, .recovery]
  | .spec_round => [.four, .recovery, .repair, .sendUna, .epBudget, .epSent, .epPartial,
      .epRoundUntil, .epLastSeq, .resend]
  | .iw_count => [.four, .sendIss, .sendUna, .sendMax, .sendFin, .sendBufLen, .iwBit, .iwSent,
      .cwnd, .mss, .recovery, .ntw]
  | .lt_credit => [.four, .limitedCredit, .ntw]
  | .recover_cover => [.state, .sendUna, .sendMax, .recover]
  | .timer_start => [.four, .ntw, .sendUna, .sendMax, .handoff, .retryClock, .timerRetransmit, .rtt]
  | .hold_start => [.four, .ntw, .sendUna, .sendMax, .handoff, .timerRetransmit, .timerHold, .rtt]
  | .r1 => [.four, .sendIss, .sendUna, .sendNext, .sendMax, .sendFin, .sendWindow, .recover,
      .recovery, .pathRetry, .retryClock, .handoff, .probeSince, .r1Advised, .reportSwitch, .probeAnswered]

/-- Field `f` holds against `inc'` for every row it holds for against `inc`. -/
def RFld.LogKept (f : RFld) (inc inc' : Inc Msg) : Prop :=
  ∀ row : conn.Conn Bf Rn, f.holds row inc → f.holds row inc'

/-- Field `f` reads a part in `changed` or is not in `logKept`. -/
def RFld.Touched (f : RFld) (changed : List RPart) (logKept : List RFld) : Bool :=
  f.reads.any (fun p => decide (p ∈ changed)) || decide (f ∉ logKept)

/-- Each field of a record. -/
theorem RFld.of_rec {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : RowRecovery row inc) :
    ∀ f : RFld, f.holds row inc
  | .newreno_sync => h.newreno_sync
  | .limited_sync => h.limited_sync
  | .retrans_origin_sync => h.retrans_origin_sync
  | .rto_sync => h.rto_sync
  | .handoff_sync => h.handoff_sync
  | .syn_resent_timeout => h.syn_resent_timeout
  | .karn_unsampled => h.karn_unsampled
  | .rto_est_sync => h.rto_est_sync
  | .last_send_sync => h.last_send_sync
  | .deferred_origin => h.deferred_origin
  | .una_since_far => h.una_since_far
  | .flight_cover => h.flight_cover
  | .resent_sync => h.resent_sync
  | .dup_idle => h.dup_idle
  | .fast_gate => h.fast_gate
  | .go_back => h.go_back
  | .go_back_pending => h.go_back_pending
  | .rxt_high => h.rxt_high
  | .lost_owed => h.lost_owed
  | .spec_round => h.spec_round
  | .iw_count => h.iw_count
  | .lt_credit => h.lt_credit
  | .r1 => h.r1
  | .recover_cover => h.recover_cover
  | .timer_start => h.timer_start
  | .hold_start => h.hold_start

/-- A record from its fields. -/
theorem RowRecovery.ofFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ∀ f : RFld, f.holds row inc) : RowRecovery row inc :=
  ⟨h .newreno_sync, h .limited_sync, h .retrans_origin_sync, h .rto_sync, h .handoff_sync,
    h .syn_resent_timeout, h .karn_unsampled, h .rto_est_sync, h .last_send_sync,
    h .deferred_origin, h .una_since_far, h .flight_cover, h .resent_sync, h .dup_idle,
    h .fast_gate, h .go_back, h .go_back_pending, h .rxt_high, h .lost_owed, h .spec_round, h .r1, h .iw_count, h .lt_credit,
    h .recover_cover, h .timer_start, h .hold_start⟩

/-- Every field holds for a row without a four-tuple (CLOSED, LISTEN), against any log: each
is about a connected row. -/
theorem RFld.of_not_four (f : RFld) {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : f.holds row inc := by
  cases f
  case syn_resent_timeout => exact fun st => absurd (by rw [st]; trivial) h
  case r1 => exact R1Row.of_not_four h
  case timer_start => exact .of_not_four h
  case hold_start => exact .of_not_timed fun f => h f.1
  all_goals exact fun four => absurd four h

/-- **Each field across a row change.** A field holds for a row that keeps
every part it reads, against the same log. -/
theorem RFld.row_frame (f : RFld) {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (same : ∀ p ∈ f.reads, p.Same row row') (h : f.holds row inc) : f.holds row' inc := by
  have e : ∀ p, p ∈ f.reads → p.Same row row' := same
  cases f with
  | newreno_sync =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have i : row'.send.iss = row.send.iss := e .sendIss (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have r : row'.congestion.recover = row.congestion.recover := e .recover (by simp [RFld.reads])
    have v : row'.congestion.recovery = row.congestion.recovery := e .recovery (by simp [RFld.reads])
    simpa only [RFld.holds, s, i, u, m, r, v] using h
  | limited_sync =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have l : row'.send_cold.limited_sent = row.send_cold.limited_sent :=
      e .limitedSent (by simp [RFld.reads])
    simpa only [RFld.holds, s, l] using h
  | retrans_origin_sync =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    obtain ⟨c1, c2⟩ : row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions :=
      e .retryClock (by simp [RFld.reads])
    simpa only [RFld.holds, s, u, m, c1, c2] using h
  | rto_sync =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have i : row'.send.iss = row.send.iss := e .sendIss (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have r : row'.congestion.recover = row.congestion.recover := e .recover (by simp [RFld.reads])
    simpa only [RFld.holds, s, i, u, m, r] using h
  | handoff_sync =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have d : row'.retrans.first_handoff = row.retrans.first_handoff :=
      e .handoff (by simp [RFld.reads])
    obtain ⟨c1, c2⟩ : row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions :=
      e .retryClock (by simp [RFld.reads])
    simpa only [RFld.holds, s, u, m, d, c1, c2] using h
  | syn_resent_timeout =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have r : row'.congestion.recovery = row.congestion.recovery :=
      e .recovery (by simp [RFld.reads])
    simpa only [RFld.holds, s, r] using h
  | karn_unsampled =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have st : row'.agreed.stamps = row.agreed.stamps := e .stamps (by simp [RFld.reads])
    have k : row'.karn = row.karn := e .karn (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    simpa only [RFld.holds, KarnUnsampled, s, st, k, u, m] using h
  | rto_est_sync =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have r : row'.rtt = row.rtt := e .rtt (by simp [RFld.reads])
    simpa only [RFld.holds, RtoEst, s, r] using h
  | last_send_sync =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have l : row'.incarnation.last_send = row.incarnation.last_send :=
      e .lastSend (by simp [RFld.reads])
    simpa only [RFld.holds, LastSendLe, s, l] using h
  | deferred_origin =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have i : row'.send.iss = row.send.iss := e .sendIss (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have w : row'.send.window = row.send.window := e .sendWindow (by simp [RFld.reads])
    have d : row'.retrans.first_handoff = row.retrans.first_handoff :=
      e .handoff (by simp [RFld.reads])
    have t : row'.timers.retransmit = row.timers.retransmit :=
      e .timerRetransmit (by simp [RFld.reads])
    have th : row'.ecn.timer_hold = row.ecn.timer_hold := (e .timerHold (by simp [RFld.reads])).1
    have p : row'.retrans.probe_since = row.retrans.probe_since :=
      e .probeSince (by simp [RFld.reads])
    intro four
    rw [s] at four
    have o := h four
    exact ⟨by rw [s, u, m, t, th, d]; exact o.unheld_deferred,
      by rw [u, m, d]; exact o.flight_no_handoff,
      by rw [s, d]; exact o.non_live_no_handoff,
      by rw [s, d]; exact o.fin_acked_no_handoff,
      o.syn_prefix_sync,
      by rw [s, u, m, d, i, w, p]; exact o.idle_probe_sync,
      o.idle_probe_far.of_same (fun f => s ▸ f) u m i p⟩
  | timer_start =>
    have s : HasFourTuple row'.state → HasFourTuple row.state := e .four (by simp [RFld.reads])
    have w : row'.state ≠ .TimeWait → row.state ≠ .TimeWait := e .ntw (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have d : row'.retrans.first_handoff = row.retrans.first_handoff := e .handoff (by simp [RFld.reads])
    obtain ⟨c, -⟩ : row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions := e .retryClock (by simp [RFld.reads])
    have t : row'.timers.retransmit = row.timers.retransmit := e .timerRetransmit (by simp [RFld.reads])
    have r : row'.rtt = row.rtt := e .rtt (by simp [RFld.reads])
    exact TimerStart.of_same h (fun f => ⟨s f.1, w f.2⟩) u m d c t (by rw [r])
  | hold_start =>
    exact HoldStart.of_same h
      (fun f => ⟨e .four (by simp [RFld.reads]) f.1, e .ntw (by simp [RFld.reads]) f.2⟩)
      (e .sendUna (by simp [RFld.reads])) (e .sendMax (by simp [RFld.reads]))
      (e .handoff (by simp [RFld.reads])) (e .timerRetransmit (by simp [RFld.reads]))
      (e .timerHold (by simp [RFld.reads])) (congrArg (·.rto) (e .rtt (by simp [RFld.reads])))
  | una_since_far =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have d : row'.retrans.first_handoff = row.retrans.first_handoff :=
      e .handoff (by simp [RFld.reads])
    obtain ⟨c1, -⟩ : row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions :=
      e .retryClock (by simp [RFld.reads])
    have t : row'.timers.retransmit = row.timers.retransmit :=
      e .timerRetransmit (by simp [RFld.reads])
    exact UnaSinceFar.of_same h (fun f => by rw [s] at f; exact f) u m d c1 t
  | flight_cover =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have i : row'.send.iss = row.send.iss := e .sendIss (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have fn : row'.send.fin = row.send.fin := e .sendFin (by simp [RFld.reads])
    have l : row'.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment :=
      e .largestFlight (by simp [RFld.reads])
    simpa only [RFld.holds, FlightCover, s, i, u, m, fn, l] using h
  | resent_sync =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have i : row'.send.iss = row.send.iss := e .sendIss (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have re : row'.send_cold.timer_resent = row.send_cold.timer_resent :=
      e .resentEnd (by simp [RFld.reads])
    have r : row'.congestion.recovery = row.congestion.recovery :=
      e .recovery (by simp [RFld.reads])
    exact ResentSync.of_same h (fun f => by rw [s] at f; exact f) i u m re r
      (fun _ => rfl) (fun _ => rfl)
  | dup_idle =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    exact DupIdle.of_same h (fun f => by rw [s] at f; exact f) u m (Or.inl rfl)
  | fast_gate =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have n : row'.send.next = row.send.next := e .sendNext (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have rc : row'.congestion.recover = row.congestion.recover := e .recover (by simp [RFld.reads])
    have ry : row'.congestion.recovery = row.congestion.recovery :=
      e .recovery (by simp [RFld.reads])
    have rp : row'.congestion.repair = row.congestion.repair := e .repair (by simp [RFld.reads])
    have sa : row'.agreed.sack = row.agreed.sack := e .sackAgreed (by simp [RFld.reads])
    have rs : row'.incarnation.resend = row.incarnation.resend := e .resend (by simp [RFld.reads])
    have lc : row'.send_cold.limited_credit = row.send_cold.limited_credit :=
      e .limitedCredit (by simp [RFld.reads])
    have b : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget :=
      e .epBudget (by simp [RFld.reads])
    have st : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent :=
      e .epSent (by simp [RFld.reads])
    have ep : row'.send_cold.ep_partial = row.send_cold.ep_partial :=
      e .epPartial (by simp [RFld.reads])
    have lb : (row'.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (row.cold_mask.val &&& conn.COLD_LIMITED.val) := e .limitedBit (by simp [RFld.reads])
    exact FastGate.of_same h (fun f => by rw [s] at f; exact f) (by rw [s]) n m ry rc rp sa rs
      lc b st ep (fun _ _ he => ⟨he, id⟩) (fun hl => by rw [lb]; exact hl)
  | go_back =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have n : row'.send.next = row.send.next := e .sendNext (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    simpa only [RFld.holds, GoBackCover, s, u, n, m] using h
  | go_back_pending =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have i : row'.send.iss = row.send.iss := e .sendIss (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have n : row'.send.next = row.send.next := e .sendNext (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    simpa only [RFld.holds, GoBackPending, s, i, u, n, m] using h
  | rxt_high =>
    have s : HasFourTuple row'.state → HasFourTuple row.state := e .four (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have fn : row'.send.fin = row.send.fin := e .sendFin (by simp [RFld.reads])
    have x : row'.send_cold.rxt = row.send_cold.rxt := e .rxt (by simp [RFld.reads])
    exact RxtHigh.of_step h s u (Nat.le_of_eq (by rw [m])) (fun p hp => by rw [fn]; exact hp) x
  | lost_owed =>
    have s : HasFourTuple row'.state → HasFourTuple row.state := e .four (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have rs : row'.incarnation.resend = row.incarnation.resend := e .resend (by simp [RFld.reads])
    have ry : row'.congestion.recovery = row.congestion.recovery :=
      e .recovery (by simp [RFld.reads])
    exact LostFast.of_same h s u m rs ry
  | spec_round =>
    have four : HasFourTuple row'.state → HasFourTuple row.state := e .four (by simp [RFld.reads])
    have recovery : row'.congestion.recovery = row.congestion.recovery := e .recovery (by simp [RFld.reads])
    have repair : row'.congestion.repair = row.congestion.repair := e .repair (by simp [RFld.reads])
    have una : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have budget : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget := e .epBudget (by simp [RFld.reads])
    have count : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent := e .epSent (by simp [RFld.reads])
    have phase : row'.send_cold.ep_partial = row.send_cold.ep_partial := e .epPartial (by simp [RFld.reads])
    have deadline : row'.send_cold.ep_round_until = row.send_cold.ep_round_until := e .epRoundUntil (by simp [RFld.reads])
    have last : row'.send_cold.ep_last_seq = row.send_cold.ep_last_seq := e .epLastSeq (by simp [RFld.reads])
    have resend : row'.incarnation.resend = row.incarnation.resend := e .resend (by simp [RFld.reads])
    intro live established episode fast
    rw [repair, una, budget, count, phase, deadline, last, resend]
    exact h (four live) established episode (recovery ▸ fast)
  | iw_count =>
    exact TcpLayerTopRowIwCount.IwCount.of_same h (e .four (by simp [RFld.reads]))
      (e .sendIss (by simp [RFld.reads])) (e .sendUna (by simp [RFld.reads]))
      (e .sendMax (by simp [RFld.reads])) (e .sendFin (by simp [RFld.reads]))
      (e .sendBufLen (by simp [RFld.reads])) (e .iwBit (by simp [RFld.reads]))
      (e .iwSent (by simp [RFld.reads])) (e .cwnd (by simp [RFld.reads]))
      (e .mss (by simp [RFld.reads])) (e .recovery (by simp [RFld.reads]))
      (TcpLayerTopRowIwCount.IwLogKept.rfl inc) (e .ntw (by simp [RFld.reads]))
  | lt_credit =>
    exact TcpLayerTopRowIwCount.LtCredit.of_same h (e .four (by simp [RFld.reads]))
      (e .limitedCredit (by simp [RFld.reads])) (TcpLayerTopRowIwCount.LtLogKept.rfl inc)
      (e .ntw (by simp [RFld.reads]))
  | r1 =>
    have s : HasFourTuple row'.state → HasFourTuple row.state := e .four (by simp [RFld.reads])
    have i : row'.send.iss = row.send.iss := e .sendIss (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have n : row'.send.next = row.send.next := e .sendNext (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have w : row'.send.window = row.send.window := e .sendWindow (by simp [RFld.reads])
    have rc : row'.congestion.recover = row.congestion.recover := e .recover (by simp [RFld.reads])
    have ry : row'.congestion.recovery = row.congestion.recovery :=
      e .recovery (by simp [RFld.reads])
    obtain ⟨-, c2⟩ : row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions :=
      e .retryClock (by simp [RFld.reads])
    have d : row'.retrans.first_handoff = row.retrans.first_handoff :=
      e .handoff (by simp [RFld.reads])
    have p : row'.retrans.probe_since = row.retrans.probe_since :=
      e .probeSince (by simp [RFld.reads])
    have a : row'.retrans.r1_advised = row.retrans.r1_advised :=
      e .r1Advised (by simp [RFld.reads])
    have rs : row'.settings.reports = row.settings.reports := e .reportSwitch (by simp [RFld.reads])
    have pa : TcpEffect.resendAnswered row' = TcpEffect.resendAnswered row :=
      TcpEffect.resendAnswered_congr (e .probeAnswered (by simp [RFld.reads])) m u
    have old : R1Row row inc := h
    have fin : row'.send.fin = row.send.fin := e .sendFin (by simp [RFld.reads])
    have marks : TcpEffect.FlightRetryFields row.flight row'.flight :=
      e .pathRetry (by simp [RFld.reads])
    exact old.append_quiet (es := []) s i u m (fun may => may.of_le u (fun atUna => n.symm.trans (atUna.trans u)) fin (.of_fields marks)) rc ry d rfl (by simp) (by simp)
      (fun _ a' s' => ⟨by rw [← a]; exact a', by rw [← rs]; exact s'⟩)
      (fun c => c.of_same s i u m d w p pa fun _ => c2)
  | recover_cover =>
    have s : row'.state = row.state := e .state (by simp [RFld.reads])
    have u : row'.send.una = row.send.una := e .sendUna (by simp [RFld.reads])
    have m : row'.send.max = row.send.max := e .sendMax (by simp [RFld.reads])
    have r : row'.congestion.recover = row.congestion.recover := e .recover (by simp [RFld.reads])
    simpa only [RFld.holds, RecoverCover, s, u, m, r] using h

/-- **The frame theorem.** A step that changes only the row parts in `changed`
and keeps the log reading of the fields in `logKept` keeps every field that reads
no changed part and is in `logKept`; the step proves the touched fields. -/
theorem rowRecovery_frame {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowRecovery row inc)
    (changed : List RPart) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (logKept : List RFld) (hlog : ∀ f ∈ logKept, RFld.LogKept (Bf := Bf) (Rn := Rn) f inc inc')
    (hrest : ∀ f : RFld, f.Touched changed logKept = true → f.holds row' inc') :
    RowRecovery row' inc' := by
  refine RowRecovery.ofFields fun f => ?_
  cases ht : f.Touched changed logKept with
  | true => exact hrest f ht
  | false =>
    simp only [RFld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq,
      decide_eq_false_iff_not, Decidable.not_not] at ht
    exact f.row_frame (fun p hp => hrow p (ht.1 p hp)) (hlog f ht.2 row (RFld.of_rec h f))

/-- `lost_owed` reads no log. -/
theorem RFld.lost_owed_logKept (inc inc' : Inc Msg) :
    RFld.LogKept (Bf := Bf) (Rn := Rn) .lost_owed inc inc' := fun _ h => h

/-- `rxt_high` across entries that are no sends. -/
theorem RFld.rxt_high_logKept {inc inc' : Inc Msg} (agreed : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (log : entries inc'.log = entries inc.log ++ es)
    (nosent : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) :
    RFld.LogKept (Bf := Bf) (Rn := Rn) .rxt_high inc inc' :=
  fun _ h => RxtHigh.append_nosent h agreed es log nosent

/-- The fields kept across entries that are no sends, for any row: those that read no log
(`una_since_far`, `lost_owed`) and `rxt_high`. -/
theorem RFld.logKept_nosent {inc inc' : Inc Msg} (agreed : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (log : entries inc'.log = entries inc.log ++ es)
    (nosent : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) :
    ∀ f ∈ ([.una_since_far, .rxt_high, .lost_owed] : List RFld),
      RFld.LogKept (Bf := Bf) (Rn := Rn) f inc inc' := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fun _ h => h
  · exact RFld.rxt_high_logKept agreed es log nosent
  · exact RFld.lost_owed_logKept inc inc'

/-- As `logKept_nosent`, with <RST> sends among the entries. -/
theorem RFld.logKept_rst {inc inc' : Inc Msg} (agreed : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (log : entries inc'.log = entries inc.log ++ es)
    (rst : ∀ e ∈ es, ∀ s n, e = .sent s n → s.seg.header.flags.rst = true) :
    ∀ f ∈ ([.una_since_far, .rxt_high, .lost_owed] : List RFld),
      RFld.LogKept (Bf := Bf) (Rn := Rn) f inc inc' := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact fun _ h => h
  · exact fun _ h => RxtHigh.append_rst h agreed es log rst
  · exact RFld.lost_owed_logKept inc inc'

/-- `recover_cover` across entries with no timeout. -/
theorem RFld.recover_cover_logKept {inc inc' : Inc Msg} (agreed : inc'.agreed = inc.agreed)
    (es : List (Entry Msg)) (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    RFld.LogKept (Bf := Bf) (Rn := Rn) .recover_cover inc inc' :=
  fun _ h => RecoverCover.append h agreed es log quiet

/-- The fields that read no log, kept across any log change. -/
theorem RFld.logKept_rowOnly (inc inc' : Inc Msg) :
    ∀ f ∈ ([.una_since_far, .lost_owed] : List RFld),
      RFld.LogKept (Bf := Bf) (Rn := Rn) f inc inc' := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact fun _ h => h
  · exact RFld.lost_owed_logKept inc inc'

/-- Every field across the same log. -/
theorem RFld.logKept_same {inc inc' : Inc Msg} (same : inc' = inc) (f : RFld) :
    RFld.LogKept (Bf := Bf) (Rn := Rn) f inc inc' := fun _ h => by subst same; exact h

end

/-- After `refine rowRecovery_frame h changed hrow logKept hlog ?_`: one goal per touched field,
tagged by the field's name. -/
macro "rr_fields" : tactic =>
  `(tactic| (intro f hf; cases f <;> first
    | exact absurd hf (by decide)
    | (clear hf; dsimp only [TcpLayerTopRowRecovery.RFld.holds])))

/-- `∀ p, p ∉ changed → p.Same row row'` from equations between the fields of `row'` and of
`row` (rewritten by `simp only`). -/
syntax "rr_parts_by" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rr_parts_by [$hs,*]) =>
    `(tactic| (intro p hp; cases p <;> first
      | exact False.elim (hp (by decide))
      | assumption
      | (simp only [TcpLayerTopRowRecovery.RPart.Same, and_self, $hs,*]; done)
      | exact rfl
      | exact ⟨rfl, rfl⟩
      | exact ⟨rfl, rfl, rfl⟩
      | exact id
      | (simp only [TcpLayerTopRowRecovery.RPart.Same, $hs,*]; first | exact id | exact ⟨rfl, rfl, rfl⟩)))

#print axioms RFld.row_frame
#print axioms rowRecovery_frame

end TcpLayerTopRowRecovery
