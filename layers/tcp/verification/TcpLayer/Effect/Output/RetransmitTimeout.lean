import FictionetLayerTcp
import ReceiveBufferProofs
import TcpLayer.Lemmas.Row.StateRead

/-! # `Conn::retransmit_timeout`, the one place proofs read it

`retransmit_timeout` runs when the retransmission timer expires (RFC 6298
5.4 to 5.7, RFC 5681 section 3.1, RFC 9293 section 3.8.3). It first clears
limited transmit (`clear_limited_transmit`); call that row `c`. A timeout
with the timer running counts one more retransmission (`counted`), unless
it is a zero-window probe timeout the peer has answered. When the count
reaches R1 the row owes negative advice, and the first time it reaches R1
it marks `COLD_RX` and, with reports on, reports R1 (`advised`).

When the count is past R1 and the R2 time has passed (`r2Due`), the row
ends. A SYN-RECEIVED row reopened from TIME-WAIT with the old incarnation
saved goes back to it (`restore_time_wait_at`). A SYN-RECEIVED row that
`returns_to_listen` goes back to LISTEN (`passive_back_to_listen`). Any other
row is closed with the report `Aborted`, its buffers cleared (`close_row`).

Otherwise, with no data outstanding (SND.MAX = SND.UNA), the RTO backs off
for the first segment still waiting (`backoff_waiting_first`). With data
outstanding the row retransmits: SACKed ranges cleared, the loss marks of
fast recovery moved (`LossMarks`), and the congestion state cut (`Cut`):
no cut when only the zero-window probe is outstanding, else Reno's or
CUBIC's timeout. Then the cold mask is refreshed, the RTO backed off
(`expire`), SND.NXT goes back to SND.UNA (or the ISS for a SYN), and the
timer is armed one RTO from now.

`retransmit_timeout_effect` states a run as `RetransmitTimeoutRun`. It is
the only proof that unfolds `output.Conn.retransmit_timeout`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerRetransmitTimeout

open TcpLayerStateRead

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## What the body computes

`c` is the row after `clear_limited_transmit`. -/

/-- SND.UNA is still the ISS: the SYN is not acknowledged (Rust `syn`). -/
def synUnacked (c : conn.Conn B E) : Bool :=
  c.incarnation.send.una = c.incarnation.send.iss

/-- A zero-window probe timeout: the SYN is acknowledged and the peer's
window is zero (Rust `zwp`). -/
def zeroWindow (c : conn.Conn B E) : Bool :=
  (¬ (c.incarnation.send.una = c.incarnation.send.iss)) && (c.incarnation.send.window = 0#u64)

/-- When the timeout's retries started: the first probe for a zero window,
else the first retry. -/
def since (c : conn.Conn B E) : U64 :=
  if zeroWindow c then c.incarnation.retrans.probe_since else c.incarnation.retrans.retry_since

/-- The R2 time: the SYN's while the SYN is not acknowledged, else the
configured one. -/
def r2Limit (c : conn.Conn B E) : U64 :=
  if c.incarnation.send.una = c.incarnation.send.iss then c.incarnation.retrans.r2_syn_ms
  else c.settings.r2_ms

/-- Whether the peer answered a zero-window probe. -/
def answered (c : conn.Conn B E) : Bool :=
  match c.incarnation.probe_answered with
  | conn.Answered.No => false
  | conn.Answered.Yes => true

/-- A zero-window probe timeout the peer has answered: not a retransmission. -/
def probeAnswered (c : conn.Conn B E) : Bool :=
  zeroWindow c && answered c

/-- The retransmissions counted with this timeout. -/
def counted (c : conn.Conn B E) : U8 :=
  if (since c < seq.FAR) && (¬ probeAnswered c) then
    core.num.U8.saturating_add c.incarnation.retrans.retransmissions 1#u8
  else c.incarnation.retrans.retransmissions

/-- R1 is reached at this timeout. -/
def r1Reached (c : conn.Conn B E) : Bool :=
  ((since c < seq.FAR) && (counted c >= conn.R1_RETRANSMISSIONS)) && (¬ probeAnswered c)

/-- R2 is reached at this timeout, `el` milliseconds after `since`: the count
is past R1 and the R2 time has passed. -/
def r2Due (c : conn.Conn B E) (el : U64) : Bool :=
  ((((since c < seq.FAR) && (counted c > conn.R1_RETRANSMISSIONS)) && (r2Limit c < seq.FAR)) &&
    (el >= r2Limit c)) && (¬ probeAnswered c)

/-- Whether reports are on. -/
def reportsOn (c : conn.Conn B E) : Bool :=
  match c.settings.reports with
  | conn.ReportSwitch.Off => false
  | conn.ReportSwitch.On => true

/-- R1 is reached for the first time. -/
def firstR1 (c : conn.Conn B E) : Bool :=
  r1Reached c && !c.incarnation.retrans.r1_advised

/-- The cold mask: `COLD_RX` marked when R1 is first reached. -/
def coldMask (c : conn.Conn B E) : U8 :=
  if firstR1 c then c.incarnation.cold_mask ||| conn.COLD_RX else c.incarnation.cold_mask

/-- R1 has been advised. -/
def r1Advised (c : conn.Conn B E) : Bool :=
  r1Reached c || c.incarnation.retrans.r1_advised

/-- Negative advice is owed. -/
def adviceOwed (c : conn.Conn B E) : Bool :=
  r1Reached c || c.incarnation.retrans.negative_advice_owed

/-- The reports: R1 reported when it is first reached and reports are on. -/
def r1Reports (c : conn.Conn B E) : conn.Reports :=
  if firstR1 c && reportsOn c then { c.reports with r1 := true, pending := true } else c.reports

/-- The row with this timeout counted and R1 advised: the row every outcome
goes on with. -/
def advised (c : conn.Conn B E) : conn.Conn B E :=
  { c with
    incarnation := { c.incarnation with
      cold_mask := coldMask c
      retrans := { c.incarnation.retrans with
        retransmissions := counted c
        r1_advised := r1Advised c
        negative_advice_owed := adviceOwed c } }
    reports := r1Reports c }

/-- The row an R2 close hands to `close_row`: reported `Aborted`, its buffers
the cleared ones. -/
def aborted (x : conn.Conn B E) (sb rb : ring.Ring B) (ea sa : assemble.Runs E) : conn.Conn B E :=
  { x with
    reports := { x.reports with close := conn.CloseReport.Aborted, pending := true }
    sacked := sa
    send_buffer := sb
    recv_buffer := rb
    early := ea }

/-- Whether the row is in fast recovery. -/
def inFast (c : conn.Conn B E) : Bool :=
  match c.incarnation.congestion.recovery with
  | congestion.Recovery.None => false
  | congestion.Recovery.Fast => true
  | congestion.Recovery.Timeout => false

/-- SND.UNA was already resent by the timer (Rust `una_resent`). -/
def unaResent (c : conn.Conn B E) : Bool :=
  c.incarnation.send.una < c.incarnation.send_cold.timer_resent_end

/-- The cold send state: the loss marks `st` and `en`, the SACK resend and
extended-pacing counts cleared. -/
def sendCold (c : conn.Conn B E) (st en : U64) : conn.SendCold :=
  { c.incarnation.send_cold with
    prev_loss_start := st
    prev_loss_end := en
    sack_resent := 0#u64
    ep_seg_budget := 0#u64
    ep_seg_sent := 0#u64 }

/-- The incarnation `flight_beyond_probe` reads: Karn's sample dropped, the
ECN reduction marked at SND.MAX and its timer hold released, the cold send
state as `sendCold`. -/
def probed (c : conn.Conn B E) (st en : U64) : conn.Incarnation :=
  { (advised c).incarnation with
    karn := { c.incarnation.karn with active := false }
    ecn := { c.incarnation.ecn with reduced_until := c.incarnation.send.max, timer_hold := false }
    send_cold := sendCold c st en }

/-- Only the zero-window probe is outstanding: probing a closed window is
not loss. -/
def probeOnly (c : conn.Conn B E) (beyond : Bool) : Bool :=
  zeroWindow c && (¬ beyond)

/-- Whether ECN was agreed. -/
def ecnOn (c : conn.Conn B E) : Bool :=
  match c.incarnation.agreed.ecn with
  | conn.Ecn.Off => false
  | conn.Ecn.On => true

/-- CWR is owed after a loss cut: always with ECN on. -/
def cwrOwed (c : conn.Conn B E) : Bool :=
  if ecnOn c then true else c.incarnation.ecn.cwr_owed

/-- A loss cut `cg` in a closed window starts no timer recovery. -/
def closedCut (c : conn.Conn B E) (cg : congestion.Congestion) : congestion.Congestion :=
  if zeroWindow c then { cg with recovery := congestion.Recovery.None } else cg

/-- The row the retransmission hands to `refresh_cold_mask`: `probed` with
the cut congestion state `cg`, CWR owed `cwr`, the CC state `cc`, and the
SACKed ranges `sa`. -/
def cutRow (c : conn.Conn B E) (sa : assemble.Runs E) (st en : U64)
    (cg : congestion.Congestion) (cwr : Bool) (cc : conn.Cc) : conn.Conn B E :=
  { advised c with
    incarnation := { probed c st en with
      congestion := cg
      ecn := { (probed c st en).ecn with cwr_owed := cwr }
      cc := cc }
    sacked := sa }

/-- Where SND.NXT goes back to on the refreshed row `x`: the ISS for a SYN,
else SND.UNA. -/
def nextFrom (c x : conn.Conn B E) : U64 :=
  if c.incarnation.send.una = c.incarnation.send.iss then x.incarnation.send.iss
  else x.incarnation.send.una

/-- The refreshed row `x` with SND.NXT back and the backed-off RTT state `t`. -/
def rewound (c x : conn.Conn B E) (t : fictionet_core.rtt.Tcp) : conn.Conn B E :=
  { x with
    incarnation := { x.incarnation with
      send := { x.incarnation.send with next := nextFrom c x }
      rtt := t } }

/-- The oldest octet goes again from the timer when a closed window has
`un` octets unsent. -/
def resendOf (c : conn.Conn B E) (un : U64) : conn.Resend :=
  if zeroWindow c && (un > 0#u64) then conn.Resend.First else conn.Resend.No

/-- The row `rto_ms` reads: `rewound` with the resend set and no persist
timer. -/
def armed (c x : conn.Conn B E) (t : fictionet_core.rtt.Tcp) (un : U64) : conn.Conn B E :=
  { x with
    incarnation := { x.incarnation with
      resend := resendOf c un
      timers := { x.incarnation.timers with persist := seq.FAR }
      send := { x.incarnation.send with next := nextFrom c x }
      rtt := t } }

/-- The answer of a retransmission: `armed` with the retransmission timer
`rto` milliseconds from `now`. -/
def rearmed (c x : conn.Conn B E) (t : fictionet_core.rtt.Tcp) (un now rto : U64) :
    conn.Conn B E :=
  { x with
    incarnation := { x.incarnation with
      resend := resendOf c un
      timers := { x.incarnation.timers with
        retransmit := core.num.U64.saturating_add now rto
        persist := seq.FAR }
      send := { x.incarnation.send with next := nextFrom c x }
      rtt := t } }

/-! ## The run -/

/-- The loss marks of fast recovery: past the recovery point when a timeout
ends fast recovery, else kept. -/
inductive LossMarks (c : conn.Conn B E) : U64 → U64 → Prop
  /-- In fast recovery: the marks run from past `recover` to SND.MAX plus
  the loss flight. -/
  | fast {width : U64}
      (recovering : c.incarnation.congestion.recovery = congestion.Recovery.Fast)
      (span : seq.max64 c.incarnation.send_cold.loss_flight 1#u64 = ok width) :
      LossMarks c (core.num.U64.saturating_add c.incarnation.congestion.recover 1#u64)
        (core.num.U64.saturating_add c.incarnation.send.max width)
  /-- Not in fast recovery: the marks are kept. -/
  | kept (notFast : c.incarnation.congestion.recovery ≠ congestion.Recovery.Fast) :
      LossMarks c c.incarnation.send_cold.prev_loss_start c.incarnation.send_cold.prev_loss_end

/-- The congestion cut of a retransmission: the congestion state, whether
CWR is owed, and the CC state. -/
inductive Cut (c : conn.Conn B E) (beyond : Bool) :
    congestion.Congestion → Bool → conn.Cc → Prop
  /-- Only the zero-window probe is outstanding: no cut, recovery ends and
  `recover` is one below SND.MAX. -/
  | probe {recover : U64}
      (probing : probeOnly c beyond = true)
      (below : seq.sub0 c.incarnation.send.max 1#u64 = ok recover) :
      Cut c beyond
        { c.incarnation.congestion with
          duplicate_acks := 0#u64
          recovery := congestion.Recovery.None
          recover := recover }
        c.incarnation.ecn.cwr_owed c.incarnation.cc
  /-- Loss under Reno. -/
  | reno {fl : U64} {cg : congestion.Congestion}
      (loss : probeOnly c beyond = false)
      (algorithm : c.settings.algorithm = congestion.Algorithm.Reno)
      (flight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl)
      (timeout : congestion.timeout c.incarnation.congestion fl c.incarnation.send.max
        (unaResent c) = ok cg) :
      Cut c beyond (closedCut c cg) (cwrOwed c) c.incarnation.cc
  /-- Loss under CUBIC. -/
  | cubic {fl : U64} {cg : congestion.Congestion} {cb : congestion.Cubic}
      (loss : probeOnly c beyond = false)
      (algorithm : c.settings.algorithm = congestion.Algorithm.Cubic)
      (flight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl)
      (timeout : congestion.cubic_timeout c.incarnation.congestion c.incarnation.cc.cubic fl
        c.incarnation.send.max (unaResent c) = ok (cg, cb)) :
      Cut c beyond (closedCut c cg) (cwrOwed c) { c.incarnation.cc with cubic := cb }

/-- What a run of `retransmit_timeout` does. Every outcome starts with
`clear_limited_transmit` (`c`) and the time since the retries started
(`el`). -/
inductive RetransmitTimeoutRun (row : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- R2 reached, SYN-RECEIVED reopened from TIME-WAIT with the old
  incarnation saved: back to it. -/
  | timeWait {c r : conn.Conn B E} {el : U64}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM row = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (r2 : r2Due c el = true)
      (synRcvd : c.incarnation.state = .SynReceived)
      (fromTw : c.reopen.from_tw = true)
      (hasSaved : conn.ReopenState.has_saved c.reopen = ok true)
      (restore : arrive.Conn.restore_time_wait_at iR iM eR eM (advised c) now = ok r) :
      RetransmitTimeoutRun row now r
  /-- R2 reached, a SYN-RECEIVED row that returns to LISTEN: back to LISTEN. -/
  | listen {saved : Bool} {c r : conn.Conn B E} {el : U64}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM row = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (r2 : r2Due c el = true)
      (synRcvd : c.incarnation.state = .SynReceived)
      (hasSaved : conn.ReopenState.has_saved c.reopen = ok saved)
      (notRestored : (c.reopen.from_tw && saved) = false)
      (back : arrive.Conn.returns_to_listen iR iM eR eM (advised c) = ok true)
      (listen : arrive.Conn.passive_back_to_listen iR iM eR eM (advised c) = ok r) :
      RetransmitTimeoutRun row now r
  /-- R2 reached, any other row: closed `Aborted`, its buffers cleared. -/
  | close {saved back : Bool} {c r : conn.Conn B E} {el : U64} {sb rb : ring.Ring B}
      {ea sa : assemble.Runs E}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM row = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (r2 : r2Due c el = true)
      (hasSaved : conn.ReopenState.has_saved c.reopen = ok saved)
      (notRestored : ((synReceived c.incarnation.state && c.reopen.from_tw) && saved) = false)
      (stays : arrive.Conn.returns_to_listen iR iM eR eM (advised c) = ok back)
      (notBack : (synReceived c.incarnation.state && back) = false)
      (sendClear : ring.Ring.clear iR iM c.send_buffer = ok sb)
      (recvClear : ring.Ring.clear iR iM c.recv_buffer = ok rb)
      (earlyClear : assemble.Runs.clear eR eM c.early = ok ea)
      (sackedClear : assemble.Runs.clear eR eM c.sacked = ok sa)
      (closeRow : arrive.Conn.close_row iR iM eR eM (aborted (advised c) sb rb ea sa) = ok r) :
      RetransmitTimeoutRun row now r
  /-- R2 not reached, no data outstanding: the RTO backs off for the first
  segment still waiting. -/
  | waitingFirst {c r : conn.Conn B E} {el : U64}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM row = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (notR2 : r2Due c el = false)
      (waiting : c.incarnation.send.max = c.incarnation.send.una)
      (backoff : output.Conn.backoff_waiting_first iR iM eR eM (advised c) now (synUnacked c) =
        ok r) :
      RetransmitTimeoutRun row now r
  /-- R2 not reached, data outstanding: the row retransmits from SND.UNA. -/
  | retransmit {c x : conn.Conn B E} {el st en un rto : U64} {sa : assemble.Runs E}
      {beyond cwr : Bool} {cg : congestion.Congestion} {cc : conn.Cc}
      {t : fictionet_core.rtt.Tcp}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM row = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (notR2 : r2Due c el = false)
      (outstanding : c.incarnation.send.max ≠ c.incarnation.send.una)
      (sackedClear : assemble.Runs.clear eR eM c.sacked = ok sa)
      (marks : LossMarks c st en)
      (beyondProbe : conn.Incarnation.flight_beyond_probe (probed c st en) = ok beyond)
      (cut : Cut c beyond cg cwr cc)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (cutRow c sa st en cg cwr cc) = ok x)
      (expire : fictionet_core.rtt.Tcp.expire x.incarnation.rtt_config x.incarnation.rtt
        (synUnacked c) = ok t)
      (unsent : conn.Conn.unsent iR iM eR eM (rewound c x t) = ok un)
      (rtoMs : conn.Conn.rto_ms iR iM eR eM (armed c x t un) = ok rto) :
      RetransmitTimeoutRun row now (rearmed c x t un now rto)

/-! ## The translation's reads of `c` -/

private theorem since_read (c : conn.Conn B E) :
    (if (¬ (c.incarnation.send.una = c.incarnation.send.iss)) && (c.incarnation.send.window = 0#u64)
      then ok c.incarnation.retrans.probe_since
      else ok c.incarnation.retrans.retry_since : Result U64) = ok (since c) :=
  (apply_ite ok _ _ _).symm

private theorem limit_read (c : conn.Conn B E) :
    (if c.incarnation.send.una = c.incarnation.send.iss
      then ok (c.settings, c.incarnation.retrans.r2_syn_ms)
      else ok (c.settings, c.settings.r2_ms) : Result (conn.Settings × U64)) =
      ok (c.settings, r2Limit c) := by
  unfold r2Limit
  split <;> simp_all

private theorem answered_read (c : conn.Conn B E) :
    (match c.incarnation.probe_answered with
      | conn.Answered.No => ok false
      | conn.Answered.Yes => ok true : Result Bool) = ok (answered c) := by
  unfold answered
  cases c.incarnation.probe_answered <;> rfl

private theorem count_read (c : conn.Conn B E) :
    (if (since c < seq.FAR) && (¬ (((¬ (c.incarnation.send.una = c.incarnation.send.iss)) &&
        (c.incarnation.send.window = 0#u64)) && answered c))
      then ok (core.num.U8.saturating_add c.incarnation.retrans.retransmissions 1#u8)
      else ok c.incarnation.retrans.retransmissions : Result U8) = ok (counted c) :=
  (apply_ite ok _ _ _).symm

private theorem advice_read (c : conn.Conn B E) :
    (if ((since c < seq.FAR) && (counted c >= conn.R1_RETRANSMISSIONS)) &&
        (¬ (((¬ (c.incarnation.send.una = c.incarnation.send.iss)) &&
          (c.incarnation.send.window = 0#u64)) && answered c))
      then do
        let (i2, b3, s2, r1) ←
          if c.incarnation.retrans.r1_advised
          then
            ok (c.incarnation.cold_mask, c.incarnation.retrans.r1_advised, c.settings, c.reports)
          else
            do
            let i3 ← lift (c.incarnation.cold_mask ||| conn.COLD_RX)
            let b4 ←
              match c.settings.reports with
              | conn.ReportSwitch.Off => ok false
              | conn.ReportSwitch.On => ok true
            let r3 ←
              if b4
              then ok { c.reports with r1 := true, pending := true }
              else ok c.reports
            ok (i3, true, c.settings, r3)
        ok (i2, b3, true, s2, r1)
      else
        ok (c.incarnation.cold_mask, c.incarnation.retrans.r1_advised,
          c.incarnation.retrans.negative_advice_owed, c.settings, c.reports) :
        Result (U8 × Bool × Bool × conn.Settings × conn.Reports)) =
      ok (coldMask c, r1Advised c, adviceOwed c, c.settings, r1Reports c) := by
  unfold coldMask r1Advised adviceOwed r1Reports firstR1 reportsOn
  split
  · rename_i hr
    have reached : r1Reached c = true := hr
    cases c.incarnation.retrans.r1_advised <;> cases c.settings.reports <;>
      simp only [reached, lift, bind_ok, ↓reduceIte, Bool.false_eq_true, Bool.true_or,
        Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, uncurry_apply_pair]
  · rename_i hr
    have reached : r1Reached c = false := Bool.eq_false_iff.mpr hr
    simp only [reached, Bool.false_or, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem recovery_read (c : conn.Conn B E) :
    (match c.incarnation.congestion.recovery with
      | congestion.Recovery.None => ok (congestion.Recovery.None, false)
      | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, true)
      | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, false) :
        Result (congestion.Recovery × Bool)) =
      ok (c.incarnation.congestion.recovery, inFast c) := by
  unfold inFast
  cases c.incarnation.congestion.recovery <;> rfl

private theorem inFast_iff (c : conn.Conn B E) :
    inFast c = true ↔ c.incarnation.congestion.recovery = congestion.Recovery.Fast := by
  unfold inFast
  cases c.incarnation.congestion.recovery <;> simp

private theorem marks_iff (c : conn.Conn B E) (st en : U64) :
    (if inFast c
      then do
        let i4 ← lift (core.num.U64.saturating_add c.incarnation.congestion.recover 1#u64)
        let span ← seq.max64 c.incarnation.send_cold.loss_flight 1#u64
        let i5 ← lift (core.num.U64.saturating_add c.incarnation.send.max span)
        ok (i4, i5)
      else
        ok (c.incarnation.send_cold.prev_loss_start, c.incarnation.send_cold.prev_loss_end) :
        Result (U64 × U64)) = ok (st, en) ↔ LossMarks c st en := by
  constructor
  · intro h
    split at h
    · rename_i fast
      simp only [lift, bind_ok] at h
      obtain ⟨width, span, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .fast ((inFast_iff c).mp fast) span
    · rename_i slow
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .kept fun e => slow ((inFast_iff c).mpr e)
  · intro marks
    cases marks with
    | fast recovering span =>
      simp only [(inFast_iff c).mpr recovering, ↓reduceIte, lift, bind_ok, span]
    | kept notFast =>
      have slow : inFast c = false :=
        Bool.eq_false_iff.mpr fun e => notFast ((inFast_iff c).mp e)
      simp only [slow, Bool.false_eq_true, ↓reduceIte]

private theorem ecn_read (c : conn.Conn B E) :
    (match c.incarnation.agreed.ecn with
      | conn.Ecn.Off => ok (conn.Ecn.Off, false)
      | conn.Ecn.On => ok (conn.Ecn.On, true) : Result (conn.Ecn × Bool)) =
      ok (c.incarnation.agreed.ecn, ecnOn c) := by
  unfold ecnOn
  cases c.incarnation.agreed.ecn <;> rfl

private theorem cwr_read (c : conn.Conn B E) :
    (if ecnOn c then ok true else ok c.incarnation.ecn.cwr_owed : Result Bool) = ok (cwrOwed c) :=
  (apply_ite ok _ _ _).symm

private theorem closed_read (c : conn.Conn B E) (cg : congestion.Congestion) :
    (if (¬ (c.incarnation.send.una = c.incarnation.send.iss)) && (c.incarnation.send.window = 0#u64)
      then ok { cg with recovery := congestion.Recovery.None }
      else ok cg : Result congestion.Congestion) = ok (closedCut c cg) :=
  (apply_ite ok _ _ _).symm

/-- The translation's congestion cut is `Cut`. -/
private theorem cut_iff (c : conn.Conn B E) (beyond : Bool)
    (tup : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings) :
    (if ((¬ (c.incarnation.send.una = c.incarnation.send.iss)) &&
        (c.incarnation.send.window = 0#u64)) && (¬ beyond)
      then do
        let i4 ← seq.sub0 c.incarnation.send.max 1#u64
        ok (c.incarnation.agreed,
          { c.incarnation.congestion with
            duplicate_acks := 0#u64
            recovery := congestion.Recovery.None
            recover := i4 }, c.incarnation.ecn.cwr_owed, c.incarnation.cc, c.settings)
      else do
        let (e, b6) ←
          match c.incarnation.agreed.ecn with
          | conn.Ecn.Off => ok (conn.Ecn.Off, false)
          | conn.Ecn.On => ok (conn.Ecn.On, true)
        let b7 ← if b6 then ok true else ok c.incarnation.ecn.cwr_owed
        let flight ← congestion.flight c.incarnation.send.una c.incarnation.send.max
        let (c2, c3) ←
          match c.settings.algorithm with
          | congestion.Algorithm.Reno =>
            do
            let c4 ← congestion.timeout c.incarnation.congestion flight c.incarnation.send.max
              (unaResent c)
            ok (c4, c.incarnation.cc)
          | congestion.Algorithm.Cubic =>
            do
            let (c4, cb) ← congestion.cubic_timeout c.incarnation.congestion
              c.incarnation.cc.cubic flight c.incarnation.send.max (unaResent c)
            ok (c4, { c.incarnation.cc with cubic := cb })
        let c4 ←
          if (¬ (c.incarnation.send.una = c.incarnation.send.iss)) &&
            (c.incarnation.send.window = 0#u64)
          then ok { c2 with recovery := congestion.Recovery.None }
          else ok c2
        ok ({ c.incarnation.agreed with ecn := e }, c4, b7, c3, c.settings) :
        Result (conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings)) = ok tup ↔
      ∃ o : congestion.Congestion × Bool × conn.Cc,
        tup = (c.incarnation.agreed, o.1, o.2.1, o.2.2, c.settings) ∧ Cut c beyond o.1 o.2.1 o.2.2 := by
  constructor
  · intro h
    split at h
    · rename_i probing
      obtain ⟨recover, below, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := (Result.ok_injective h).symm
      exact ⟨(_, _, _), rfl, .probe probing below⟩
    · rename_i loss
      obtain ⟨p, hp, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hp.symm.trans (ecn_read c))
      simp only [uncurry_apply_pair] at h
      obtain ⟨b7, hb7, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hb7.symm.trans (cwr_read c))
      obtain ⟨fl, flight, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨⟨cg, cc⟩, hcc, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨c4, hc4, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hc4.symm.trans (closed_read c cg))
      obtain rfl := (Result.ok_injective h).symm
      split at hcc
      · rename_i algorithm
        obtain ⟨c5, timeout, hcc⟩ := ReceiveBufferProofs.bind_ok_inv hcc
        simp only [Result.ok.injEq, Prod.mk.injEq] at hcc
        obtain ⟨rfl, rfl⟩ := hcc
        exact ⟨(_, _, _), rfl, .reno (Bool.eq_false_iff.mpr loss) algorithm flight timeout⟩
      · rename_i algorithm
        obtain ⟨⟨c5, cb⟩, timeout, hcc⟩ := ReceiveBufferProofs.bind_ok_inv hcc
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at hcc
        obtain ⟨rfl, rfl⟩ := hcc
        exact ⟨(_, _, _), rfl, .cubic (Bool.eq_false_iff.mpr loss) algorithm flight timeout⟩
  · rintro ⟨⟨cg, cwr, cc⟩, rfl, cut⟩
    cases cut with
    | probe probing below =>
      split
      · simp only [below, bind_ok]
      · rename_i notOnly
        exact absurd probing notOnly
    | reno loss algorithm flight timeout =>
      split
      · rename_i probing
        nomatch probing.symm.trans loss
      · refine (congrArg (Aeneas.Std.bind · _) (ecn_read c)).trans ?_
        simp only [bind_ok, uncurry_apply_pair, cwr_read, flight, algorithm, timeout, closed_read]
        rfl
    | cubic loss algorithm flight timeout =>
      split
      · rename_i probing
        nomatch probing.symm.trans loss
      · refine (congrArg (Aeneas.Std.bind · _) (ecn_read c)).trans ?_
        simp only [bind_ok, uncurry_apply_pair, cwr_read, flight, algorithm, timeout, closed_read]
        rfl

private theorem next_read (c x : conn.Conn B E) :
    (if c.incarnation.send.una = c.incarnation.send.iss
      then ok x.incarnation.send.iss
      else ok x.incarnation.send.una : Result U64) = ok (nextFrom c x) :=
  (apply_ite ok _ _ _).symm

private theorem resend_read (c : conn.Conn B E) (un : U64) :
    (if ((¬ (c.incarnation.send.una = c.incarnation.send.iss)) &&
        (c.incarnation.send.window = 0#u64)) && (un > 0#u64)
      then ok conn.Resend.First
      else ok conn.Resend.No : Result conn.Resend) = ok (resendOf c un) :=
  (apply_ite ok _ _ _).symm

/-! ## The effect -/

theorem retransmit_timeout_to_run {row r : conn.Conn B E} {now : U64}
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok r) :
    RetransmitTimeoutRun iR iM eR eM row now r := by
  unfold output.Conn.retransmit_timeout at h
  obtain ⟨c, clear, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨sn, hsn, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hsn.symm.trans (since_read c))
  obtain ⟨el, elapsed, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨sr, hsr, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hsr.symm.trans (limit_read c))
  simp only [uncurry_apply_pair] at h
  obtain ⟨b, hb, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hb.symm.trans (answered_read c))
  obtain ⟨i, hi, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hi.symm.trans (count_read c))
  obtain ⟨adv, hadv, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hadv.symm.trans (advice_read c))
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i hR2
    obtain ⟨sf, hsf, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain rfl := Result.ok_injective (hsf.symm.trans (state_read c))
    simp only [uncurry_apply_pair] at h
    obtain ⟨saved, hasSaved, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    by_cases restored : ((synReceived c.incarnation.state && c.reopen.from_tw) && saved) = true
    · simp only [restored, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at restored
      obtain ⟨⟨hs, fromTw⟩, rfl⟩ := restored
      exact .timeWait clear elapsed hR2 (synReceived_of hs) fromTw hasSaved h
    · simp only [Bool.not_eq_true] at restored
      simp only [restored, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b5, hb5, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hb5.symm.trans (flag_of c.incarnation.state))
      obtain ⟨back, hback, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      by_cases goes : (synReceived c.incarnation.state && back) = true
      · simp only [goes, ↓reduceIte] at h
        simp only [Bool.and_eq_true] at goes
        obtain ⟨hs, rfl⟩ := goes
        refine .listen clear elapsed hR2 (synReceived_of hs) hasSaved ?_ hback h
        simpa [hs] using restored
      · simp only [Bool.not_eq_true] at goes
        simp only [goes, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨sb, sendClear, h⟩ := ReceiveBufferProofs.bind_ok_inv h
        obtain ⟨rb, recvClear, h⟩ := ReceiveBufferProofs.bind_ok_inv h
        obtain ⟨ea, earlyClear, h⟩ := ReceiveBufferProofs.bind_ok_inv h
        obtain ⟨sa, sackedClear, h⟩ := ReceiveBufferProofs.bind_ok_inv h
        exact .close clear elapsed hR2 hasSaved restored hback goes sendClear recvClear earlyClear
          sackedClear h
  · rename_i hR2
    have notR2 : r2Due c el = false := Bool.eq_false_iff.mpr hR2
    split at h
    · rename_i waiting
      exact .waitingFirst clear elapsed notR2 waiting h
    · rename_i outstanding
      obtain ⟨sa, sackedClear, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨rf, hrf, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hrf.symm.trans (recovery_read c))
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨st, en⟩, hmarks, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      have marks := (marks_iff c st en).mp hmarks
      simp only [uncurry_apply_pair] at h
      obtain ⟨beyond, beyondProbe, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨tup, hcut, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨o, rfl, cut⟩ := (cut_iff c beyond tup).mp hcut
      simp only [uncurry_apply_pair] at h
      obtain ⟨x, refresh, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨t, expire, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨nx, hnx, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hnx.symm.trans (next_read c x))
      obtain ⟨un, unsent, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨rs, hrs, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hrs.symm.trans (resend_read c un))
      obtain ⟨rto, rtoMs, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain rfl := (Result.ok_injective h).symm
      exact .retransmit clear elapsed notR2 outstanding sackedClear marks beyondProbe cut refresh
        expire unsent rtoMs

theorem retransmit_timeout_of_run {row r : conn.Conn B E} {now : U64}
    (run : RetransmitTimeoutRun iR iM eR eM row now r) :
    output.Conn.retransmit_timeout iR iM eR eM row now = ok r := by
  unfold output.Conn.retransmit_timeout
  cases run with
  | @timeWait c _ el clear elapsed r2 synRcvd fromTw hasSaved restore =>
    simp only [clear, bind_ok, since_read, elapsed, limit_read, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) (answered_read c)).trans ?_
    simp only [bind_ok, count_read]
    refine (congrArg (Aeneas.Std.bind · _) (advice_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    split
    · refine (congrArg (Aeneas.Std.bind · _) (state_read c)).trans ?_
      have hs : synReceived c.incarnation.state = true := by rw [synRcvd]; rfl
      simp only [uncurry_apply_pair, hasSaved, bind_ok, hs, fromTw, Bool.and_self, ↓reduceIte]
      exact restore
    · rename_i hn
      exact absurd r2 hn
  | @listen saved c _ el clear elapsed r2 synRcvd hasSaved notRestored back listen =>
    simp only [clear, bind_ok, since_read, elapsed, limit_read, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) (answered_read c)).trans ?_
    simp only [bind_ok, count_read]
    refine (congrArg (Aeneas.Std.bind · _) (advice_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    split
    · refine (congrArg (Aeneas.Std.bind · _) (state_read c)).trans ?_
      have hs : synReceived c.incarnation.state = true := by rw [synRcvd]; rfl
      have hq : ((synReceived c.incarnation.state && c.reopen.from_tw) && saved) = false := by
        simpa [hs] using notRestored
      simp only [uncurry_apply_pair, hasSaved, bind_ok, hq, Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (Aeneas.Std.bind · _) (flag_of c.incarnation.state)).trans ?_
      rw [bind_ok]
      refine (congrArg (Aeneas.Std.bind · _) back).trans ?_
      simp only [bind_ok, hs, Bool.and_self, ↓reduceIte]
      exact listen
    · rename_i hn
      exact absurd r2 hn
  | @close saved bk c _ el sb rb ea sa clear elapsed r2 hasSaved notRestored stays notBack
      sendClear recvClear earlyClear sackedClear closeRow =>
    simp only [clear, bind_ok, since_read, elapsed, limit_read, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) (answered_read c)).trans ?_
    simp only [bind_ok, count_read]
    refine (congrArg (Aeneas.Std.bind · _) (advice_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    split
    · refine (congrArg (Aeneas.Std.bind · _) (state_read c)).trans ?_
      simp only [uncurry_apply_pair, hasSaved, bind_ok, notRestored, Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (Aeneas.Std.bind · _) (flag_of c.incarnation.state)).trans ?_
      rw [bind_ok]
      refine (congrArg (Aeneas.Std.bind · _) stays).trans ?_
      simp only [bind_ok, notBack, Bool.false_eq_true, ↓reduceIte, sendClear, recvClear, earlyClear,
        sackedClear]
      exact closeRow
    · rename_i hn
      exact absurd r2 hn
  | @waitingFirst c _ el clear elapsed notR2 _ backoff =>
    simp only [clear, bind_ok, since_read, elapsed, limit_read, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) (answered_read c)).trans ?_
    simp only [bind_ok, count_read]
    refine (congrArg (Aeneas.Std.bind · _) (advice_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    split
    · rename_i hR2
      nomatch hR2.symm.trans notR2
    · exact backoff
  | @retransmit c x el st en un rto sa beyond cwr cg cc t clear elapsed notR2 _
      sackedClear marks beyondProbe cut refresh expire unsent rtoMs =>
    simp only [clear, bind_ok, since_read, elapsed, limit_read, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) (answered_read c)).trans ?_
    simp only [bind_ok, count_read]
    refine (congrArg (Aeneas.Std.bind · _) (advice_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    split
    · rename_i hR2
      nomatch hR2.symm.trans notR2
    · simp only [sackedClear, bind_ok]
      refine (congrArg (Aeneas.Std.bind · _) (recovery_read c)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (Aeneas.Std.bind · _) ((marks_iff c st en).mpr marks)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (Aeneas.Std.bind · _) beyondProbe).trans ?_
      rw [bind_ok]
      refine (congrArg (Aeneas.Std.bind · _)
        ((cut_iff c beyond _).mpr ⟨(cg, cwr, cc), rfl, cut⟩)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (Aeneas.Std.bind · _) refresh).trans ?_
      rw [bind_ok]
      refine (congrArg (Aeneas.Std.bind · _) expire).trans ?_
      simp only [bind_ok, next_read]
      refine (congrArg (Aeneas.Std.bind · _) unsent).trans ?_
      simp only [bind_ok, resend_read]
      refine (congrArg (Aeneas.Std.bind · _) rtoMs).trans ?_
      simp only [bind_ok, lift]
      rfl

theorem retransmit_timeout_effect (row : conn.Conn B E) (now : U64) (r : conn.Conn B E) :
    output.Conn.retransmit_timeout iR iM eR eM row now = ok r ↔
      RetransmitTimeoutRun iR iM eR eM row now r :=
  ⟨retransmit_timeout_to_run iR iM eR eM, retransmit_timeout_of_run iR iM eR eM⟩

end TcpLayerRetransmitTimeout
