import FictionetLayerTcp
import TcpLayer.Effect.Flight.CancelRetry
import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Effect.Alive.ResendAnswered
import ReceiveBufferProofs
import TcpLayer.Lemmas.Row.StateRead

/-! # `Conn::retransmit_timeout`, the one place proofs read it

`retransmit_timeout` runs when the retransmission timer expires (RFC 6298
5.4 to 5.7, RFC 5681 section 3.1, RFC 9293 section 3.8.3). It cancels
selective path repair and clears limited transmit. Call that row `c`. A timeout
with the timer running counts one more retransmission (`counted`), unless
it is a zero-window probe timeout the peer has answered. When the count
reaches R1 the row owes negative advice, and the first time it reaches R1
it marks `COLD_RX` and, with reports on, reports R1 (`advised`).

When the count is past R1 and the R2 time has passed (`r2Due`), the row
ends. A SYN-RECEIVED row that `returns_to_listen` goes back to LISTEN
(`passive_back_to_listen`). Any other row is closed with the report
`Aborted` and its buffers cleared.

Otherwise, with no data outstanding (SND.MAX = SND.UNA), the RTO backs off
for the first segment still waiting (`backoff_waiting_first`). With data
outstanding the row retransmits: SACKed ranges cleared, the loss marks of
fast recovery moved (`LossMarks`), and the congestion state cut (`Cut`) by
Reno's or CUBIC's timeout, with no timer recovery started in a closed
window. Then the cold mask is refreshed, the RTO backed off
(`expire`), SND.NXT goes back to SND.UNA (or the ISS for a SYN), and the
timer is armed one RTO from now.

The counting and the R2 close are `timeout_counted`, which the persist
timer shares; `timeout_counted_effect` states its run, for the row's own
`syn`, as `TimeoutCountedRun`. `retransmit_timeout_effect` states a run as
`RetransmitTimeoutRun`. It is the only proof that unfolds
`output.Conn.retransmit_timeout`.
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

/-- A zero-window probe timeout the peer has answered: not a retransmission. -/
def probeAnswered (c : conn.Conn B E) : Bool :=
  zeroWindow c && TcpEffect.resendAnswered c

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

/-- Counting a timeout marks no bit but `COLD_RX`. -/
theorem advised_bit (c : conn.Conn B E) (bit : U8) (other : conn.COLD_RX.val &&& bit.val = 0) :
    (advised c).incarnation.cold_mask.val &&& bit.val = c.incarnation.cold_mask.val &&& bit.val := by
  change (coldMask c).val &&& bit.val = _
  unfold coldMask
  split
  · rw [UScalar.val_or, Nat.and_or_distrib_right, other, Nat.or_zero]
  · rfl

/-- The row an R2 close hands to `close_row`: reported `Aborted`, its buffers
the cleared ones. -/
abbrev aborted (x : conn.Conn B E) (sb : ring.Ring B) (ea sa : assemble.Runs E) : conn.Conn B E :=
  TcpEffect.timedOutRow x .Aborted sb ea sa

/-- Whether the row is in fast recovery. -/
def inFast (c : conn.Conn B E) : Bool :=
  match c.incarnation.congestion.recovery with
  | congestion.Recovery.None => false
  | congestion.Recovery.Fast => true
  | congestion.Recovery.Timeout => false

/-- SND.UNA is in what the timer resent (Rust `una_resent`). -/
def unaResent (c : conn.Conn B E) : Bool :=
  c.incarnation.send_cold.timer_resent.start <= c.incarnation.send.una &&
    c.incarnation.send.una < c.incarnation.send_cold.timer_resent.end

/-- The cold send state: nothing past SND.UNA resent, the loss marks `st` and `en`, the SACK resend and
extended-pacing counts cleared. -/
def sendCold (c : conn.Conn B E) (st en : U64) : conn.SendCold :=
  { c.incarnation.send_cold with
    rxt := c.incarnation.send.una
    prev_loss_start := st
    prev_loss_end := en
    sack_resent := 0#u64
    ep_seg_budget := 0#u64
    ep_seg_sent := 0#u64
    sack_dups := 0#u8 }

/-- The incarnation of a retransmission before the cut: Karn's sample
dropped, the ECN timer hold released, and the cold send state as
`sendCold`. -/
def probed (c : conn.Conn B E) (st en : U64) : conn.Incarnation :=
  { (advised c).incarnation with
    karn := { c.incarnation.karn with active := false }
    ecn := { c.incarnation.ecn with timer_hold := false }
    send_cold := sendCold c st en }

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
the cut congestion state `cg`, CWR owed `cwr`, reduction marker `red`, the CC
state `cc`, and the SACKed ranges `sa`. -/
def cutRow (c : conn.Conn B E) (sa : assemble.Runs E) (st en : U64)
    (cg : congestion.Congestion) (cwr : Bool) (red : U64) (cc : conn.Cc) : conn.Conn B E :=
  { advised c with
    incarnation := { probed c st en with
      congestion := cg
      ecn := { (probed c st en).ecn with cwr_owed := cwr, reduced_until := red }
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
CWR is owed, the ECN reduction marker, and the CC state. -/
inductive Cut (c : conn.Conn B E) :
    congestion.Congestion → Bool → U64 → conn.Cc → Prop
  /-- Loss under Reno: the cut marks `reduced_until` at SND.MAX. -/
  | reno {fl : U64} {cg : congestion.Congestion}
      (algorithm : c.settings.algorithm = congestion.Algorithm.Reno)
      (flight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl)
      (timeout : congestion.timeout c.incarnation.congestion fl c.incarnation.send.max
        (unaResent c) = ok cg) :
      Cut c (closedCut c cg) (cwrOwed c) c.incarnation.send.max c.incarnation.cc
  /-- Loss under CUBIC: the cut marks `reduced_until` at SND.MAX. -/
  | cubic {fl : U64} {cg : congestion.Congestion} {cb : congestion.Cubic}
      (algorithm : c.settings.algorithm = congestion.Algorithm.Cubic)
      (flight : congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl)
      (timeout : congestion.cubic_timeout c.incarnation.congestion c.incarnation.cc.cubic fl
        c.incarnation.send.max (unaResent c) = ok (cg, cb)) :
      Cut c (closedCut c cg) (cwrOwed c) c.incarnation.send.max
        { c.incarnation.cc with cubic := cb }

/-- After resending, a listener's half-open connection with idle timers on
rearms them (`put_off`) so its user timeout runs from this resend: a segment
put off before was not that resend, so the mark is taken off. -/
inductive HalfOpenRearm (row : conn.Conn B E) : conn.Conn B E → Prop
  | arm {armed : conn.Conn B E}
      (resumes : (TcpEffect.halfOpenPassive row && TcpLayerIdleOn.idleOn row) = true)
      (arm : alive.Conn.arm_idle iR iM eR eM (TcpEffect.marked false row) = ok armed) :
      HalfOpenRearm row armed
  | keep
      (stays : (TcpEffect.halfOpenPassive row && TcpLayerIdleOn.idleOn row) = false) :
      HalfOpenRearm row row

/-- The row after the timeout cancels the active path-MTU retry. -/
abbrev retransmitCancelled (row : conn.Conn B E) : conn.Conn B E :=
  { row with flight := TcpEffect.flightCancelled row.flight }

/-- A timeout counted on the row `c` whose SYN is unacknowledged as
`synUnacked c` says, `el` milliseconds after the retries started: R2 ends
the row (`true`), or the row goes on `advised` (`false`). -/
inductive TimeoutCountedRun (c : conn.Conn B E) (now : U64) : Bool → conn.Conn B E → Prop
  /-- R2 reached, a SYN-RECEIVED row that returns to LISTEN: back to LISTEN. -/
  | listen {r : conn.Conn B E} {el : U64}
      (elapsed : seq.sub0 now (since c) = ok el)
      (r2 : r2Due c el = true)
      (synRcvd : c.incarnation.state = .SynReceived)
      (back : arrive.Conn.returns_to_listen iR iM eR eM (advised c) = ok true)
      (listen : arrive.Conn.passive_back_to_listen iR iM eR eM (advised c) = ok r) :
      TimeoutCountedRun c now true r
  /-- R2 reached, any other row: closed `Aborted`, its buffers cleared. -/
  | close {back : Bool} {r : conn.Conn B E} {el : U64} {sb : ring.Ring B}
      {ea sa : assemble.Runs E}
      (elapsed : seq.sub0 now (since c) = ok el)
      (r2 : r2Due c el = true)
      (stays : arrive.Conn.returns_to_listen iR iM eR eM (advised c) = ok back)
      (notBack : (synReceived c.incarnation.state && back) = false)
      (sendClear : ring.Ring.clear iR iM c.send_buffer = ok sb)
      (earlyClear : assemble.Runs.clear eR eM c.early = ok ea)
      (sackedClear : assemble.Runs.clear eR eM c.sacked = ok sa)
      (closeRow : arrive.Conn.close_row iR iM eR eM (aborted (advised c) sb ea sa) = ok r) :
      TimeoutCountedRun c now true r
  /-- R2 not reached: the row goes on with the timeout counted. -/
  | goOn {el : U64}
      (elapsed : seq.sub0 now (since c) = ok el)
      (notR2 : r2Due c el = false) :
      TimeoutCountedRun c now false (advised c)

/-- Every timeout outcome starts by cancelling path repair, clearing limited
transmit (`c`), and reading the time since the retries started (`el`). -/
inductive RetransmitTimeoutRun (row : conn.Conn B E) (now : U64) : conn.Conn B E → Prop
  /-- R2 reached, a SYN-RECEIVED row that returns to LISTEN: back to LISTEN. -/
  | listen {c r : conn.Conn B E} {el : U64}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM (retransmitCancelled row) = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (r2 : r2Due c el = true)
      (synRcvd : c.incarnation.state = .SynReceived)
      (back : arrive.Conn.returns_to_listen iR iM eR eM (advised c) = ok true)
      (listen : arrive.Conn.passive_back_to_listen iR iM eR eM (advised c) = ok r) :
      RetransmitTimeoutRun row now r
  /-- R2 reached, any other row: closed `Aborted`, its buffers cleared. -/
  | close {back : Bool} {c r : conn.Conn B E} {el : U64} {sb : ring.Ring B}
      {ea sa : assemble.Runs E}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM (retransmitCancelled row) = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (r2 : r2Due c el = true)
      (stays : arrive.Conn.returns_to_listen iR iM eR eM (advised c) = ok back)
      (notBack : (synReceived c.incarnation.state && back) = false)
      (sendClear : ring.Ring.clear iR iM c.send_buffer = ok sb)
      (earlyClear : assemble.Runs.clear eR eM c.early = ok ea)
      (sackedClear : assemble.Runs.clear eR eM c.sacked = ok sa)
      (closeRow : arrive.Conn.close_row iR iM eR eM (aborted (advised c) sb ea sa) = ok r) :
      RetransmitTimeoutRun row now r
  /-- R2 not reached, no data outstanding: the RTO backs off for the first
  segment still waiting. -/
  | waitingFirst {c r : conn.Conn B E} {el : U64}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM (retransmitCancelled row) = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (notR2 : r2Due c el = false)
      (waiting : c.incarnation.send.max = c.incarnation.send.una)
      (backoff : output.Conn.backoff_waiting_first iR iM eR eM (advised c) now (synUnacked c) =
        ok r) :
      RetransmitTimeoutRun row now r
  /-- R2 not reached, data outstanding: the row retransmits from SND.UNA. -/
  | retransmit {c x r : conn.Conn B E} {el st en red un rto : U64} {sa : assemble.Runs E}
      {cwr : Bool} {cg : congestion.Congestion} {cc : conn.Cc}
      {t : fictionet_core.rtt.Tcp}
      (clear : conn.Conn.clear_limited_transmit iR iM eR eM (retransmitCancelled row) = ok c)
      (elapsed : seq.sub0 now (since c) = ok el)
      (notR2 : r2Due c el = false)
      (outstanding : c.incarnation.send.max ≠ c.incarnation.send.una)
      (sackedClear : assemble.Runs.clear eR eM c.sacked = ok sa)
      (marks : LossMarks c st en)
      (cut : Cut c cg cwr red cc)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (cutRow c sa st en cg cwr red cc) = ok x)
      (expire : fictionet_core.rtt.Tcp.expire x.incarnation.rtt_config x.incarnation.rtt
        (synUnacked c) = ok t)
      (unsent : conn.Conn.unsent iR iM eR eM (rewound c x t) = ok un)
      (rtoMs : conn.Conn.rto_ms iR iM eR eM (armed c x t un) = ok rto)
      (rearm : HalfOpenRearm iR iM eR eM (rearmed c x t un now rto) r) :
      RetransmitTimeoutRun row now r

/-! ## The translation's reads of `c` -/

/-- The zero-window test the translation writes with `syn`. -/
private theorem zw_eq (c : conn.Conn B E) :
    ((¬ synUnacked c) && (c.incarnation.send.window = 0#u64) : Bool) = zeroWindow c := by
  unfold zeroWindow synUnacked
  by_cases h1 : c.incarnation.send.una = c.incarnation.send.iss <;> simp [h1]

private theorem since_read (c : conn.Conn B E) :
    (if (¬ synUnacked c) && (c.incarnation.send.window = 0#u64)
      then ok c.incarnation.retrans.probe_since
      else ok c.incarnation.retrans.retry_since : Result U64) = ok (since c) := by
  rw [zw_eq]
  exact (apply_ite ok _ _ _).symm

private theorem limit_read (c : conn.Conn B E) :
    (if synUnacked c
      then ok (c.settings, c.incarnation.retrans.r2_syn_ms)
      else ok (c.settings, c.settings.r2_ms) : Result (conn.Settings × U64)) =
      ok (c.settings, r2Limit c) := by
  unfold r2Limit synUnacked
  by_cases h1 : c.incarnation.send.una = c.incarnation.send.iss <;> simp [h1]

private theorem count_read (c : conn.Conn B E) :
    (if (since c < seq.FAR) && (¬ (((¬ synUnacked c) &&
        (c.incarnation.send.window = 0#u64)) && TcpEffect.resendAnswered c))
      then ok (core.num.U8.saturating_add c.incarnation.retrans.retransmissions 1#u8)
      else ok c.incarnation.retrans.retransmissions : Result U8) = ok (counted c) := by
  rw [zw_eq]
  exact (apply_ite ok _ _ _).symm

private theorem advice_read (c : conn.Conn B E) :
    (if ((since c < seq.FAR) && (counted c >= conn.R1_RETRANSMISSIONS)) &&
        (¬ (((¬ synUnacked c) && (c.incarnation.send.window = 0#u64)) && TcpEffect.resendAnswered c))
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
  rw [zw_eq]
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

/-- The translation's R2 test is `r2Due`. -/
private theorem r2_read (c : conn.Conn B E) (el : U64) :
    (((((since c < seq.FAR) && (counted c > conn.R1_RETRANSMISSIONS)) && (r2Limit c < seq.FAR)) &&
      (el >= r2Limit c)) &&
      (¬ (((¬ synUnacked c) && (c.incarnation.send.window = 0#u64)) && TcpEffect.resendAnswered c)) : Bool) =
      r2Due c el := by
  rw [zw_eq]
  rfl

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

private theorem rearm_read (y r : conn.Conn B E) :
    (do
      let b6 ← alive.Conn.half_open_passive iR iM eR eM y
      let b7 ← alive.Conn.idle_on iR iM eR eM y
      if b6 && b7 then alive.Conn.put_off iR iM eR eM y false else ok y) = ok r ↔
      HalfOpenRearm iR iM eR eM y r := by
  rw [TcpEffect.half_open_passive_eq, bind_ok, TcpLayerIdleOn.idle_on_eq, bind_ok]
  constructor
  · intro h
    cases hb : (TcpEffect.halfOpenPassive y && TcpLayerIdleOn.idleOn y)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := (Result.ok_injective h).symm
      exact .keep hb
    · simp only [hb, ↓reduceIte] at h
      rw [TcpEffect.put_off_eq, TcpEffect.putOff_armed false hb, ← TcpEffect.arm_idle_eq iR iM eR eM] at h
      exact .arm hb h
  · intro run
    cases run with
    | arm resumes arm =>
      simp only [resumes, ↓reduceIte]
      rw [TcpEffect.put_off_eq, TcpEffect.putOff_armed false resumes, ← TcpEffect.arm_idle_eq iR iM eR eM, arm]
    | keep stays => simp only [stays, Bool.false_eq_true, ↓reduceIte]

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

/-! ## The count -/

theorem timeout_counted_to_run {c s : conn.Conn B E} {now : U64} {b : Bool}
    (h : output.Conn.timeout_counted iR iM eR eM c now (synUnacked c) = ok (b, s)) :
    TimeoutCountedRun iR iM eR eM c now b s := by
  unfold output.Conn.timeout_counted at h
  obtain ⟨sn, hsn, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hsn.symm.trans (since_read c))
  obtain ⟨el, elapsed, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨sr, hsr, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hsr.symm.trans (limit_read c))
  simp only [uncurry_apply_pair] at h
  obtain ⟨b, hb, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hb.symm.trans (TcpEffect.resend_answered_eq iR iM eR eM c))
  obtain ⟨i, hi, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hi.symm.trans (count_read c))
  obtain ⟨adv, hadv, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain rfl := Result.ok_injective (hadv.symm.trans (advice_read c))
  simp only [uncurry_apply_pair] at h
  split at h
  · rename_i hR2
    have r2 : r2Due c el = true := (r2_read c el).symm.trans hR2
    obtain ⟨⟨state, syn⟩, readState, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := state_read_inv ((state_read c).symm.trans readState)
    simp only [uncurry_apply_pair] at h
    obtain ⟨back, hback, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    by_cases goes : (synReceived c.incarnation.state && back) = true
    · simp only [goes, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at goes
      obtain ⟨hs, rfl⟩ := goes
      obtain ⟨r, listen, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .listen elapsed r2 (synReceived_of hs) hback listen
    · have notBack := Bool.eq_false_iff.mpr goes
      simp only [notBack, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r, del, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨sb, ea, sa, sendClear, earlyClear, sackedClear, del⟩ :=
        (TcpEffect.delete_timed_out_effect iR iM eR eM (advised c) .Aborted r).mp del
      exact .close elapsed r2 hback notBack sendClear earlyClear sackedClear del
  · rename_i hR2
    have notR2 : r2Due c el = false := (r2_read c el).symm.trans (Bool.eq_false_iff.mpr hR2)
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .goOn elapsed notR2

theorem timeout_counted_of_run {c s : conn.Conn B E} {now : U64} {b : Bool}
    (run : TimeoutCountedRun iR iM eR eM c now b s) :
    output.Conn.timeout_counted iR iM eR eM c now (synUnacked c) = ok (b, s) := by
  unfold output.Conn.timeout_counted
  cases run with
  | @listen _ el elapsed r2 synRcvd back listen =>
    simp only [since_read, bind_ok, elapsed, limit_read, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) (TcpEffect.resend_answered_eq iR iM eR eM c)).trans ?_
    simp only [bind_ok, count_read]
    refine (congrArg (Aeneas.Std.bind · _) (advice_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair, r2_read, r2, ↓reduceIte]
    have hs : synReceived c.incarnation.state = true := by rw [synRcvd]; rfl
    refine (congrArg (Aeneas.Std.bind · _) (state_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) back).trans ?_
    simp only [bind_ok, hs, Bool.and_self, ↓reduceIte]
    refine (congrArg (Aeneas.Std.bind · _) listen).trans ?_
    simp only [bind_ok]
  | @close bk _ el sb ea sa elapsed r2 stays notBack sendClear earlyClear sackedClear closeRow =>
    simp only [since_read, bind_ok, elapsed, limit_read, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) (TcpEffect.resend_answered_eq iR iM eR eM c)).trans ?_
    simp only [bind_ok, count_read]
    refine (congrArg (Aeneas.Std.bind · _) (advice_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair, r2_read, r2, ↓reduceIte]
    refine (congrArg (Aeneas.Std.bind · _) (state_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) stays).trans ?_
    simp only [bind_ok, notBack, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (Aeneas.Std.bind · _)
      ((TcpEffect.delete_timed_out_effect iR iM eR eM (advised c) .Aborted _).mpr
        ⟨_, _, _, sendClear, earlyClear, sackedClear, closeRow⟩)).trans ?_
    simp only [bind_ok]
  | @goOn el elapsed notR2 =>
    simp only [since_read, bind_ok, elapsed, limit_read, uncurry_apply_pair]
    refine (congrArg (Aeneas.Std.bind · _) (TcpEffect.resend_answered_eq iR iM eR eM c)).trans ?_
    simp only [bind_ok, count_read]
    refine (congrArg (Aeneas.Std.bind · _) (advice_read c)).trans ?_
    simp only [bind_ok, uncurry_apply_pair, r2_read, notR2, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem timeout_counted_effect (c : conn.Conn B E) (now : U64) (b : Bool) (s : conn.Conn B E) :
    output.Conn.timeout_counted iR iM eR eM c now (synUnacked c) = ok (b, s) ↔
      TimeoutCountedRun iR iM eR eM c now b s :=
  ⟨timeout_counted_to_run iR iM eR eM, timeout_counted_of_run iR iM eR eM⟩

/-! ## The effect -/

theorem retransmit_timeout_to_run {row r : conn.Conn B E} {now : U64}
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok r) :
    RetransmitTimeoutRun iR iM eR eM row now r := by
  unfold output.Conn.retransmit_timeout at h
  rw [TcpEffect.flight_cancel_retry_eq, bind_ok] at h
  obtain ⟨c, clear, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨⟨b, s⟩, hcount, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases timeout_counted_to_run iR iM eR eM hcount with
  | listen elapsed r2 synRcvd back listen =>
    simp only [↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .listen clear elapsed r2 synRcvd back listen
  | close elapsed r2 stays notBack sendClear earlyClear sackedClear closeRow =>
    simp only [↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .close clear elapsed r2 stays notBack sendClear earlyClear sackedClear closeRow
  | goOn elapsed notR2 =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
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
      obtain ⟨p, hp, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hp.symm.trans (ecn_read c))
      simp only [uncurry_apply_pair] at h
      obtain ⟨b3, hb3, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hb3.symm.trans (cwr_read c))
      obtain ⟨fl, flight, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨⟨cg, cc⟩, hcc, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨c4, hc4, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hc4.symm.trans (closed_read c cg))
      obtain ⟨x, refresh, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨t, expire, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨nx, hnx, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hnx.symm.trans (next_read c x))
      obtain ⟨un, unsent, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain ⟨rs, hrs, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      obtain rfl := Result.ok_injective (hrs.symm.trans (resend_read c un))
      obtain ⟨rto, rtoMs, h⟩ := ReceiveBufferProofs.bind_ok_inv h
      simp only [lift, bind_ok] at h
      have rearm := (rearm_read iR iM eR eM _ r).mp h
      split at hcc
      · rename_i algorithm
        obtain ⟨c5, timeout, hcc⟩ := ReceiveBufferProofs.bind_ok_inv hcc
        simp only [Result.ok.injEq, Prod.mk.injEq] at hcc
        obtain ⟨rfl, rfl⟩ := hcc
        exact .retransmit clear elapsed notR2 outstanding sackedClear marks
          (.reno algorithm flight timeout) refresh expire unsent rtoMs rearm
      · rename_i algorithm
        obtain ⟨⟨c5, cb⟩, timeout, hcc⟩ := ReceiveBufferProofs.bind_ok_inv hcc
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at hcc
        obtain ⟨rfl, rfl⟩ := hcc
        exact .retransmit clear elapsed notR2 outstanding sackedClear marks
          (.cubic algorithm flight timeout) refresh expire unsent rtoMs rearm

theorem retransmit_timeout_of_run {row r : conn.Conn B E} {now : U64}
    (run : RetransmitTimeoutRun iR iM eR eM row now r) :
    output.Conn.retransmit_timeout iR iM eR eM row now = ok r := by
  unfold output.Conn.retransmit_timeout
  rw [TcpEffect.flight_cancel_retry_eq, bind_ok]
  cases run with
  | @listen c _ el clear elapsed r2 synRcvd back listen =>
    simp only [clear, bind_ok]
    refine (congrArg (Aeneas.Std.bind · _)
      (timeout_counted_of_run iR iM eR eM (.listen elapsed r2 synRcvd back listen))).trans ?_
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
  | @close bk c _ el sb ea sa clear elapsed r2 stays notBack
      sendClear earlyClear sackedClear closeRow =>
    simp only [clear, bind_ok]
    refine (congrArg (Aeneas.Std.bind · _)
      (timeout_counted_of_run iR iM eR eM
        (.close elapsed r2 stays notBack sendClear earlyClear sackedClear closeRow))).trans ?_
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
  | @waitingFirst c _ el clear elapsed notR2 waiting backoff =>
    simp only [clear, bind_ok]
    refine (congrArg (Aeneas.Std.bind · _)
      (timeout_counted_of_run iR iM eR eM (.goOn elapsed notR2))).trans ?_
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    split
    · exact backoff
    · rename_i hw
      exact absurd waiting hw
  | @retransmit c x _ el st en red un rto sa cwr cg cc t clear elapsed notR2 outstanding
      sackedClear marks cut refresh expire unsent rtoMs rearm =>
    simp only [clear, bind_ok]
    refine (congrArg (Aeneas.Std.bind · _)
      (timeout_counted_of_run iR iM eR eM (.goOn elapsed notR2))).trans ?_
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hw
      exact absurd hw outstanding
    · refine (congrArg (Aeneas.Std.bind · _) sackedClear).trans ?_
      rw [bind_ok]
      refine (congrArg (Aeneas.Std.bind · _) (recovery_read c)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (Aeneas.Std.bind · _) ((marks_iff c st en).mpr marks)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (Aeneas.Std.bind · _) (ecn_read c)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      refine (congrArg (Aeneas.Std.bind · _) (cwr_read c)).trans ?_
      rw [bind_ok]
      cases cut with
      | @reno fl cg0 algorithm flight timeout =>
        refine (congrArg (Aeneas.Std.bind · _) flight).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) (show _ = ok (cg0, c.incarnation.cc) by
          split
          · exact (congrArg (Aeneas.Std.bind · _) timeout).trans
              (by simp only [bind_ok]; rfl)
          · rename_i other
            nomatch algorithm.symm.trans other)).trans ?_
        simp only [bind_ok, uncurry_apply_pair]
        refine (congrArg (Aeneas.Std.bind · _) (closed_read c cg0)).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) refresh).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) expire).trans ?_
        simp only [bind_ok, next_read]
        refine (congrArg (Aeneas.Std.bind · _) unsent).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) (resend_read c un)).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) rtoMs).trans ?_
        simp only [bind_ok, lift]
        exact (rearm_read iR iM eR eM _ _).mpr rearm
      | @cubic fl cg0 cb algorithm flight timeout =>
        refine (congrArg (Aeneas.Std.bind · _) flight).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) (show _ = ok (cg0, { c.incarnation.cc with cubic := cb }) by
          split
          · rename_i other
            nomatch algorithm.symm.trans other
          · exact (congrArg (Aeneas.Std.bind · _) timeout).trans
              (by simp only [bind_ok, uncurry_apply_pair]))).trans ?_
        simp only [bind_ok, uncurry_apply_pair]
        refine (congrArg (Aeneas.Std.bind · _) (closed_read c cg0)).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) refresh).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) expire).trans ?_
        simp only [bind_ok, next_read]
        refine (congrArg (Aeneas.Std.bind · _) unsent).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) (resend_read c un)).trans ?_
        rw [bind_ok]
        refine (congrArg (Aeneas.Std.bind · _) rtoMs).trans ?_
        simp only [bind_ok, lift]
        exact (rearm_read iR iM eR eM _ _).mpr rearm

theorem retransmit_timeout_effect (row : conn.Conn B E) (now : U64) (r : conn.Conn B E) :
    output.Conn.retransmit_timeout iR iM eR eM row now = ok r ↔
      RetransmitTimeoutRun iR iM eR eM row now r :=
  ⟨retransmit_timeout_to_run iR iM eR eM, retransmit_timeout_of_run iR iM eR eM⟩

end TcpLayerRetransmitTimeout
