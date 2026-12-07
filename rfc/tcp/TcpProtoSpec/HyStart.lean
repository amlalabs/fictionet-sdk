module

@[expose] public section

/-!
# RFC 9406: HyStart++, modified slow start for TCP

HyStart++ as RFC 9406 §4.2 gives it: rounds measured by sequence numbers,
the least RTT of each round, the exit from standard slow start to
Conservative Slow Start (CSS) on a delay increase, the return to slow start
when the RTT falls back, and congestion avoidance after `CSS_ROUNDS` rounds
of CSS. Each step is a function of the HyStart++ variables before it; the
endpoint specification (`TcpProtoSpec.Endpoint`, `hyStartNow`) runs them
over the log.

RTTs are in milliseconds and `none` is infinity. A position is a sequence
number counted from the start of the connection without wrapping, so "When
windowEnd is ACKed" is the ACK passing it.

| RFC 9406 section | Requirement | Definition |
| --- | --- | --- |
| §4.3 | The constants | `minRttThresh`, `maxRttThresh`, `minRttDivisor`, `nRttSample`, `cssGrowthDivisor`, `cssRounds` |
| §4.2 | The variables and their initial values | `Vars`, `Vars.init` |
| §4.2 | Rounds: "When windowEnd is ACKed, the current round ends" | `Vars.roundEnds`, `Vars.startRound` |
| §4.2 | Each RTT sample: the round's minimum, the count, the exit to CSS and the return to slow start | `rttThresh`, `Vars.sample` |
| §4.2 | cwnd growth in CSS, `min(N, L * SMSS) / CSS_GROWTH_DIVISOR` | `cssIncrease` |
| §4.2 | After `CSS_ROUNDS` rounds of CSS, `ssthresh = cwnd` | `Vars.exits` |
-/

namespace TcpProtoSpec.HyStart

/- RFC 9406 §4.3, verbatim:

   It is RECOMMENDED that a HyStart++ implementation use the following
   constants:

   MIN_RTT_THRESH = 4 msec
   MAX_RTT_THRESH = 16 msec
   MIN_RTT_DIVISOR = 8
   N_RTT_SAMPLE = 8
   CSS_GROWTH_DIVISOR = 4
   CSS_ROUNDS = 5
   L = infinity if paced, L = 8 if non-paced

   These constants have been determined with lab measurements and real-
   world deployments.  An implementation MAY tune them for different
   network characteristics.
-/

/-- `MIN_RTT_THRESH`, ms. -/
def minRttThresh : Nat := 4
/-- `MAX_RTT_THRESH`, ms. -/
def maxRttThresh : Nat := 16
/-- `MIN_RTT_DIVISOR`. -/
def minRttDivisor : Nat := 8
/-- `N_RTT_SAMPLE`. -/
def nRttSample : Nat := 8
/-- `CSS_GROWTH_DIVISOR`. -/
def cssGrowthDivisor : Nat := 4
/-- `CSS_ROUNDS`. -/
def cssRounds : Nat := 5

/- RFC 9406 §4.2, verbatim:

   lastRoundMinRTT and currentRoundMinRTT are initialized to infinity at
   the initialization time.  currRTT is the RTT sampled from the latest
   incoming ACK and initialized to infinity.

   lastRoundMinRTT = infinity
   currentRoundMinRTT = infinity
   currRTT = infinity

   HyStart++ measures rounds using sequence numbers, as follows:

   *  Define windowEnd as a sequence number initialized to SND.NXT.

   *  When windowEnd is ACKed, the current round ends and windowEnd is
      set to SND.NXT.
-/

/-- The HyStart++ variables. `cssBaselineMinRtt` is `none` (infinity) in
standard slow start and the minimum RTT that started CSS while in CSS;
`cssRoundsBegun` counts the rounds of CSS begun, "If the transition into
CSS happens in the middle of a round, that partial round counts towards the
limit". -/
structure Vars where
  windowEnd : Nat
  lastRoundMinRtt : Option Nat
  currentRoundMinRtt : Option Nat
  rttSampleCount : Nat
  cssBaselineMinRtt : Option Nat
  cssRoundsBegun : Nat
deriving DecidableEq, Repr

/-- The variables at the initialization time, `windowEnd` at SND.NXT
`next`. -/
def Vars.init (next : Nat) : Vars :=
  { windowEnd := next, lastRoundMinRtt := none, currentRoundMinRtt := none,
    rttSampleCount := 0, cssBaselineMinRtt := none, cssRoundsBegun := 0 }

/-- In Conservative Slow Start. -/
def Vars.inCss (v : Vars) : Bool := v.cssBaselineMinRtt.isSome

/-- An ACK up to position `ack` ends the round: it acknowledges the octet at
`windowEnd`. -/
def Vars.roundEnds (v : Vars) (ack : Nat) : Bool := decide (v.windowEnd < ack)

/- RFC 9406 §4.2, verbatim:

   CSS lasts at most CSS_ROUNDS rounds.  If the transition into CSS
   happens in the middle of a round, that partial round counts towards
   the limit.

   If CSS_ROUNDS rounds are complete, enter congestion avoidance by
   setting the ssthresh to the current cwnd.

   ssthresh = cwnd
-/

/-- The ACK up to `ack` completes `CSS_ROUNDS` rounds of CSS: "enter
congestion avoidance by setting the ssthresh to the current cwnd". -/
def Vars.exits (v : Vars) (ack : Nat) : Bool :=
  v.inCss && v.roundEnds ack && decide (cssRounds ≤ v.cssRoundsBegun)

/- RFC 9406 §4.2, verbatim:

   At the start of each round during standard slow start [RFC5681] and
   CSS, initialize the variables used to compute the last round's and
   current round's minimum RTT:

   lastRoundMinRTT = currentRoundMinRTT
   currentRoundMinRTT = infinity
   rttSampleCount = 0
-/

/-- The next round starts, with `windowEnd` at SND.NXT `next`; in CSS it
is one more round of CSS. -/
def Vars.startRound (v : Vars) (next : Nat) : Vars :=
  { v with
    windowEnd := next, lastRoundMinRtt := v.currentRoundMinRtt, currentRoundMinRtt := none,
    rttSampleCount := 0,
    cssRoundsBegun := if v.inCss then v.cssRoundsBegun + 1 else v.cssRoundsBegun }

/-- The variables after an ACK up to `ack`, with SND.NXT at `next`, before
its RTT sample: a new round when the ACK ends the round (an ACK that
completes CSS is `Vars.exits`, after which HyStart++ does not run). -/
def Vars.ack (v : Vars) (ack next : Nat) : Vars :=
  if v.roundEnds ack && !v.exits ack then v.startRound next else v

/- RFC 9406 §4.2, verbatim:

   For each arriving ACK in slow start, where N is the number of
   previously unacknowledged bytes acknowledged in the arriving ACK:

   Update the cwnd:

     cwnd = cwnd + min(N, L * SMSS)

   Keep track of the minimum observed RTT:

     currentRoundMinRTT = min(currentRoundMinRTT, currRTT)
     rttSampleCount += 1

   For rounds where at least N_RTT_SAMPLE RTT samples have been obtained
   and currentRoundMinRTT and lastRoundMinRTT are valid, check to see if
   delay increase triggers slow start exit:

   if ((rttSampleCount >= N_RTT_SAMPLE) AND
       (currentRoundMinRTT != infinity) AND
       (lastRoundMinRTT != infinity))
     RttThresh = max(MIN_RTT_THRESH,
       min(lastRoundMinRTT / MIN_RTT_DIVISOR, MAX_RTT_THRESH))
     if (currentRoundMinRTT >= (lastRoundMinRTT + RttThresh))
       cssBaselineMinRtt = currentRoundMinRTT
       exit slow start and enter CSS

   For each arriving ACK in CSS, where N is the number of previously
   unacknowledged bytes acknowledged in the arriving ACK:

   Update the cwnd:

   cwnd = cwnd + (min(N, L * SMSS) / CSS_GROWTH_DIVISOR)

   Keep track of the minimum observed RTT:

   currentRoundMinRTT = min(currentRoundMinRTT, currRTT)
   rttSampleCount += 1

   For CSS rounds where at least N_RTT_SAMPLE RTT samples have been
   obtained, check to see if the current round's minRTT drops below
   baseline (cssBaselineMinRtt) indicating that slow start exit was
   spurious:

   if (currentRoundMinRTT < cssBaselineMinRtt)
     cssBaselineMinRtt = infinity
     resume slow start including HyStart++
-/

/-- `RttThresh` for a last round's minimum RTT of `last` ms. -/
def rttThresh (last : Nat) : Nat := max minRttThresh (min (last / minRttDivisor) maxRttThresh)

/-- The variables after an RTT sample `currRTT` of `r` ms: the round's
minimum and count, then the exit from slow start to CSS or the return
from CSS to slow start. -/
def Vars.sample (v : Vars) (r : Nat) : Vars :=
  let current := some (match v.currentRoundMinRtt with | none => r | some m => min m r)
  let w := { v with currentRoundMinRtt := current, rttSampleCount := v.rttSampleCount + 1 }
  if w.rttSampleCount < nRttSample then w
  else
    match v.cssBaselineMinRtt, current, v.lastRoundMinRtt with
    | none, some cur, some last =>
      if last + rttThresh last ≤ cur then { w with cssBaselineMinRtt := some cur, cssRoundsBegun := 1 }
      else w
    | some base, some cur, _ =>
      if cur < base then { w with cssBaselineMinRtt := none, cssRoundsBegun := 0 } else w
    | _, _, _ => w

/-- cwnd's increase for an ACK of `n` new octets in CSS, with L = 1:
"`cwnd = cwnd + (min(N, L * SMSS) / CSS_GROWTH_DIVISOR)`". An
implementation "MAY tune" L (§4.3); L = 1 keeps RFC 5681 §3.1's "During
slow start, a TCP increments cwnd by at most SMSS bytes for each ACK
received that cumulatively acknowledges new data". -/
def cssIncrease (n smss : Nat) : Nat := min n smss / cssGrowthDivisor

/-! ## Witnesses -/

/-- Eight samples at 50 ms after a round at 40 ms: 50 ≥ 40 + max(4, min(5, 16)),
so CSS starts with a baseline of 50 ms and the partial round counted. -/
theorem witness_enters_css :
    let v0 := ((Vars.init 0).startRound 100).sample 40
    let v1 := (List.replicate 8 50).foldl Vars.sample (v0.startRound 200)
    v1.cssBaselineMinRtt = some 50 ∧ v1.cssRoundsBegun = 1 := by decide

/-- Seven samples are not enough to leave slow start. -/
theorem witness_seven_samples_stay :
    let v0 := ((Vars.init 0).startRound 100).sample 40
    ((List.replicate 7 50).foldl Vars.sample (v0.startRound 200)).cssBaselineMinRtt = none := by
  decide

/-- A rise below RttThresh (44 < 40 + 5) stays in slow start. -/
theorem witness_small_rise_stays :
    let v0 := ((Vars.init 0).startRound 100).sample 40
    ((List.replicate 8 44).foldl Vars.sample (v0.startRound 200)).cssBaselineMinRtt = none := by
  decide

/-- In CSS, a round whose minimum falls below the baseline resumes slow start. -/
theorem witness_resumes :
    let v := { (Vars.init 0) with
      lastRoundMinRtt := some 40, cssBaselineMinRtt := some 50, cssRoundsBegun := 2 }
    ((List.replicate 8 45).foldl Vars.sample v).cssBaselineMinRtt = none := by decide

/-- The ACK that ends the fifth round of CSS exits; the one that ends the
fourth does not. -/
theorem witness_exits :
    let v := { (Vars.init 300) with cssBaselineMinRtt := some 50, cssRoundsBegun := 5 }
    v.exits 301 = true ∧ v.exits 300 = false ∧
      ({ v with cssRoundsBegun := 4 } : Vars).exits 301 = false := by decide

/-- A quarter of the slow start step, `min(N, SMSS) / 4`. -/
theorem witness_css_increase : cssIncrease 2920 1460 = 365 ∧ cssIncrease 100 1460 = 25 := by
  decide

end TcpProtoSpec.HyStart
