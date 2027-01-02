import StackProofs.Acceptance.Written.Decided
import StackProofs.Acceptance.Written.Follows

/-! # What a log of steps must keep

`Kept` is what TCP's rules for a whole log ask of a log of steps, in a form that Lean decides. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses

set_option autoImplicit false

namespace StackAccept.Written

open HeldBack (Msg host key agreed)

abbrev Log := List (Entry Msg)

/-! ## What stands at a place of a log -/

/-- The segment that went there, if one did. -/
def sentAt (l : Log) (i : Nat) : Option Tx := l[i]?.bind fun | .sent x _ => some x | _ => none
def cameAt (l : Log) (i : Nat) : Option Rx := l[i]?.bind fun | .received x _ => some x | _ => none
def expiredAt (l : Log) (i : Nat) : Option Nat := l[i]?.bind fun | .timerExpired t => some t | _ => none
def probeDueAt (l : Log) (i : Nat) : Option Nat := l[i]?.bind fun | .probeExpired t => some t | _ => none
def windowAt (l : Log) (i : Nat) : Option CongestionVars := l[i]?.bind fun | .congestion _ c => some c | _ => none
def rttAt (l : Log) (i : Nat) : Option Nat := l[i]?.bind fun | .rtt _ r => some r | _ => none
def reportAt (l : Log) (i : Nat) : Option Nat := l[i]?.bind fun | .report t .excessiveRetransmission => some t | _ => none
def adviceAt (l : Log) (i : Nat) : Bool := l[i]?.any fun | .negativeAdvice _ => true | _ => false
def reducedAt (l : Log) (i : Nat) : Bool := l[i]?.any fun | .wire (.cwndReduced _) => true | _ => false

/-- What went and came before the place `i`. -/
abbrev before (l : Log) (i : Nat) : List Event := proj (l.take i)

/-- What the host has in flight there. -/
abbrev sending (l : Log) (i : Nat) : SndState := sndState agreed (before l i)

/-- The octets that `s` takes of the sequence space. -/
def octets (s : Segment) : List UInt32 := (List.range s.segLen).map (s.header.seq + UInt32.ofNat ·)

theorem mem_octets {s : Segment} {y : UInt32} (is : occupies s y = true) : y ∈ octets s := by
  obtain ⟨k, short, rfl⟩ := EndpointSatisfiable.inRange32_some is
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr short, rfl⟩

/-- The program was told before the place `j` that R1 was reached (`hit`) in the same stall, and IP was just before it. -/
def Told (l : Log) (j : Nat) (stall : Nat → Prop) (hit : Nat → Nat → Bool) : Prop :=
  (0 < j ∧ adviceAt l (j - 1) = true) ∧ ∃ k < j, ∃ t, reportAt l k = some t ∧ stall k ∧ hit k t = true

instance {l : Log} {j : Nat} {stall : Nat → Prop} {hit : Nat → Nat → Bool} [DecidablePred stall] :
    Decidable (Told l j stall hit) := by
  unfold Told; infer_instance

/-- The timer ran out while `y` was in flight, and nothing went since. -/
def TimedOut (l : Log) (i : Nat) (y : UInt32) : Prop :=
  ∃ k < i, (expiredAt l k).isSome = true ∧ earliestOutstanding agreed (before l k) ≠ none ∧ outstanding (sending l k) y = true ∧
    ∀ j < i, k < j → (sentAt l j).isNone = true

instance {l : Log} {i : Nat} {y : UInt32} : Decidable (TimedOut l i y) := by unfold TimedOut; infer_instance

/-- Before a segment goes after the place `i`, a window that is `P` was set. -/
def SetBeforeNext (l : Log) (i : Nat) (P : CongestionVars → Prop) : Prop :=
  ∀ j < l.length, i < j → (sentAt l j).isSome = true → ∃ k < j, i < k ∧ ∃ c, windowAt l k = some c ∧ P c

instance {l : Log} {i : Nat} {P : CongestionVars → Prop} [DecidablePred P] : Decidable (SetBeforeNext l i P) := by
  unfold SetBeforeNext; infer_instance

/-- After the place `i` nothing goes and no retransmission timer runs out. -/
def Stops (l : Log) (i : Nat) : Prop := ∀ j < l.length, i < j → (sentAt l j).isNone = true ∧ (expiredAt l j).isNone = true

instance {l : Log} {i : Nat} : Decidable (Stops l i) := by unfold Stops; infer_instance

/-- `c` is the window `pc` as an ECN-Echo at the place `i` reduces it. -/
def Halved (l : Log) (i : Nat) (pc c : CongestionVars) : Prop :=
  c.ssthresh ≤ lossThresholdFor (cubicOn (l.take i)) (flightSize agreed (before l i)) c.smss ∧
  c.cwnd ≤ if cubicOn (l.take i) then max (7 * flightSize agreed (before l i) / 10) c.smss else max (pc.cwnd / 2) c.smss

instance {l : Log} {i : Nat} {pc c : CongestionVars} : Decidable (Halved l i pc c) := by unfold Halved; infer_instance

/-- TCP takes the window for reduced before a segment goes after the place `i`. -/
def ReducesBeforeNext (l : Log) (i : Nat) : Prop :=
  ∀ j < l.length, i < j → (sentAt l j).isSome = true → ∃ k < j, i < k ∧ reducedAt l k = true

instance {l : Log} {i : Nat} : Decidable (ReducesBeforeNext l i) := by unfold ReducesBeforeNext; infer_instance

/-- The segment that went at `i` is the only one with its octets, and the one that came at `k` is the first ACK for one of
them. -/
def FirstAckOf (l : Log) (k : Nat) (x : Rx) (i : Nat) (s : Tx) : Prop :=
  streamSend agreed (before l i) s.seg = true ∧
  (∃ y ∈ octets s.seg, occupies s.seg y = true ∧ outstanding (sending l k) y = true ∧
    lt32 y (sndState agreed (before l k ++ [Event.received x])).una = true) ∧
  ∀ j < k, j ≠ i → ∀ z, sentAt l j = some z → ∀ y ∈ octets s.seg, occupies z.seg y = false

instance {l : Log} {k : Nat} {x : Rx} {i : Nat} {s : Tx} : Decidable (FirstAckOf l k x i s) := by
  unfold FirstAckOf; infer_instance

/-- An octet that goes at `j` went before. -/
def Went (l : Log) (j : Nat) (y : UInt32) : Prop := ∃ i < j, (sentAt l i).any (occupies ·.seg y) = true

instance {l : Log} {j : Nat} {y : UInt32} : Decidable (Went l j y) := by unfold Went; infer_instance

/-- R2 is a time, and it was not reached. -/
def NotYet (r2 : Threshold) (hit : Bool) : Prop := match r2 with | .count _ => False | _ => hit = false

instance {r2 : Threshold} {hit : Bool} : Decidable (NotYet r2 hit) := by cases r2 <;> unfold NotYet <;> infer_instance

/-! ## What the log must keep -/

/-- What a log must keep beside the rules for each event: TCP's rules, as far as a log of steps can break them. A rule is here as
`rfc/tcp` has it, or as what makes it hold for a log of steps. `Written.Trace` has the proof that it is enough. -/
structure Kept (l : Log) : Prop where
  times : (l.map Entry.time).Pairwise (· ≤ ·)
  eventTimes : TimesOk (proj l)
  acks : (∀ n ≤ (proj l).length, acksSpent agreed ((proj l).take n) ≤ (rxs ((proj l).take n)).length) ∧
    (withPrefix (proj l)).all (fun pe => match pe.2 with
      | .sent t => !(bareAck agreed pe.1 t.seg && !windowUpdate agreed pe.1 t.seg) || decide (0 < (ackAllowance agreed pe.1).1)
      | _ => true) = true
  lives : ∀ i < l.length + 1, ended (before l i) = false ∧ timeWait agreed (before l i) = false
  flags : ∀ i < l.length, (∀ x, sentAt l i = some x → x.seg.header.flags.rst = false ∧ x.seg.header.flags.fin = false ∧
      x.seg.isSynAck = false) ∧
    ∀ x, cameAt l i = some x → x.seg.header.flags.urg = false ∧ x.seg.sackValues = []
  settings : ∀ i < l.length, ttlNow tcpEndpointConfig (l.take i) = 64 ∧ userRoute (l.take i) = none ∧
    returnRoutes (l.take i) = [] ∧
    urgentEndOffset (l.take i) = none ∧ userTimeoutNow (l.take i) = none ∧ (l.take i).any Entry.closeCall = false ∧
    (l.take i).any Entry.abortCall = false
  calls : UserCallsStateOk agreed l
  opened : SynRequiresOpenOk agreed l
  /-- The clock shows the number of the first SYN, 1000, at microsecond 1000. -/
  isn : ∀ i < l.length, ∀ x, sentAt l i = some x → IsnShownAt 1000 exNet (host key) agreed (l.take i) x
  sends : SendDataOk agreed l
  push : PushOk tcpEndpointConfig agreed l
  window : CwndBoundOk agreed l
  expiry : TimerExpiryOk tcpEndpointConfig.rto agreed l
  again : ∀ i < l.length, ∀ x, sentAt l i = some x → ∀ y ∈ octets x.seg, retransmits agreed (before l i) x.seg y = true →
    TimedOut l i y
  sample : ∀ k < l.length, ∀ r, rttAt l k = some r → 0 < k ∧ ∃ x, cameAt l (k - 1) = some x ∧
    acksNew agreed (before l (k - 1)) x = true ∧
      ∃ i < k - 1, ∃ s, sentAt l i = some s ∧ r = x.t - s.t ∧ FirstAckOf l (k - 1) x i s
  sampled : ∀ j < l.length, ∀ x, cameAt l j = some x → reactionEnd l j < l.length →
    (∀ n < ((sending l j).nxt - (sending l j).una).toNat,
      lt32 ((sending l j).una + UInt32.ofNat n) (sending l (j + 1)).una = false) ∨
    ∃ k < reactionEnd l j, j < k ∧ (rttAt l k).isSome = true
  r1 : ∀ j < l.length, ∀ z, sentAt l j = some z → streamSend agreed (before l j) z.seg = true → ∀ y ∈ octets z.seg,
    Went l j y ∧ reached agreed (l.take j) y z.t (thresholds tcpEndpointConfig agreed (l.take j) y).1 = true ∧
      probesAnswered agreed (before l j) = false →
    Told l j (sameStall agreed l y · j) fun k t =>
      reached agreed (l.take k) y t (thresholds tcpEndpointConfig agreed (l.take k) y).1
  r1Probe : ∀ j < l.length, ∀ z, sentAt l j = some z → isWindowProbe agreed (l.take j) z.seg = true →
    windowProbesReached agreed (l.take j) z.t (windowThresholds tcpEndpointConfig (l.take j)).1 = true →
    Told l j (sameProbeStall agreed l · j) fun k t =>
      windowProbesReached agreed (l.take k) t (windowThresholds tcpEndpointConfig (l.take k)).1
  r2 : ∀ j < l.length, ∀ z, sentAt l j = some z → streamSend agreed (before l j) z.seg = true → ∀ y ∈ octets z.seg,
    outstanding (sending l j) y = true → ∀ r2, (thresholds tcpEndpointConfig agreed (l.take j) y).2 = some r2 →
      NotYet r2 (reached agreed (l.take j) y z.t r2)
  r2Probe : ∀ j < l.length, ∀ z, sentAt l j = some z → isWindowProbe agreed (l.take j) z.seg = true →
    ∀ r2, (windowThresholds tcpEndpointConfig (l.take j)).2 = some r2 →
      NotYet r2 (windowProbesReached agreed (l.take j) z.t r2)
  r2Expiry : ∀ i < l.length, i + 1 < l.length → ∀ t, expiredAt l i = some t → probePutOff agreed (l.take i) = false ∧
    ∀ y, earliestRtoPosition agreed (l.take i) = some y → ∀ r2, (thresholds tcpEndpointConfig agreed (l.take i) y).2 = some r2 →
      r2ReachedAtTimeout agreed (l.take i) y t r2 = false
  r2ProbeDue : ∀ i < l.length, i + 1 < l.length → ∀ t, probeDueAt l i = some t →
    ∀ r2, (windowThresholds tcpEndpointConfig (l.take i)).2 = some r2 → windowProbesReached agreed (l.take (i + 1)) t r2 = false
  retryAck : ∀ i < l.length, ∀ x, sentAt l i = some x →
    retryAckForm agreed (before l i) x.seg (owedReplies agreed (before l i)) = false
  noKeepAlive : ∀ i < l.length, ∀ x, sentAt l i = some x →
    keepAliveForm (sending l i) x.seg = true → isWindowProbe agreed (l.take i) x.seg = true
  steps : ∀ i < l.length, ∀ c, windowAt l i = some c → CongestionStepOk agreed (l.take i) (congestionNow (l.take i)) c ∧
    c.smss ≤ smssCap (host key) exNet agreed (l.take i) ∧
      ∀ pc, congestionNow (l.take i) = some pc → c.smss ≤ pc.smss ∧ c.cwnd ≤ pc.cwnd
  /-- The window after an expiry, before the next segment goes. -/
  slows : ∀ i < l.length, (expiredAt l i).isSome = true ∧ established agreed (before l i) = true ∧
    (congestionNow (l.take i)).isSome = true ∧ earliestOutstanding agreed (before l i) ≠ none →
    SetBeforeNext l i fun c => c.cwnd ≤ c.smss ∧
      (resentByTimer agreed (l.take i) = false →
        c.ssthresh ≤ lossThresholdFor (cubicOn (l.take i)) (flightSize agreed (before l i)) c.smss)
  noRecovery : ∀ i < l.length, (lossEpisode agreed (l.take i)).1 = none ∧
    recoveryRoundBound agreed l i tcpEndpointConfig.rto = true ∧
    ∀ x, cameAt l i = some x → repairs agreed (l.take i) x = false ∧
      (acksNew agreed (before l i) x = true → inRecovery agreed (l.take i) = false)
  echo : ∀ i < l.length, ∀ x, cameAt l i = some x → x.seg.header.flags.ece = true ∧ ecnMayMark (before l i) = true ∧
    reducedThisWindow agreed (l.take i) = false → ∀ pc, congestionNow (l.take i) = some pc →
      Stops l i ∨ (pc.smss < pc.cwnd ∧ SetBeforeNext l i (Halved l i pc))
  reduces : ∀ i < l.length, ectEver (before l i) = true → expiredAt l i = none ∧
    ∀ c, windowAt l i = some c → ∀ pc, congestionNow (l.take i) = some pc → c.cwnd < pc.cwnd → ReducesBeforeNext l i
  reduced : ∀ i < l.length, reducedAt l i = true → 0 < i ∧ isRecoveryDeflation agreed (l.take (i - 1)) = false ∧
    ∃ c, windowAt l (i - 1) = some c ∧ ∃ pc, congestionNow (l.take (i - 1)) = some pc ∧ c.cwnd < pc.cwnd
  updates : ∀ i < l.length, ∀ x, sentAt l i = some x → bareAck agreed (before l i) x.seg = true →
    windowUpdate agreed (before l i) x.seg = true → (ackAllowance agreed (before l i)).1 ≠ 0
  reports : ∀ i < l.length, ∀ t, reportAt l i = some t →
    (∃ y, earliestRtoPosition agreed (l.take i) = some y ∧
      reached agreed (l.take i) y t (thresholds tcpEndpointConfig agreed (l.take i) y).1 = true ∧
      probesAnswered agreed (before l i) = false) ∨
    (windowWaits agreed (l.take i) = true ∧ windowProbesAnswered agreed (l.take i) = false ∧
      windowProbesReached agreed (l.take i) t (windowThresholds tcpEndpointConfig (l.take i)).1 = true)

end StackAccept.Written
