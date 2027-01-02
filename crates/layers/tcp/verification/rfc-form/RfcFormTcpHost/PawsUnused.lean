import RfcFormTcpHost.Alone
import RfcFormTcpR3Fixtures
import TcpProtoSpec.EndpointSatisfiable

/-! # The form accepts a reading that does not use PAWS

A connection negotiates Timestamps, and the peer's <SYN,ACK> leaves TS.Recent at 100. A segment with
the TSval 99 arrives outside the window, and an ACK answers it: RFC 7323 5.3 R1 and RFC 9293
3.10.7.4 both ask for it, so what crossed does not tell which rule refused the segment. The log with
the verdict of PAWS (`used := true`) and the log with the verdict of the window, read with
`Agreed.pawsEnabled := false`, both meet the rules. -/

set_option autoImplicit false

namespace TcpProtoSpec.HostForm.PawsUnused

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.HostForm TcpProtoSpec.R3Witnesses
open TcpProtoSpec.Satisfiable (wire segOf lp rp tx rx mss1460 ackDeadlinesOk_of_acked ackCountOk_of_bounded)
open TcpProtoSpec.EndpointSatisfiable (forall_occupies no_occupied not_outstanding_of_eq
  not_outstanding_of_none retransmits_none ne_some_of_isNone)

/-! ## The segments -/

def stampOctets (value echo : UInt32) : Bytes := [1, 1, 8, 10] ++ beBytes 4 value.toNat ++ beBytes 4 echo.toNat

def syn : Tx := tx 1 (wire lp rp 1000 0 2 65535 (mss1460 ++ stampOctets 1 0) []) [.mss 1460, .timestamps 1 0]
def synAck : Rx :=
  let base := rx 10 (wire rp lp 5000 1001 18 65535 (mss1460 ++ stampOctets 100 1) [])
    [.mss 1460, .timestamps 100 1] 5001
  { base with d := { base.d with activeOpen := true, tsVal := some 100 } }
def ack : Tx := tx 11 (wire lp rp 1001 5001 16 65535 (stampOctets 11 100) []) [.timestamps 11 100]

/-- One octet from before the window, with the TSval 99. -/
def old (used : Bool) : Rx :=
  let base := rx 20 (wire rp lp 4000 1001 16 65535 (stampOctets 99 1) [7]) [.timestamps 99 1] 5001
  { base with d := { base.d with
      inWindow := false, tsVal := some 99, action := .replyAck,
      verdict := if used then .rejectSendAck else .outsideWindow } }
def answer : Tx := tx 21 (wire lp rp 1001 5001 16 65535 (stampOctets 21 100) []) [.timestamps 21 100]

/-- What the handshake agreed, and whether the reading says PAWS is used. -/
def agreedStamps (used : Bool) : Agreed :=
  { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := true, pawsEnabled := used }

/-- The RFC 5681 3.1 initial window for the segments that go beside the Timestamps option. -/
def cwnd0 : CongestionVars := { cwnd := 4344, ssthresh := 65535, smss := 1448 }

/-! ## The endpoint's log -/

def log (used : Bool) : List (Entry Unit) :=
  [.user 1 (.openActive (some addr1) false none),
   .sent syn sendMore1,
   .received synAck recvMore1,
   .rtt 10 9,
   .congestion 10 cwnd0,
   .sent ack sendMore1,
   .received (old used) recvMore1,
   .sent answer sendMore1]

def segments (used : Bool) : List Event := proj (log used)

theorem segments_withPrefix (used : Bool) : withPrefix (segments used) =
    [([], .sent syn), ((segments used).take 1, .received synAck), ((segments used).take 2, .sent ack),
     ((segments used).take 3, .received (old used)), ((segments used).take 4, .sent answer)] := rfl

theorem syn_isn :
    UInt32.ofNat (exWireConfig.isnClock (1000 * syn.t) +
      exWireConfig.isnOffset exNet syn.seg.header.srcPort syn.seg.header.dstPort) = 1000 :=
  exWireIsn

/-- `event_rules` for a segment sent with the Timestamps option `stamp`, whose TSecr is `echo`. -/
macro "stamp_rules" stamp:term:max echo:term:max "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
    simp only [EventOk, SendOk, SendRules, RecvOk, Received]
    try simp only [$xs,*]
    try simp only [reduceCtorEq, Bool.false_eq_true, implies_true, List.not_mem_nil,
      IsEmpty.forall_iff, true_and, and_true, exists_false, imp_false, false_implies, forall_const]
    and_intros
    all_goals first
      | decide +kernel
      | exact Wire.tolerated_of_parse _ _ (by decide +kernel)
      | (intro q mem
         have same : q = $stamp := List.mem_singleton.mp (show q ∈ [$stamp] from mem)
         subst same
         exact ⟨Or.inl (by decide +kernel), fun no => absurd no (by decide +kernel)⟩)
      | (intro q mem
         have same : q = $stamp := List.mem_singleton.mp (show q ∈ [$stamp] from mem)
         subst same
         obtain ⟨c, state, recent⟩ := $echo
         refine ⟨Or.inl (by decide +kernel), fun _ => Or.inl ?_⟩
         rw [state]
         exact recent.symm)))

/-- TS.Recent is 100 from the <SYN,ACK> on. -/
theorem recent_100 (used : Bool) {n : Nat} (after : n = 2 ∨ n = 4) :
    ∃ c, tsState (agreedStamps used) ((segments used).take n) = some c ∧ c.st.tsRecent = 100 := by
  have holds : (tsState (agreedStamps used) ((segments used).take n)).any
      (fun c => c.st.tsRecent == 100) = true := by
    rcases after with rfl | rfl <;> cases used <;> decide +kernel
  cases state : tsState (agreedStamps used) ((segments used).take n) with
  | none => rw [state] at holds; cases holds
  | some c => rw [state] at holds; exact ⟨c, rfl, beq_iff_eq.mp holds⟩

theorem ev0 (used : Bool) : EventOk exNet exWireConfig (agreedStamps used) ([], .sent syn) := by
  have h1 : syn.loc.held = fun _ => false := rfl
  have h2 : syn.seg.sackValues = [] := rfl
  have h3 : syn.seg.tsValues = [(1, 0)] := rfl
  have h4 : owedReplies (agreedStamps used) [] = [] := rfl
  cases used <;> stamp_rules ((1 : UInt32), (0 : UInt32)) h4 [h1, h2, h3, h4, syn_isn]

theorem ev1 (used : Bool) :
    EventOk exNet exWireConfig (agreedStamps used) ((segments used).take 1, .received synAck) := by
  cases used <;> event_rules []

theorem ev2 (used : Bool) :
    EventOk exNet exWireConfig (agreedStamps used) ((segments used).take 2, .sent ack) := by
  have h1 : ack.loc.held = fun _ => false := rfl
  have h2 : ack.seg.sackValues = [] := rfl
  have h3 : ack.seg.tsValues = [(11, 100)] := rfl
  have h4 : owedReplies (agreedStamps used) ((segments used).take 2) = [.ackData] := by
    cases used <;> decide +kernel
  have h5 := recent_100 used (n := 2) (.inl rfl)
  cases used <;> stamp_rules ((11 : UInt32), (100 : UInt32)) h5 [h1, h2, h3, h4]

theorem ev3 (used : Bool) :
    EventOk exNet exWireConfig (agreedStamps used) ((segments used).take 3, .received (old used)) := by
  cases used <;> event_rules []

theorem ev4 (used : Bool) :
    EventOk exNet exWireConfig (agreedStamps used) ((segments used).take 4, .sent answer) := by
  have h1 : answer.loc.held = fun _ => false := rfl
  have h2 : answer.seg.sackValues = [] := rfl
  have h3 : answer.seg.tsValues = [(21, 100)] := rfl
  have h4 : owedReplies (agreedStamps used) ((segments used).take 4) = [.ack 5001] := by
    cases used <;> decide +kernel
  have h5 := recent_100 used (n := 4) (.inr rfl)
  cases used <;> stamp_rules ((21 : UInt32), (100 : UInt32)) h5 [h1, h2, h3, h4]

theorem bytesSent_none (used : Bool) (t : Nat) : bytesSent (segments used) t = 0 := by
  show (((txs (segments used)).filter (·.t ≤ t)).map (·.seg.data.length)).sum = 0
  rw [List.sum_eq_zero_iff_forall_eq_nat]
  intro n mem
  obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
  have all_ : ∀ x ∈ txs (segments used), x.seg.data.length = 0 := by cases used <;> decide +kernel
  exact all_ x (List.mem_filter.mp inside).1

theorem clock_ok (used : Bool) : TsClockOk exWireConfig.clock 0 (bytesSent (segments used)) mslMs := by
  have none_ : bytesSent (segments used) = fun _ => 0 := funext (bytesSent_none used)
  rw [none_]
  refine ⟨?_, fun _ _ h => h, fun t₁ t₂ h => ⟨?_, ?_⟩, by decide, fun t₁ t₂ h => ?_, fun t₁ t₂ h m => ?_⟩
  · refine ⟨by decide, 1, 1, by decide, by decide, by decide, by decide, fun t₁ t₂ _ => ?_⟩
    show (t₂ - t₁) * 1 * 1000000 ≤ (t₂ - t₁) * 1 * 1000000 + 1 * 1000000 + 0 * (t₂ - t₁) * 1 ∧
      (t₂ - t₁) * 1 * 1000000 ≤ (t₂ - t₁) * 1 * 1000000 + 1 * 1000000 + 0 * (t₂ - t₁) * 1
    omega
  · show t₂ - t₁ ≤ t₂ - t₁ + 1; omega
  · show t₂ - t₁ ≤ 1000 * (t₂ - t₁ + 1); omega
  · show 0 - 0 < (t₂ - t₁ + 1) * 2 ^ 31; omega
  · show t₂ - t₁ < 2 ^ 32
    have : mslMs = 120000 := by decide
    omega

theorem segments_valid (used : Bool) :
    ValidTrace exWireCfgOf 0 exNet 0 (agreedStamps used) (segments used) := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; cases used <;> decide +kernel, by decide, by decide,
    by cases used <;> decide, by decide, by decide, by cases used <;> decide +kernel,
    fun _ _ => clock_ok used, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · apply ackDeadlinesOk_of_acked
    cases used <;> decide +kernel
  · apply ackCountOk_of_bounded
    cases used <;> decide +kernel
  · rw [segments_withPrefix]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0 used, ev1 used, ev2 used, ev3 used, ev4 used⟩

/-! ## The endpoint rules, one at a time -/

section Endpoint

variable (used : Bool)

theorem log_prefixes : prefixes (log used) =
    [([], (.user 1 (.openActive (some addr1) false none) : Entry Unit)),
     ((log used).take 1, .sent syn sendMore1),
     ((log used).take 2, .received synAck recvMore1),
     ((log used).take 3, .rtt 10 9),
     ((log used).take 4, .congestion 10 cwnd0),
     ((log used).take 5, .sent ack sendMore1),
     ((log used).take 6, .received (old used) recvMore1),
     ((log used).take 7, .sent answer sendMore1)] := rfl

/-- Split `h : (log used)[i]? = some e` into the entries the log holds. -/
macro "log_at" i:ident h:ident : tactic => `(tactic| (
  have hlt := (List.getElem?_eq_some_iff.1 $h).1
  rw [show (log _).length = 8 from rfl] at hlt
  rcases (show $i:ident = 0 ∨ $i:ident = 1 ∨ $i:ident = 2 ∨ $i:ident = 3 ∨ $i:ident = 4 ∨
    $i:ident = 5 ∨ $i:ident = 6 ∨ $i:ident = 7 by omega) with hi | hi | hi | hi | hi | hi | hi | hi <;>
  subst hi <;>
  simp only [log, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq,
    Entry.sent.injEq, Entry.received.injEq, Entry.user.injEq, Entry.rtt.injEq, Entry.congestion.injEq,
    and_false, false_and] at $h:ident))

macro "log_prefix_rule" : tactic => `(tactic| (
  rw [log_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals (cases used <;> decide +kernel)))

theorem log_shape : ShapeOk (log used) := by
  intro e he
  simp only [log, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h <;> subst h <;> trivial

theorem log_times : EntryTimesOk (log used) := by
  intro i j hij x y hx hy
  log_at i hx <;> log_at j hy <;> (try subst hx) <;> (try subst hy) <;>
    first | omega | (cases used <;> decide +kernel)

theorem log_rttClear : RttClearOk ecfg.rto (agreedStamps used) (log used) := by
  unfold RttClearOk
  log_prefix_rule

theorem log_retransmitTiming : RetransmitTimingOk ecfg.rto (agreedStamps used) (log used) := by
  unfold RetransmitTimingOk
  rw [log_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals
    intro _ y hy
    rw [retransmits_none _ _ _ (by cases used <;> decide +kernel) y] at hy
    cases hy

theorem log_timerExpiry : TimerExpiryOk ecfg.rto (agreedStamps used) (log used) := by
  unfold TimerExpiryOk
  log_prefix_rule

theorem log_timeoutResend : TimeoutResendOk (agreedStamps used) (log used) := by
  intro i j t _ h
  log_at i h

theorem log_rttSamples : RttSamplesOk (agreedStamps used) (log used) := by
  intro k t r h
  log_at k h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨2, synAck, recvMore1, by decide, by cases used <;> rfl, by cases used <;> rfl,
    by cases used <;> decide +kernel, Or.inl ⟨1, syn, sendMore1, by decide, rfl,
    by cases used <;> decide +kernel, ⟨1000, by cases used <;> decide +kernel⟩, rfl, ?_⟩⟩
  intro j hj hji z m hz hs
  have hj2 : j < 2 := hj
  have hz' : (log used)[j]? = some (.sent z m) := by
    rw [List.getElem?_take_of_lt hj2] at hz
    exact hz
  log_at j hz' <;> omega

theorem log_rttPerRtt : RttPerRttOk (agreedStamps used) (log used) := by
  intro i j s n x m hij hj hs hx _ _ hex _
  log_at i hs <;> log_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals first
    | omega
    | (refine ⟨3, by decide, ?_, _, _, rfl⟩; cases used <;> decide +kernel)
    | (obtain ⟨y, _, out, _⟩ := hex
       rw [not_outstanding_of_eq _ (by cases used <;> decide +kernel)] at out; cases out)

/-- The peer's window never closes: no segment probes it. -/
theorem no_window_probe {j : Nat} {z : Tx} {n : SendMore} (sent : (log used)[j]? = some (.sent z n)) :
    isWindowProbe (agreedStamps used) ((log used).take j) z.seg = false := by
  log_at j sent
  all_goals obtain ⟨rfl, rfl⟩ := sent
  all_goals cases used <;> decide +kernel

theorem log_r1 : R1Ok ecfg (agreedStamps used) (log used) := by
  refine ⟨?_, fun i j x m z n _ _ sent _ probe => absurd ((no_window_probe used sent).symm.trans probe) Bool.false_ne_true⟩
  intro i j x m z n y hij hx hz _ hox _ hoz
  log_at i hx <;> log_at j hz
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals obtain ⟨rfl, rfl⟩ := hz
  all_goals first
    | omega
    | exact absurd ⟨y, hox, hoz⟩ (no_occupied _ (fun y => occupies _ y = true) (by decide +kernel))

theorem log_r2 : R2Ok ecfg (agreedStamps used) (log used) := by
  refine ⟨?_, ?_, ?_, fun j z n sent probe =>
    absurd ((no_window_probe used sent).symm.trans probe) Bool.false_ne_true, ?_⟩
  · intro j z n hz _ y _ hout
    log_at j hz
    all_goals obtain ⟨rfl, rfl⟩ := hz
    all_goals cases used
    all_goals
      first
      | rw [not_outstanding_of_none _ (by decide +kernel)] at hout
      | rw [not_outstanding_of_eq _ (by decide +kernel)] at hout
    all_goals cases hout
  · intro i t h
    log_at i h
  · rw [log_prefixes]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros <;> dsimp only [RetryAckThresholdOk] <;>
      exact fun form => absurd form (by cases used <;> decide +kernel)
  · intro i t h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> log_at i h

theorem log_timeoutClose : TimeoutCloseOk ecfg (agreedStamps used) (log used) := by
  intro i t c hc h
  rcases hc with rfl | rfl <;> log_at i h

theorem log_keepAlive : KeepAliveOk ecfg (agreedStamps used) (log used) := by
  unfold KeepAliveOk
  log_prefix_rule

theorem log_congestion :
    CongestionRecordsOk (exWireCfgOf 0) ecfg.rto exNet (agreedStamps used) (log used) := by
  unfold CongestionRecordsOk CongestionStepOk
  refine ⟨?_, fun i t h => by log_at i h, ?_, fun i t n h => by log_at i h⟩
  · log_prefix_rule
  · intro i x m h _ hrec
    log_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hrec (by cases used <;> decide +kernel)

theorem log_caPerRtt : CaPerRttOk (agreedStamps used) (log used) := by
  intro i j s n x m hij hs hx _ _
  log_at i hs <;> log_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hs
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals exact Nat.le_trans (Nat.le_of_eq (by cases used <;> decide +kernel)) (Nat.zero_le _)

theorem log_cwndBound : CwndBoundOk (agreedStamps used) (log used) := by
  unfold CwndBoundOk
  log_prefix_rule

theorem log_eceTimer : EceTimerOk ecfg.rto (agreedStamps used) (log used) := by
  refine ⟨?_, ?_⟩ <;>
  · intro i x m h _ hece
    log_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by cases used <;> decide +kernel)

theorem log_ecnResponse : EcnResponseOk (agreedStamps used) (log used) := by
  intro i x m pc h _ hece
  log_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact absurd hece (by cases used <;> decide +kernel)

theorem log_cwndReduced : CwndReducedOk (agreedStamps used) (log used) := by
  refine ⟨?_, fun i t h => by log_at i h, ?_, fun i t h => by log_at i h⟩
  · intro i t c pc h hpc
    log_at i h
    obtain ⟨rfl, rfl⟩ := h
    exact absurd hpc (ne_some_of_isNone (by cases used <;> decide +kernel) pc)
  · intro i x m pc h _ hece
    log_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hece (by cases used <;> decide +kernel)

theorem log_closeReport : CloseReportOk (agreedStamps used) (log used) := by
  intro i hi
  constructor
  · intro x m h
    log_at i h
    all_goals (obtain ⟨rfl, rfl⟩ := h; intro ha; exact absurd ha (by cases used <;> decide +kernel))
  · intro t c h hc
    log_at i h

theorem log_urgentReport : UrgentReportOk (agreedStamps used) (log used) := by
  intro i x m h _ _ _ _ _ _ uOff hu
  log_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact absurd hu (ne_some_of_isNone (by cases used <;> decide +kernel) uOff)

theorem log_sendUrgent : SendUrgentOk (agreedStamps used) (log used) := by
  unfold SendUrgentOk
  rw [log_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (intro _ _ _ iss _; rfl)

theorem log_windowUpdateBacked : WindowUpdateBackedOk (agreedStamps used) (log used) := by
  intro i x m h _ bare update spent
  log_at i h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals cases used
  all_goals first
    | exact absurd bare (by decide +kernel)
    | exact absurd update (by decide +kernel)
    | exact absurd spent (by decide +kernel)

theorem log_userCallsState : UserCallsStateOk (agreedStamps used) (log used) := by
  unfold UserCallsStateOk
  log_prefix_rule

theorem log_open : OpenOk exNet (log used) := by
  refine ⟨?_, fun i t c e h => by log_at i h⟩
  intro i t c h
  log_at i h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro l (⟨b, r, h⟩ | h)
    · cases h
      refine ⟨rfl, fun x m h => ?_, fun x m h => ?_⟩ <;>
      · simp only [log, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
          Entry.sent.injEq, Entry.received.injEq] at h
        first
          | rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
          | rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    · cases h
  · intro b r h; cases h
  · intro l b r h
    cases h
    exact ⟨rfl, by decide +kernel⟩

theorem log_push : PushOk ecfg (agreedStamps used) (log used) := by
  intro _
  log_prefix_rule

theorem log_icmp : IcmpOk ecfg (agreedStamps used) (log used) ∧
    IcmpPathMtuOk (exWireCfgOf 0) (agreedStamps used) (log used) := by
  refine ⟨⟨fun i t c h => by log_at i h, fun i t e h => by log_at i h⟩,
    fun i t e h => by log_at i h, fun i t l h => by log_at i h⟩

theorem log_ipFields : IpFieldsOk ecfg (log used) := by
  unfold IpFieldsOk
  rw [log_prefixes]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals
    split
    · next r hr => exact absurd hr (ne_some_of_isNone (by cases used <;> decide +kernel) r)
    · intro _ hr
      exact absurd hr (by cases used <;> decide +kernel)

theorem log_lossRecovery : LossRecoveryOk (agreedStamps used) (log used) ecfg.rto := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i t y h
    log_at i h
  · unfold RecoveryRoundOk; cases used <;> decide +kernel
  · intro i x m h hr
    log_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by cases used <;> decide +kernel)
  · intro i x m h hr
    log_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by cases used <;> decide +kernel)
  · intro i j s n x m h hr
    log_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hr (by cases used <;> decide +kernel)
  · intro i t y h
    log_at i h
  · intro i s n e r hi _ he _ hlen7
    log_at i hi
    all_goals obtain ⟨rfl, rfl⟩ := hi
    all_goals
      have some_ := congrArg Option.isSome he
      rw [Option.isSome_some] at some_
      exact absurd some_ (by cases used <;> decide +kernel)

theorem log_localAddress : LocalAddressOk (log used) := by
  intro i j x m hij hx
  log_at j hx
  all_goals obtain ⟨rfl, rfl⟩ := hx
  all_goals
    refine ⟨fun y n hy => ?_, fun y n hy => ?_⟩ <;> log_at i hy <;> obtain ⟨rfl, rfl⟩ := hy <;> rfl

theorem log_returnRoute : ReturnRouteFromOptionOk (log used) := by
  intro x m h hr
  simp only [log, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Entry.received.injEq,
    false_or, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hr (by cases used <;> decide +kernel)

theorem log_sendData : SendDataOk (agreedStamps used) (log used) := by
  unfold SendDataOk
  log_prefix_rule

theorem log_sendAfterClose : SendAfterCloseOk (log used) := by
  unfold SendAfterCloseOk
  log_prefix_rule

theorem log_finAfterClose : FinAfterCloseOk (agreedStamps used) (log used) := by
  unfold FinAfterCloseOk
  log_prefix_rule

theorem log_abortCall : AbortCallOk (log used) := by
  unfold AbortCallOk
  log_prefix_rule

theorem log_receiveData : ReceiveDataOk (agreedStamps used) (log used) := by
  unfold ReceiveDataOk
  log_prefix_rule

theorem log_abortClose (net : Network) (cfg : LocalConfig) (o : Option EndpointConfig) :
    AbortCloseOk net cfg (agreedStamps used) (log used) o := by
  intro i t h
  log_at i h

theorem log_refused : RefusedOk exNet (agreedStamps used) (log used) := by
  unfold RefusedOk
  log_prefix_rule

theorem log_closeCall : CloseCallOk (agreedStamps used) (log used) := by
  refine ⟨fun i t h => by log_at i h, ?_⟩
  intro i t h _ hph
  log_at i h

theorem log_lossDetected : LossDetectedOk (agreedStamps used) (log used) := by
  unfold LossDetectedOk
  log_prefix_rule

theorem log_synRequiresOpen : SynRequiresOpenOk (agreedStamps used) (log used) := by
  unfold SynRequiresOpenOk
  log_prefix_rule

theorem log_userTimeout : UserTimeoutOk (agreedStamps used) (log used) :=
  ⟨fun i t h => by rcases h with h | h <;> log_at i h, fun i t h => by log_at i h⟩

theorem log_reportSound : ReportSoundOk ecfg (agreedStamps used) (log used) := by
  intro i t r h
  log_at i h

theorem log_timestampOffer : TimestampOfferOk (agreedStamps used) (log used) false := by
  refine ⟨fun j x m h hsa => ?_, fun i x m h _ => ?_⟩
  · log_at j h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hsa (by cases used <;> decide +kernel)
  · log_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals cases used <;> decide +kernel

theorem log_challengeThrottle :
    ChallengeThrottleOk (exWireCfgOf 0) ecfg (agreedStamps used) (log used) := by
  intro i x m h
  log_at i h <;> (obtain ⟨rfl, rfl⟩ := h
                  exact ⟨fun hh => absurd hh (by cases used <;> decide),
                    fun hth => absurd hth (by cases used <;> decide)⟩)

theorem log_isnClockDriven :
    IsnClockDrivenOk exNet (exWireCfgOf 0) (agreedStamps used) (log used) false := by
  intro _
  unfold IsnFormulaOk
  log_prefix_rule

theorem log_orphanClose : OrphanCloseOk ecfg (agreedStamps used) (log used) := by
  intro i t h
  log_at i h

/-- Each of the two readings meets every endpoint rule, the 500 ms ACK deadline too. -/
theorem log_endpointTrace :
    EndpointTrace exWireCfgOf 0 exNet 0 ecfg (agreedStamps used) (log used) :=
  ⟨log_shape used, log_times used, ecfg_valid, rfl, segments_valid used, log_rttClear used,
   ⟨log_retransmitTiming used, log_timerExpiry used⟩, log_timeoutResend used, log_rttSamples used,
   (log_rttPerRtt used).withCookie false, log_r1 used, log_r2 used, log_timeoutClose used,
   log_keepAlive used, log_congestion used, log_caPerRtt used, log_cwndBound used, log_eceTimer used,
   log_ecnResponse used, log_cwndReduced used, log_closeReport used, log_urgentReport used,
   log_sendUrgent used, log_windowUpdateBacked used, log_userCallsState used, log_open used,
   log_push used, log_icmp used, log_ipFields used, log_lossRecovery used, log_localAddress used,
   log_returnRoute used, log_sendData used, log_sendAfterClose used, log_finAfterClose used,
   log_abortCall used, log_receiveData used, log_abortClose used _ _ _, log_refused used,
   log_closeCall used, log_lossDetected used, log_synRequiresOpen used, log_userTimeout used,
   log_reportSound used, log_timestampOffer used, log_challengeThrottle used,
   (fun _ _ => log_isnClockDriven used), log_orphanClose used⟩

end Endpoint

/-! ## The host's log -/

section Host

variable (used : Bool)

/-- The record's events: the log above, each for the pair of the connection. -/
def hostLog (used : Bool) : List (HostEv Unit) := ((log used).map (dialledEntry p1)).map (.conn 1)

/-- The reading: one connection, with PAWS `used` or not. -/
def reading (used : Bool) (nm : Nat) : List (Inc Unit) := if nm = 1 then [dialled p1 (agreedStamps used) (log used)] else []

/-- The log meets the host's rules as well: a reading without PAWS is one of `HostReads`. -/
theorem hostReads : HostReads (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg (hostLog used) (reading used) := by
  refine hostReads_dialled network_p1
    ((endpointTrace_iff_untimed_and_ackDeadlines exWireCfgOf 0 net12 0 ecfg (agreedStamps used) _ false).mp (log_endpointTrace used)).1
    (by cases used <;> decide +kernel) (fun e mem => ?_) fun i x more came => ?_
  · obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    log_at i found <;> subst found <;> trivial
  · log_at i came <;> cases used <;> decide +kernel

/-- A log of a connection with Timestamps, read as one that does not use PAWS, meets today's
rules, and the segment older than TS.Recent has the verdict of the window. -/
theorem reads_without_paws :
    HostReads (fun secret => .all (exWireCfgOf secret)) 0 0 ecfg (hostLog false) (reading false) ∧
      (∀ c ∈ reading false 1, c.agreed.tsOk = true ∧ c.agreed.pawsEnabled = false) ∧
      (old false).d.verdict = .outsideWindow ∧ (old false).d.tsVal = some 99 ∧
      (tsState (agreedStamps false) ((segments false).take 3)).any (fun c =>
        c.st.tsRecentValid && c.st.tsRecent == 100 && c.lastRecordMs == 10) = true := by
  refine ⟨hostReads false, fun c mem => ?_, rfl, rfl, by decide +kernel⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨rfl, rfl⟩

end Host

end TcpProtoSpec.HostForm.PawsUnused
