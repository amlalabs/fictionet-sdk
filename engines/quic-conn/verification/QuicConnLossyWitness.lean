import QuicConnSilentWitness
import QuicConnSettle

/-!
# `lossyRun`: a packet lost by the time threshold after its probe is acknowledged (RFC 9002 sections 5, 6.1.2, 6.2.1 and 6.2.4)

The client of `QuicConnTrackedWitness` (two rows, no idle timeout). Review
1834 item 3: the probe is the legal Initial 1 (`send5`), and the loss of
Initial 0 is by the time threshold after the probe's acknowledgment.

* 0 ms: the ClientHello in Initial 0, flushed; the burst wake at 1.
* 1001 ms: the PTO; the PING probe in Initial 1, flushed; the burst wake at 1002.
* 1041 ms: a server Initial with an ACK of Initial 1 alone. Its sample is
  1041 - 1001 = 40 ms (`DutiesWitness.firstSample`). Initial 1 gets its verdict
  (`.acked`), then Initial 0 is lost: it was sent before the acknowledged
  Initial 1, and 0 + `LossDelay DutiesWitness.firstSample` = 45 ≤ 1041 (`LossAllowed`, time
  disjunct). The probe is a PING, so no CRYPTO byte is claimed delivered: the
  claim is the verdicts for 1 and 0.
* The application then closes with a closing period that ends at 6100000 ms
  (`Step.close` allows any period of at least three PTOs, RFC 9000 section
  10.2). The CONNECTION_CLOSE is sent and flushed, the clock stops at 1042
  (the next close response time) and at the deadline, where `Step.expire`
  closes.

Every clock step meets `Urgent` and `Punctual`. `packet_settles_by` and
`packet_settles_by_urgent` are applied to Initial 0 from step 3 (`c3`, 0 ms)
with `AcksOneOf … 1 40` and `PeriodsWithin … 1001`, at the last state, which is
past both bounds (3043 and 6025065); the loss at step 12 is the resolution.
-/

namespace QuicConnSpec.LossyWitness

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness
open QuicConnSpec.TimedWitness
open QuicConnSpec.SilentWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The states -/

/-- The header after the server's Initial: its Source Connection ID is the
client's destination now (RFC 9000 section 7.2). -/
def lhdr (n : Nat) : Header := { hdr n with destinationId := retryPeer }

/-- An ACK of Initial 1 alone. -/
def ackOne : Frame := .ack 1 0 0 [] none

/-- The server's Initial 0, to the client's ID, with the ACK of 1. -/
def qb : Packet := { DutiesWitness.q1 with frames := [ackOne] }

/-- The burst wake after the probe. -/
def l8 : Machine := clocked c7 1002
/-- 40 ms after the probe. -/
def l9 : Machine := clocked l8 1041

/-- The peer's acknowledgments after the ACK frame (`FrameStep.ack`). -/
def table1 : Space → Nat → Bool :=
  setAt l9.peerAcked .initial (fun n => l9.peerAcked .initial n ||
    (([(1, 1)] : List (Nat × Nat)).any (fun range => decide (range.1 ≤ n ∧ n ≤ range.2)) &&
      decide (n < l9.next .initial)))

/-- The state after the ACK frame: the first sample, 40 ms. -/
def l9f : Machine :=
  { l9 with peerAcked := table1, updateAcknowledgedAt := updateAckTime l9 .initial [(1, 1)],
            rtt := DutiesWitness.firstSample, ptoCount := l9.ptoCount, timerSet := l9.now }

noncomputable def l10 : Machine := received l9 qb l9f

/-- Initial 1's verdict (acknowledging a PING changes nothing else). -/
noncomputable def l11 : Machine :=
  { l10 with
    inFlight := l10.inFlight - CurrentBytes l10 rec1,
    sent := setAt l10.sent .initial (setAt (l10.sent .initial) 1 (some { rec1 with acknowledged := true })) }

/-- Initial 0 lost by the time threshold; the backoff is kept. -/
noncomputable def l12 : Machine :=
  lose { l11 with
    inFlight := l11.inFlight - CurrentBytes l11 rec0,
    sent := setAt l11.sent .initial (setAt (l11.sent .initial) 0 (some { rec0 with lost := true })),
    ptoCount := l11.ptoCount, timerSet := l11.now } rec0

/-- The closing period: it ends at 1041 + 6098959 = 6100000 ms. -/
def period : Nat := 6098959

noncomputable def l13 : Machine := closing l12 .noError [] period
noncomputable def l14 : Machine := recordSend l13 .initial 2 1200 (lhdr 2) closeFrames
noncomputable def l15 : Machine := flushed l14 1200 addr
noncomputable def l16 : Machine := clocked l15 1042
noncomputable def l17 : Machine := { silence l16 with now := 6100000 }

macro "losimp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [-List.reduceReplicate, l17, l16, l15, l14, l13, l12, l11, l10, l9f, table1,
    l9, l8, qb, ackOne, lhdr, period, c7, c6, c5, c4, d1, c3, c2, c1, c0, closing, silence,
    DutiesWitness.q1, DutiesWitness.firstSample, received, clocked, probed, initial, hdr, rec0, rec1,
    chFrames, chCore, pingFrames, closeFrames, hello, cfg, addr, cid, own, retryPeer,
    recordSend, flushed, creditNew, creditBytes, Known, observePath, recordReceive,
    applyGeneration, discard, expirePaths, keepSmall, lose, loseFrame, CurrentBytes,
    OutstandingBytes, FlightBytes, Live, Retiring, KeysSpent, Unusable, SendFrame,
    FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid,
    NumberEncoding, IdOnPath, Probing, ProbingFrame, FrameBytes, PacketBytes, TagBytes,
    SampleRoom, VarintBytes, SendPermit, InFlight, CountsInFlight, Eliciting, CloseFrame,
    ExceedsConfidentiality, SpaceAead, InitialWindow, SentHeld, setAt, usableCid,
    sendFrameState, Tracked, Space.rank, SpaceFlight, ImmediateAck, Expected, WindowFloor,
    ackDue, countEcn, Routable, PacketVersionAllowed, AcceptsDestination, DecodeNumber,
    SerialArithmetic.Quic.appendixCandidate, SerialArithmetic.Quic.window,
    SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken, SmallInitial,
    OldKeysAfterNew, MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked, CarriesStreamFrame,
    ChallengeFrames, ChosenId, AckIntervals, AckTail, AckTailValid, AckRanges, Covers,
    IdleDue, EffectiveIdle, BurstLimit, peerMaxAckDelay, updateAckTime, Error.code,
    Error.Transport, Frame.isAck, List.filter_cons, List.foldl_append, frames_bytes_append,
    List.range_succ, List.range_zero] $[$loc]?)

/-! ## The steps -/

theorem lclock1002 : Step c7 (.clock 1002) [] l8 :=
  .clock (by wsimp) (by wsimp) (by wsimp)

theorem lclock1041 : Step l8 (.clock 1041) [] l9 :=
  .clock (by losimp) (by losimp) (by losimp)

/-- RFC 9000 section 19.3, RFC 9002 sections 5 and 6.2.1: the ACK of Initial 1
takes the sample from Initial 1, sent at 1001, and keeps the client's backoff. -/
theorem ack_one_frame :
    FrameStep l9 qb ackOne
      [.recoveryAck .initial [(1, 1)] (0 * 2^((l9.parameters.map (·.ackDelayExponent)).getD 3) / 1000) none]
      l9f := by
  refine FrameStep.ack (ranges := [(1, 1)]) (rtt := DutiesWitness.firstSample) (count := l9.ptoCount)
    (armed := l9.now) (by losimp) (by losimp) (fun n cov => by losimp at cov ⊢; omega) ⟨.inl ?_, .inl ?_⟩
  · refine ⟨40, ⟨1, 1, [], rec1, rfl, ⟨by losimp, by losimp, rfl, rfl, by losimp⟩, by losimp, by losimp,
      1, rec1, ⟨by losimp, by losimp, rfl, rfl, by losimp⟩, by losimp, by losimp⟩, ?_⟩
    exact RttUpdate.first (by losimp; decide)
  · refine ⟨⟨1, rec1, by losimp, by losimp, rfl, rfl, by losimp⟩, rfl, .inr ⟨?_, rfl⟩⟩
    rintro (⟨server | confirmed | ⟨n, acked⟩⟩ | handshake)
    · losimp at server
    · losimp at confirmed
    · losimp at acked
    · cases handshake

theorem lrecv : ∃ out, Step l9 (.packet qb) out l10 := by
  have frames : Frames (applyGeneration l9 qb) qb qb.frames
      (.ok ([Effect.recoveryAck .initial [(1, 1)]
        (0 * 2^((l9.parameters.map (·.ackDelayExponent)).getD 3) / 1000) none] ++ []) l9f) := by
    have gen : applyGeneration l9 qb = l9 := by losimp
    rw [gen]
    exact .cons (by losimp) ack_one_frame .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by losimp)
    (by losimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by losimp)
    rfl (by losimp) (by losimp) (by losimp) (by losimp) (by losimp)
    (by losimp) rfl (by intro full; losimp at full) frames (fun h => by cases h)
    (by losimp)⟩

/-- Acknowledging the PING probe changes nothing but the row. -/
theorem ack_ping (x : Machine) (sp : Space) : acknowledge x sp pingFrames = x := by
  unfold acknowledge pingFrames
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold pad
  exact ack_padding _ _ _

/-- The verdict output. -/
noncomputable def ackedOut : List Effect :=
  if rec1.epoch = l10.pathEpoch then [.feedback .initial 1 true] else []

/-- RFC 9002 Appendix A.7: Initial 1's verdict. -/
theorem lacked : Step l10 (.acked .initial 1) ackedOut l11 := by
  have h := Step.acked (s := l10) (space := .initial) (number := 1) (record := rec1)
    (by losimp) (by losimp) (by losimp) rfl
  rw [show rec1.frames = pingFrames from rfl, ack_ping] at h
  exact h

/-- RFC 9002 section 6.1.2: Initial 0 was sent before the acknowledged Initial
1, and 9/8 of the 40 ms sample, 45 ms, has passed since its send at 0. -/
theorem loss_allowed : LossAllowed l11 .initial 0 rec0 :=
  ⟨rfl, rfl, by losimp, by losimp, 1, by decide, by losimp, .inr (by losimp; decide)⟩

noncomputable def lostOut : List Effect :=
  if rec0.epoch = l11.pathEpoch then [.feedback .initial 0 false] else []

theorem llost : Step l11 (.lost .initial 0) lostOut l12 :=
  .lost (record := rec0) (count := l11.ptoCount) (by losimp) (by losimp) rfl rfl (.inl ⟨loss_allowed, rfl⟩)

/-- The current PTO after the sample: 40 + 4 * 20 = 120 ms. -/
theorem sampled_pto : PtoPeriod DutiesWitness.firstSample .application false 25 0 = 120 := by decide

theorem l12_pto : l12.pto = 120 := by
  have r : l12.rtt = DutiesWitness.firstSample := by losimp
  have p : l12.phase = .handshaking := by losimp
  have q : peerMaxAckDelay l12 = 25 := by losimp
  simp only [Machine.pto, r, p, q]
  exact sampled_pto

theorem lclose : Step l12 (.close .noError []) [.closed .noError, .streamClosed] l13 :=
  .close (by losimp) (by decide) (by decide) (by rw [l12_pto]; decide)

set_option maxHeartbeats 2000000 in
/-- RFC 9000 section 10.2.1: the CONNECTION_CLOSE in Initial 2, to the server's ID. -/
theorem lsendClose : Step l13 (.send .initial 2 1200 (lhdr 2) closeFrames)
    (sendOut l13 .initial 2 1200 (lhdr 2) closeFrames) l14 := by
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by losimp) (by decide) (fun h => by losimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun live _ => absurd live (by losimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := fun live _ _ => absurd live (by losimp) }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> losimp))
  all_goals first | (losimp; done) | (losimp; intro higher; cases higher <;> simp; done) |
    (losimp; intro higher; cases higher <;> simp; intro h _; omega) |
    (losimp; exact ⟨"", by simp⟩) | (losimp; exact ⟨"", by decide⟩) | (losimp; exact ⟨0, by simp⟩)

theorem lflushClose : Step l14 (.flush 1200) [.datagram 1200 addr] l15 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals losimp

theorem l15_deadline : l15.closeDeadline = some 6100000 ∧ Retiring l15.phase ∧ l15.now = 1041 := by
  refine ⟨?_, by losimp, by losimp⟩
  show (recordSend l13 .initial 2 1200 (lhdr 2) closeFrames).closeDeadline = _
  rw [record_send_stable.2]
  show some (l12.now + period) = _
  rw [show l12.now = 1041 by losimp]
  rfl

theorem lclock1042 : Step l15 (.clock 1042) [] l16 :=
  .clock (by losimp) (by rintro ⟨-, d, dl, le⟩; rw [l15_deadline.1] at dl; cases dl; losimp at le)
    (by losimp)

theorem l16_deadline : l16.closeDeadline = some 6100000 ∧ Retiring l16.phase ∧ l16.now = 1042 :=
  ⟨l15_deadline.1, by losimp, by losimp⟩

theorem lexpire : Step l16 (.clock 6100000) [] l17 := by
  have h := Step.expire (s := l16) (now := 6100000) (d := 6100000) l16_deadline.2.1 l16_deadline.1
    (by rw [l16_deadline.2.2]; decide)
  have e : max l16.now 6100000 = 6100000 := by rw [l16_deadline.2.2]; decide
  rw [e] at h
  exact h

/-- RFC 9002 section 5.1: the sample is taken from Initial 1, the largest
acknowledged, ack-eliciting and newly acknowledged: 1041 - 1001 = 40 ms. -/
theorem sample_from_one : RttSample l9 .initial [(1, 1)] 40 :=
  ⟨1, 1, [], rec1, rfl, ⟨by losimp, by losimp, rfl, rfl, by losimp⟩, by losimp, by losimp,
    1, rec1, ⟨by losimp, by losimp, rfl, rfl, by losimp⟩, by losimp, by losimp⟩

/-! ## The run -/

noncomputable def lossyState : Nat → Machine
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => d1 | 5 => c4 | 6 => c5 | 7 => c6 | 8 => c7
  | 9 => l8 | 10 => l9 | 11 => l10 | 12 => l11 | 13 => l12 | 14 => l13 | 15 => l14 | 16 => l15
  | 17 => l16 | _ => l17

def lossyEvent : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | 3 => .clock 1 | 4 => .clock 1001 | 5 => .probe .initial
  | 6 => .send .initial 1 1200 (hdr 1) pingFrames | 7 => .flush 1200 | 8 => .clock 1002
  | 9 => .clock 1041 | 10 => .packet qb | 11 => .acked .initial 1 | 12 => .lost .initial 0
  | 13 => .close .noError [] | 14 => .send .initial 2 1200 (lhdr 2) closeFrames
  | 15 => .flush 1200 | 16 => .clock 1042 | _ => .clock 6100000

noncomputable def lossyOutput : Nat → List Effect
  | 1 => sendOut c1 .initial 0 1200 (hdr 0) chFrames
  | 2 | 7 | 15 => [.datagram 1200 addr]
  | 6 => sendOut c5 .initial 1 1200 (hdr 1) pingFrames
  | 10 => Classical.choose lrecv
  | 11 => ackedOut
  | 12 => lostOut
  | 13 => [.closed .noError, .streamClosed]
  | 14 => sendOut l13 .initial 2 1200 (lhdr 2) closeFrames
  | _ => []

noncomputable def lossyRun : Trace where
  steps := 18
  state := lossyState
  event := lossyEvent
  output := lossyOutput
  start := client_start
  valid n lt := by
    match n, lt with
    | 0, _ => exact write0
    | 1, _ => exact send0
    | 2, _ => exact flush0
    | 3, _ => exact clock_one
    | 4, _ => show Step d1 (.clock 1001) [] c4; rw [← d2_c4]; exact clock_pto
    | 5, _ => exact probe4
    | 6, _ => exact send5
    | 7, _ => exact flush6
    | 8, _ => exact lclock1002
    | 9, _ => exact lclock1041
    | 10, _ => exact Classical.choose_spec lrecv
    | 11, _ => exact lacked
    | 12, _ => exact llost
    | 13, _ => exact lclose
    | 14, _ => exact lsendClose
    | 15, _ => exact lflushClose
    | 16, _ => exact lclock1042
    | 17, _ => exact lexpire
    | _ + 18, h => exact absurd h (by omega)

/-- The verdicts: Initial 1 acknowledged at step 11, Initial 0 lost at step 12,
both at 1041 ms, before the close at step 13. -/
theorem lossy_verdicts : lossyRun.event 11 = .acked .initial 1 ∧ lossyRun.event 12 = .lost .initial 0 ∧
    (lossyRun.state 12).now = 1041 ∧ Live (lossyRun.state 12).phase ∧ Live (lossyRun.state 13).phase := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · show l11.now = 1041; losimp
  · show Live l11.phase; losimp
  · show Live l12.phase; losimp

/-! ## `Urgent` and `Punctual` -/

/-- Nothing timed is due at a closing or draining state that has flushed and
sent its CONNECTION_CLOSE: every other timed duty needs a live connection. -/
theorem retiring_settled {s : Machine} (ret : Retiring s.phase) (flush : s.datagram = [])
    (sent : s.closePending = false) : SettledOn Duty.Timed s := by
  intro d timed due
  have nl := retiring_not_live ret
  exfalso
  cases d with
  | flush => exact due flush
  | close sp => obtain ⟨_, p, _⟩ := due; rw [sent] at p; cases p
  | pto sp => obtain ⟨_, ⟨live, _⟩, _⟩ := due; exact nl live
  | ack => exact nl due.1
  | probe => exact nl due.1
  | verdict => exact nl due.1
  | done => exact nl due.1
  | response => exact nl due.1
  | deliver => exact nl due.1
  | process => exact nl due.1
  | loss => exact nl due.1
  | crypto _ _ => exact timed
  | retire _ => exact timed
  | announce _ => exact timed
  | token _ => exact timed
  | stream _ => exact timed
  | elicit _ => exact timed

/-- Builds `Quiet` on this file's live states (no idle timeout). -/
macro "lquiet" pto:term : term => `(⟨by losimp, fun sp n => by cases sp <;> losimp,
  fun sp n => by cases sp <;> losimp, by losimp, fun _ => by losimp, fun _ => by losimp, by losimp,
  by losimp, by losimp, by losimp, by losimp, by losimp, by losimp, fun sp i => by cases sp <;> losimp,
  by losimp, $pto, fun t eff => by losimp at eff⟩)

theorem c7_quiet : Quiet c7 3003 3003 :=
  lquiet (fun _ _ h => only_pto c7_pto c7_elig (initial_only fun n => by losimp) h)

theorem l8_elig : PtoEligible l8 .initial :=
  ⟨by losimp, ⟨0, rec0, by losimp, rfl, rfl, by losimp⟩, fun h => by cases h⟩

theorem l8_pto : PtoAt l8 .initial 3003 :=
  initial_pto_at (L := 1001) (by losimp) (by losimp) (fun sp k => by cases sp <;> losimp) l8_elig
    (by losimp) (by have p := period_values.2.1; losimp; omega)

theorem l8_quiet : Quiet l8 3003 3003 :=
  lquiet (fun _ _ h => only_pto l8_pto l8_elig (initial_only fun n => by losimp) h)

theorem lossy_clock {k now : Nat} (lt : k < 18) (ev : lossyEvent k = .clock now) :
    (k = 3 ∧ now = 1) ∨ (k = 4 ∧ now = 1001) ∨ (k = 8 ∧ now = 1002) ∨ (k = 9 ∧ now = 1041) ∨
      (k = 16 ∧ now = 1042) ∨ (k = 17 ∧ now = 6100000) := by
  match k, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ => simp [lossyEvent] at ev <;> omega
  | _ + 18, h => exact absurd h (by omega)

/-- RFC 9002 sections 6.2.1 and 6.2.4: on `lossyRun` nothing timed is due and
possible when the clock moves. -/
theorem lossy_urgent : Urgent lossyRun := by
  intro k ⟨lt, now, ev, _⟩
  rcases lossy_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact settled_c3
  · exact settled_d1
  · exact c7_quiet.settled (by losimp)
  · exact l8_quiet.settled (by losimp)
  · exact retiring_settled (s := l15) l15_deadline.2.1 (by losimp) (by losimp)
  · exact retiring_settled (s := l16) l16_deadline.2.1 (by losimp) (by losimp)

/-- At 1042 every row has its verdict: Initial 0 lost, Initial 1 acknowledged
(the CONNECTION_CLOSE took no row). -/
theorem l16_rows (sp : Space) (n : Nat) (r : Sent) (h : l16.sent sp n = some r) :
    r.acknowledged = true ∨ r.lost = true := by
  cases sp
  · by_cases n0 : n = 0
    · subst n0; losimp at h; subst h; simp
    · by_cases n1 : n = 1
      · subst n1; losimp at h; subst h; simp
      · losimp at h; simp [n0, n1] at h
  all_goals losimp at h

/-- No step changes the configuration (`step_config`). -/
theorem l16_config : l16.config = cfg := by
  rw [step_config lclock1042, step_config lflushClose, step_config lsendClose, step_config lclose,
    step_config llost, step_config lacked, step_config (Classical.choose_spec lrecv),
    step_config lclock1041, step_config lclock1002]
  wsimp

/-- At 1042 the only wake time ahead is the close deadline. -/
theorem l16_wakes {d : Nat} (w : WakeAt l16 d) (later : l16.now < d) : 6100000 ≤ d := by
  have now_ : l16.now = 1042 := l16_deadline.2.2
  have interval : l16.config.closeResponseInterval = 1 := by rw [l16_config]; rfl
  cases w with
  | ack owed => losimp at owed
  | pto armed => exact absurd armed.1 (retiring_not_live l16_deadline.2.1)
  | lossTime sent unacked kept =>
      rcases l16_rows _ _ _ sent with h | h
      · rw [unacked] at h; cases h
      · rw [kept] at h; cases h
  | idle live _ => exact absurd live (retiring_not_live l16_deadline.2.1)
  | closed _ deadline => rw [l16_deadline.1] at deadline; cases deadline; exact le_refl _
  | burst spent => losimp at spent
  | closeResponse at_ => losimp at at_ ⊢; omega
  | challenge at_ => losimp at at_
  | validation deadline => losimp at deadline
  | oldKeys at_ => losimp at at_
  | oldKeysKept at_ => losimp at at_
  | keyUpdate at_ => losimp at at_

/-- `lossyRun` stops the clock at every wake time: 1 and 1002 (burst), 1001
(PTO), 1041 (before the PTO at 3003), 1042 (the close response time) and the
close deadline. -/
theorem lossy_punctual : Punctual lossyRun := by
  intro k now lt ev d w early
  rcases lossy_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · change c3.now < d at early
    have : c3.now = 0 := by wsimp
    omega
  · exact d1_wakes w early
  · change c7.now < d at early
    have : c7.now = 1001 := by wsimp
    omega
  · exact l8_quiet.stops (fun _ => by decide) (fun _ => by decide) (fun h => by losimp at h) d w early
  · change l15.now < d at early
    have : l15.now = 1041 := l15_deadline.2.2
    omega
  · exact l16_wakes w early

/-! ## `packet_settles_by` on Initial 0 -/

theorem lossy_now (m : Nat) (le : m ≤ 18) : (lossyRun.state m).now ≤ 1041 ∨ 17 ≤ m := by
  match m, le with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ => left; simp only [lossyRun, lossyState]; losimp
  | 17, _ | 18, _ => right; omega
  | _ + 19, h => exact absurd h (by omega)

/-- The ack-eliciting sends of `lossyRun`: Initial 0 at step 1 and the probe at
step 6. The CONNECTION_CLOSE at step 14 is not ack-eliciting. -/
theorem lossy_eliciting {k n : Nat} (e : ElicitingAt lossyRun .initial k n) :
    (k = 1 ∧ n = 0) ∨ (k = 6 ∧ n = 1) := by
  obtain ⟨lt, bytes, header, frames, ev, -, el⟩ := e
  match k, lt with
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 15, _
  | 16, _ | 17, _ => simp [lossyRun, lossyEvent] at ev
  | _ + 18, h => exact absurd h (by simp [lossyRun])
  | 1, _ =>
      simp only [lossyRun, lossyEvent, Event.send.injEq] at ev
      exact .inl ⟨rfl, ev.2.1.symm⟩
  | 6, _ =>
      simp only [lossyRun, lossyEvent, Event.send.injEq] at ev
      exact .inr ⟨rfl, ev.2.1.symm⟩
  | 14, _ =>
      simp only [lossyRun, lossyEvent, Event.send.injEq] at ev
      obtain ⟨-, -, -, -, rfl⟩ := ev
      losimp at el

/-- RFC 9002 section 6.1, the path's count: of any one ack-eliciting Initial
packet sent from step 3, one is acknowledged by the first state more than 40
ms after its send. -/
theorem lossy_acks : AcksOneOf lossyRun .initial 3 1 40 := by
  intro sends len _ later m m_le past
  match sends, len with
  | [p], _ =>
    have hp := later p (by simp)
    rcases lossy_eliciting hp.2 with ⟨k1, -⟩ | ⟨k6, n1⟩
    · omega
    refine ⟨p, by simp, ?_⟩
    have sendNow : (lossyRun.state p.1).now = 1001 := by rw [k6]; show c5.now = 1001; wsimp
    have late := past p (by simp)
    rw [sendNow] at late
    rcases lossy_now m m_le with early | big
    · omega
    · rw [n1]
      have steps : lossyRun.steps = 18 := rfl
      rcases (show m = 17 ∨ m = 18 by omega) with rfl | rfl
      · show l16.peerAcked .initial 1 = true; losimp
      · show l17.peerAcked .initial 1 = true; losimp

theorem lossy_rtt (i : Nat) (le : i ≤ 18) :
    ((lossyRun.state i).rtt = initialRtt ∨ (lossyRun.state i).rtt = DutiesWitness.firstSample) ∧
      (lossyRun.state i).phase ≠ .confirmed ∧ peerMaxAckDelay (lossyRun.state i) = 25 := by
  match i, le with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ => simp only [lossyRun, lossyState]; losimp
  | _ + 19, h => exact absurd h (by omega)

/-- The recovery periods stay within the initial PTO, 1001 ms. -/
theorem lossy_periods : PeriodsWithin lossyRun .initial 3 1001 := by
  intro i _ le
  obtain ⟨rtt, phase, delay⟩ := lossy_rtt i le
  rw [delay, decide_eq_false phase]
  rcases rtt with e | e <;> rw [e] <;> decide

theorem lossy_rows (i : Nat) (le : i ≤ 18) (n : Nat) :
    (lossyRun.state i).sent .handshake n = none ∧ (lossyRun.state i).sent .application n = none := by
  match i, le with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ => simp only [lossyRun, lossyState]; losimp
  | _ + 19, h => exact absurd h (by omega)

theorem lossy_others (j : Nat) (le : j ≤ 18) (sp : Space) (ne : sp ≠ .initial) (n : Nat) :
    ¬ SentHeld (lossyRun.state j) (sp, n) := by
  rintro ⟨r, at_, -⟩
  cases sp with
  | initial => exact ne rfl
  | handshake => rw [(lossy_rows j le n).1] at at_; cases at_
  | application => rw [(lossy_rows j le n).2] at at_; cases at_

theorem c3_outstanding : Liveness.Outstanding c3 .initial 0 rec0 :=
  ⟨c3_sent0, rfl, rfl, by wsimp⟩

theorem lossy_now_3 : (lossyRun.state 3).now = 0 := by
  show c3.now = 0
  wsimp

theorem lossy_now_18 : (lossyRun.state 18).now = 6100000 := by
  show l17.now = 6100000
  simp [l17]

/-- `packet_settles_by` applied to Initial 0, outstanding at step 3 (0 ms):
the bound is 0 + 2002 + 40 + 1001 = 3043 ms, and the run reaches 6100000. -/
theorem lossy_settles :
    (∃ j, 3 ≤ j ∧ j < 18 ∧ PacketResolved lossyRun j .initial 0) ∨
    (∃ j sp, 3 ≤ j ∧ j < 18 ∧ (Stuck lossyRun j (.pto sp) ∨ Stuck lossyRun j (.probe sp))) ∨
    (∃ j, 3 ≤ j ∧ j < 18 ∧ AmplificationBlocked (lossyRun.state j)) :=
  packet_settles_by lossyRun lossy_urgent lossy_punctual (start := 3) (k := 1) (delay := 40)
    (base := 1001) (c := 0) (number := 0) (space := .initial) (record := rec0) lossy_acks lossy_periods
    (show Liveness.Outstanding (lossyRun.state 3) .initial 0 rec0 from c3_outstanding)
    (show c3.discarded .initial = false by wsimp) (fun h => by cases h)
    (show c3.ptoCount = 0 by wsimp) 18 (by decide) (le_refl _)
    (fun j _ le sp ne n => lossy_others j le sp ne n)
    (by rw [lossy_now_3, lossy_now_18]
        simp [SettleSpan, rec0])

/-- The same with the closed bound of `packet_settles_by_urgent`:
(2 * 0 + 1001 + 1) * 6012 + 40 + 1001 = 6025065 < 6100000. -/
theorem lossy_settles_urgent :
    (∃ j, 3 ≤ j ∧ j < 18 ∧ PacketResolved lossyRun j .initial 0) ∨
    (∃ j sp, 3 ≤ j ∧ j < 18 ∧ Stuck lossyRun j (.probe sp)) ∨
    (∃ j, 3 ≤ j ∧ j < 18 ∧ AmplificationBlocked (lossyRun.state j)) :=
  packet_settles_by_urgent lossyRun lossy_urgent lossy_punctual (start := 3) (k := 1) (delay := 40)
    (base := 1001) (c := 0) (number := 0) (space := .initial) (record := rec0) lossy_acks lossy_periods
    (show Liveness.Outstanding (lossyRun.state 3) .initial 0 rec0 from c3_outstanding)
    (show c3.discarded .initial = false by wsimp) (fun h => by cases h)
    (show c3.ptoCount = 0 by wsimp) 18 (by decide) (le_refl _)
    (fun j _ le sp ne n => lossy_others j le sp ne n)
    (by rw [lossy_now_3, lossy_now_18]
        simp [SettleSpan, rec0])

/-- The resolution the theorems promise is the recorded loss at step 12, in
the live connection before the close. -/
theorem lossy_resolved : PacketResolved lossyRun 12 .initial 0 := .inr (.inl rfl)

#print axioms lossyRun
#print axioms sample_from_one
#print axioms lossy_verdicts
#print axioms lossy_urgent
#print axioms lossy_punctual
#print axioms lossy_acks
#print axioms lossy_periods
#print axioms lossy_settles
#print axioms lossy_settles_urgent
#print axioms lossy_resolved

end QuicConnSpec.LossyWitness
