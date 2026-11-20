import QuicConnTimedWitness
import QuicConnInitialAckWitness

/-!
# Persistent congestion after a first RTT sample

RFC 9002 section 7.6.2: "The persistent congestion period SHOULD NOT start
until there is at least one RTT sample." These two traces start at the real
client initial state. Both have a long span bounded by lost eliciting packets,
but only the second has taken a sample before the span starts. The first
span lasts 5005 ms against an initial duration of 3078 ms. The second lasts
600 ms against a sampled duration of 435 ms.
-/

namespace QuicConnSpec.CongestionWitness

open QuicSpec QuicConnSpec QuicConnSpec.TrackedWitness QuicConnSpec.TimedWitness
open QuicConnSpec.DutiesWitness (firstSample)
open QuicConnSpec.InitialAckWitness (hdrS)

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem initial_unsampled : initialRtt.sampled = false := by decide

def b13 : Machine := flushed c12 1200 addr
def b14 : Machine := clocked b13 13013
def recBefore : Sent := ⟨1200, 5005, 0, 0, chFrames, false, false, addr⟩
def b15 : Machine :=
  lose { b14 with
    inFlight := b14.inFlight - CurrentBytes b14 recBefore,
    sent := setAt b14.sent .initial
      (setAt (b14.sent .initial) 2 (some { recBefore with lost := true })),
    ptoCount := b14.ptoCount + 1, timerSet := b14.now } recBefore

macro "bsimp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons, b15, b14, b13, recBefore, initial_unsampled,
    c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0,
    clocked, probed, BurstLimit, peerMaxAckDelay, initial_smoothed,
    rec0, rec1, initial, hdr, chFrames, chCore, pingFrames, hello, cfg, addr, cid, own,
    List.foldl_append, frames_bytes_append, FrameBytes, PacketBytes, TagBytes, SampleRoom,
    VarintBytes, recordSend, flushed, lose, loseFrame, expirePaths, CurrentBytes,
    OutstandingBytes, FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable,
    SendFrame, FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination,
    ActivePeer, PeerCid, NumberEncoding, IdOnPath, Probing, ProbingFrame, SendPermit,
    InFlight, CountsInFlight, Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead,
    InitialWindow, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState,
    Tracked, Space.rank, List.range_succ, List.range_zero] $[$loc]?)

theorem before_flush : Step c12 (.flush 1200) [.datagram 1200 addr] b13 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> bsimp

theorem before_clock : Step b13 (.clock 13013) [] b14 :=
  .clock (by bsimp) (by bsimp) (by bsimp)

theorem before_period : PtoPeriod initialRtt .initial false 25 3 = 8008 := by decide

theorem before_eligible : PtoEligible b14 .initial :=
  ⟨by bsimp, ⟨2, recBefore, by bsimp, rfl, rfl, by bsimp⟩, fun h => by cases h⟩

theorem before_pto : PtoAt b14 .initial 13013 := by
  have h := pto_at_of (s := b14) (L := 5005) (by bsimp) (by bsimp)
    (fun sp k => by cases sp <;> bsimp) before_eligible (by bsimp)
  have e : 5005 + PtoPeriod b14.rtt .initial (decide (b14.phase = .confirmed))
      (peerMaxAckDelay b14) b14.ptoCount = 13013 := by
    bsimp
    rw [before_period]
  rwa [e] at h

theorem before_due : PtoDue b14 .initial :=
  pto_due_initial before_pto before_eligible
    (only_initial fun sp k ne => by cases sp <;> first | exact absurd rfl ne | bsimp)
    (by bsimp)

theorem before_full : ¬ AtMost (SentHeld b14) (b14.config.sentLimit - 1) := by
  have e : b14.config.sentLimit - 1 = 1 := by bsimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 1)) (b := (Space.initial, 2)) (by simp)
    ⟨rec1, by bsimp, rfl, rfl⟩ ⟨recBefore, by bsimp, rfl, rfl⟩

theorem before_loss : Step b14 (.lost .initial 2) [.feedback .initial 2 false] b15 := by
  have loss : PtoLoss b14 .initial 2 recBefore :=
    ⟨rfl, rfl, by bsimp, by bsimp, ⟨.initial, before_due⟩, before_full⟩
  have h := Step.lost (s := b14) (space := .initial) (number := 2) (record := recBefore)
    (count := b14.ptoCount + 1) (by bsimp) (by bsimp) rfl rfl (.inr ⟨loss, rfl⟩)
  have e : (if recBefore.epoch = b14.pathEpoch then [Effect.feedback .initial 2 false] else []) =
      [Effect.feedback .initial 2 false] := by bsimp
  rw [e] at h
  exact h

def beforeState : Nat → Machine
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6
  | 7 => c7 | 8 => c8 | 9 => c9 | 10 => c10 | 11 => c11 | 12 => c12
  | 13 => b13 | 14 => b14 | _ => b15

def beforeEvent : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | 3 => .clock 1001 | 4 => .probe .initial
  | 5 => .send .initial 1 1200 (hdr 1) pingFrames | 6 => .flush 1200
  | 7 => .clock 3003 | 8 => .lost .initial 0 | 9 => .clock 5005
  | 10 => .probe .initial | 11 => .send .initial 2 1200 (hdr 2) chFrames
  | 12 => .flush 1200 | 13 => .clock 13013 | _ => .lost .initial 2

def beforeOutput : Nat → List Effect
  | 1 => sendOut c1 .initial 0 1200 (hdr 0) chFrames
  | 5 => sendOut c5 .initial 1 1200 (hdr 1) pingFrames
  | 11 => sendOut c11 .initial 2 1200 (hdr 2) chFrames
  | 2 | 6 | 12 => [.datagram 1200 addr]
  | 8 => [.feedback .initial 0 false] | 14 => [.feedback .initial 2 false] | _ => []

def beforeRun : Trace where
  steps := 15
  state := beforeState
  event := beforeEvent
  output := beforeOutput
  start := client_start
  valid k lt := by
    match k, lt with
    | 0, _ => exact write0 | 1, _ => exact send0 | 2, _ => exact flush0
    | 3, _ => exact clock3 | 4, _ => exact probe4 | 5, _ => exact send5
    | 6, _ => exact flush6 | 7, _ => exact clock7 | 8, _ => exact lost8
    | 9, _ => exact clock9 | 10, _ => exact probe10 | 11, _ => exact send11
    | 12, _ => exact before_flush | 13, _ => exact before_clock | 14, _ => exact before_loss

theorem before_span :
    0 < 5005 ∧
    3 * (b15.rtt.smoothed + max (4 * b15.rtt.variance) 1 + peerMaxAckDelay b15) < 5005 ∧
    (∃ sp k r, b15.sent sp k = some r ∧ r.time = 0 ∧ r.lost = true ∧
      r.frames.any Eliciting = true) ∧
    (∃ sp k r, b15.sent sp k = some r ∧ r.time = 5005 ∧ r.lost = true ∧
      r.frames.any Eliciting = true) ∧
    ∀ sp k r, b15.sent sp k = some r → 0 ≤ r.time → r.time ≤ 5005 →
      r.acknowledged = false ∧ b15.peerAcked sp k = false := by
  refine ⟨by decide, ?_, ⟨.initial, 0, { rec0 with lost := true }, by bsimp, rfl, rfl, by bsimp⟩,
    ⟨.initial, 2, { recBefore with lost := true }, by bsimp, rfl, rfl, by bsimp⟩, ?_⟩
  · bsimp
    decide
  · intro sp k r at_ _ _
    cases sp <;> by_cases h2 : k = 2 <;> by_cases h0 : k = 0 <;>
      by_cases h1 : k = 1 <;> bsimp at at_ ⊢ <;>
      simp [h2, h0, h1] at at_ <;> subst r <;> rfl

theorem before_unsampled (i : Nat) (le : i ≤ beforeRun.steps) :
    (beforeRun.state i).rtt.sampled = false := by
  change i ≤ 15 at le
  match i, le with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    simp only [beforeRun, beforeState]
    bsimp

theorem before_not_shown : ¬ CongestionShown beforeRun beforeRun.steps := by
  rintro ⟨sample, start, finish, lt, _, after, _⟩
  have := after beforeRun.steps lt (Nat.le_refl _)
  rw [before_unsampled _ (Nat.le_refl _)] at this
  cases this

noncomputable def a9 : Machine := recordSend z1 .initial 1 1200 (hdrS 1) pingFrames
noncomputable def a10 : Machine := flushed a9 1200 addr
noncomputable def a11 : Machine := clocked a10 161
noncomputable def a12 : Machine := probed a11 .initial
noncomputable def a13 : Machine := recordSend a12 .initial 2 1200 (hdrS 2) pingFrames
noncomputable def a14 : Machine := flushed a13 1200 addr
noncomputable def a15 : Machine := clocked a14 401
def rowOne : Sent := ⟨1200, 41, 0, 0, pingFrames, false, false, addr⟩
def rowTwo : Sent := ⟨1200, 161, 0, 0, pingFrames, false, false, addr⟩
def rowThree : Sent := ⟨1200, 641, 0, 0, pingFrames, false, false, addr⟩
noncomputable def a16 : Machine :=
  lose { a15 with
    inFlight := a15.inFlight - CurrentBytes a15 rowOne,
    sent := setAt a15.sent .initial
      (setAt (a15.sent .initial) 1 (some { rowOne with lost := true })),
    ptoCount := a15.ptoCount + 1, timerSet := a15.now } rowOne
noncomputable def a17 : Machine := clocked a16 641
noncomputable def a18 : Machine := probed a17 .initial
noncomputable def a19 : Machine := recordSend a18 .initial 3 1200 (hdrS 3) pingFrames
noncomputable def a20 : Machine := flushed a19 1200 addr
noncomputable def a21 : Machine := clocked a20 1601
noncomputable def a22 : Machine :=
  lose { a21 with
    inFlight := a21.inFlight - CurrentBytes a21 rowThree,
    sent := setAt a21.sent .initial
      (setAt (a21.sent .initial) 3 (some { rowThree with lost := true })),
    ptoCount := a21.ptoCount + 1, timerSet := a21.now } rowThree

macro "csimp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons, a22, a21, a20, a19, a18, a17, a16, a15, a14,
    a13, a12, a11, a10, a9, z1, z0, acknowledgeFrame, rowOne, rowTwo, rowThree,
    DutiesWitness.ackedZero, DutiesWitness.a1f, DutiesWitness.ackedTable, DutiesWitness.a1,
    DutiesWitness.qa, DutiesWitness.ackZero, firstSample, DutiesWitness.q1,
    received, d1, c3, c2, c1, c0, clocked, probed, initial, hdrS, hdr, rec0,
    chFrames, chCore, pingFrames, hello, cfg, addr, cid, own, retryPeer,
    recordSend, flushed, creditNew, creditBytes, Known, observePath, recordReceive,
    applyGeneration, discard, expirePaths, keepSmall, lose, loseFrame, CurrentBytes,
    OutstandingBytes, FlightBytes, Live, Retiring, KeysSpent, Unusable, SendFrame,
    FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid,
    NumberEncoding, IdOnPath, Probing, ProbingFrame, FrameBytes, PacketBytes, TagBytes,
    SampleRoom, VarintBytes, SendPermit, InFlight, CountsInFlight, Eliciting, CloseFrame,
    ExceedsConfidentiality, SpaceAead, InitialWindow, SentHeld, setAt, usableCid,
    sendFrameState, Tracked, Space.rank, SpaceFlight, ImmediateAck, Expected, WindowFloor,
    ackDue, countEcn, IdleDue, EffectiveIdle, BurstLimit, peerMaxAckDelay, updateAckTime,
    initial_unsampled, List.foldl_append, frames_bytes_append, List.range_succ, List.range_zero] $[$loc]?)

theorem after_periods :
    PtoPeriod firstSample .initial false 25 0 = 120 ∧
    PtoPeriod firstSample .initial false 25 1 = 240 ∧
    PtoPeriod firstSample .initial false 25 2 = 480 ∧
    PtoPeriod firstSample .initial false 25 3 = 960 := by decide

theorem after_send_one : Step z1 (.send .initial 1 1200 (hdrS 1) pingFrames)
    (sendOut z1 .initial 1 1200 (hdrS 1) pingFrames) a9 := by
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by csimp) (by decide) (fun h => by csimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => by
          apply AtMost.le (Nat.zero_le _) (AtMost.none ?_)
          rintro ⟨sp, k⟩ ⟨r, at_, unacked, _⟩
          cases sp with
          | initial =>
              by_cases zero : k = 0
              · subst k
                csimp at at_
                subst r
                cases unacked
              · csimp at at_
                simp [zero] at at_
          | handshake => csimp at at_
          | application => csimp at at_,
      responseCount := ?_, doneFirst := ?_,
      firstCrypto := by intro _ _ empty; have e := empty 0; csimp at e, lastShort := ?_,
      onePerLevel := ?_, sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> csimp))
  all_goals csimp
  intro higher
  cases higher <;> simp

theorem after_flush_one : Step a9 (.flush 1200) [.datagram 1200 addr] a10 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> csimp

theorem after_clock_one : Step a10 (.clock 161) [] a11 :=
  .clock (by csimp) (by csimp) (by csimp)

theorem after_pto_of {s : Machine} {last deadline : Nat}
    (live : Live s.phase) (client : s.role = .client)
    (ackedOnlyZero : ∀ sp k, s.peerAcked sp k = true → k = 0)
    (eligible : PtoEligible s .initial) (sent : s.lastEliciting .initial = some last)
    (period : deadline = last + PtoPeriod s.rtt .initial
      (decide (s.phase = .confirmed)) (peerMaxAckDelay s) s.ptoCount) :
    PtoAt s .initial deadline := by
  refine ⟨live, ?_, ?_, .inl ⟨eligible, last, sent, period⟩⟩
  · rintro ⟨server, _⟩
    rw [client] at server
    cases server
  · rintro ⟨sp, number, record, later, _, _, _, _, _, _, lt, ack⟩
    have := ackedOnlyZero sp later ack
    omega

theorem after_eligible_one : PtoEligible a11 .initial :=
  ⟨by csimp, ⟨1, rowOne, by csimp, rfl, rfl, by csimp⟩, fun h => by cases h⟩

theorem after_pto_one : PtoAt a11 .initial 161 := by
  refine after_pto_of (last := 41) (by csimp) (by csimp) ?_ after_eligible_one (by csimp) ?_
  · intro sp k h
    cases sp <;> csimp at h
    exact h
  · csimp
    decide

theorem after_due_one : PtoDue a11 .initial :=
  pto_due_initial after_pto_one after_eligible_one
    (only_initial fun sp k other => by cases sp <;> first | exact absurd rfl other | csimp)
    (by csimp)

theorem after_room_one : AtMost (SentHeld a11) (a11.config.sentLimit - 1) := by
  apply AtMost.le (by csimp) (atMost_single (a := (Space.initial, 1)) ?_)
  rintro ⟨sp, k⟩ ⟨r, at_, ua, ul⟩
  cases sp <;> by_cases h1 : k = 1 <;> by_cases h0 : k = 0 <;>
    csimp at at_ ⊢ <;> simp [h1, h0] at at_ <;> subst r <;> simp_all

theorem after_probe_one : Step a11 (.probe .initial) [] a12 :=
  .probe (by csimp) (by csimp) after_due_one after_room_one

theorem after_send_two : Step a12 (.send .initial 2 1200 (hdrS 2) pingFrames)
    (sendOut a12 .initial 2 1200 (hdrS 2) pingFrames) a13 := by
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by csimp) (by decide) (fun h => by csimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => by
          change AtMost (SentHeld a11) (a11.config.sentLimit - 1)
          exact after_room_one,
      responseCount := ?_, doneFirst := ?_,
      firstCrypto := by intro _ _ empty; have e := empty 0; csimp at e, lastShort := ?_,
      onePerLevel := ?_, sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> csimp))
  all_goals csimp

theorem after_flush_two : Step a13 (.flush 1200) [.datagram 1200 addr] a14 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> csimp

theorem after_clock_two : Step a14 (.clock 401) [] a15 :=
  .clock (by csimp) (by csimp) (by csimp)

theorem after_eligible_two : PtoEligible a15 .initial :=
  ⟨by csimp, ⟨2, rowTwo, by csimp, rfl, rfl, by csimp⟩, fun h => by cases h⟩

theorem after_pto_two : PtoAt a15 .initial 401 := by
  refine after_pto_of (last := 161) (by csimp) (by csimp) ?_ after_eligible_two (by csimp) ?_
  · intro sp k h
    cases sp <;> csimp at h
    exact h
  · csimp
    decide

theorem after_due_two : PtoDue a15 .initial :=
  pto_due_initial after_pto_two after_eligible_two
    (only_initial fun sp k other => by cases sp <;> first | exact absurd rfl other | csimp)
    (by csimp)

theorem after_full_two : ¬ AtMost (SentHeld a15) (a15.config.sentLimit - 1) := by
  have e : a15.config.sentLimit - 1 = 1 := by csimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 1)) (b := (Space.initial, 2)) (by simp)
    ⟨rowOne, by csimp, rfl, rfl⟩ ⟨rowTwo, by csimp, rfl, rfl⟩

theorem after_loss_one : Step a15 (.lost .initial 1) [.feedback .initial 1 false] a16 := by
  have loss : PtoLoss a15 .initial 1 rowOne :=
    ⟨rfl, rfl, by csimp, by csimp, ⟨.initial, after_due_two⟩, after_full_two⟩
  have h := Step.lost (s := a15) (space := .initial) (number := 1) (record := rowOne)
    (count := a15.ptoCount + 1) (by csimp) (by csimp) rfl rfl (.inr ⟨loss, rfl⟩)
  have e : (if rowOne.epoch = a15.pathEpoch then [Effect.feedback .initial 1 false] else []) =
      [Effect.feedback .initial 1 false] := by csimp
  rw [e] at h
  exact h

theorem after_clock_three : Step a16 (.clock 641) [] a17 :=
  .clock (by csimp) (by csimp) (by csimp)

theorem after_eligible_three : PtoEligible a17 .initial :=
  ⟨by csimp, ⟨2, rowTwo, by csimp, rfl, rfl, by csimp⟩, fun h => by cases h⟩

theorem after_pto_three : PtoAt a17 .initial 641 := by
  refine after_pto_of (last := 161) (by csimp) (by csimp) ?_ after_eligible_three (by csimp) ?_
  · intro sp k h
    cases sp <;> csimp at h
    exact h
  · csimp
    decide

theorem after_due_three : PtoDue a17 .initial :=
  pto_due_initial after_pto_three after_eligible_three
    (only_initial fun sp k other => by cases sp <;> first | exact absurd rfl other | csimp)
    (by csimp)

theorem after_room_three : AtMost (SentHeld a17) (a17.config.sentLimit - 1) := by
  apply AtMost.le (by csimp) (atMost_single (a := (Space.initial, 2)) ?_)
  rintro ⟨sp, k⟩ ⟨r, at_, ua, ul⟩
  cases sp <;> by_cases h2 : k = 2 <;> by_cases h1 : k = 1 <;> by_cases h0 : k = 0 <;>
    csimp at at_ ⊢ <;> simp [h2, h1, h0] at at_ <;> subst r <;> simp_all

theorem after_probe_three : Step a17 (.probe .initial) [] a18 :=
  .probe (by csimp) (by csimp) after_due_three after_room_three

theorem after_send_three : Step a18 (.send .initial 3 1200 (hdrS 3) pingFrames)
    (sendOut a18 .initial 3 1200 (hdrS 3) pingFrames) a19 := by
  refine Step.send (after := 4)
    { sending := ?_, keys := ?_, reserve := .next (by csimp) (by decide) (fun h => by csimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => by
          change AtMost (SentHeld a17) (a17.config.sentLimit - 1)
          exact after_room_three,
      responseCount := ?_, doneFirst := ?_,
      firstCrypto := by intro _ _ empty; have e := empty 0; csimp at e, lastShort := ?_,
      onePerLevel := ?_, sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> csimp))
  all_goals csimp

theorem after_flush_three : Step a19 (.flush 1200) [.datagram 1200 addr] a20 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> csimp

theorem after_clock_four : Step a20 (.clock 1601) [] a21 :=
  .clock (by csimp) (by csimp) (by csimp)

theorem after_eligible_four : PtoEligible a21 .initial :=
  ⟨by csimp, ⟨3, rowThree, by csimp, rfl, rfl, by csimp⟩, fun h => by cases h⟩

theorem after_pto_four : PtoAt a21 .initial 1601 := by
  refine after_pto_of (last := 641) (by csimp) (by csimp) ?_ after_eligible_four (by csimp) ?_
  · intro sp k h
    cases sp <;> csimp at h
    exact h
  · csimp
    decide

theorem after_due_four : PtoDue a21 .initial :=
  pto_due_initial after_pto_four after_eligible_four
    (only_initial fun sp k other => by cases sp <;> first | exact absurd rfl other | csimp)
    (by csimp)

theorem after_full_four : ¬ AtMost (SentHeld a21) (a21.config.sentLimit - 1) := by
  have e : a21.config.sentLimit - 1 = 1 := by csimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 2)) (b := (Space.initial, 3)) (by simp)
    ⟨rowTwo, by csimp, rfl, rfl⟩ ⟨rowThree, by csimp, rfl, rfl⟩

theorem after_loss_three : Step a21 (.lost .initial 3) [.feedback .initial 3 false] a22 := by
  have loss : PtoLoss a21 .initial 3 rowThree :=
    ⟨rfl, rfl, by csimp, by csimp, ⟨.initial, after_due_four⟩, after_full_four⟩
  have h := Step.lost (s := a21) (space := .initial) (number := 3) (record := rowThree)
    (count := a21.ptoCount + 1) (by csimp) (by csimp) rfl rfl (.inr ⟨loss, rfl⟩)
  have e : (if rowThree.epoch = a21.pathEpoch then [Effect.feedback .initial 3 false] else []) =
      [Effect.feedback .initial 3 false] := by csimp
  rw [e] at h
  exact h

def n : Nat := 22

noncomputable def afterState (k : Nat) : Machine :=
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => ackedState k
  | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14
  | 15 => a15 | 16 => a16 | 17 => a17 | 18 => a18 | 19 => a19 | 20 => a20
  | 21 => a21 | _ => a22

def afterEvent (k : Nat) : Event :=
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => ackedEvent k
  | 8 => .send .initial 1 1200 (hdrS 1) pingFrames | 9 => .flush 1200
  | 10 => .clock 161 | 11 => .probe .initial
  | 12 => .send .initial 2 1200 (hdrS 2) pingFrames | 13 => .flush 1200
  | 14 => .clock 401 | 15 => .lost .initial 1 | 16 => .clock 641
  | 17 => .probe .initial | 18 => .send .initial 3 1200 (hdrS 3) pingFrames
  | 19 => .flush 1200 | 20 => .clock 1601 | _ => .lost .initial 3

noncomputable def afterOutput (k : Nat) : List Effect :=
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => ackedOutput k
  | 8 => sendOut z1 .initial 1 1200 (hdrS 1) pingFrames
  | 12 => sendOut a12 .initial 2 1200 (hdrS 2) pingFrames
  | 18 => sendOut a18 .initial 3 1200 (hdrS 3) pingFrames
  | 9 | 13 | 19 => [.datagram 1200 addr]
  | 15 => [.feedback .initial 1 false] | 21 => [.feedback .initial 3 false] | _ => []

noncomputable def afterRun : Trace where
  steps := n
  state := afterState
  event := afterEvent
  output := afterOutput
  start := client_start
  valid k lt := by
    change k < 22 at lt
    match k, lt with
    | 0, _ => exact write0 | 1, _ => exact send0 | 2, _ => exact flush0
    | 3, _ => exact clock_one | 4, _ => exact clock_forty
    | 5, _ => exact Classical.choose_spec DutiesWitness.recvA
    | 6, _ => exact verdict0 | 7, _ => exact clock_after
    | 8, _ => exact after_send_one | 9, _ => exact after_flush_one
    | 10, _ => exact after_clock_one | 11, _ => exact after_probe_one
    | 12, _ => exact after_send_two | 13, _ => exact after_flush_two
    | 14, _ => exact after_clock_two | 15, _ => exact after_loss_one
    | 16, _ => exact after_clock_three | 17, _ => exact after_probe_three
    | 18, _ => exact after_send_three | 19, _ => exact after_flush_three
    | 20, _ => exact after_clock_four | 21, _ => exact after_loss_three
    | _ + 22, h => omega

theorem after_sampled (i : Nat) (lower : 5 < i) (upper : i ≤ n) :
    (afterRun.state i).rtt.sampled = true := by
  change i ≤ 22 at upper
  match i, lower, upper with
  | 6, _, _ | 7, _, _ | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _
  | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ | 16, _, _ | 17, _, _
  | 18, _, _ | 19, _, _ | 20, _, _ | 21, _, _ | 22, _, _ =>
    simp only [afterRun, afterState, ackedState]
    csimp
  | _ + 23, _, h => omega

theorem after_congestion : PersistentCongestion a22 a22.rtt 40 (peerMaxAckDelay a22) 41 641 := by
  refine ⟨by decide, by decide, ?_,
    ⟨.initial, 1, { rowOne with lost := true }, by csimp, rfl, rfl, by csimp⟩,
    ⟨.initial, 3, { rowThree with lost := true }, by csimp, rfl, rfl, by csimp⟩, ?_⟩
  · csimp
  · intro sp k r at_ lo hi
    cases sp <;> by_cases h3 : k = 3 <;> by_cases h2 : k = 2 <;>
      by_cases h1 : k = 1 <;> by_cases h0 : k = 0 <;>
      csimp at at_ ⊢ <;> simp [h3, h2, h1, h0] at at_ <;> subst r <;> simp_all

theorem after_shown : CongestionShown afterRun n := by
  refine ⟨5, 41, 641, by decide, by change DutiesWitness.a1.rtt.sampled = false; csimp,
    after_sampled, ?_⟩
  have clock : (afterRun.state 5).now = 40 := by
    change DutiesWitness.a1.now = 40
    csimp
  rw [clock]
  exact after_congestion

theorem after_only_lost (sp : Space) (k : Nat) (r : Sent)
    (at_ : a21.sent sp k = some r) (lost : r.lost = true) : r.time = 41 := by
  cases sp <;> by_cases h3 : k = 3 <;> by_cases h2 : k = 2 <;>
    by_cases h1 : k = 1 <;> by_cases h0 : k = 0 <;>
    csimp at at_ ⊢ <;> simp [h3, h2, h1, h0] at at_ <;> subst r <;> simp_all

theorem after_not_shown_before : ¬ CongestionShown afterRun (n - 1) := by
  rintro ⟨sample, start, finish, _, _, _, _, lt, _,
    ⟨sp, k, r, at_, time, lost, _⟩, ⟨sp', k', r', at_', time', lost', _⟩, _⟩
  have a := after_only_lost sp k r at_ lost
  have b := after_only_lost sp' k' r' at_' lost'
  omega

theorem after_sample_first : ∃ sample record,
    sample < n ∧
    afterRun.event sample = .packet DutiesWitness.qa ∧
    (afterRun.state sample).now = 40 ∧
    (afterRun.state sample).rtt.sampled = false ∧
    (afterRun.state (sample + 1)).rtt.sampled = true ∧
    (afterRun.state sample).now < record.time ∧
    (afterRun.state n).sent .initial 1 = some record ∧ record.time = 41 ∧ record.lost = true ∧
    record.frames.any Eliciting = true := by
  obtain ⟨sample, start, lt, unsampled, sampled, _⟩ := congestion_shown_sample after_shown
  have sample_eq : sample = 5 := by
    by_cases early : sample < 5
    · have sampled_succ := sampled
      match sample, early with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
        simp only [afterRun, afterState, ackedState] at sampled_succ
        csimp at sampled_succ
    · by_cases eq : sample = 5
      · exact eq
      · have := after_sampled sample (by omega) (by omega)
        rw [unsampled] at this
        cases this
  subst sample
  refine ⟨5, { rowOne with lost := true }, lt, rfl, ?_, unsampled, sampled, ?_, ?_, rfl, rfl, ?_⟩
  · change DutiesWitness.a1.now = 40
    csimp
  · change DutiesWitness.a1.now < 41
    csimp
  · change a22.sent .initial 1 = _
    csimp
  · csimp

#print axioms before_flush
#print axioms initial_unsampled
#print axioms before_clock
#print axioms before_period
#print axioms before_eligible
#print axioms before_pto
#print axioms before_due
#print axioms before_full
#print axioms before_loss
#print axioms before_span
#print axioms before_unsampled
#print axioms before_not_shown
#print axioms after_periods
#print axioms after_send_one
#print axioms after_flush_one
#print axioms after_clock_one
#print axioms after_pto_of
#print axioms after_eligible_one
#print axioms after_pto_one
#print axioms after_due_one
#print axioms after_room_one
#print axioms after_probe_one
#print axioms after_send_two
#print axioms after_flush_two
#print axioms after_clock_two
#print axioms after_eligible_two
#print axioms after_pto_two
#print axioms after_due_two
#print axioms after_full_two
#print axioms after_loss_one
#print axioms after_clock_three
#print axioms after_eligible_three
#print axioms after_pto_three
#print axioms after_due_three
#print axioms after_room_three
#print axioms after_probe_three
#print axioms after_send_three
#print axioms after_flush_three
#print axioms after_clock_four
#print axioms after_eligible_four
#print axioms after_pto_four
#print axioms after_due_four
#print axioms after_full_four
#print axioms after_loss_three
#print axioms after_sampled
#print axioms after_congestion
#print axioms after_shown
#print axioms after_only_lost
#print axioms after_not_shown_before
#print axioms after_sample_first

end QuicConnSpec.CongestionWitness
