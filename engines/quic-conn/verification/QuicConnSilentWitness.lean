import QuicConnTimedWitness

/-!
# `silentRun`: a client that hears nothing closes at its idle timeout (RFC 9000 section 10.1; RFC 9002 sections 6.2.1, 6.2.4 and 7.7)

The client of `QuicConnTrackedWitness` with an idle timeout of 5000 ms and a
sent table of `rows` rows (`silentCfg rows`). The server never answers. Each
clock step stops at the next wake time (`Punctual`), and nothing timed is due
and possible when the clock moves (`Urgent`).

* The common prefix, for any `rows ≥ 2`: the ClientHello in Initial 0 at 0
  ms, the burst wake at 1, the first PTO at 1001, the PING probe in Initial 1,
  the burst wake at 1002, and the second PTO at 3003 (`e8`).
* `silentRun` (three rows): the second probe in Initial 2 at 3003, the burst
  wake at 3004, and the idle close at 5001, before the third PTO at 7007.
* `fullRun` (two rows): at 3003 the table has no row for the probe, so
  Initial 0 is declared lost (`PtoLoss`), and the idle close comes at 5001,
  before the third PTO at 5005.

Both apply `idle_closes_by` and `handshake_ends_by` with `limit := 5000` and
`base := 1001`: the idle timer starts at the first send, at 0, and the
connection is not live past 5000.
-/

namespace QuicConnSpec.SilentWitness

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The states -/

/-- `TrackedWitness.cfg` with a 5000 ms idle timeout and `rows` rows. -/
def silentCfg (rows : Nat) : Local := { cfg with maxIdleTimeout := 5000, sentLimit := rows }

def e0 (rows : Nat) : Machine := initial .client .aes128Gcm (silentCfg rows) own cid cid [] addr false

/-- After TLS writes the ClientHello. -/
def e1 (rows : Nat) : Machine :=
  { e0 rows with
    sendOffset := setAt (e0 rows).sendOffset .initial ((e0 rows).sendOffset .initial + hello.length),
    sendData := setAt (e0 rows).sendData .initial (fun n =>
      if (e0 rows).sendOffset .initial ≤ n then hello[n - (e0 rows).sendOffset .initial]?
      else (e0 rows).sendData .initial n) }

def e2 (rows : Nat) : Machine := recordSend (e1 rows) .initial 0 1200 (hdr 0) chFrames
def e3 (rows : Nat) : Machine := flushed (e2 rows) 1200 addr
/-- The burst wake after the first send. -/
def e3b (rows : Nat) : Machine := clocked (e3 rows) 1
/-- The first PTO time. -/
def e4 (rows : Nat) : Machine := clocked (e3b rows) 1001
def e5 (rows : Nat) : Machine := probed (e4 rows) .initial
def e6 (rows : Nat) : Machine := recordSend (e5 rows) .initial 1 1200 (hdr 1) pingFrames
def e7 (rows : Nat) : Machine := flushed (e6 rows) 1200 addr
/-- The burst wake after the probe. -/
def e7b (rows : Nat) : Machine := clocked (e7 rows) 1002
/-- The second PTO time. -/
def e8 (rows : Nat) : Machine := clocked (e7b rows) 3003

/-- Three rows: the second probe. -/
def g9 : Machine := probed (e8 3) .initial
def g10 : Machine := recordSend g9 .initial 2 1200 (hdr 2) pingFrames
def g11 : Machine := flushed g10 1200 addr
def g12 : Machine := clocked g11 3004
/-- The idle close at 5001. -/
def g13 : Machine := { silence g12 with now := 5001 }

/-- Two rows: no row for the probe, so Initial 0 is lost. -/
def f9 : Machine :=
  lose { e8 2 with
    inFlight := (e8 2).inFlight - CurrentBytes (e8 2) rec0,
    sent := setAt (e8 2).sent .initial (setAt ((e8 2).sent .initial) 0 (some { rec0 with lost := true })),
    ptoCount := (e8 2).ptoCount + 1, timerSet := (e8 2).now } rec0
/-- The idle close at 5001. -/
def f10 : Machine := { silence f9 with now := 5001 }

/-- The row of Initial 2, sent at 3003 ms. -/
def rec2 : Sent := ⟨1200, 3003, 0, 0, pingFrames, false, false, addr⟩

set_option linter.unusedSimpArgs false in
/-- Evaluates the premises of a step on this file's states. -/
macro "esimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate,
  g13, g12, g11, g10, g9, f10, f9, e8, e7b, e7, e6, e5, e4, e3b, e3, e2, e1, e0, silentCfg,
  clocked, probed, BurstLimit, peerMaxAckDelay, initial_smoothed,
  rec0, rec1, rec2, initial, hdr, chFrames, chCore, pingFrames, hello, cfg, addr, cid, own,
  List.foldl_append, frames_bytes_append, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  recordSend, flushed, lose, loseFrame, expirePaths, CurrentBytes, OutstandingBytes,
  FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable, SendFrame, FrameAllowed,
  WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid, NumberEncoding,
  IdOnPath, Probing, ProbingFrame, SendPermit, InFlight, CountsInFlight,
  Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead, InitialWindow, Error.code,
  Error.Transport, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState, Tracked,
  Space.rank, Frame.isAck, List.filter_cons, silence, Machine.pto, keepSmall, List.range_succ, List.range_zero] $[$loc]?)

/-! ## The steps of the common prefix -/

theorem silent_valid (two : 2 ≤ rows) : LocalValid (silentCfg rows) := by
  simp [LocalValid, KnownVersion, silentCfg, cfg]
  omega

theorem silent_start (two : 2 ≤ rows) :
    ∃ role aead config localId original peer token address validatedToken,
      (InitialChoice role localId original peer ∧ LocalValid config ∧
        (role = .client → config.originalVersion ∈ config.versions ∧
          config.compatibleVersions.Sublist config.versions ∧ InitialTokenFits localId token)) ∧
      e0 rows = initial role aead config localId original peer token address validatedToken :=
  ⟨.client, .aes128Gcm, silentCfg rows, own, cid, cid, [], addr, false,
    ⟨by simp [InitialChoice, cid, own], silent_valid two, fun _ => by simp only [silentCfg, cfg]; decide⟩, rfl⟩

theorem ewrite : Step (e0 rows) (.write .initial hello) [] (e1 rows) :=
  .write (by esimp) (by esimp) (by esimp) (by esimp) (by esimp)

theorem esend0 : Step (e1 rows) (.send .initial 0 1200 (hdr 0) chFrames)
    (sendOut (e1 rows) .initial 0 1200 (hdr 0) chFrames) (e2 rows) := by
  refine Step.send (after := 1)
    { sending := ?_, keys := ?_, reserve := (.next (by esimp) (by decide) (fun _ => rfl)),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := (fun _ _ => atMost_empty _ (by esimp)), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> esimp))
  all_goals esimp

theorem eflush0 : Step (e2 rows) (.flush 1200) [.datagram 1200 addr] (e3 rows) := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals esimp

theorem eclock1 : Step (e3 rows) (.clock 1) [] (e3b rows) :=
  .clock (by esimp) (by esimp) (by esimp)

theorem eclock1001 : Step (e3b rows) (.clock 1001) [] (e4 rows) :=
  .clock (by esimp) (by esimp) (by esimp)

/-- At most two things satisfy `P` when every member is `a` or `b`. -/
theorem atMost_pair {α : Type} {P : α → Prop} {a b : α} (sole : ∀ x, P x → x = a ∨ x = b) :
    AtMost P 2 := by
  intro items distinct members
  have sub : items.Subperm [a, b] := distinct.subperm fun x hx => by
    rcases sole x (members x hx) with rfl | rfl <;> simp
  exact sub.length_le

/-- RFC 9002 section 6.2.1: the PTO of a client state whose only rows are
Initial rows, from the last ack-eliciting send. -/
theorem initial_pto_at {s : Machine} {L D : Nat} (live : Live s.phase) (client : s.role = .client)
    (noAcks : ∀ sp k, s.peerAcked sp k = false) (elig : PtoEligible s .initial)
    (last : s.lastEliciting .initial = some L)
    (value : L + PtoPeriod s.rtt .initial (decide (s.phase = .confirmed)) (peerMaxAckDelay s)
      s.ptoCount = D) : PtoAt s .initial D :=
  value ▸ pto_at_of live client noAcks elig last

/-- With only the Initial space eligible, every PTO time is the Initial one. -/
theorem only_pto {s : Machine} {D : Nat} (at_ : PtoAt s .initial D) (elig : PtoEligible s .initial)
    (onlyIn : ∀ sp, PtoEligible s sp → sp = .initial) {sp : Space} {d : Nat}
    (h : PtoAt s sp d) : d = D := by
  have h' := h
  obtain ⟨-, -, -, own | anti⟩ := h
  · have e := onlyIn sp own.1
    subst e
    exact pto_at_unique h' at_
  · exact absurd elig (anti.2.1 .initial)

/-- RFC 9002 section 6.2.2: the current PTO before any RTT sample. -/
theorem pto_value : PtoPeriod initialRtt .application false 25 0 = 1001 := by decide

/-- A live client state that has heard nothing from the peer, has flushed and
owes no probe; `P` is its one PTO time and `I` its idle time. -/
structure Quiet (s : Machine) (P I : Nat) : Prop where
  live : Live s.phase
  owed : ∀ sp n, s.ackOwed sp n = none
  acked : ∀ sp n, s.peerAcked sp n = false
  response : s.closeResponseAt = none
  challenge : ∀ a, s.challengeAt a = none
  validation : ∀ a, s.validationDeadline a = none
  newKeys : s.newKeysReceivedAt = none
  update : s.updateAcknowledgedAt = none
  flush : s.datagram = []
  probe : s.probeOwed = none
  done : s.donePending = false
  responses : s.pathResponses = []
  notClosing : s.phase ≠ .closing
  crypto : ∀ sp i, (s.crypto sp).bytes i = none
  pending : s.pendingStreamPackets = []
  pto : ∀ sp d, PtoAt s sp d → d = P
  idle : ∀ t, EffectiveIdle s = some t → s.idleStart + max t (3 * s.pto) + 1 = I

/-- The wake times of a quiet state: its PTO time, its idle time, and the
burst wake. -/
theorem Quiet.wakes {s : Machine} {P I d : Nat} (q : Quiet s P I) (w : WakeAt s d) :
    d = P ∨ d = I ∨ (0 < s.burst ∧ d = s.now + 1) := by
  cases w with
  | ack o => rw [q.owed] at o; cases o
  | pto armed => exact .inl (q.pto _ _ armed)
  | lossTime _ _ _ _ _ _ a => rw [q.acked] at a; cases a
  | idle _ effective => exact .inr (.inl (q.idle _ effective))
  | closed retiring => exact absurd q.live (retiring_not_live retiring)
  | burst spent => exact .inr (.inr ⟨spent, rfl⟩)
  | closeResponse at_ => rw [q.response] at at_; cases at_
  | challenge at_ => rw [q.challenge] at at_; cases at_
  | validation deadline => rw [q.validation] at deadline; cases deadline
  | oldKeys at_ => rw [q.newKeys] at at_; cases at_
  | oldKeysKept at_ => rw [q.newKeys] at at_; cases at_
  | keyUpdate at_ => rw [q.update] at at_; cases at_

/-- A clock step from a quiet state that stops at or before each of its wake
times keeps `Punctual` there. -/
theorem Quiet.stops {s : Machine} {P I now : Nat} (q : Quiet s P I) (toP : s.now < P → now ≤ P)
    (toI : s.now < I → now ≤ I) (toBurst : 0 < s.burst → now ≤ s.now + 1) :
    ∀ d, WakeAt s d → s.now < d → now ≤ d := by
  intro d w early
  rcases q.wakes w with rfl | rfl | ⟨spent, rfl⟩
  · exact toP early
  · exact toI early
  · exact toBurst spent

/-- Nothing timed is due at a quiet state whose PTO time is in the future. -/
theorem Quiet.settled {s : Machine} {P I : Nat} (q : Quiet s P I) (early : s.now < P) :
    SettledOn Duty.Timed s := by
  intro d timed due
  exfalso
  cases d with
  | flush => exact due q.flush
  | ack sp n => obtain ⟨_, dl, o, _⟩ := due; rw [q.owed] at o; cases o
  | probe sp => obtain ⟨_, o⟩ := due; rw [q.probe] at o; cases o
  | verdict sp n => obtain ⟨_, r, _, a, _⟩ := due; rw [q.acked] at a; cases a
  | done => obtain ⟨_, p⟩ := due; rw [q.done] at p; cases p
  | response a dt => obtain ⟨_, m⟩ := due; rw [q.responses] at m; cases m
  | close sp => exact q.notClosing due.1
  | deliver sp =>
      obtain ⟨_, _, data, tgt, ne, _, _, _, bytes⟩ := due
      cases data with
      | nil => exact ne rfl
      | cons b rest =>
          have := bytes 0 b rfl
          rw [q.crypto] at this
          cases this
  | process sp n => obtain ⟨_, m⟩ := due; rw [q.pending] at m; cases m
  | pto sp =>
      obtain ⟨d, at_, le, _⟩ := due
      have := q.pto sp d at_
      omega
  | loss sp n =>
      obtain ⟨_, r, _, _, _, _, _, later, _, a, _⟩ := due
      rw [q.acked] at a
      cases a
  | crypto _ _ => exact timed
  | retire _ => exact timed
  | announce _ => exact timed
  | token _ => exact timed
  | stream _ => exact timed
  | elicit _ => exact timed

/-- Builds `Quiet` on this file's concrete states; the PTO field is given. -/
macro "quiet" pto:term : term => `(⟨by esimp, fun sp n => by cases sp <;> esimp,
  fun sp n => by cases sp <;> esimp, by esimp, fun _ => by esimp, fun _ => by esimp, by esimp,
  by esimp, by esimp, by esimp, by esimp, by esimp, by esimp, fun sp i => by cases sp <;> esimp,
  by esimp, $pto, fun t eff => by esimp at eff ⊢; subst eff; simp [pto_value]⟩)

/-! ## The first probe, from 1001 ms -/

theorem e4_elig : PtoEligible (e4 rows) .initial :=
  ⟨by esimp, ⟨0, rec0, by esimp, rfl, rfl, by esimp⟩, fun h => by cases h⟩

theorem e4_only : ∀ sp, PtoEligible (e4 rows) sp → sp = .initial :=
  only_initial fun sp n i => by cases sp <;> first | exact absurd rfl i | esimp

theorem e4_pto : PtoAt (e4 rows) .initial 1001 :=
  initial_pto_at (L := 0) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) e4_elig
    (by esimp) (by have p := period_values.1; esimp; exact p)

theorem e4_due : PtoDue (e4 rows) .initial :=
  pto_due_initial e4_pto e4_elig e4_only (by esimp)

theorem eprobe4 (two : 2 ≤ rows) : Step (e4 rows) (.probe .initial) [] (e5 rows) :=
  .probe (by esimp) (by esimp) e4_due
    (AtMost.le (by esimp; omega) (atMost_single (a := (Space.initial, 0)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
      cases sp <;> by_cases k0 : k = 0 <;> esimp at at_ ⊢ <;> simp_all))

set_option maxHeartbeats 1000000 in
theorem esend5 (two : 2 ≤ rows) : Step (e5 rows) (.send .initial 1 1200 (hdr 1) pingFrames)
    (sendOut (e5 rows) .initial 1 1200 (hdr 1) pingFrames) (e6 rows) := by
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by esimp) (by decide) (fun h => by esimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by esimp; omega) (atMost_single (a := (Space.initial, 0))
      fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
        cases sp <;> by_cases k0 : k = 0 <;> esimp at at_ ⊢ <;> simp_all),
      responseCount := ?_, doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_,
      sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> esimp))
  all_goals first | (esimp; done) | (esimp; intro higher; cases higher <;> simp)

theorem eflush6 : Step (e6 rows) (.flush 1200) [.datagram 1200 addr] (e7 rows) := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals esimp

theorem eclock1002 : Step (e7 rows) (.clock 1002) [] (e7b rows) :=
  .clock (by esimp) (by esimp) (by esimp)

theorem eclock3003 : Step (e7b rows) (.clock 3003) [] (e8 rows) :=
  .clock (by esimp) (by esimp) (by esimp)

theorem e8_sent : (e8 rows).sent .initial 0 = some rec0 ∧ (e8 rows).sent .initial 1 = some rec1 := by
  esimp

theorem e8_elig : PtoEligible (e8 rows) .initial :=
  ⟨by esimp, ⟨0, rec0, e8_sent.1, rfl, rfl, by esimp⟩, fun h => by cases h⟩

theorem e8_only : ∀ sp, PtoEligible (e8 rows) sp → sp = .initial :=
  only_initial fun sp n i => by cases sp <;> first | exact absurd rfl i | esimp

/-- RFC 9002 section 6.2.1: 1001 + 2002 = 3003. -/
theorem e8_pto : PtoAt (e8 rows) .initial 3003 :=
  initial_pto_at (L := 1001) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) e8_elig
    (by esimp) (by have p := period_values.2.1; esimp; omega)

theorem e8_due : PtoDue (e8 rows) .initial :=
  pto_due_initial e8_pto e8_elig e8_only (by esimp)

/-! ## Three rows: the second probe, and the idle close -/

theorem gprobe8 : Step (e8 3) (.probe .initial) [] g9 :=
  .probe (by esimp) (by esimp) e8_due
    (AtMost.le (by esimp) (atMost_pair (a := (Space.initial, 0)) (b := (Space.initial, 1))
      fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
        cases sp <;> by_cases k0 : k = 0 <;> by_cases k1 : k = 1 <;> esimp at at_ ⊢ <;> simp_all))

set_option maxHeartbeats 1000000 in
theorem gsend9 : Step g9 (.send .initial 2 1200 (hdr 2) pingFrames)
    (sendOut g9 .initial 2 1200 (hdr 2) pingFrames) g10 := by
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by esimp) (by decide) (fun h => by esimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by esimp) (atMost_pair (a := (Space.initial, 0)) (b := (Space.initial, 1))
      fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
        cases sp <;> by_cases k0 : k = 0 <;> by_cases k1 : k = 1 <;> esimp at at_ ⊢ <;> simp_all),
      responseCount := ?_, doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_,
      sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> esimp))
  all_goals first | (esimp; done) | (esimp; intro higher; cases higher <;> simp) |
    (esimp; exact ⟨0, by simp⟩)

theorem gflush10 : Step g10 (.flush 1200) [.datagram 1200 addr] g11 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals esimp

theorem gclock3004 : Step g11 (.clock 3004) [] g12 :=
  .clock (by esimp) (by esimp) (by esimp)

/-- RFC 9000 section 10.1: idle since the first send at 0, past 5000 ms. -/
theorem g12_idle : IdleDue g12 (max g12.now 5001) := by
  refine ⟨by esimp, 5000, by esimp, ?_⟩
  esimp
  simp [PtoPeriod, RttSpec.Quic.pto, Rtt.shared, rttConfig, initialRtt]; decide

theorem gidle : Step g12 (.clock 5001) [.silent .idle, .streamClosed] g13 := by
  have h := Step.idle (now := 5001) g12_idle
  have e : max g12.now 5001 = 5001 := by esimp
  rw [e] at h
  exact h

/-! ## Two rows: the table is full at 3003 -/

theorem e8_full : ¬ AtMost (SentHeld (e8 2)) ((e8 2).config.sentLimit - 1) := by
  have e : (e8 2).config.sentLimit - 1 = 1 := by esimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 0)) (b := (Space.initial, 1)) (by simp)
    ⟨rec0, e8_sent.1, rfl, rfl⟩ ⟨rec1, e8_sent.2, rfl, rfl⟩

/-- RFC 9002 section 6.2.4, the MAY alternative: no row for the probe, so
Initial 0 is declared lost and the backoff doubles. -/
theorem flost8 : Step (e8 2) (.lost .initial 0) [.feedback .initial 0 false] f9 := by
  have loss : PtoLoss (e8 2) .initial 0 rec0 :=
    ⟨rfl, rfl, by esimp, by esimp, ⟨.initial, e8_due⟩, e8_full⟩
  have h := Step.lost (s := e8 2) (space := .initial) (number := 0) (record := rec0)
    (count := (e8 2).ptoCount + 1) (by esimp) e8_sent.1 rfl rfl (.inr ⟨loss, rfl⟩)
  have e : (if rec0.epoch = (e8 2).pathEpoch then [Effect.feedback .initial 0 false] else []) =
      [Effect.feedback .initial 0 false] := by esimp
  rw [e] at h
  exact h

theorem f9_idle : IdleDue f9 (max f9.now 5001) := by
  refine ⟨by esimp, 5000, by esimp, ?_⟩
  esimp
  simp [PtoPeriod, RttSpec.Quic.pto, Rtt.shared, rttConfig, initialRtt]; decide

theorem fidle : Step f9 (.clock 5001) [.silent .idle, .streamClosed] f10 := by
  have h := Step.idle (now := 5001) f9_idle
  have e : max f9.now 5001 = 5001 := by esimp
  rw [e] at h
  exact h

/-! ## `silentRun`: three rows -/

def silentState : Nat → Machine
  | 0 => e0 3 | 1 => e1 3 | 2 => e2 3 | 3 => e3 3 | 4 => e3b 3 | 5 => e4 3 | 6 => e5 3
  | 7 => e6 3 | 8 => e7 3 | 9 => e7b 3 | 10 => e8 3 | 11 => g9 | 12 => g10 | 13 => g11
  | 14 => g12 | _ => g13

def silentEvent : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | 3 => .clock 1 | 4 => .clock 1001 | 5 => .probe .initial
  | 6 => .send .initial 1 1200 (hdr 1) pingFrames | 7 => .flush 1200 | 8 => .clock 1002
  | 9 => .clock 3003 | 10 => .probe .initial | 11 => .send .initial 2 1200 (hdr 2) pingFrames
  | 12 => .flush 1200 | 13 => .clock 3004 | _ => .clock 5001

def silentOutput : Nat → List Effect
  | 1 => sendOut (e1 3) .initial 0 1200 (hdr 0) chFrames
  | 2 | 7 | 12 => [.datagram 1200 addr]
  | 6 => sendOut (e5 3) .initial 1 1200 (hdr 1) pingFrames
  | 11 => sendOut g9 .initial 2 1200 (hdr 2) pingFrames
  | 14 => [.silent .idle, .streamClosed]
  | _ => []

/-- The ClientHello at 0, probes at 1001 and 3003, each flushed, a clock stop
at every wake time, and the idle close at 5001. -/
def silentRun : Trace where
  steps := 15
  state := silentState
  event := silentEvent
  output := silentOutput
  start := silent_start (by decide)
  valid n lt := by
    match n, lt with
    | 0, _ => exact ewrite
    | 1, _ => exact esend0
    | 2, _ => exact eflush0
    | 3, _ => exact eclock1
    | 4, _ => exact eclock1001
    | 5, _ => exact eprobe4 (by decide)
    | 6, _ => exact esend5 (by decide)
    | 7, _ => exact eflush6
    | 8, _ => exact eclock1002
    | 9, _ => exact eclock3003
    | 10, _ => exact gprobe8
    | 11, _ => exact gsend9
    | 12, _ => exact gflush10
    | 13, _ => exact gclock3004
    | 14, _ => exact gidle

/-! ## `fullRun`: two rows -/

def fullState : Nat → Machine
  | 0 => e0 2 | 1 => e1 2 | 2 => e2 2 | 3 => e3 2 | 4 => e3b 2 | 5 => e4 2 | 6 => e5 2
  | 7 => e6 2 | 8 => e7 2 | 9 => e7b 2 | 10 => e8 2 | 11 => f9 | _ => f10

def fullEvent : Nat → Event
  | 10 => .lost .initial 0 | 11 => .clock 5001 | n => silentEvent n

def fullOutput : Nat → List Effect
  | 1 => sendOut (e1 2) .initial 0 1200 (hdr 0) chFrames
  | 2 | 7 => [.datagram 1200 addr]
  | 6 => sendOut (e5 2) .initial 1 1200 (hdr 1) pingFrames
  | 10 => [.feedback .initial 0 false]
  | 11 => [.silent .idle, .streamClosed]
  | _ => []

/-- `silentRun`'s prefix on two rows; at 3003 Initial 0 is lost in place of a
probe, and the idle close comes at 5001. -/
def fullRun : Trace where
  steps := 12
  state := fullState
  event := fullEvent
  output := fullOutput
  start := silent_start (by decide)
  valid n lt := by
    match n, lt with
    | 0, _ => exact ewrite
    | 1, _ => exact esend0
    | 2, _ => exact eflush0
    | 3, _ => exact eclock1
    | 4, _ => exact eclock1001
    | 5, _ => exact eprobe4 (by decide)
    | 6, _ => exact esend5 (by decide)
    | 7, _ => exact eflush6
    | 8, _ => exact eclock1002
    | 9, _ => exact eclock3003
    | 10, _ => exact flost8
    | 11, _ => exact fidle

/-! ## The states where the clock moves are quiet -/

theorem initial_only {s : Machine} (none_ : ∀ n, s.sent .handshake n = none ∧ s.sent .application n = none) :
    ∀ sp, PtoEligible s sp → sp = .initial :=
  only_initial fun sp n i => by
    cases sp
    · exact absurd rfl i
    · exact (none_ n).1
    · exact (none_ n).2

theorem e3_elig : PtoEligible (e3 rows) .initial :=
  ⟨by esimp, ⟨0, rec0, by esimp, rfl, rfl, by esimp⟩, fun h => by cases h⟩
theorem e3_pto : PtoAt (e3 rows) .initial 1001 :=
  initial_pto_at (L := 0) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) e3_elig
    (by esimp) (by have p := period_values.1; esimp; exact p)
theorem e3_quiet : Quiet (e3 rows) 1001 5001 :=
  quiet (fun _ _ h => only_pto e3_pto e3_elig (initial_only fun n => by esimp) h)

theorem e3b_elig : PtoEligible (e3b rows) .initial :=
  ⟨by esimp, ⟨0, rec0, by esimp, rfl, rfl, by esimp⟩, fun h => by cases h⟩
theorem e3b_pto : PtoAt (e3b rows) .initial 1001 :=
  initial_pto_at (L := 0) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) e3b_elig
    (by esimp) (by have p := period_values.1; esimp; exact p)
theorem e3b_quiet : Quiet (e3b rows) 1001 5001 :=
  quiet (fun _ _ h => only_pto e3b_pto e3b_elig (initial_only fun n => by esimp) h)

theorem e7_elig : PtoEligible (e7 rows) .initial :=
  ⟨by esimp, ⟨0, rec0, by esimp, rfl, rfl, by esimp⟩, fun h => by cases h⟩
theorem e7_pto : PtoAt (e7 rows) .initial 3003 :=
  initial_pto_at (L := 1001) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) e7_elig
    (by esimp) (by have p := period_values.2.1; esimp; omega)
theorem e7_quiet : Quiet (e7 rows) 3003 5001 :=
  quiet (fun _ _ h => only_pto e7_pto e7_elig (initial_only fun n => by esimp) h)

theorem e7b_elig : PtoEligible (e7b rows) .initial :=
  ⟨by esimp, ⟨0, rec0, by esimp, rfl, rfl, by esimp⟩, fun h => by cases h⟩
theorem e7b_pto : PtoAt (e7b rows) .initial 3003 :=
  initial_pto_at (L := 1001) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) e7b_elig
    (by esimp) (by have p := period_values.2.1; esimp; omega)
theorem e7b_quiet : Quiet (e7b rows) 3003 5001 :=
  quiet (fun _ _ h => only_pto e7b_pto e7b_elig (initial_only fun n => by esimp) h)

theorem g11_elig : PtoEligible g11 .initial :=
  ⟨by esimp, ⟨0, rec0, by esimp, rfl, rfl, by esimp⟩, fun h => by cases h⟩
/-- RFC 9002 section 6.2.1: after two expiries, 3003 + 4004 = 7007. -/
theorem g11_pto : PtoAt g11 .initial 7007 :=
  initial_pto_at (L := 3003) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) g11_elig
    (by esimp) (by have p := period_values.2.2; esimp; omega)
theorem g11_quiet : Quiet g11 7007 5001 :=
  quiet (fun _ _ h => only_pto g11_pto g11_elig (initial_only fun n => by esimp) h)

theorem g12_elig : PtoEligible g12 .initial :=
  ⟨by esimp, ⟨0, rec0, by esimp, rfl, rfl, by esimp⟩, fun h => by cases h⟩
theorem g12_pto : PtoAt g12 .initial 7007 :=
  initial_pto_at (L := 3003) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) g12_elig
    (by esimp) (by have p := period_values.2.2; esimp; omega)
theorem g12_quiet : Quiet g12 7007 5001 :=
  quiet (fun _ _ h => only_pto g12_pto g12_elig (initial_only fun n => by esimp) h)

theorem f9_elig : PtoEligible f9 .initial :=
  ⟨by esimp, ⟨1, rec1, by esimp, rfl, rfl, by esimp⟩, fun h => by cases h⟩
/-- After the loss the PTO counts from the probe at 1001, doubled twice:
1001 + 4004 = 5005. -/
theorem f9_pto : PtoAt f9 .initial 5005 :=
  initial_pto_at (L := 1001) (by esimp) (by esimp) (fun sp k => by cases sp <;> esimp) f9_elig
    (by esimp) (by have p := period_values.2.2; esimp; omega)
theorem f9_quiet : Quiet f9 5005 5001 :=
  quiet (fun _ _ h => only_pto f9_pto f9_elig (initial_only fun n => by esimp) h)

/-! ## `Urgent` and `Punctual` on both runs -/

theorem silent_clock {k now : Nat} (lt : k < 15) (ev : silentEvent k = .clock now) :
    (k = 3 ∧ now = 1) ∨ (k = 4 ∧ now = 1001) ∨ (k = 8 ∧ now = 1002) ∨ (k = 9 ∧ now = 3003) ∨
      (k = 13 ∧ now = 3004) ∨ (k = 14 ∧ now = 5001) := by
  match k, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ => simp [silentEvent] at ev <;> omega

theorem full_clock {k now : Nat} (lt : k < 12) (ev : fullEvent k = .clock now) :
    (k = 3 ∧ now = 1) ∨ (k = 4 ∧ now = 1001) ∨ (k = 8 ∧ now = 1002) ∨ (k = 9 ∧ now = 3003) ∨
      (k = 11 ∧ now = 5001) := by
  match k, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ => simp [fullEvent, silentEvent] at ev <;> omega

/-- RFC 9002 sections 6.2.1 and 6.2.4: on `silentRun` nothing timed is due and
possible when the clock moves; each PTO is met by its probe before the clock
passes it. -/
theorem silent_urgent : Urgent silentRun := by
  intro k ⟨lt, now, ev, _⟩
  rcases silent_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact e3_quiet.settled (by esimp)
  · exact e3b_quiet.settled (by esimp)
  · exact e7_quiet.settled (by esimp)
  · exact e7b_quiet.settled (by esimp)
  · exact g11_quiet.settled (by esimp)
  · exact g12_quiet.settled (by esimp)

/-- `silentRun` stops the clock at every wake time: 1 and 1002 and 3004 (the
burst wakes), 1001 and 3003 (the PTO times), 5001 (the idle time). -/
theorem silent_punctual : Punctual silentRun := by
  intro k now lt ev
  rcases silent_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact e3_quiet.stops (by omega) (by omega) (fun _ => by esimp)
  · exact e3b_quiet.stops (by omega) (by omega) (fun h => by esimp at h)
  · exact e7_quiet.stops (by omega) (by omega) (fun _ => by esimp)
  · exact e7b_quiet.stops (by omega) (by omega) (fun h => by esimp at h)
  · exact g11_quiet.stops (by omega) (by omega) (fun _ => by esimp)
  · exact g12_quiet.stops (by omega) (by omega) (fun h => by esimp at h)

theorem full_urgent : Urgent fullRun := by
  intro k ⟨lt, now, ev, _⟩
  rcases full_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e3_quiet.settled (by esimp)
  · exact e3b_quiet.settled (by esimp)
  · exact e7_quiet.settled (by esimp)
  · exact e7b_quiet.settled (by esimp)
  · exact f9_quiet.settled (by esimp)

/-- `fullRun` stops at 1, 1001, 1002 and 3003, then at the idle time 5001,
before the PTO at 5005. -/
theorem full_punctual : Punctual fullRun := by
  intro k now lt ev
  rcases full_clock lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e3_quiet.stops (by omega) (by omega) (fun _ => by esimp)
  · exact e3b_quiet.stops (by omega) (by omega) (fun h => by esimp at h)
  · exact e7_quiet.stops (by omega) (by omega) (fun _ => by esimp)
  · exact e7b_quiet.stops (by omega) (by omega) (fun h => by esimp at h)
  · exact f9_quiet.stops (by omega) (by omega) (fun h => by esimp at h)

/-! ## `idle_closes_by` and `handshake_ends_by` applied -/

/-- Every state of `silentRun` has idle start 0, the 5000 ms timeout and the
1001 ms PTO. -/
theorem silent_facts (k : Nat) (le : k ≤ 15) : (silentRun.state k).idleStart = 0 ∧
    EffectiveIdle (silentRun.state k) = some 5000 ∧ (silentRun.state k).pto = 1001 := by
  match k, le with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ => simp only [silentRun, silentState]; esimp; simp [pto_value]

theorem full_facts (k : Nat) (le : k ≤ 12) : (fullRun.state k).idleStart = 0 ∧
    EffectiveIdle (fullRun.state k) = some 5000 ∧ (fullRun.state k).pto = 1001 := by
  match k, le with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ => simp only [fullRun, fullState]; esimp; simp [pto_value]

/-- RFC 9000 section 10.1 on `silentRun`: idle since 0, so not live at 5001. -/
theorem silent_idle_closes : ¬ Live (silentRun.state 15).phase :=
  idle_closes_by silentRun (n := 0) (m := 15) (limit := 5000) (base := 1001) (by decide) (le_refl _)
    (fun k _ km => by rw [(silent_facts (k + 1) (by omega)).1, (silent_facts k (by omega)).1])
    (fun k _ km => ⟨5000, (silent_facts k km).2.1, le_refl _⟩)
    (fun k _ km => le_of_eq (silent_facts k km).2.2)
    (by rw [(silent_facts 0 (by decide)).1]; show _ < g13.now; esimp)
    (by show (e0 3).now < g13.now; esimp)

theorem silent_handshake_ends : (silentRun.state 15).phase ≠ .handshaking :=
  handshake_ends_by silentRun (n := 0) (m := 15) (limit := 5000) (base := 1001) (by decide)
    (le_refl _)
    (fun k _ km => by rw [(silent_facts (k + 1) (by omega)).1, (silent_facts k (by omega)).1])
    (fun k _ km => ⟨5000, (silent_facts k km).2.1, le_refl _⟩)
    (fun k _ km => le_of_eq (silent_facts k km).2.2)
    (by rw [(silent_facts 0 (by decide)).1]; show _ < g13.now; esimp)
    (by show (e0 3).now < g13.now; esimp)

theorem full_idle_closes : ¬ Live (fullRun.state 12).phase :=
  idle_closes_by fullRun (n := 0) (m := 12) (limit := 5000) (base := 1001) (by decide) (le_refl _)
    (fun k _ km => by rw [(full_facts (k + 1) (by omega)).1, (full_facts k (by omega)).1])
    (fun k _ km => ⟨5000, (full_facts k km).2.1, le_refl _⟩)
    (fun k _ km => le_of_eq (full_facts k km).2.2)
    (by rw [(full_facts 0 (by decide)).1]; show _ < f10.now; esimp)
    (by show (e0 2).now < f10.now; esimp)

theorem full_handshake_ends : (fullRun.state 12).phase ≠ .handshaking :=
  handshake_ends_by fullRun (n := 0) (m := 12) (limit := 5000) (base := 1001) (by decide)
    (le_refl _)
    (fun k _ km => by rw [(full_facts (k + 1) (by omega)).1, (full_facts k (by omega)).1])
    (fun k _ km => ⟨5000, (full_facts k km).2.1, le_refl _⟩)
    (fun k _ km => le_of_eq (full_facts k km).2.2)
    (by rw [(full_facts 0 (by decide)).1]; show _ < f10.now; esimp)
    (by show (e0 2).now < f10.now; esimp)

/-- The idle close is the last step of each run, and it is `Step.idle`'s
output: the connection closes silently, without a CONNECTION_CLOSE. -/
theorem idle_outputs : silentRun.output 14 = [.silent .idle, .streamClosed] ∧
    fullRun.output 11 = [.silent .idle, .streamClosed] := ⟨rfl, rfl⟩

/-- Three rows: two probes, at 1001 and 3003, both ack-eliciting and flushed.
Two rows: one probe, and Initial 0 declared lost at 3003. -/
theorem probes_sent : silentRun.event 6 = .send .initial 1 1200 (hdr 1) pingFrames ∧
    silentRun.event 11 = .send .initial 2 1200 (hdr 2) pingFrames ∧
    (silentRun.state 10).now = 3003 ∧ fullRun.event 10 = .lost .initial 0 ∧
    (fullRun.state 10).now = 3003 := by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩ <;> show (e8 _).now = 3003 <;> esimp

#print axioms silentRun
#print axioms fullRun
#print axioms silent_urgent
#print axioms silent_punctual
#print axioms full_urgent
#print axioms full_punctual
#print axioms silent_idle_closes
#print axioms silent_handshake_ends
#print axioms full_idle_closes
#print axioms full_handshake_ends
#print axioms probes_sent

end QuicConnSpec.SilentWitness
