import QuicConnTracked
import QuicConnTimer
import QuicTlsFitReceive

/-!
# Which sent packets get a row: witnesses (RFC 9002 sections 2, 6.2.4 and 7; RFC 9000 section 10.2.1)

* `ptoRun`: a client with `sentLimit := 2` sends its ClientHello in Initial 0
  at 0 ms. Its PTO expires at 1001 ms, a probe is owed, and a padded PING goes
  as the probe in Initial 1 on the last row (`Step.send`'s `room` keeps that row
  for the probe). The table is full. The PTO, doubled, expires at 3003 ms; no
  probe has a row (`Step.probe`'s `room`), so the loss alternative of RFC 9002
  section 6.2.4 marks Initial 0 lost (`PtoLoss`). The PTO, doubled again,
  expires at 5005 ms, and the ClientHello goes out again as the probe in
  Initial 2. Rejected on the way: a probe before its deadline (at 0 and at
  2002 ms) and a loss with no acknowledgment and a free row.
* `burstFull`: a hand-built state with 12000 bytes sent this millisecond. A
  1200-byte PING that is not a probe passes the burst limit and is refused; one
  millisecond later it is a step (RFC 9002 section 7.7).
* `closeAtLimit`: the same client, table full, closes. The CONNECTION_CLOSE
  packet is sent (it takes no row), which is what `Duty.close` (QuicConnDuties) asks. The
  same full state has no step at all for a live in-flight send.
* `ackOnlyThree`: a server with `sentLimit := 2` receives three ack-eliciting
  client Initial packets and answers each with an ACK-only Initial packet. No
  ACK takes a row, every acknowledgment owed is met, and under the old rule
  (every live send takes a row and needs room) the third ACK has no room.
-/

namespace QuicConnSpec.TrackedWitness

open QuicSpec
open QuicConnSpec

/-! ## Helpers -/

/-- At most one thing satisfies `P` when every member is `a`. -/
theorem atMost_single {α : Type} {P : α → Prop} {a : α} (sole : ∀ x, P x → x = a) :
    AtMost P 1 := by
  intro items distinct members
  match items, distinct, members with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, distinct, members =>
    have hx := sole x (members x (by simp))
    have hy := sole y (members y (by simp))
    exact absurd (by rw [hx, hy]; simp) (List.nodup_cons.mp distinct).1

/-- Two distinct members exceed a bound of one. -/
theorem not_atMost_one {α : Type} {P : α → Prop} {a b : α} (ne : a ≠ b) (pa : P a) (pb : P b) :
    ¬ AtMost P 1 := by
  intro h
  have := h [a, b] (by simp [ne]) (by simp [pa, pb])
  simp at this

/-- The output of `Step.send`. -/
def sendOut (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) : List Effect :=
  [.transmit space number bytes header frames,
    .recoverySent space number bytes (frames.any Eliciting) (CountsInFlight frames)] ++
    (if s.role = .client ∧ space = .handshake ∧ s.discarded .initial = false
      then [.recoveryDiscard .initial] else [])

/-- The state after `Step.flush`. -/
def flushed (s : Machine) (bytes : Nat) (address : Address) : Machine :=
  { s with datagram := [], datagramProbe := false,
           closeDatagram := if s.phase = .closing then some (bytes, address) else s.closeDatagram,
           closeResponseAt := if s.phase = .closing then some s.now else s.closeResponseAt,
           smallChallenges := if bytes < 1200
             then addSmall s.challenges s.smallChallenges (s.datagram.map (·.challenges)).flatten
             else s.smallChallenges,
           closePending := if s.phase = .closing then false else s.closePending,
           probeBudget := if s.datagramProbe then s.probeBudget - 1 else s.probeBudget }

/-! ## The client: states -/

def cfg : Local :=
  { maxIdleTimeout := 0, maxAckDelay := 25, activeIdLimit := 2,
    protocols := [[104, 51]], largeConfidentiality := false, smallPackets := false,
    sentLimit := 2 }

def addr : Address := ⟨[192, 0, 2, 1], 443⟩

/-- The client's chosen Destination Connection ID (8 bytes, RFC 9000 section 7.2). -/
def cid : List UInt8 := List.replicate 8 1

def own : List UInt8 := List.replicate 8 2

/-- The TLS bytes of the ClientHello (the connection does not parse them). -/
def hello : List UInt8 := [1, 0, 0, 0]

def hdr (n : Nat) : Header :=
  { address := addr, destinationId := cid, sourceId := own, token := [], bits := 8,
    truncated := n, keyPhase := false }

/-- `k` PADDING frames (RFC 9000 section 19.1), one byte each. Irreducible, so
that evaluation never spells out a thousand of them; the lemmas below are what
the proofs use. -/
@[irreducible] def pad (k : Nat) : List Frame := List.replicate k .padding

theorem pad_eq (k : Nat) : pad k = List.replicate k .padding := by unfold pad; rfl

@[simp] theorem mem_pad : f ∈ pad k ↔ k ≠ 0 ∧ f = .padding := by
  rw [pad_eq]; exact List.mem_replicate

@[simp] theorem pad_any (p : Frame → Bool) : (pad k).any p = if k = 0 then false else p .padding := by
  rw [pad_eq]; simp [List.any_replicate]

@[simp] theorem pad_all (p : Frame → Bool) : (pad k).all p = if k = 0 then true else p .padding := by
  rw [pad_eq]; simp [List.all_replicate]

@[simp] theorem pad_filter (p : Frame → Bool) : (pad k).filter p = if p .padding then pad k else [] := by
  rw [pad_eq]; simp [List.filter_replicate]

@[simp] theorem pad_filterMap {α : Type} (f : Frame → Option α) (h : f .padding = none) :
    (pad k).filterMap f = [] := by
  rw [pad_eq]; simp [h]

@[simp] theorem pad_bytes : FramesBytes (pad k) = k := by rw [pad_eq]; exact frames_bytes_padding k

@[simp] theorem frames_bytes_cons (f : Frame) (fs : List Frame) :
    FramesBytes (f :: fs) = FrameBytes f + FramesBytes fs := by simp [FramesBytes]

@[simp] theorem frames_bytes_nil : FramesBytes [] = 0 := rfl

/-- PADDING changes no connection state (`sendFrameState`). -/
theorem pad_foldl (g : Machine → Frame → Machine) (s : Machine) (h : ∀ x, g x .padding = x) :
    (pad k).foldl g s = s := by
  rw [pad_eq]
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.foldl_cons, h]; exact ih

@[simp] theorem pad_foldl_send (a : Address) (s : Machine) : (pad k).foldl (sendFrameState a) s = s :=
  pad_foldl _ s (fun _ => rfl)

@[simp] theorem pad_foldl_lose (s : Machine) : (pad k).foldl loseFrame s = s :=
  pad_foldl _ s (fun _ => rfl)

/-- The ClientHello's CRYPTO frame alone (7 bytes). -/
def chCore : List Frame := [.crypto 0 hello]

/-- RFC 9000 section 14.1: the ClientHello padded to a 1200-byte Initial packet.
With this header (8-byte IDs, no token, one-byte packet number) the frames
take 1157 bytes (`PacketBytes`). -/
def chFrames : List Frame := chCore ++ pad 1150

/-- A padded PING, 1200 bytes: ack-eliciting and in flight. -/
def pingFrames : List Frame := [.ping] ++ pad 1156

/-- A CONNECTION_CLOSE, padded to 1200 bytes. -/
def closeFrames : List Frame := [.connectionCloseQuic 0 0 []] ++ pad 1153

def c0 : Machine := initial .client .aes128Gcm cfg own cid cid [] addr false

def c1 : Machine :=
  { c0 with
    sendOffset := setAt c0.sendOffset .initial (c0.sendOffset .initial + hello.length),
    sendData := setAt c0.sendData .initial (fun n =>
      if c0.sendOffset .initial ≤ n then hello[n - c0.sendOffset .initial]? else c0.sendData .initial n) }

def c2 : Machine := recordSend c1 .initial 0 1200 (hdr 0) chFrames
def c3 : Machine := flushed c2 1200 addr

/-- The state after `Step.clock now`. -/
def clocked (s : Machine) (now : Nat) : Machine :=
  { expirePaths s (max s.now now) with now := max s.now now,
                                       burst := if s.now < now then 0 else s.burst }

/-- The state after `Step.probe space`. -/
def probed (s : Machine) (space : Space) : Machine :=
  { s with probeOwed := some space, probeBudget := 2, ptoCount := s.ptoCount + 1, timerSet := s.now }

/-- The first PTO expires at 1001 ms. -/
def c4 : Machine := clocked c3 1001
def c5 : Machine := probed c4 .initial
/-- The PING probe in Initial 1 takes the last row. -/
def c6 : Machine := recordSend c5 .initial 1 1200 (hdr 1) pingFrames
/-- Two tracked packets outstanding: the table is full. -/
def c7 : Machine := flushed c6 1200 addr

/-- The row of Initial 0. -/
def rec0 : Sent := ⟨1200, 0, 0, 0, chFrames, false, false, addr⟩
/-- The row of Initial 1, sent at 1001 ms. -/
def rec1 : Sent := ⟨1200, 1001, 0, 0, pingFrames, false, false, addr⟩

/-- Halfway to the second expiry: no probe yet. -/
def c7b : Machine := clocked c7 2002
/-- The second PTO expires at 3003 ms (backoff doubled). -/
def c8 : Machine := clocked c7 3003
/-- With no row free, Initial 0 is declared lost (`PtoLoss`), and the backoff doubles. -/
def c9 : Machine :=
  lose { c8 with
    inFlight := c8.inFlight - CurrentBytes c8 rec0,
    sent := setAt c8.sent .initial (setAt (c8.sent .initial) 0 (some { rec0 with lost := true })),
    ptoCount := c8.ptoCount + 1, timerSet := c8.now } rec0
/-- The third PTO expires at 5005 ms. -/
def c10 : Machine := clocked c9 5005
def c11 : Machine := probed c10 .initial
/-- The ClientHello goes again as the probe, in Initial 2. -/
def c12 : Machine := recordSend c11 .initial 2 1200 (hdr 2) chFrames

def k6 : Machine := closing c7 .noError [] (3 * c7.pto)
def k7 : Machine := recordSend k6 .initial 2 1200 (hdr 2) closeFrames

def k8 : Machine := flushed k7 1200 addr
/-- Witness 5, on a hand-built state: `c3` with 12000 bytes already sent at
this millisecond, a window of 24000 and a table of three rows. Its burst limit
is 12000 + 5 * 24000 / (4 * 333) = 12090. -/
def burstFull : Machine :=
  { c3 with burst := 12000, window := 24000, config := { c3.config with sentLimit := 3 } }
/-- One millisecond later the burst count is 0 (`Step.clock`, `clock_burst`). -/
def burstNext : Machine := clocked burstFull 1

theorem initial_smoothed : initialRtt.smoothed = 333 := by decide

set_option linter.unusedSimpArgs false in
/-- Evaluates the premises of a step on this file's concrete states. -/
macro "wsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons, c12, c11, c10, c9, c8, c7b, c7, c6, c5, c4, c3, c2, c1, c0, k6, k7, k8,
  clocked, probed, BurstLimit, peerMaxAckDelay, burstFull, burstNext, initial_smoothed,
  rec0, rec1, initial, hdr, chFrames, chCore, pingFrames, closeFrames, hello, cfg, addr, cid, own,
  List.foldl_append, frames_bytes_append, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  recordSend, flushed, closing, lose, loseFrame, expirePaths, CurrentBytes, OutstandingBytes,
  FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable, SendFrame, FrameAllowed,
  WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid, NumberEncoding,
  IdOnPath, Probing, ProbingFrame, SendPermit, InFlight, CountsInFlight,
  Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead, InitialWindow, Error.code,
  Error.Transport, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState, Tracked, Space.rank,
  List.range_succ, List.range_zero] $[$loc]?)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The client: steps -/

theorem cfg_valid : LocalValid cfg := by
  simp [LocalValid, KnownVersion, cfg]

theorem c0_reachable : Reachable c0 :=
  .start cfg_valid (by simp [InitialChoice, cid, own]) (fun _ => by decide)

theorem write0 : Step c0 (.write .initial hello) [] c1 :=
  .write (by wsimp) (by wsimp) (by wsimp) (by wsimp) (by wsimp)

/-- Nothing is outstanding in a state whose table is empty. -/
theorem atMost_empty {s : Machine} (n : Nat) (empty : ∀ sp k, s.sent sp k = none) :
    AtMost (SentHeld s) n :=
  AtMost.le (Nat.zero_le _) (AtMost.none fun k ⟨_, at_, _⟩ => by rw [empty] at at_; cases at_)

theorem send0 : Step c1 (.send .initial 0 1200 (hdr 0) chFrames)
    (sendOut c1 .initial 0 1200 (hdr 0) chFrames) c2 := by
  refine Step.send (after := 1)
    { sending := ?_, keys := ?_, reserve := (.next (by wsimp) (by decide) (fun _ => rfl)),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := (fun _ _ => atMost_empty _ (by wsimp)), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
  all_goals wsimp

theorem flush0 : Step c2 (.flush 1200) [.datagram 1200 addr] c3 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals wsimp

theorem c3_sent0 : c3.sent .initial 0 = some rec0 := by wsimp

theorem c3_reachable : Reachable c3 :=
  .step (.step (.step c0_reachable write0) send0) flush0

/-! ## `ptoRun`: the PTO expires at 1001, 3003 and 5005 ms (RFC 9002 sections 6.2.1 and 6.2.4)

The client's only packets are Initial packets and the peer acknowledges none,
so its PTO is that of the Initial space, from its last ack-eliciting send
(`PtoAt`, first disjunct): `last + PtoPeriod … ptoCount`, where the period is
1001 ms and doubles with each expiry (review finding Q2-4). -/

/-- RFC 9002 section 6.2.1: the period for the Initial space before any RTT
sample, with backoff `2^count`. -/
theorem period_values :
    PtoPeriod initialRtt .initial false 25 0 = 1001 ∧ PtoPeriod initialRtt .initial false 25 1 = 2002 ∧
      PtoPeriod initialRtt .initial false 25 2 = 4004 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- A client with no acknowledgment from the peer and an ack-eliciting packet
in flight in the Initial space has its PTO there, from its last ack-eliciting
send. -/
theorem pto_at_of {s : Machine} {L : Nat} (live : Live s.phase) (client : s.role = .client)
    (noAcks : ∀ sp k, s.peerAcked sp k = false) (elig : PtoEligible s .initial)
    (last : s.lastEliciting .initial = some L) :
    PtoAt s .initial
      (L + PtoPeriod s.rtt .initial (decide (s.phase = .confirmed)) (peerMaxAckDelay s) s.ptoCount) := by
  unfold PtoAt AmplificationBlocked LossPending
  refine ⟨live, ?_, ?_, .inl ⟨elig, L, last, rfl⟩⟩
  · rintro ⟨server, -⟩
    rw [client] at server
    cases server
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, acked⟩
    rw [noAcks] at acked
    cases acked

/-- With only the Initial space eligible, its expired PTO time is the earliest:
the PTO is due there (RFC 9002 section 6.2.1). -/
theorem pto_due_initial {s : Machine} {d : Nat} (at_ : PtoAt s .initial d)
    (elig : PtoEligible s .initial) (onlyIn : ∀ sp, PtoEligible s sp → sp = .initial)
    (due : d ≤ s.now) : PtoDue s .initial := by
  refine ⟨d, at_, due, fun other d' at' => ?_⟩
  have at'' := at'
  obtain ⟨-, -, -, own | anti⟩ := at'
  · have e := onlyIn other own.1
    subst e
    exact Nat.le_of_eq (pto_at_unique at_ at'')
  · exact absurd elig (anti.2.1 .initial)

/-- No `.probe` step before the PTO time. -/
theorem no_probe_before {s : Machine} {d : Nat} (at_ : PtoAt s .initial d) (early : s.now < d) :
    ¬ ∃ out t, Step s (.probe .initial) out t := by
  rintro ⟨out, t, h⟩
  obtain ⟨⟨d', at', due, -⟩, -⟩ := probe_step_timer h
  have := pto_at_unique at_ at'
  omega

/-- Only the Initial space has rows in these states. -/
theorem only_initial {s : Machine} (none_ : ∀ sp n, sp ≠ .initial → s.sent sp n = none) :
    ∀ sp, PtoEligible s sp → sp = .initial := by
  intro sp ⟨_, ⟨n, r, e, _⟩, _⟩
  by_cases i : sp = .initial
  · exact i
  · rw [none_ sp n i] at e; cases e

theorem c3_elig : PtoEligible c3 .initial :=
  ⟨by wsimp, ⟨0, rec0, c3_sent0, rfl, rfl, by wsimp⟩, fun h => by cases h⟩

/-- RFC 9002 sections 6.2.1 and 6.2.2: the first PTO is at 1001 ms
(`InitialPto`) after the ClientHello sent at 0. -/
theorem c3_pto : PtoAt c3 .initial 1001 := by
  have h := pto_at_of (s := c3) (L := 0) (by wsimp) (by wsimp) (fun sp k => by cases sp <;> wsimp) c3_elig
    (by wsimp)
  have e : 0 + PtoPeriod c3.rtt .initial (decide (c3.phase = .confirmed)) (peerMaxAckDelay c3)
      c3.ptoCount = 1001 := by
    have p := period_values.1
    wsimp
    exact p
  rwa [e] at h

/-- Rejected: a probe before its deadline (witness 2). -/
theorem c3_no_probe : ¬ ∃ out t, Step c3 (.probe .initial) out t :=
  no_probe_before c3_pto (by wsimp)

theorem clock3 : Step c3 (.clock 1001) [] c4 :=
  .clock (by wsimp) (by wsimp) (by wsimp)

theorem c4_elig : PtoEligible c4 .initial :=
  ⟨by wsimp, ⟨0, rec0, by wsimp, rfl, rfl, by wsimp⟩, fun h => by cases h⟩

theorem c4_pto : PtoAt c4 .initial 1001 := by
  have h := pto_at_of (s := c4) (L := 0) (by wsimp) (by wsimp) (fun sp k => by cases sp <;> wsimp) c4_elig
    (by wsimp)
  have e : 0 + PtoPeriod c4.rtt .initial (decide (c4.phase = .confirmed)) (peerMaxAckDelay c4)
      c4.ptoCount = 1001 := by
    have p := period_values.1
    wsimp
    exact p
  rwa [e] at h

theorem c4_due : PtoDue c4 .initial :=
  pto_due_initial c4_pto c4_elig (only_initial fun sp n i => by cases sp <;> first | exact absurd rfl i | wsimp)
    (by wsimp)

/-- One row is held: the probe has its row. -/
theorem c4_room : AtMost (SentHeld c4) (c4.config.sentLimit - 1) :=
  AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 0)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
    cases sp <;> by_cases k0 : k = 0 <;> wsimp at at_ ⊢ <;> simp_all)

/-- RFC 9002 section 6.2.4: the PTO expired, so a probe is owed. -/
theorem probe4 : Step c4 (.probe .initial) [] c5 :=
  .probe (by wsimp) (by wsimp) c4_due c4_room

theorem c5_count : c5.ptoCount = 1 ∧ c5.probeOwed = some .initial := by wsimp

/-- The PING probe takes the last row: it is the owed probe (`Step.send`'s
`room`), and as a probe datagram it is exempt from the burst limit. -/
theorem send5 : Step c5 (.send .initial 1 1200 (hdr 1) pingFrames)
    (sendOut c5 .initial 1 1200 (hdr 1) pingFrames) c6 := by
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by wsimp) (by decide) (fun h => by wsimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 0))
      fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
        cases sp <;> by_cases k0 : k = 0 <;> wsimp at at_ ⊢ <;> simp_all),
      responseCount := ?_, doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_,
      sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
  all_goals first | (wsimp; done) | (wsimp; intro higher; cases higher <;> simp)

theorem flush6 : Step c6 (.flush 1200) [.datagram 1200 addr] c7 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals wsimp

theorem c7_sent : c7.sent .initial 0 = some rec0 ∧ c7.sent .initial 1 = some rec1 := by
  wsimp

/-- The table is full: two tracked packets are outstanding at `sentLimit = 2`. -/
theorem c7_full : ¬ AtMost (SentHeld c7) (c7.config.sentLimit - 1) := by
  have e : c7.config.sentLimit - 1 = 1 := by wsimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 0)) (b := (Space.initial, 1)) (by simp)
    ⟨rec0, c7_sent.1, rfl, rfl⟩ ⟨rec1, c7_sent.2, rfl, rfl⟩

theorem c7_reachable : Reachable c7 :=
  .step (.step (.step (.step c3_reachable clock3) probe4) send5) flush6

theorem c7_elig : PtoEligible c7 .initial :=
  ⟨by wsimp, ⟨0, rec0, c7_sent.1, rfl, rfl, by wsimp⟩, fun h => by cases h⟩

/-- RFC 9002 section 6.2.1: after one expiry the PTO is twice as long, from the
probe sent at 1001: 1001 + 2002 = 3003 (review finding Q2-4, on a real run). -/
theorem c7_pto : PtoAt c7 .initial 3003 := by
  have h := pto_at_of (s := c7) (L := 1001) (by wsimp) (by wsimp) (fun sp k => by cases sp <;> wsimp) c7_elig
    (by wsimp)
  have e : 1001 + PtoPeriod c7.rtt .initial (decide (c7.phase = .confirmed)) (peerMaxAckDelay c7)
      c7.ptoCount = 3003 := by
    have p := period_values.2.1
    wsimp
    omega
  rwa [e] at h

theorem clock7b : Step c7 (.clock 2002) [] c7b :=
  .clock (by wsimp) (by wsimp) (by wsimp)

theorem c7b_pto : PtoAt c7b .initial 3003 := by
  have h := pto_at_of (s := c7b) (L := 1001) (by wsimp) (by wsimp) (fun sp k => by cases sp <;> wsimp)
    ⟨by wsimp, ⟨0, rec0, by wsimp, rfl, rfl, by wsimp⟩, fun h => by cases h⟩ (by wsimp)
  have e : 1001 + PtoPeriod c7b.rtt .initial (decide (c7b.phase = .confirmed)) (peerMaxAckDelay c7b)
      c7b.ptoCount = 3003 := by
    have p := period_values.2.1
    wsimp
    omega
  rwa [e] at h

/-- Rejected: a probe at 2002 ms, before the doubled deadline (witness 2). -/
theorem c7b_no_probe : ¬ ∃ out t, Step c7b (.probe .initial) out t :=
  no_probe_before c7b_pto (by wsimp)

theorem clock7 : Step c7 (.clock 3003) [] c8 :=
  .clock (by wsimp) (by wsimp) (by wsimp)

theorem c8_sent : c8.sent .initial 0 = some rec0 ∧ c8.sent .initial 1 = some rec1 := by
  wsimp

theorem c8_full : ¬ AtMost (SentHeld c8) (c8.config.sentLimit - 1) := by
  have e : c8.config.sentLimit - 1 = 1 := by wsimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 0)) (b := (Space.initial, 1)) (by simp)
    ⟨rec0, c8_sent.1, rfl, rfl⟩ ⟨rec1, c8_sent.2, rfl, rfl⟩

theorem c8_elig : PtoEligible c8 .initial :=
  ⟨by wsimp, ⟨0, rec0, c8_sent.1, rfl, rfl, by wsimp⟩, fun h => by cases h⟩

theorem c8_pto : PtoAt c8 .initial 3003 := by
  have h := pto_at_of (s := c8) (L := 1001) (by wsimp) (by wsimp) (fun sp k => by cases sp <;> wsimp) c8_elig
    (by wsimp)
  have e : 1001 + PtoPeriod c8.rtt .initial (decide (c8.phase = .confirmed)) (peerMaxAckDelay c8)
      c8.ptoCount = 3003 := by
    have p := period_values.2.1
    wsimp
    omega
  rwa [e] at h

theorem c8_due : PtoDue c8 .initial :=
  pto_due_initial c8_pto c8_elig (only_initial fun sp n i => by cases sp <;> first | exact absurd rfl i | wsimp)
    (by wsimp)

/-- No probe at the second expiry: the table has no row (`Step.probe`'s `room`). -/
theorem c8_no_probe : ¬ ∃ out t, Step c8 (.probe .initial) out t := by
  rintro ⟨out, t, h⟩
  cases h with
  | probe _ _ _ room => exact c8_full room

/-- RFC 9002 section 6.2.4, the MAY alternative: with no row, the expired PTO
marks Initial 0 lost (`PtoLoss`), and the backoff doubles (`count = 2`). -/
theorem lost8 : Step c8 (.lost .initial 0) [.feedback .initial 0 false] c9 := by
  have loss : PtoLoss c8 .initial 0 rec0 :=
    ⟨rfl, rfl, by wsimp, by wsimp, ⟨.initial, c8_due⟩, c8_full⟩
  have h := Step.lost (s := c8) (space := .initial) (number := 0) (record := rec0)
    (count := c8.ptoCount + 1) (by wsimp) c8_sent.1 rfl rfl (.inr ⟨loss, rfl⟩)
  have e : (if rec0.epoch = c8.pathEpoch then [Effect.feedback .initial 0 false] else []) =
      [Effect.feedback .initial 0 false] := by wsimp
  rw [e] at h
  exact h

theorem c9_count : c9.ptoCount = 2 := by wsimp

/-- After the loss only Initial 1 is outstanding. -/
theorem c9_held (sp : Space) (k : Nat) (r : Sent) (at_ : c9.sent sp k = some r)
    (unlost : r.lost = false) : (sp, k) = (Space.initial, 1) := by
  have zero : c9.sent .initial 0 = some { rec0 with lost := true } := by wsimp
  by_cases here : sp = .initial ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := here
    rw [zero, Option.some.injEq] at at_
    rw [← at_] at unlost
    cases unlost
  · cases sp <;> by_cases k1 : k = 1 <;> wsimp at at_ here ⊢ <;> simp_all

theorem clock9 : Step c9 (.clock 5005) [] c10 :=
  .clock (by wsimp) (by wsimp) (by wsimp)

theorem c10_sent1 : c10.sent .initial 1 = some rec1 := by wsimp

theorem c10_elig : PtoEligible c10 .initial :=
  ⟨by wsimp, ⟨1, rec1, c10_sent1, rfl, rfl, by wsimp⟩, fun h => by cases h⟩

/-- RFC 9002 section 6.2.1: after two expiries, 1001 + 4004 = 5005. -/
theorem c10_pto : PtoAt c10 .initial 5005 := by
  have h := pto_at_of (s := c10) (L := 1001) (by wsimp) (by wsimp) (fun sp k => by cases sp <;> wsimp)
    c10_elig (by wsimp)
  have e : 1001 + PtoPeriod c10.rtt .initial (decide (c10.phase = .confirmed)) (peerMaxAckDelay c10)
      c10.ptoCount = 5005 := by
    have p := period_values.2.2
    wsimp
    omega
  rwa [e] at h

theorem c10_due : PtoDue c10 .initial :=
  pto_due_initial c10_pto c10_elig
    (only_initial fun sp n i => by cases sp <;> first | exact absurd rfl i | wsimp) (by wsimp)

theorem c10_room : AtMost (SentHeld c10) (c10.config.sentLimit - 1) :=
  AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 1)) fun ⟨sp, k⟩ ⟨r, at_, _, unlost⟩ =>
    c9_held sp k r (by wsimp at at_ ⊢; exact at_) unlost)

theorem probe10 : Step c10 (.probe .initial) [] c11 :=
  .probe (by wsimp) (by wsimp) c10_due c10_room

set_option maxHeartbeats 1000000 in
/-- The ClientHello goes out again in Initial 2, as the probe of the third
expiry, on the row the loss freed. -/
theorem send11 : Step c11 (.send .initial 2 1200 (hdr 2) chFrames)
    (sendOut c11 .initial 2 1200 (hdr 2) chFrames) c12 := by
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by wsimp) (by decide) (fun h => by wsimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 1))
      fun ⟨sp, k⟩ ⟨r, at_, _, unlost⟩ => c9_held sp k r (by wsimp at at_ ⊢; exact at_) unlost),
      responseCount := ?_, doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_,
      sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
  all_goals first | (wsimp; done) | (wsimp; intro higher; cases higher <;> simp)

/-- `ptoRun` is a run from `initial`. -/
theorem c12_reachable : Reachable c12 :=
  .step (.step (.step (.step (.step c7_reachable clock7) lost8) clock9) probe10) send11

/-- RFC 9002 section 7: the congestion controller reports a window and leaves
the bytes in flight to the connection (`Step.recovery`, witness 6). -/
theorem recovery_keeps : ∃ t, Step c3 (.recovery c3.window false) [] t ∧ t.inFlight = c3.inFlight ∧
    t.window = c3.window := by
  have h : Step c3 (.recovery c3.window false) [] _ := .recovery (by wsimp) (by wsimp)
  exact ⟨_, h, (recovery_keeps_flight h).1, (recovery_keeps_flight h).2.1⟩

/-- `in_flight_rows` on the run is not vacuous: one 1200-byte row at `c3`. -/
theorem c3_flight : c3.inFlight = 1200 ∧ c3.inFlight = FlightBytes c3 :=
  ⟨by wsimp, in_flight_rows c3_reachable⟩

/-- Rejected: a threshold loss with no later acknowledgment (witness 3). At
`c3` nothing is acknowledged, and a row is free, so `PtoLoss` does not apply
either (`lost_needs_later`). -/
theorem c3_no_loss : ¬ ∃ out t, Step c3 (.lost .initial 0) out t := by
  rintro ⟨out, t, h⟩
  have room : AtMost (SentHeld c3) (c3.config.sentLimit - 1) :=
    AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 0)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
      cases sp <;> by_cases k0 : k = 0 <;> wsimp at at_ ⊢ <;> simp_all)
  exact (lost_needs_later h (fun later _ => by wsimp)).2 room

/-- `Step.send`'s `paced`: an in-flight packet that is not a PTO probe keeps
the burst within `BurstLimit` (RFC 9002 section 7.7), unless the send is the
silent close of a spent connection, which sends nothing. -/
theorem send_burst {s t : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect} (h : Step s (.send space number bytes header frames) out t)
    (live : Live s.phase) (flight : InFlight frames)
    (notProbe : ¬ (frames.any Eliciting = true ∧ 0 < s.probeBudget)) :
    s.burst + bytes ≤ BurstLimit s ∨ t.phase = .closed := by
  match h with
  | .send ok _ => exact .inl (ok.paced live flight notProbe)
  | .exhaust .. => exact .inr rfl
  | .keysExhausted .. => exact .inr rfl


theorem burst_limit_value : BurstLimit burstFull = 12090 := by wsimp

/-- Rejected: the PING in Initial 1 (1200 bytes, not a probe) would pass the
burst limit. -/
theorem burst_refused : ¬ ∃ out t, Step burstFull (.send .initial 1 1200 (hdr 1) pingFrames) out t := by
  rintro ⟨out, t, h⟩
  have bad : ¬ burstFull.burst + 1200 ≤ BurstLimit burstFull := by
    rw [burst_limit_value]; simp [burstFull]
  cases h with
  | send ok _ =>
    exact bad (ok.paced (by wsimp) (by wsimp) (by wsimp))
  | exhaust _ exhausted => wsimp at exhausted
  | keysExhausted _ spent =>
    obtain ⟨sp, keys, spentKeys, _⟩ := spent
    cases sp <;> wsimp at keys spentKeys


theorem burst_clock : Step burstFull (.clock 1) [] burstNext :=
  .clock (by wsimp) (by wsimp) (by wsimp)

theorem burst_next_zero : burstNext.burst = 0 := clock_burst burst_clock (by wsimp)
  (by wsimp)

/-- Accepted after `.clock 1`: the same PING is a step. One row is held of
three, so `room` (two free rows for a packet that is not a probe) holds. -/
theorem burst_accepted : ∃ t, Step burstNext (.send .initial 1 1200 (hdr 1) pingFrames)
    (sendOut burstNext .initial 1 1200 (hdr 1) pingFrames) t := by
  refine ⟨recordSend burstNext .initial 1 1200 (hdr 1) pingFrames, ?_⟩
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by wsimp) (by decide) (fun h => by wsimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 0))
      fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
        cases sp <;> by_cases k0 : k = 0 <;> wsimp at at_ ⊢ <;> simp_all),
      responseCount := ?_, doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_,
      sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
  all_goals first | (wsimp; done) | (wsimp; intro higher; cases higher <;> simp)

/-! ## `closeAtLimit`: a close with the table full -/

theorem close7 : Step c7 (.close .noError []) [.closed .noError, .streamClosed] k6 :=
  .close (by wsimp) (by decide) (by decide) (Nat.le_refl _)

set_option maxHeartbeats 1000000 in
/-- RFC 9000 section 10.2.1: the CONNECTION_CLOSE packet goes out although the
table is full. It takes no row. -/
theorem send6 : Step k6 (.send .initial 2 1200 (hdr 2) closeFrames)
    (sendOut k6 .initial 2 1200 (hdr 2) closeFrames) k7 := by
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by wsimp) (by decide) (fun h => by wsimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun live _ => absurd live (by wsimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := fun live _ _ => absurd live (by wsimp) }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
  all_goals first | (wsimp; done) | (wsimp; intro higher; cases higher <;> simp) | (wsimp; exact ⟨"", by simp⟩) | (wsimp; exact ⟨"", by decide⟩)

theorem flush7 : Step k7 (.flush 1200) [.datagram 1200 addr] k8 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals wsimp

theorem k8_reachable : Reachable k8 :=
  .step (.step (.step c7_reachable close7) send6) flush7

/-- `Duty.close` met at the closing state: at the same clock value a
packet carrying the CONNECTION_CLOSE frame is transmitted. -/
theorem close_sent : k7.now = k6.now ∧
    Effect.transmit .initial 2 1200 (hdr 2) closeFrames ∈ sendOut k6 .initial 2 1200 (hdr 2) closeFrames ∧
    ∃ f ∈ closeFrames, CloseFrame .initial k6.closeError k6.closeReason f := by
  refine ⟨by wsimp, by simp [sendOut], .connectionCloseQuic 0 0 [], by simp [closeFrames], ?_⟩
  wsimp

/-- The same full state has no step at all for a live in-flight send, whatever
its space, number, size, header or frames: even the owed probe needs a row. -/
theorem c7_no_tracked_send (frames : List Frame) (inFlight : InFlight frames) :
    ¬ ∃ out t, Step c7 (.send space number bytes header frames) out t := by
  rintro ⟨out, t, h⟩
  cases h with
  | send ok _ =>
    exact c7_full (AtMost.le (by split <;> omega) (ok.room (by wsimp) inFlight))
  | exhaust _ exhausted => cases space <;> wsimp at exhausted
  | keysExhausted _ spent =>
    obtain ⟨sp, keys, spentKeys, _⟩ := spent
    cases sp <;> wsimp at keys spentKeys

/-! ## `ackOnlyThree`: a server answers three ack-eliciting packets with ACKs

The server has `sentLimit := 2` and a token-validated client address (RFC 9000
section 8.1.3), so amplification does not limit it. The client's Initial 0
carries the ClientHello, Initial 1 and 2 a PING. The server answers each with
an ACK-only Initial packet. A server's ACK-only Initial needs no padding (RFC
9000 section 14.1 pads only ack-eliciting server Initial packets), so these
packets stay ACK-only once frame sizes are checked. -/

/-- A client Initial packet numbered `n`. -/
def cpkt (n : Nat) (frames : List Frame) : Packet :=
  { source := addr, space := .initial, number := n, bits := 8, truncated := n, bytes := 1200,
    datagramBytes := 1200, version := 1, destinationId := cid, leadId := cid, sourceId := some [],
    token := [], generation := 0, fixedBit := true, reservedZero := true, authenticated := true,
    frames }

def p0 : Packet := cpkt 0 chCore
def p1 : Packet := cpkt 1 [.ping]
def p2 : Packet := cpkt 2 [.ping]

/-- The server's header for Initial `n`: the client chose an empty Source
Connection ID. -/
def shdr (n : Nat) : Header :=
  { address := addr, destinationId := [], sourceId := own, token := [], bits := 8,
    truncated := n, keyPhase := false }

/-- An ACK of `0 ..= n`. -/
def ackTo (n : Nat) : List Frame := [.ack n 0 n [] none]

def s0 : Machine := initial .server .aes128Gcm cfg own cid [] [] addr true

/-- After the CRYPTO frame of Initial 0. -/
def s0f : Machine :=
  { s0 with crypto := setAt s0.crypto .initial (TlsFit.rxCrypto hello 0),
            receiveHigh := setAt s0.receiveHigh .initial (max (s0.receiveHigh .initial) (0 + hello.length)) }

/-- The state after receiving `p` with `target` the state after its frames. -/
noncomputable def received (s : Machine) (p : Packet) (target : Machine) : Machine :=
  creditNew s p (observePath
    (if s.role = .server ∧ p.space = .handshake
     then discard (recordReceive target p false) .initial
     else recordReceive target p false) p false)

noncomputable def s1 : Machine := received s0 p0 s0f
noncomputable def s2 : Machine := recordSend s1 .initial 0 39 (shdr 0) (ackTo 0)
noncomputable def s3 : Machine := flushed s2 39 addr
noncomputable def s4 : Machine := received s3 p1 s3
noncomputable def s5 : Machine := recordSend s4 .initial 1 39 (shdr 1) (ackTo 1)
noncomputable def s6 : Machine := flushed s5 39 addr
noncomputable def s7 : Machine := received s6 p2 s6
noncomputable def s8 : Machine := recordSend s7 .initial 2 39 (shdr 2) (ackTo 2)
noncomputable def s9 : Machine := flushed s8 39 addr

/-- The table the old rule (a row for every live send) would hold before the
third ACK: the first two ACK packets, outstanding, since nothing acknowledges
an ACK-only packet. -/
def oldTable : Space → Nat → Option Sent :=
  setAt (fun _ _ => none) .initial (fun k =>
    if k = 0 then some ⟨39, 0, 0, 0, ackTo 0, false, false, addr⟩
    else if k = 1 then some ⟨39, 0, 0, 0, ackTo 1, false, false, addr⟩ else none)

noncomputable def old7 : Machine := { s7 with sent := oldTable }

/-- Evaluates the premises of a step on the server's concrete states. -/
macro "ssimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons, s9, s8, s7, s6, s5,
  s4, s3, s2, s1, s0f, s0, old7, oldTable, received, p0, p1, p2, cpkt, shdr, ackTo, initial,
  chCore, hello, cfg, addr, cid, own, TlsFit.rxCrypto, creditNew, creditBytes, Known,
  observePath, recordReceive, applyGeneration, discard, recordSend, flushed, Live, Retiring,
  KeysSpent, Unusable, SendFrame, FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination,
  ActivePeer, PeerCid, NumberEncoding, IdOnPath, Probing, ProbingFrame, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  SendPermit, InFlight, CountsInFlight, Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead,
  InitialWindow, SentHeld, setAt, usableCid, sendFrameState, Tracked, Space.rank, TruthfulAck, Processed, AckCurrent,
  AckDelay, AckRanges, AckIntervals, AckTail, AckTailValid, Covers, Frame.ackCovers,
  Frame.ackRanges, ImmediateAck, Expected, WindowFloor, ackDue, countEcn, Routable,
  PacketVersionAllowed, AcceptsDestination, DecodeNumber, SerialArithmetic.Quic.appendixCandidate,
  SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken,
  SmallInitial, OldKeysAfterNew, MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked, CarriesStreamFrame,
  ChallengeFrames, ChosenId, List.range_succ, List.range_zero] $[$loc]?)

theorem s0_reachable : Reachable s0 :=
  .start cfg_valid (by simp [InitialChoice, cid, own]) (fun h => by cases h)

theorem recv0 : ∃ out, Step s0 (.packet p0) out s1 := by
  have frames : Frames (applyGeneration s0 p0) p0 p0.frames (.ok [] s0f) := by
    have gen : applyGeneration s0 p0 = s0 := by ssimp
    rw [gen]
    have insert : Insert (s0.crypto p0.space) 0 hello (TlsFit.rxCrypto hello 0) :=
      ⟨by ssimp, rfl, fun i => by simp [s0, initial, TlsFit.rxCrypto, p0, cpkt]⟩
    refine .cons (by ssimp) (.crypto (by ssimp) insert ⟨?_, ?_⟩
      (by ssimp)) .nil
    · exact AtMost.le (Nat.zero_le _) (AtMost.none fun i ⟨_, present, notFront⟩ => notFront
        ⟨Nat.zero_le _, fun j _ hj => by
          have : i < hello.length := by
            apply Classical.byContradiction
            intro ge
            exact present (by simp [TlsFit.rxCrypto]; omega)
          simp [TlsFit.rxCrypto]; omega⟩)
    · exact fun items d m => Nat.le_trans
        (TlsFit.rx_held hello items d fun i mem => ⟨(m i mem).1, (m i mem).2.2 i (m i mem).1 (by omega)⟩)
        (by ssimp)
  exact ⟨_, .receive (validates := false) (migrate := false) (by ssimp) (by ssimp) rfl (by ssimp)
    rfl (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) rfl
    (by intro full; ssimp at full) frames (fun h => by cases h) (by ssimp)⟩

theorem sendA0 : Step s1 (.send .initial 0 39 (shdr 0) (ackTo 0))
    (sendOut s1 .initial 0 39 (shdr 0) (ackTo 0)) s2 := by
  refine Step.send (after := 1)
    { sending := ?_, keys := ?_, reserve := .next (by ssimp) (by decide) (fun _ => rfl), skip := ?_,
      applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ inFlight => absurd inFlight (by ssimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> ssimp))
  all_goals first | (ssimp; done) | (ssimp; intro higher; (cases higher <;> simp); done) | (ssimp; omega) | (ssimp; exact ⟨1, by simp⟩) | (ssimp; exact ⟨2, by simp⟩)

theorem sflush0 : Step s2 (.flush 39) [.datagram 39 addr] s3 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ssimp

theorem recv1 : ∃ out, Step s3 (.packet p1) out s4 := by
  have frames : Frames (applyGeneration s3 p1) p1 p1.frames (.ok [] s3) := by
    have gen : applyGeneration s3 p1 = s3 := by ssimp
    rw [gen]
    exact .cons (by ssimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by ssimp) (by ssimp) rfl (by ssimp)
    rfl (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) rfl
    (by intro full; ssimp at full) frames (fun h => by cases h) (by ssimp)⟩

set_option maxHeartbeats 2000000 in
theorem sendA1 : Step s4 (.send .initial 1 39 (shdr 1) (ackTo 1))
    (sendOut s4 .initial 1 39 (shdr 1) (ackTo 1)) s5 := by
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by ssimp) (by decide) (fun h => by ssimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ inFlight => absurd inFlight (by ssimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> ssimp))
  all_goals first | (ssimp; done) | (ssimp; intro higher; (cases higher <;> simp); done) | (ssimp; omega) | (ssimp; exact ⟨1, by simp⟩) | (ssimp; exact ⟨2, by simp⟩)

theorem sflush1 : Step s5 (.flush 39) [.datagram 39 addr] s6 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ssimp

theorem recv2 : ∃ out, Step s6 (.packet p2) out s7 := by
  have frames : Frames (applyGeneration s6 p2) p2 p2.frames (.ok [] s6) := by
    have gen : applyGeneration s6 p2 = s6 := by ssimp
    rw [gen]
    exact .cons (by ssimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by ssimp) (by ssimp) rfl (by ssimp)
    rfl (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) rfl
    (by intro full; ssimp at full) frames (fun h => by cases h) (by ssimp)⟩

set_option maxHeartbeats 2000000 in
theorem sendA2 : Step s7 (.send .initial 2 39 (shdr 2) (ackTo 2))
    (sendOut s7 .initial 2 39 (shdr 2) (ackTo 2)) s8 := by
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by ssimp) (by decide) (fun h => by ssimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_,
      noAckLoop := fun _ _ => ⟨2, 0, .ack 2 0 2 [] none, by ssimp, by simp [ackTo],
      by simp [Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩,
      ackOnly := ?_, ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_,
      pathUsable := ?_, oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ inFlight => absurd inFlight (by ssimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> ssimp))
  all_goals first | (ssimp; done) | (ssimp; intro higher; (cases higher <;> simp); done) | (ssimp; omega) | ssimp

theorem sflush2 : Step s8 (.flush 39) [.datagram 39 addr] s9 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ssimp

theorem s9_reachable : Reachable s9 := by
  obtain ⟨_, r0⟩ := recv0
  obtain ⟨_, r1⟩ := recv1
  obtain ⟨_, r2⟩ := recv2
  exact .step (.step (.step (.step (.step (.step (.step (.step (.step s0_reachable r0) sendA0)
    sflush0) r1) sendA1) sflush1) r2) sendA2) sflush2

/-- RFC 9002 section 7: after three ACK-only packets nothing is outstanding. -/
theorem s9_nothing_held (k : Space × Nat) : ¬ SentHeld s9 k := by
  rintro ⟨r, at_, _⟩
  obtain ⟨sp, n⟩ := k
  cases sp <;> ssimp at at_

/-- RFC 9000 section 13.2.1: every acknowledgment the server owed is met. -/
theorem s9_owed_met : s9.ackOwed .initial 0 = none ∧ s9.ackOwed .initial 1 = none ∧
    s9.ackOwed .initial 2 = none := by
  ssimp

/-- The old rule's failure: had the first two ACK packets taken rows, the
table would be full before the third ACK, so a rule requiring room of every
live send would refuse it. -/
theorem old_rule_full : ¬ AtMost (SentHeld old7) (old7.config.sentLimit - 1) := by
  have e : old7.config.sentLimit - 1 = 1 := by ssimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 0)) (b := (Space.initial, 1)) (by simp)
    ⟨⟨39, 0, 0, 0, ackTo 0, false, false, addr⟩, by ssimp, rfl, rfl⟩
    ⟨⟨39, 0, 0, 0, ackTo 1, false, false, addr⟩, by ssimp, rfl, rfl⟩

/-- The current rule sends that third ACK from the same state:
`ack_send_ignores_table` carries `sendA2` to the old table. -/
theorem old_table_still_sends : ∃ out t, Step old7 (.send .initial 2 39 (shdr 2) (ackTo 2)) out t :=
  ack_send_ignores_table sendA2 (by ssimp) oldTable (fun client => by ssimp at client)
    (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> ssimp)

#print axioms c12_reachable
#print axioms c3_pto
#print axioms c7_pto
#print axioms c10_pto
#print axioms c3_no_probe
#print axioms c7b_no_probe
#print axioms c8_no_probe
#print axioms c3_no_loss
#print axioms c9_count
#print axioms c3_flight
#print axioms burst_refused
#print axioms burst_accepted
#print axioms burst_next_zero
#print axioms c7_full
#print axioms recovery_keeps
#print axioms k8_reachable
#print axioms close_sent
#print axioms c7_no_tracked_send
#print axioms s9_reachable
#print axioms s9_nothing_held
#print axioms s9_owed_met
#print axioms old_rule_full
#print axioms old_table_still_sends


/-! ## A Retry token an Initial can carry (Fable decision 5; RFC 9000 sections 8.1.2, 14.1, 17.2.5.2)

The sizes are `PacketBytes`, the encoded length (QuicConnProtocol
`packet_bytes_image`). With an 8-byte client ID and a 20-byte server ID, the
first Initial with its duty frames (`InitialDutyFrames`, 70 bytes) and a
four-byte packet number takes 119 + 8 bytes, the Token Length and the token:
a token of 1071 bytes (two-byte Token Length) makes it exactly 1200 bytes, and
one of 1072 bytes makes it 1201. -/

def retryPeer : List UInt8 := List.replicate 8 3

def shortToken : List UInt8 := List.replicate 16 9

/-- The longest token `InitialTokenFits` takes for an 8-byte client ID. -/
def edgeToken : List UInt8 := List.replicate 1071 9

/-- One byte longer: refused. -/
def overToken : List UInt8 := List.replicate 1072 9

/-- Taken by the old rule (`token.length ≤ maxUdpPayload`), and too long for
any first Initial once the server picks a 20-byte connection ID. -/
def longToken : List UInt8 := List.replicate 1144 9

theorem long_length : longToken.length = 1144 := List.length_replicate ..

theorem own_length : own.length = 8 := List.length_replicate ..

/-- A 20-byte connection ID, the most RFC 9000 section 17.2 allows. -/
def wideId : List UInt8 := List.replicate 20 7

/-- The first Initial with its duty frames is exactly 1200 bytes with the
1071-byte token, and 1201 bytes with the 1072-byte one. -/
theorem edge_sizes :
    PacketBytes .initial wideId own edgeToken 4 (FramesBytes InitialDutyFrames) = 1200 ∧
      PacketBytes .initial wideId own overToken 4 (FramesBytes InitialDutyFrames) = 1201 := by
  simp [-List.reduceReplicate, List.length_replicate, PacketBytes, initial_duty_frames_bytes, TagBytes, VarintBytes, wideId, own, edgeToken,
    overToken]

/-- `InitialTokenFits` takes the 1071-byte token and refuses the 1072-byte one. -/
theorem edge_token_fits : InitialTokenFits own edgeToken ∧ ¬ InitialTokenFits own overToken := by
  constructor
  · exact (initial_token_fits_iff _ _).2 (by simp [-List.reduceReplicate, List.length_replicate, own, edgeToken, VarintBytes])
  · intro h
    have := (initial_token_fits_iff _ _).1 h
    simp [-List.reduceReplicate, List.length_replicate, own, overToken, VarintBytes] at this

/-- The fresh client takes a Retry with a 16-byte token. -/
theorem retry_short_taken :
    ∃ t, Step c0 (.retry retryPeer shortToken) [.recoveryDiscard .initial, .recoveryReset] t ∧ t.token = shortToken :=
  ⟨_, .retry rfl rfl rfl rfl (by simp [shortToken]) (by simp [retryPeer])
    (by simp [c0, initial, retryPeer, cid]) (by decide) rfl, rfl⟩

/-- It takes the Retry with the 1071-byte token. -/
theorem retry_edge_taken :
    ∃ t, Step c0 (.retry retryPeer edgeToken) [.recoveryDiscard .initial, .recoveryReset] t ∧ t.token = edgeToken :=
  ⟨_, .retry rfl rfl rfl rfl (by simp [-List.reduceReplicate, edgeToken]) (by simp [retryPeer])
    (by simp [c0, initial, retryPeer, cid]) edge_token_fits.1 rfl, rfl⟩

/-- It ignores the one with the 1072-byte token: every step for that Retry is
`Step.noRetry`, which changes nothing. -/
theorem retry_over_ignored (h : Step c0 (.retry retryPeer overToken) out t) : t = c0 ∧ out = [] := by
  cases h with
  | retry _ _ _ _ _ _ _ fits _ => exact absurd fits edge_token_fits.2
  | noRetry => exact ⟨rfl, rfl⟩

/-- It ignores one whose token leaves no room for an Initial packet. -/
theorem retry_long_ignored (h : Step c0 (.retry retryPeer longToken) out t) : t = c0 ∧ out = [] := by
  cases h with
  | retry _ _ _ _ _ _ _ fits _ =>
    have := (initial_token_fits_iff _ _).1 fits
    rw [show c0.localId = own from rfl, long_length, own_length] at this
    omega
  | noRetry => exact ⟨rfl, rfl⟩

/-- The rule it replaces (`token.length ≤ maxUdpPayload`) took that token, and
afterwards, once the server uses a 20-byte connection ID (RFC 9000 section 17.2
allows it), no first Initial fits the 1200 bytes every QUIC path carries:
whatever its packet number length, a packet with even a one-byte CRYPTO frame
(RFC 9000 section 17.2.2) is longer. -/
theorem long_token_old_rule :
    longToken.length ≤ c0.config.maxUdpPayload ∧
      ∀ peer : List UInt8, peer.length = 20 → ∀ numberBytes, 1 ≤ numberBytes →
        1200 < PacketBytes .initial peer c0.localId longToken numberBytes
          (FrameBytes (.crypto 0 [0])) := by
  refine ⟨by rw [long_length]; decide, fun peer len numberBytes one => ?_⟩
  have pos := varint_bytes_pos (numberBytes + FrameBytes (.crypto 0 [0]) + TagBytes)
  have tok : VarintBytes longToken.length = 2 := by rw [long_length]; decide
  simp only [PacketBytes, show c0.localId = own from rfl, own_length, len, tok]
  simp only [long_length] at pos ⊢
  have crypto : FrameBytes (.crypto 0 [0]) = 4 := by decide
  rw [crypto] at pos ⊢
  simp only [TagBytes] at pos ⊢
  omega

#print axioms edge_sizes
#print axioms edge_token_fits
#print axioms retry_short_taken
#print axioms retry_edge_taken
#print axioms retry_over_ignored
#print axioms retry_long_ignored
#print axioms long_token_old_rule
end QuicConnSpec.TrackedWitness
