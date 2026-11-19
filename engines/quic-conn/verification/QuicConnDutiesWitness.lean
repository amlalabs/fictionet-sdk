import QuicConnDuties
import QuicConnTrackedWitness
import QuicConnProtocol

/-!
# Duties: witnesses (RFC 9000 sections 12.2 and 13.2.1)

* `stalledRun`: the server of `QuicConnTrackedWitness` receives the client's
  Initial and then lets the clock move. The acknowledgment is due at once
  (an Initial packet is acknowledged immediately) and `sendA0` could send it,
  so the trace breaks `Urgent` (`stalled_not_urgent`): an engine that does
  nothing cannot meet the contract.
* `ackTrace`: the same server answers three client Initial packets with
  ACK-only packets, then the clock moves. It meets `Urgent` and `AckPunctual`,
  and `ack_by_deadline` applies to the first acknowledgment; the step that
  meets it is step 1 (`ack_step_named`).
* `small_initial_stuck`: the failure case of the old send rule. A client with
  only Initial keys built an Initial datagram of 49 bytes, which `Step.flush`
  refuses (RFC 9000 section 14.1) and no packet can complete. Every premise of
  that send but `padded` holds (`send_small_if_padded`); `padded` refuses it
  now (`send_small_refused`).
-/

namespace QuicConnSpec.DutiesWitness

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem server_start : ∃ role aead config localId original peer token address validatedToken,
    (InitialChoice role localId original peer ∧ LocalValid config ∧
      (role = .client → config.originalVersion ∈ config.versions ∧
        config.compatibleVersions.Sublist config.versions ∧ InitialTokenFits localId token)) ∧
    s0 = initial role aead config localId original peer token address validatedToken :=
  ⟨.server, .aes128Gcm, cfg, own, cid, [], [], addr, true,
    ⟨by simp [InitialChoice, cid, own], cfg_valid, fun h => by cases h⟩, rfl⟩

/-- The state after `Step.clock`. -/
def ticked (s : Machine) (now : Nat) : Machine :=
  clocked s now

theorem s1_now : s1.now = 0 := by ssimp

theorem s1_owed : s1.ackOwed .initial 0 = some 0 := by ssimp

theorem s1_live : Live s1.phase := by ssimp

theorem clock1 : Step s1 (.clock 1) [] (ticked s1 1) :=
  .clock (by ssimp) (by ssimp) (by simp only [IdleDue, EffectiveIdle]; ssimp)

/-! ## `stalledRun` -/

/-- The server receives the client's Initial, then the clock moves to 1. -/
noncomputable def stalledRun : Trace where
  steps := 2
  state n := if n = 0 then s0 else if n = 1 then s1 else ticked s1 1
  event n := if n = 0 then .packet p0 else .clock 1
  output n := if n = 0 then Classical.choose recv0 else []
  start := by simpa using server_start
  valid n lt := by
    match n, lt with
    | 0, _ => simpa using Classical.choose_spec recv0
    | 1, _ => simpa using clock1

/-- RFC 9000 section 13.2.1: the owed acknowledgment of Initial 0 is due at
step 1, `sendA0` meets it, and step 1 moves the clock. So doing nothing
breaks the contract. -/
theorem stalled_not_urgent : ¬ Urgent stalledRun := by
  intro urgent
  have adv : Advances stalledRun 1 :=
    ⟨by decide, 1, by simp [stalledRun], by simp [stalledRun, s1_now]⟩
  have due : Due (stalledRun.state 1) (.ack .initial 0) := by
    show Due s1 (.ack .initial 0)
    exact ⟨s1_live, 0, s1_owed, by rw [s1_now]⟩
  apply urgent 1 adv (.ack .initial 0) trivial due
  show Enabled s1 (.ack .initial 0)
  exact ⟨_, _, _, sendA0, 0, 39, shdr 0, ackTo 0, rfl, by simp [sendOut],
    .ack 0 0 0 [] none, by simp [ackTo],
    by simp [Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩

/-! ## `ackTrace` -/

noncomputable def ackState : Nat → Machine
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6 | 7 => s7
  | 8 => s8 | 9 => s9 | _ => ticked s9 1

def ackEvent : Nat → Event
  | 0 => .packet p0 | 1 => .send .initial 0 39 (shdr 0) (ackTo 0) | 2 => .flush 39
  | 3 => .packet p1 | 4 => .send .initial 1 39 (shdr 1) (ackTo 1) | 5 => .flush 39
  | 6 => .packet p2 | 7 => .send .initial 2 39 (shdr 2) (ackTo 2) | 8 => .flush 39
  | _ => .clock 1

noncomputable def ackOutput : Nat → List Effect
  | 0 => Classical.choose recv0 | 1 => sendOut s1 .initial 0 39 (shdr 0) (ackTo 0)
  | 2 => [.datagram 39 addr]
  | 3 => Classical.choose recv1 | 4 => sendOut s4 .initial 1 39 (shdr 1) (ackTo 1)
  | 5 => [.datagram 39 addr]
  | 6 => Classical.choose recv2 | 7 => sendOut s7 .initial 2 39 (shdr 2) (ackTo 2)
  | 8 => [.datagram 39 addr]
  | _ => []

theorem clock9 : Step s9 (.clock 1) [] (ticked s9 1) :=
  .clock (by ssimp) (by ssimp) (by simp only [IdleDue, EffectiveIdle]; ssimp)

/-- The server answers three client Initial packets with ACK-only packets,
then the clock moves to 1. -/
noncomputable def ackTrace : Trace where
  steps := 10
  state := ackState
  event := ackEvent
  output := ackOutput
  start := server_start
  valid n lt := by
    match n, lt with
    | 0, _ => exact Classical.choose_spec recv0
    | 1, _ => exact sendA0
    | 2, _ => exact sflush0
    | 3, _ => exact Classical.choose_spec recv1
    | 4, _ => exact sendA1
    | 5, _ => exact sflush1
    | 6, _ => exact Classical.choose_spec recv2
    | 7, _ => exact sendA2
    | 8, _ => exact sflush2
    | 9, _ => exact clock9

theorem s9_owed_none (sp : Space) (n : Nat) : s9.ackOwed sp n = none := by
  cases h : s9.ackOwed sp n with
  | none => rfl
  | some d =>
    have within := (reachable_bounded s9_reachable).receive.owed sp n (by rw [h]; simp)
    exfalso
    cases sp
    · have three : Expected s9 .initial = 3 := by ssimp
      rw [three] at within
      have met := s9_owed_met
      match n, within.2 with
      | 0, _ => rw [met.1] at h; cases h
      | 1, _ => rw [met.2.1] at h; cases h
      | 2, _ => rw [met.2.2] at h; cases h
    all_goals exact absurd within.2 (by ssimp)

theorem s9_sent_none (sp : Space) (n : Nat) : s9.sent sp n = none := by
  cases sp <;> ssimp

/-- At the one step that moves the clock, no duty whose instant the RFC fixes
is due: the datagrams are flushed, every acknowledgment is sent, nothing is
in the sent table, and no probe, HANDSHAKE_DONE, PATH_RESPONSE, close or
CRYPTO delivery is pending. -/
theorem s9_settled : SettledOn Duty.Timed s9 := by
  intro d _ due
  cases d with
  | flush => exact absurd (by ssimp) due
  | ack sp n =>
      obtain ⟨_, deadline, owed, _⟩ := due
      rw [s9_owed_none] at owed; cases owed
  | probe sp => obtain ⟨_, owed⟩ := due; ssimp at owed
  | verdict sp n =>
      obtain ⟨_, record, sent, _⟩ := due
      rw [s9_sent_none] at sent; cases sent
  | done => obtain ⟨_, pending⟩ := due; ssimp at pending
  | response a data => obtain ⟨_, mem⟩ := due; ssimp at mem
  | close sp => obtain ⟨closing, _⟩ := due; ssimp at closing
  | deliver sp =>
      obtain ⟨_, level, data, target, nonempty, credit, _⟩ := due
      subst level
      have zero : s9.readCredit s9.tlsReadLevel = 0 := by ssimp
      rw [zero] at credit
      exact fun _ => nonempty (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp credit))
  | crypto => exact absurd ‹Duty.Timed (.crypto _ _)› id
  | retire => exact absurd ‹Duty.Timed (.retire _)› id
  | announce => exact absurd ‹Duty.Timed (.announce _)› id
  | token => exact absurd ‹Duty.Timed (.token _)› id
  | process sp n => obtain ⟨_, mem⟩ := due; ssimp at mem
  | stream => exact absurd ‹Duty.Timed (.stream _)› id
  | elicit => exact absurd ‹Duty.Timed (.elicit _)› id
  | pto sp =>
      -- No row, so no space is eligible; a server has validated its peer's
      -- address, so no anti-deadlock PTO (RFC 9002 section 6.2.2.1).
      obtain ⟨d, ⟨_, _, _, own | anti⟩, _⟩ := due
      · obtain ⟨⟨_, ⟨n, r, e, _⟩, _⟩, _⟩ := own
        rw [s9_sent_none] at e; cases e
      · exact absurd (.inl (by ssimp)) anti.1
  | loss sp n =>
      obtain ⟨_, record, sent, _⟩ := due
      rw [s9_sent_none] at sent; cases sent

theorem ack_event_clock {k now : Nat} (lt : k < 10) (ev : ackEvent k = .clock now) : k = 9 := by
  match k, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => simp [ackEvent] at ev
  | 9, _ => rfl

theorem ack_urgent : Urgent ackTrace := by
  intro k ⟨lt, now, ev, _⟩
  obtain rfl := ack_event_clock lt ev
  exact s9_settled

theorem ack_punctual : AckPunctual ackTrace := by
  intro k now lt ev space number d owed _
  obtain rfl := ack_event_clock lt ev
  change s9.ackOwed space number = some d at owed
  rw [s9_owed_none] at owed; cases owed

/-- RFC 9000 section 13.2.1 on a real trace: the acknowledgment owed for the
client's Initial 0 at step 1, due at once, is on the wire before the clock
passes 0. -/
theorem ack_applied : ∃ k, 1 ≤ k ∧ k < 10 ∧ (ackTrace.state k).now ≤ 0 ∧
    (Meets (ackTrace.state k) (.ack .initial 0) (ackTrace.event k) (ackTrace.output k) ∨
      (ackTrace.state (k + 1)).discarded .initial = true ∨
      ¬ Live (ackTrace.state (k + 1)).phase ∨ Stuck ackTrace k (.ack .initial 0)) :=
  ack_by_deadline ackTrace ack_urgent ack_punctual (n := 1) (by decide) s1_owed (by
    change s1.now ≤ 0; rw [s1_now]) 10 (by decide) (Nat.le_refl _) (by
    change 0 < (ticked s9 1).now; simp [ticked, clocked])

/-- The step that meets it: step 1 sends `ACK 0`. -/
theorem ack_step_named :
    Meets (ackTrace.state 1) (.ack .initial 0) (ackTrace.event 1) (ackTrace.output 1) :=
  ⟨0, 39, shdr 0, ackTo 0, rfl, by simp [ackTrace, ackOutput, sendOut], .ack 0 0 0 [] none, by simp [ackTo],
    by simp [Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩

/-! ## The old send rule built a client Initial datagram it could never flush

Before `Step.send` had `padded`, the client of `QuicConnTrackedWitness` (it
holds only Initial keys) could send its ClientHello in a 49-byte Initial
packet. `small` is that state. `Step.flush` refuses it (RFC 9000 section
14.1), and no packet can join it: `onePerLevel` stops a second Initial packet
and the client has no other keys. Every premise of that send except `padded`
holds (`send_small_if_padded`), so the old rule took it; `padded` now refuses
it (`send_small_refused`). -/

/-- The client of `QuicConnTrackedWitness` sends its ClientHello in a
49-byte Initial packet. -/
def small : Machine := recordSend c1 .initial 0 49 (hdr 0) chCore

theorem small_datagram : small.datagram =
    [{ space := .initial, number := 0, bytes := 49, eliciting := true, pathResponse := false, challenges := [],
       destinationId := cid, address := addr }] := by
  simp only [small]; wsimp

/-- The one packet in `small`'s datagram is an Initial packet. -/
theorem small_initial : ∃ q ∈ small.datagram, q.space = .initial := by
  rw [small_datagram]; simp

/-- `small` cannot be flushed as built. -/
theorem small_not_flushable : ¬ FlushOk small := by
  rintro ⟨_, _, _, clientInitial, _⟩
  have big := clientInitial (by simp only [small]; wsimp) (by rw [small_datagram]; simp)
  rw [small_datagram] at big
  simp at big

/-- No packet can complete `small`: the only keys are Initial ones and the
datagram already holds an Initial packet. -/
theorem small_not_coalescable : ¬ Coalescable small := by
  rintro ⟨space, number, after, bytes, header, frames, ok, _⟩
  have keys := ok.keys
  cases space with
  | initial => obtain ⟨q, mem, sp⟩ := small_initial; exact ok.onePerLevel q mem sp
  | handshake => simp only [small] at keys; wsimp at keys
  | application => simp only [small] at keys; wsimp at keys

/-- Every other premise of the 49-byte send holds: `padded` is the only one
that refuses it. -/
theorem send_small_if_padded (padded : FlushOk small ∨ Coalescable small) :
    Step c1 (.send .initial 0 49 (hdr 0) chCore) (sendOut c1 .initial 0 49 (hdr 0) chCore)
      small := by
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
    padded
  all_goals wsimp

/-- RFC 9000 section 14.1: the current rule refuses the 49-byte send. -/
theorem send_small_refused : ¬ ∃ out t, Step c1 (.send .initial 0 49 (hdr 0) chCore) out t := by
  rintro ⟨out, t, h⟩
  cases h with
  | send =>
      rename_i padded
      rcases padded with ok | more
      · exact small_not_flushable ok
      · exact small_not_coalescable more
  | exhaust _ exhausted => wsimp at exhausted
  | keysExhausted _ spent =>
      obtain ⟨sp, keys, spentKeys, _⟩ := spent
      cases sp <;> wsimp at keys spentKeys

/-- The old rule's failure: at `small` the flush duty is due, no flush and no
coalescing send meets it, and only `Step.dropDatagram` would empty it. -/
theorem small_initial_stuck : Due small .flush ∧ (¬ ∃ bytes out t, Step small (.flush bytes) out t) ∧
    ¬ ∃ space number bytes header frames out t,
      Step small (.send space number bytes header frames) out t ∧ FlushOk t := by
  refine ⟨show small.datagram ≠ [] by rw [small_datagram]; simp, ?_, ?_⟩
  · rintro ⟨bytes, out, t, h⟩
    cases h with
    | flush _ _ _ size _ clientInitial =>
        have big := clientInitial (by simp only [small]; wsimp) (by rw [small_datagram]; simp)
        rw [size, small_datagram] at big
        simp at big
  · rintro ⟨space, number, bytes, header, frames, out, t, h, flushOk⟩
    cases h with
    | send ok _ =>
        have keys := ok.keys
        cases space with
        | initial => obtain ⟨q, mem, sp⟩ := small_initial; exact ok.onePerLevel q mem sp
        | handshake => simp only [small] at keys; wsimp at keys
        | application => simp only [small] at keys; wsimp at keys
    | exhaust _ _ => exact flushOk.1 rfl
    | keysExhausted _ _ => exact flushOk.1 rfl

#print axioms stalled_not_urgent
#print axioms ack_urgent
#print axioms ack_punctual
#print axioms ack_applied
#print axioms ack_step_named
#print axioms send_small_if_padded
#print axioms send_small_refused
#print axioms small_not_coalescable
#print axioms small_initial_stuck


/-! ## Fable's remaining witnesses (decisions 1, 3 and 4; the `started` decision)

Hand-built states (`gapState`, `ecnFullState`, `lateState`, `pendingTop`) are
not proved reachable: the first three need more steps than a witness can
have (2^30, 2^62, 2^63 ms), and `pendingTop` waits for a 1-RTT run. -/

/-- Decision 1, part B: `c5` (after the first PTO expiry of `ptoRun`) has used
Initial 0, so its next number is 1. The client may skip one number: its probe
as Initial 2 is a step. (At `c3` a PING that is not a probe has no row: the
last row is kept for the probe.) -/
theorem skip_one_taken : ∃ out t, Step c5 (.send .initial 2 1200 (hdr 2) pingFrames) out t := by
  refine ⟨sendOut c5 .initial 2 1200 (hdr 2) pingFrames, recordSend c5 .initial 2 1200 (hdr 2) pingFrames, ?_⟩
  refine Step.send (after := 3)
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

/-- Skipping two (Initial 3) is refused now. `Reserve`, the rule before
`skip`, allows it. -/
theorem skip_two_refused (h : Step c3 (.send .initial 3 1200 (hdr 3) pingFrames) out t) :
    Effect.transmit .initial 3 1200 (hdr 3) pingFrames ∉ out :=
  skip_far_no_transmit (by wsimp) h

theorem skip_two_reserved : Reserve (c3.next .initial) 3 4 :=
  .next (by wsimp) (by decide) (fun h => by wsimp at h)

/-- Decision 1: the gap state. The server `s1` owes an acknowledgment of
Initial 0 and has used 2^32 numbers with none acknowledged. -/
noncomputable def gapState : Machine := { s1 with next := setAt s1.next .initial (2^32) }

theorem gap_due : Due gapState (.ack .initial 0) := by
  simp only [gapState, Due]
  ssimp

/-- RFC 9000 section 17.1: no number is encodable, so the owed ACK cannot be
sent; this is why `ack_enabled` carries `Encodable`. -/
theorem gap_not_enabled : ¬ Enabled gapState (.ack .initial 0) := by
  rintro ⟨e, out, t, step, number, bytes, header, frames, rfl, tx, -⟩
  exact unacked_unencodable_no_transmit (fun k => by simp only [gapState]; ssimp)
    (by simp [gapState]) step tx

theorem gap_not_encodable : ¬ Encodable gapState .initial (gapState.next .initial) := by
  intro enc
  have := enc.1 (fun k => by simp only [gapState]; ssimp)
  simp [gapState] at this

/-- Decision 4, ECN: the server `s3` with its Initial ECT(0) count at
2^62 - 1, and the client's Initial 1 marked ECT(0). -/
noncomputable def ecnFullState : Machine :=
  { s3 with ecnCounts := setAt s3.ecnCounts .initial ⟨2^62 - 1, 0, 0⟩ }

def pE : Packet := { p1 with ecn := some .ect0 }

theorem ecn_full : EcnFull ecnFullState pE := by
  simp [EcnFull, pE, p1, cpkt, ecnFullState, setAt]

/-- The packet is refused by `Step.receive` (`capacity`) and taken by
`Step.discardPacket`, unprocessed and unacknowledged. -/
theorem ecn_full_discarded : Step ecnFullState (.packet pE) [] ecnFullState := by
  refine .discardPacket ?_ ?_ rfl ?_ (.inl (.inl ecn_full))
  all_goals simp only [ecnFullState, pE]
  all_goals ssimp

/-- No step on that packet changes a count: it never reaches 2^62. -/
theorem ecn_full_kept (h : Step ecnFullState (.packet pE) out t) :
    t.ecnCounts = ecnFullState.ecnCounts := by
  cases h
  case receive => exact absurd (Or.inl ecn_full) ‹¬ ReceiveFull _ _›
  all_goals rfl

/-- The ACK that reports the counts is still well formed (RFC 9000 section
19.3.2). -/
theorem ecn_full_ack_encodes :
    WellFormedFrame (.ack 1 0 1 [] (some (ecnFullState.ecnCounts .initial))) := by
  simp [WellFormedFrame, AckTailValid, AckRanges, AckIntervals, AckTail, ecnFullState, setAt]

/-- Decision 4, ACK Delay: the rule before the cap pinned the exact measured
delay. -/
def OldAckDelay (s : Machine) (space : Space) (ranges : List (Nat × Nat)) (delay : Nat) : Prop :=
  ∀ lo largest rest, ranges = (lo, largest) :: rest →
    delay = (s.now - s.receivedAt space largest) * 1000 / 2^s.config.ackDelayExponent

/-- `s1` at 2^63 ms with ACK Delay Exponent 0. -/
noncomputable def lateState : Machine :=
  { s1 with now := 2^63, config := { s1.config with ackDelayExponent := 0 } }

theorem late_received : lateState.receivedAt .initial 0 = 0 := by
  simp only [lateState]
  ssimp

/-- The old rule's delay does not fit the field, so no well-formed ACK frame
existed and the owed ACK was stuck. -/
theorem old_delay_unencodable (h : OldAckDelay lateState .initial [(0, 0)] delay) :
    ¬ delay < 2^62 := by
  rw [h 0 0 [] rfl, late_received]
  simp [lateState]

/-- The capped rule reports 2^62 - 1, which fits. -/
theorem new_delay_fits : AckDelay lateState .initial [(0, 0)] (2^62 - 1) := by
  intro lo largest rest e
  simp only [List.cons.injEq, Prod.mk.injEq] at e
  obtain ⟨⟨-, rfl⟩, -⟩ := e
  rw [late_received]
  simp [lateState]

/-- Decision 3: a confirmed server that has received 1-RTT packet 0 (a PING,
processed, owed) and packet 1 (STREAM data, waiting for the stream engine, the
largest). -/
noncomputable def pendingTop : Machine :=
  { s1 with phase := .confirmed,
            received := setAt s1.received .application (fun n => n == 0 || n == 1),
            pendingStreamPackets := [(.application, 1)],
            ackOwed := setAt s1.ackOwed .application (fun n => if n ≤ 1 then some 0 else none) }

/-- The rule before decision 3: an ACK covers only processed packets, and
always the largest received one. -/
def OldTruthfulAck (s : Machine) (space : Space) (ranges : List (Nat × Nat)) : Prop :=
  AckRanges ranges ∧ (∀ n, Covers ranges n → Processed s space n) ∧
  ∀ top, s.received space top = true → (∀ n, s.received space n = true → n ≤ top) →
    Covers ranges top

/-- Under the old rule no ACK frame of the space exists in `pendingTop`. -/
theorem pending_top_old_none (ranges : List (Nat × Nat)) :
    ¬ OldTruthfulAck pendingTop .application ranges := by
  rintro ⟨-, truthful, top⟩
  have covers := top 1 (by simp [pendingTop, setAt]) (fun n r => by
    simp [pendingTop, setAt] at r
    omega)
  exact (truthful 1 covers).2 (by simp [pendingTop])

/-- Under the new rule the ACK of packet 0 is a frame the server may send. -/
theorem pending_top_ack_ok : SendFrame pendingTop .application addr (.ack 0 0 0 [] none) := by
  refine ⟨trivial, fun ret => by simp [pendingTop, Retiring] at ret, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [AckRanges, AckIntervals, AckTail]
  · intro n ⟨lo, hi, mem, l, h⟩
    simp [AckIntervals, AckTail] at mem
    obtain ⟨rfl, rfl⟩ := mem
    have : n = 0 := by omega
    subst this
    exact ⟨by simp [pendingTop, setAt], by simp [pendingTop]⟩
  · intro t ⟨received, notPending⟩ _
    simp [pendingTop, setAt] at received notPending
    have : t = 0 := by omega
    subst this
    exact ⟨0, 0, by simp [AckIntervals, AckTail], Nat.le_refl _, Nat.le_refl _⟩
  · intro lo largest rest e
    simp only [AckIntervals, AckTail, List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨-, rfl⟩, -⟩ := e
    simp only [pendingTop]
    ssimp
  · simp only [pendingTop]
    ssimp

theorem pending_top_due : Due pendingTop (.ack .application 1) ∧ Due pendingTop (.ack .application 0) := by
  simp only [pendingTop, Due]
  ssimp

/-- RFC 9000 section 13.1: packet 1 cannot be acknowledged, and processing it
is enabled. -/
theorem pending_top_process :
    (∀ address top delay first ranges ecn,
      SendFrame pendingTop .application address (.ack top delay first ranges ecn) →
      ¬ Covers (AckIntervals top first ranges) 1) ∧
    Enabled pendingTop (.process .application 1) :=
  ⟨fun _ _ _ _ _ _ ok => pending_not_acknowledged (by simp [pendingTop]) ok,
    process_enabled ⟨by simp [pendingTop, Live], by simp [pendingTop]⟩⟩

/-- The `AckPath` length bound is a theorem: a Retry with a 21-byte Source
Connection ID is ignored (RFC 9000 section 17.2). -/
def longPeer : List UInt8 := List.replicate 21 3

theorem retry_long_id_ignored (h : Step c0 (.retry longPeer shortToken) out t) : t = c0 ∧ out = [] := by
  cases h with
  | retry _ _ _ _ _ cidLen => simp [longPeer] at cidLen
  | noRetry => exact ⟨rfl, rfl⟩

#print axioms skip_one_taken
#print axioms skip_two_refused
#print axioms gap_due
#print axioms gap_not_enabled
#print axioms gap_not_encodable
#print axioms ecn_full_discarded
#print axioms ecn_full_kept
#print axioms ecn_full_ack_encodes
#print axioms old_delay_unencodable
#print axioms new_delay_fits
#print axioms pending_top_old_none
#print axioms pending_top_ack_ok
#print axioms pending_top_due
#print axioms pending_top_process
#print axioms retry_long_id_ignored

/-! ## S5: the charge is the encoded size (QUIC-H1, QUIC-H2)

`Step.send` charges a packet exactly `PacketBytes` (QuicConnProtocol
`send_image`: the protocol image has that length).

* QUIC-H2, at the step: `sendA0`'s ACK-only packet (`ackTo 0`, one-byte packet
  number) is 39 bytes, and the amplification limit is checked against those
  39 bytes. Hand-built from `s1` with the client address not validated:
  `ampExact` has exactly 39 bytes of room and the send is a step; `ampShort`
  has 38 and no step sends that packet, whatever size is named.
* QUIC-H1, from the grammar: the first Initial with its duty frames is a
  protocol image of exactly 1200 bytes with the 1071-byte token
  (`edge_initial_image`) and 1201 bytes with the 1072-byte one
  (`over_initial_image`). -/

/-- `s1` with the client address not validated and 13 bytes received from it:
room for 39 bytes. Hand-built, not proved reachable. -/
noncomputable def ampExact : Machine :=
  { s1 with validated := fun _ => false, receivedBytes := fun _ => 13, sentBytes := fun _ => 0 }

/-- The same with one byte already sent: room for 38 bytes. -/
noncomputable def ampShort : Machine := { ampExact with sentBytes := fun _ => 1 }

/-- The ACK-only packet is charged 39 bytes. -/
theorem ack_to_zero_bytes :
    PacketBytes .initial (shdr 0).destinationId (shdr 0).sourceId (shdr 0).token ((shdr 0).bits / 8)
      (FramesBytes (ackTo 0)) = 39 := by
  simp [PacketBytes, shdr, ackTo, own, FramesBytes, FrameBytes, VarintBytes, TagBytes]

set_option maxHeartbeats 2000000 in
/-- Exactly 39 bytes of room: the packet is sent. -/
theorem amp_exact_taken : Step ampExact (.send .initial 0 39 (shdr 0) (ackTo 0))
    (sendOut ampExact .initial 0 39 (shdr 0) (ackTo 0))
    (recordSend ampExact .initial 0 39 (shdr 0) (ackTo 0)) := by
  refine Step.send (after := 1)
    { sending := ?_, keys := ?_,
      reserve := .next (by (try simp only [ampExact]); ssimp) (by decide) (fun _ => rfl),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ inFlight => absurd inFlight (by ssimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> (try simp only [ampExact]) <;> ssimp))
  all_goals first | ((try simp only [ampExact]); ssimp; done) |
    ((try simp only [ampExact]); ssimp; intro higher; (cases higher <;> simp); done) |
    ((try simp only [ampExact]); ssimp; omega) | ((try simp only [ampExact]); ssimp; exact ⟨1, by simp⟩) |
    ((try simp only [ampExact]); ssimp; exact ⟨2, by simp⟩)

/-- One byte less of room: no step sends the packet. `Step.send` charges it its
39 bytes (`packetSize`), which the limit refuses; no other `.send` step applies. -/
theorem amp_short_refused (h : Step ampShort (.send .initial 0 bytes (shdr 0) (ackTo 0)) out t) :
    False := by
  cases h with
  | send ok _ =>
    have charged : bytes = 39 := ok.packetSize.2.2.1.1.trans ack_to_zero_bytes
    have amp := ok.permit.1 (by simp [ampShort, ampExact])
    simp only [ampShort, ampExact, charged] at amp
    omega
  | exhaust _ exhausted => simp only [ampShort, ampExact] at exhausted; ssimp at exhausted
  | keysExhausted _ spent =>
    obtain ⟨sp, keys, spentKeys, _⟩ := spent
    cases sp <;> simp only [ampShort, ampExact] at keys spentKeys <;> ssimp at keys spentKeys

/-- The same packet with a two-byte Length would be 40 bytes. No step sends it
charged 40: the Length takes its shortest encoding (RFC 9000 section 16). -/
theorem two_byte_length_no_step (out : List Effect) (t : Machine) :
    ¬ Step ampExact (.send .initial 0 40 (shdr 0) (ackTo 0)) out t := by
  intro h
  cases h with
  | send ok _ =>
    have charged : (40 : Nat) = 39 := ok.packetSize.2.2.1.1.trans ack_to_zero_bytes
    omega
  | exhaust _ exhausted => simp only [ampExact] at exhausted; ssimp at exhausted
  | keysExhausted _ spent =>
    obtain ⟨sp, keys, spentKeys, _⟩ := spent
    cases sp <;> simp only [ampExact] at keys spentKeys <;> ssimp at keys spentKeys

/-- RFC 9000 section 16, Table 4: with the shortest Length, the Length field
and the bytes it covers never take 65, 16386 or 16387 bytes. -/
theorem length_gap (body : Nat) :
    VarintBytes body + body ≠ 65 ∧ VarintBytes body + body ≠ 16386 ∧
      VarintBytes body + body ≠ 16387 := by
  unfold VarintBytes
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem initial_duty_frames_valid : ∀ f ∈ InitialDutyFrames, WellFormedFrame f := by
  intro f m
  simp only [InitialDutyFrames, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · refine ⟨by decide, by simp [AckTailValid], by simp [AckRanges, AckIntervals, AckTail], by decide,
      fun counts e => ?_, by decide, by decide, fun r m => ?_⟩
    · simp only [Option.some.injEq] at e
      subst e
      decide
    · simp only [List.mem_singleton] at m
      subst m
      decide
  · simp [WellFormedFrame]

/-- QUIC-H1 from the grammar: with the 1071-byte token and a 20-byte server
ID, the first Initial with its duty frames and a four-byte packet number has a
protocol image (QuicSpec `PacketImage`, `FramesEnc`) of exactly 1200 bytes. -/
theorem edge_initial_image :
    ∃ wires plain, List.Forall₂ (fun f w => protocolFrame f = some w) InitialDutyFrames wires ∧
      QuicSpec.FramesEnc wires plain ∧ plain.length = 70 ∧
      ∀ sealed : QuicSpec.Bytes, sealed.length = plain.length + TagBytes →
        ∃ image pnOff, QuicSpec.PacketImage 20 (.initial .v1 0 wideId own edgeToken 4 0 sealed) image pnOff ∧
          image.length = 1200 := by
  obtain ⟨wires, plain, all, encs, plen, image⟩ := packet_bytes_image .initial .v1 wideId own
    edgeToken 4 0 false InitialDutyFrames ⟨by simp [wideId], by simp [own]⟩ ⟨by decide, by decide, by decide⟩
    initial_duty_frames_valid (fun _ => by simp [-List.reduceReplicate, edgeToken])
    (by rw [initial_duty_frames_bytes]; decide)
  refine ⟨wires, plain, all, encs, plen.trans initial_duty_frames_bytes, fun sealed len => ?_⟩
  obtain ⟨img, pnOff, ok, -, imgLen⟩ := image false sealed len
  have width : wideId.length = 20 := by simp [wideId]
  rw [width] at ok
  exact ⟨img, pnOff, ok, imgLen.trans edge_sizes.1⟩

/-- The first rejection: with the 1072-byte token the same packet's image is
1201 bytes, which no 1200-byte path carries. -/
theorem over_initial_image :
    ∃ wires plain, List.Forall₂ (fun f w => protocolFrame f = some w) InitialDutyFrames wires ∧
      QuicSpec.FramesEnc wires plain ∧
      ∀ sealed : QuicSpec.Bytes, sealed.length = plain.length + TagBytes →
        ∃ image pnOff, QuicSpec.PacketImage 20 (.initial .v1 0 wideId own overToken 4 0 sealed) image pnOff ∧
          image.length = 1201 := by
  obtain ⟨wires, plain, all, encs, -, image⟩ := packet_bytes_image .initial .v1 wideId own
    overToken 4 0 false InitialDutyFrames ⟨by simp [wideId], by simp [own]⟩ ⟨by decide, by decide, by decide⟩
    initial_duty_frames_valid (fun _ => by simp [-List.reduceReplicate, overToken])
    (by rw [initial_duty_frames_bytes]; decide)
  refine ⟨wires, plain, all, encs, fun sealed len => ?_⟩
  obtain ⟨img, pnOff, ok, -, imgLen⟩ := image false sealed len
  have width : wideId.length = 20 := by simp [wideId]
  rw [width] at ok
  exact ⟨img, pnOff, ok, imgLen.trans edge_sizes.2⟩

/-- Hourly review 20261118-1441, QUIC-H1: the image carries the header's Key
Phase. A 1-RTT PING sent after an odd number of key updates (`Step.send`:
`keyPhase = decide (generation % 2 = 1)`) is the protocol packet with Key
Phase 1, and its first byte, before header protection, is 0x44 (Fixed Bit
and Key Phase, RFC 9000 section 17.3.1). The old lemma built Key Phase 0
whatever the header said. -/
theorem odd_phase_image :
    ∃ wires plain, List.Forall₂ (fun f w => protocolFrame f = some w) [Frame.ping] wires ∧
      QuicSpec.FramesEnc wires plain ∧
      ∀ sealed : QuicSpec.Bytes, sealed.length = plain.length + TagBytes →
        ∃ image pnOff, QuicSpec.PacketImage 8 (.oneRtt false 0 true own 1 0 sealed) image pnOff ∧
          image.headD 0 = 0x44 ∧
          image.length = PacketBytes .application own [] [] 1 (FramesBytes [Frame.ping]) := by
  obtain ⟨wires, plain, all, encs, -, image⟩ := packet_bytes_image .application .v1 own []
    [] 1 0 true [Frame.ping] ⟨by simp [own], by simp⟩ ⟨by decide, by decide, by decide⟩
    (fun f m => by simp only [List.mem_singleton] at m; subst m; simp [WellFormedFrame])
    (fun h => by cases h) (by simp [FramesBytes, FrameBytes, TagBytes])
  refine ⟨wires, plain, all, encs, fun sealed len => ?_⟩
  obtain ⟨img, pnOff, ok, -, imgLen⟩ := image false sealed len
  have width : own.length = 8 := by simp [own]
  rw [width] at ok
  refine ⟨img, pnOff, ok, ?_, imgLen⟩
  obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := ok
  rfl

/-- Hourly review 20261118-1441, QUIC-H1: the image carries the version. A
Handshake PING sent with version 2 (RFC 9369 section 3.1) is the protocol
packet of version 2, and its Version field holds 0x6b3343cf. -/
theorem v2_handshake_image :
    ∃ wires plain, List.Forall₂ (fun f w => protocolFrame f = some w) [Frame.ping] wires ∧
      QuicSpec.FramesEnc wires plain ∧
      ∀ sealed : QuicSpec.Bytes, sealed.length = plain.length + TagBytes →
        ∃ image pnOff, QuicSpec.PacketImage 8 (.handshake .v2 0 own own 1 0 sealed) image pnOff ∧
          (∃ first rest, image = first :: (QuicSpec.beBytes 4 0x6b3343cf ++ rest)) ∧
          image.length = PacketBytes .handshake own own [] 1 (FramesBytes [Frame.ping]) := by
  obtain ⟨wires, plain, all, encs, -, image⟩ := packet_bytes_image .handshake .v2 own own
    [] 1 0 false [Frame.ping] ⟨by simp [own], by simp [own]⟩ ⟨by decide, by decide, by decide⟩
    (fun f m => by simp only [List.mem_singleton] at m; subst m; simp [WellFormedFrame])
    (fun h => by cases h) (by simp [FramesBytes, FrameBytes, TagBytes])
  refine ⟨wires, plain, all, encs, fun sealed len => ?_⟩
  obtain ⟨img, pnOff, ok, -, imgLen⟩ := image false sealed len
  have width : own.length = 8 := by simp [own]
  rw [width] at ok
  refine ⟨img, pnOff, ok, ?_, imgLen⟩
  obtain ⟨-, -, -, -, -, -, -, lenEnc, -, -, rfl⟩ := ok
  exact ⟨_, _, by simp only [List.append_assoc, List.singleton_append, QuicSpec.Version.wire]; rfl⟩

#print axioms ack_to_zero_bytes
#print axioms amp_exact_taken
#print axioms amp_short_refused
#print axioms two_byte_length_no_step
#print axioms length_gap
#print axioms initial_duty_frames_valid
#print axioms edge_initial_image
#print axioms over_initial_image
#print axioms odd_phase_image
#print axioms v2_handshake_image

/-! ## `firstRun`: after a Retry, the owed Initial ACK rides with the ClientHello

Fable's started decision, witness. The client `c0` writes its ClientHello,
sends its first Initial (`send0`, 1200 bytes), flushes it, takes a Retry with
a 16-byte token (its Initial table is emptied, `Step.retry`), and then
receives a server Initial numbered 0 carrying a PING. In that state
(`owedFirst`) the client owes an ACK of Initial 0 and its next Initial is its
first since the Retry (`FirstOwed`). -/

/-- The state after `Step.retry` on `c3`. -/
def r4 : Machine :=
  { c3 with
    peerId := retryPeer, initialId := retryPeer, retryId := some retryPeer, token := shortToken,
    readKeys := setAt c3.readKeys .initial true, writeKeys := setAt c3.writeKeys .initial true,
    sealed := setAt c3.sealed .initial 0, sent := setAt c3.sent .initial (fun _ => none),
    initialSealed := setAt c3.initialSealed c3.config.startVersion 0,
    initialFailures := setAt c3.initialFailures c3.config.startVersion 0,
    inFlight := c3.inFlight - SpaceFlight c3 .initial,
    rtt := initialRtt, ptoCount := 0, timerSet := c3.now,
    lastEliciting := setAt c3.lastEliciting .initial none,
    datagram := [], datagramProbe := false, probeOwed := none, probeBudget := 0,
    window := InitialWindow c3.maxDatagram, recoveryCredit := false, burst := 0 }

/-- The server's Initial 0 after the Retry: from the Retry's connection ID, to
the client's ID, with a PING. -/
def q0 : Packet :=
  { source := addr, space := .initial, number := 0, bits := 8, truncated := 0, bytes := 1200,
    datagramBytes := 1200, version := 1, destinationId := own, leadId := own,
    sourceId := some retryPeer, token := [], generation := 0, fixedBit := true,
    reservedZero := true, authenticated := true, frames := [.ping] }

noncomputable def owedFirst : Machine := received r4 q0 r4
/-- `noHello`: the same server Initial reaches `c0` before TLS has written the
ClientHello. -/
noncomputable def noHello : Machine := received c0 q0 c0

/-- Evaluates the premises on the states of `firstRun`. -/
macro "fsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons,
  owedFirst, noHello, r4, q0, retryPeer, shortToken, c3, c2, c1, c0, initial, hdr, chFrames, chCore, hello,
  BurstLimit, initial_smoothed, peerMaxAckDelay,
  cfg, addr, cid, own, recordSend, flushed, received, creditNew, creditBytes, Known, observePath,
  recordReceive, applyGeneration, discard, Live, Retiring, KeysSpent, Unusable, SendFrame,
  FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid,
  NumberEncoding, IdOnPath, Probing, ProbingFrame, FrameBytes, PacketBytes, TagBytes, SampleRoom,
  VarintBytes, SendPermit, InFlight, CountsInFlight, Eliciting, CloseFrame, ExceedsConfidentiality,
  SpaceAead, InitialWindow, SentHeld, setAt, usableCid, sendFrameState, Tracked, Space.rank,
  SpaceFlight, ImmediateAck, Expected, WindowFloor, ackDue, countEcn, Routable, PacketVersionAllowed,
  AcceptsDestination, DecodeNumber, SerialArithmetic.Quic.appendixCandidate,
  SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken,
  SmallInitial, OldKeysAfterNew, MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked,
  CarriesStreamFrame, ChallengeFrames, ChosenId, List.range_succ, List.range_zero] $[$loc]?)

theorem retry3 : Step c3 (.retry retryPeer shortToken) [.recoveryDiscard .initial, .recoveryReset] r4 :=
  .retry (by wsimp) (by wsimp) (by wsimp) (by wsimp) (by simp [shortToken]) (by simp [retryPeer])
    (by wsimp; decide) (by rw [show c3.localId = own by wsimp]; decide) (by wsimp)

/-- RFC 9002 sections 6.2.2.1 and 6.3: after the Retry the backoff is reset and
no packet is in flight, so no space is eligible for a PTO, and the client's
anti-deadlock PTO runs from the Retry: `timerSet + InitialPto` (witness 6). -/
theorem retry_anti_deadlock :
    r4.ptoCount = 0 ∧ (∀ sp, ¬ PtoEligible r4 sp) ∧ PtoAt r4 .initial (r4.timerSet + InitialPto) := by
  have none_ : ∀ sp n, r4.sent sp n = none := fun sp n => by cases sp <;> fsimp
  have noElig : ∀ sp, ¬ PtoEligible r4 sp := fun sp ⟨_, ⟨n, r, e, _⟩, _⟩ => by
    rw [none_] at e; cases e
  refine ⟨by fsimp, noElig, ?_⟩
  unfold PtoAt AmplificationBlocked LossPending
  refine ⟨by fsimp, ?_, ?_, .inr ⟨?_, noElig, by fsimp, ?_⟩⟩
  · rintro ⟨server, -⟩
    fsimp at server
  · rintro ⟨_, _, _, _, _, e, _⟩
    rw [none_] at e
    cases e
  · rintro (server | confirmed | ⟨n, acked⟩)
    · fsimp at server
    · fsimp at confirmed
    · fsimp at acked
  · have rtt : r4.rtt = initialRtt := by fsimp
    have count : r4.ptoCount = 0 := by fsimp
    rw [rtt, count]
    rfl

theorem recvQ0 : ∃ out, Step r4 (.packet q0) out owedFirst := by
  have frames : Frames (applyGeneration r4 q0) q0 q0.frames (.ok [] r4) := by
    have gen : applyGeneration r4 q0 = r4 := by fsimp
    rw [gen]
    exact .cons (by fsimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by fsimp) (by fsimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by fsimp)
    rfl (by fsimp) (by fsimp) (by fsimp) (by fsimp) (by fsimp) (by fsimp) rfl
    (by intro full; fsimp at full) frames (fun h => by cases h) (by fsimp)⟩

theorem c3_reachable : Reachable c3 :=
  .step (.step (.step c0_reachable write0) send0) flush0

theorem owed_first_reachable : Reachable owedFirst := by
  obtain ⟨_, q⟩ := recvQ0
  exact .step (.step c3_reachable retry3) q

theorem owed_first_due : Due owedFirst (.ack .initial 0) ∧ FirstOwed owedFirst .initial := by
  refine ⟨⟨by fsimp, 0, by fsimp, by fsimp⟩, by fsimp, rfl, fun k => by fsimp⟩

/-- The ACK is enabled at `owedFirst`, by `ack_enabled` itself: every one of its
hypotheses holds in this state. The packet it sends is the client's first
Initial since the Retry, with the ACK, the start of the ClientHello and
PADDING to 1200 bytes. -/
theorem owed_first_enabled : Enabled owedFirst (.ack .initial 0) := by
  obtain ⟨due, fo⟩ := owed_first_due
  rcases ack_enabled owed_first_reachable due (by fsimp) (by fsimp)
      ⟨retryPeer, fun _ _ => by simp only [AckPath, AckBytes]; fsimp⟩ (by fsimp)
      (fun _ ne => absurd rfl ne)
      ⟨fun _ => by fsimp, fun _ acked _ => by fsimp at acked⟩
      (fun _ => ⟨by simp only [HelloWritten]; fsimp,
        ⟨.inl (by fsimp; omega), atMost_empty _ (fun sp k => by cases sp <;> fsimp), by fsimp⟩⟩)
      (fun _ _ nf => absurd fo nf) with e | p | spent
  · exact e
  · exfalso
    obtain ⟨_, _, _, h, result, rfl⟩ := p
    cases h with
    | streamProcessed _ pending => fsimp at pending
    | streamError _ pending => fsimp at pending
  · exfalso
    obtain ⟨spent, -⟩ := spent
    fsimp at spent

/-- The reason the hypothesis is needed: no ACK-only Initial packet is
transmitted at `owedFirst`. Its next Initial is its first since the Retry,
which must carry CRYPTO at offset 0 (RFC 9000 sections 17.2.2, 17.2.5.3). -/
theorem first_ack_only_refused (h : Step owedFirst (.send .initial n bytes header
    [.ack largest delay first ranges ecn]) out t) :
    Effect.transmit .initial n bytes header [.ack largest delay first ranges ecn] ∉ out := by
  intro tx
  obtain ⟨data, mem, -⟩ := first_needs_crypto owed_first_due.2 (by fsimp) h tx
  simp at mem


theorem recvNoHello : ∃ out, Step c0 (.packet q0) out noHello := by
  have frames : Frames (applyGeneration c0 q0) q0 q0.frames (.ok [] c0) := by
    have gen : applyGeneration c0 q0 = c0 := by fsimp
    rw [gen]
    exact .cons (by fsimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by fsimp)
    (by fsimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by fsimp)
    rfl (by fsimp) (by fsimp) (by fsimp) (by fsimp) (by fsimp) (by fsimp) rfl
    (by intro full; fsimp at full) frames (fun h => by cases h) (by fsimp)⟩

theorem no_hello_reachable : Reachable noHello := by
  obtain ⟨_, q⟩ := recvNoHello
  exact .step c0_reachable q

/-- The failure case: at `noHello` the ACK is due, and no step meets it. Every
Initial send needs a nonempty CRYPTO frame at offset 0 and `sendData` is empty
(`no_hello_no_initial`). The hypothesis `ack_enabled` lacks here is
`HelloWritten`, which is TLS's. -/
theorem no_hello_stuck : Due noHello (.ack .initial 0) ∧ FirstOwed noHello .initial ∧
    ¬ HelloWritten noHello ∧ ¬ Enabled noHello (.ack .initial 0) := by
  refine ⟨⟨by fsimp, 0, by fsimp, by fsimp⟩, ⟨by fsimp, rfl,
    fun k => by fsimp⟩, by simp only [HelloWritten, noHello]; fsimp, ?_⟩
  rintro ⟨_, _, _, h, n, b, hd, fr, rfl, tx, -⟩
  exact no_hello_no_initial ⟨by fsimp, rfl, fun k => by fsimp⟩
    (by fsimp) (fun k => by fsimp) h tx

/-! ## `laterOwed`: a later Initial ACK on the last free row

Hourly review 20261118-1441, QUIC-H2. `c3` (`sentLimit := 2`) has sent and
flushed its ClientHello in Initial 0, which still holds a row. A server
Initial 0 with a PING arrives (`q1`). The client owes an ACK of it; its next
Initial is not its first, it holds no Handshake or 1-RTT write key, and one
row is free. `ack_enabled` sends ACK + PING + PADDING on that row. Under the
old `initialRoom` (`sentLimit - 2`, the cost of an ACK + PADDING packet) the
hypothesis was false here. -/

/-- The server's first Initial, to the client's ID, with a PING. -/
def q1 : Packet :=
  { source := addr, space := .initial, number := 0, bits := 8, truncated := 0, bytes := 1200,
    datagramBytes := 1200, version := 1, destinationId := own, leadId := own,
    sourceId := some retryPeer, token := [], generation := 0, fixedBit := true,
    reservedZero := true, authenticated := true, frames := [.ping] }

noncomputable def laterOwed : Machine := received c3 q1 c3

/-- `fsimp` with the states of `laterOwed`. -/
macro "lsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons,
  laterOwed, q1, rec0, retryPeer, c3, c2, c1, c0, initial, hdr, chFrames, chCore, hello,
  cfg, addr, cid, own, recordSend, flushed, received, creditNew, creditBytes, Known, observePath,
  recordReceive, applyGeneration, discard, Live, Retiring, KeysSpent, Unusable, SendFrame,
  FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid,
  NumberEncoding, IdOnPath, Probing, ProbingFrame, FrameBytes, PacketBytes, TagBytes, SampleRoom,
  VarintBytes, SendPermit, InFlight, CountsInFlight, Eliciting, CloseFrame, ExceedsConfidentiality,
  SpaceAead, InitialWindow, SentHeld, setAt, usableCid, sendFrameState, Tracked, Space.rank,
  SpaceFlight, ImmediateAck, Expected, WindowFloor, ackDue, countEcn, Routable, PacketVersionAllowed,
  AcceptsDestination, DecodeNumber, SerialArithmetic.Quic.appendixCandidate,
  SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken,
  SmallInitial, OldKeysAfterNew, MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked,
  CarriesStreamFrame, ChallengeFrames, ChosenId, List.range_succ, List.range_zero] $[$loc]?)

theorem recvQ1 : ∃ out, Step c3 (.packet q1) out laterOwed := by
  have frames : Frames (applyGeneration c3 q1) q1 q1.frames (.ok [] c3) := by
    have gen : applyGeneration c3 q1 = c3 := by lsimp
    rw [gen]
    exact .cons (by lsimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by lsimp)
    (by lsimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by lsimp)
    rfl (by lsimp) (by lsimp) (by lsimp) (by lsimp) (by lsimp)
    (by lsimp) rfl (by intro full; lsimp at full) frames (fun h => by cases h)
    (by lsimp)⟩

theorem later_owed_reachable : Reachable laterOwed := by
  obtain ⟨_, q⟩ := recvQ1
  exact .step c3_reachable q

/-- Initial 0 is the only held row. -/
theorem later_owed_held : SentHeld laterOwed (.initial, 0) ∧ AtMost (SentHeld laterOwed) 1 :=
  ⟨⟨rec0, by lsimp, by lsimp, by lsimp⟩,
    atMost_single (a := (Space.initial, 0)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
      cases sp <;> by_cases k0 : k = 0 <;> lsimp at at_ ⊢ <;> simp_all⟩

/-- The old hypothesis fails here: no room for zero held rows. -/
theorem later_owed_old_room_fails : ¬ AtMost (SentHeld laterOwed) (laterOwed.config.sentLimit - 2) := by
  intro h
  have one := h [(Space.initial, 0)] (by simp) (by simpa using later_owed_held.1)
  have limit : laterOwed.config.sentLimit = 2 := by lsimp
  rw [limit] at one
  simp at one

theorem later_owed_due : Due laterOwed (.ack .initial 0) ∧ ¬ FirstOwed laterOwed .initial := by
  refine ⟨⟨by lsimp, 0, by lsimp, by lsimp⟩, ?_⟩
  rintro ⟨-, -, none_⟩
  have := none_ 0
  lsimp at this

/-- Refused now: no in-flight packet leaves `laterOwed`. No probe is owed, so
`Step.send`'s `room` asks two free rows of a table of two with one held: the
last row is kept for a PTO probe (engine choice under RFC 9002 section 6.2.4).
A client's Initial ACK is padded to 1200 bytes and so in flight, so the ACK
waits for the PTO and goes out with the probe (`ackPiggyback`). The duty is
still due (`later_owed_due`). With `sentLimit ≥ 3` the row is there. A packet
that is not in flight holds one ACK frame (`Step.send`'s `oneAck`) and is too short
for a client's Initial datagram (`later_owed_not_enabled`, QuicConnInitialAckWitness). -/
theorem later_owed_no_row (frames : List Frame) (inFlight : InFlight frames) :
    ¬ ∃ out t, Step laterOwed (.send space number bytes header frames) out t := by
  rintro ⟨out, t, h⟩
  have none_ : ¬ AtMost (SentHeld laterOwed) 0 := fun z => by
    have one := z [(Space.initial, 0)] (by simp) (by simpa using later_owed_held.1)
    simp at one
  cases h with
  | send ok _ =>
    have r := ok.room (by lsimp) inFlight
    have owed : laterOwed.probeOwed = none := by lsimp
    have limit : laterOwed.config.sentLimit = 2 := by lsimp
    simp only [owed, reduceCtorEq, and_false, ↓reduceIte, limit] at r
    exact none_ r
  | exhaust _ exhausted => cases space <;> lsimp at exhausted
  | keysExhausted _ spent =>
    obtain ⟨sp, keys, spentKeys, _⟩ := spent
    cases sp <;> lsimp at keys spentKeys

/-! ## `ackedZero`: the peer acknowledges Initial 0 (RFC 9002 sections 5, 6.1 and 6.2.1)

Witness 4 of Fable's task 2. `c3` has sent its ClientHello in Initial 0 at 0
ms. At 40 ms a server Initial arrives with an ACK of Initial 0. The ACK frame
takes the first RTT sample (40 ms), sets the timer, and leaves the PTO backoff
alone: "a client does not reset the PTO backoff factor on receiving
acknowledgments in Initial packets" (RFC 9002 section 6.2.1). Initial 0 then
has a verdict step (`.acked`), and no loss step: a packet the peer has
acknowledged is never declared lost (review finding Q2-3). -/

/-- An ACK of Initial 0. -/
def ackZero : Frame := .ack 0 0 0 [] none

/-- The server's Initial 0, to the client's ID, with the ACK. -/
def qa : Packet := { q1 with frames := [ackZero] }

/-- `c3` at 40 ms. -/
def a1 : Machine := clocked c3 40

/-- RFC 9002 section 5.3: the first sample sets latest, min and smoothed RTT
to it and rttvar to half of it. -/
def firstSample : Rtt := ⟨true, 40, 40, 40, 20⟩

/-- The peer's acknowledgments after the ACK frame (`FrameStep.ack`). -/
def ackedTable : Space → Nat → Bool :=
  setAt a1.peerAcked .initial (fun n => a1.peerAcked .initial n ||
    (([(0, 0)] : List (Nat × Nat)).any (fun range => decide (range.1 ≤ n ∧ n ≤ range.2)) &&
      decide (n < a1.next .initial)))

/-- The state after the ACK frame. -/
def a1f : Machine :=
  { a1 with peerAcked := ackedTable, updateAcknowledgedAt := updateAckTime a1 .initial [(0, 0)],
            rtt := firstSample, ptoCount := a1.ptoCount, timerSet := a1.now }

noncomputable def ackedZero : Machine := received a1 qa a1f

/-- `lsimp` with the states of `ackedZero`. -/
macro "asimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons,
  ackedZero, a1f, ackedTable, a1, qa, ackZero, firstSample, clocked, q1, rec0, retryPeer, c3, c2, c1, c0, initial,
  hdr, chFrames, chCore, hello, cfg, addr, cid, own, recordSend, flushed, received, creditNew,
  creditBytes, Known, observePath, recordReceive, applyGeneration, discard, Live, Retiring, expirePaths,
  KeysSpent, Unusable, FrameAllowed, WellFormedFrame, InFlight, CountsInFlight, Eliciting, SentHeld,
  setAt, usableCid, sendFrameState, Tracked, Space.rank, SpaceFlight, ImmediateAck, Expected,
  WindowFloor, ackDue, countEcn, Routable, PacketVersionAllowed, AcceptsDestination, DecodeNumber,
  SerialArithmetic.Quic.appendixCandidate, SerialArithmetic.Quic.window,
  SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken, SmallInitial, OldKeysAfterNew,
  MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked, CarriesStreamFrame, ChallengeFrames,
  ChosenId, AckIntervals, AckTail, AckTailValid, AckRanges, Covers, IdleDue, EffectiveIdle, updateAckTime,
  List.range_succ, List.range_zero] $[$loc]?)

theorem clockA : Step c3 (.clock 40) [] a1 :=
  .clock (by asimp) (by asimp) (by simp only [IdleDue, EffectiveIdle]; asimp)

/-- RFC 9000 section 19.3 and RFC 9002 sections 5 and 6.2.1: the ACK frame of
Initial 0 is a step, with the first sample and the client's kept backoff. -/
theorem ack_frame :
    FrameStep a1 qa (.ack 0 0 0 [] none)
      [.recoveryAck .initial [(0, 0)] (0 * 2^((a1.parameters.map (·.ackDelayExponent)).getD 3) / 1000) none]
      a1f := by
  refine FrameStep.ack (ranges := [(0, 0)]) (rtt := firstSample) (count := a1.ptoCount)
    (armed := a1.now) (by asimp) (by asimp) (fun n cov => by asimp at cov ⊢; omega) ⟨.inl ?_, .inl ?_⟩
  · refine ⟨40, ⟨0, 0, [], rec0, rfl, ⟨by asimp, by asimp, rfl, rfl, by asimp⟩, by asimp, by asimp,
      0, rec0, ⟨by asimp, by asimp, rfl, rfl, by asimp⟩, by asimp, by asimp⟩, ?_⟩
    exact RttUpdate.first (by asimp; decide)
  · refine ⟨⟨0, rec0, by asimp, by asimp, rfl, rfl, by asimp⟩, rfl, .inr ⟨?_, rfl⟩⟩
    rintro (⟨server | confirmed | ⟨n, acked⟩⟩ | handshake)
    · asimp at server
    · asimp at confirmed
    · asimp at acked
    · cases handshake

theorem recvA : ∃ out, Step a1 (.packet qa) out ackedZero := by
  have frames : Frames (applyGeneration a1 qa) qa qa.frames
      (.ok ([Effect.recoveryAck .initial [(0, 0)]
        (0 * 2^((a1.parameters.map (·.ackDelayExponent)).getD 3) / 1000) none] ++ []) a1f) := by
    have gen : applyGeneration a1 qa = a1 := by asimp
    rw [gen]
    exact .cons (by asimp) ack_frame .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by asimp)
    (by asimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by asimp)
    rfl (by asimp) (by asimp) (by asimp) (by asimp) (by asimp)
    (by asimp) rfl (by intro full; asimp at full) frames (fun h => by cases h)
    (by asimp)⟩

theorem acked_zero_reachable : Reachable ackedZero := by
  obtain ⟨_, q⟩ := recvA
  exact .step (.step c3_reachable clockA) q

/-- RFC 9002 section 5.3: the first sample, 40 ms after the send; the timer is
set at the ACK (Appendix A.7); the client's backoff is kept (section 6.2.1). -/
theorem acked_zero_recovery :
    ackedZero.rtt = firstSample ∧ ackedZero.timerSet = 40 ∧ ackedZero.ptoCount = c3.ptoCount := by
  refine ⟨by asimp, by asimp, by asimp⟩

/-- Initial 0 has its verdict step. -/
theorem acked_zero_verdict : ∃ out t, Step ackedZero (.acked .initial 0) out t :=
  ⟨_, _, .acked (record := rec0) (by asimp) (by asimp) (by asimp) rfl⟩

/-- Rejected: a loss of a packet the peer acknowledged (witness 4, finding Q2-3). -/
theorem acked_zero_not_lost : ¬ ∃ out t, Step ackedZero (.lost .initial 0) out t :=
  fun ⟨_, _, h⟩ => acked_not_lost h (by asimp)

#print axioms acked_zero_reachable
#print axioms acked_zero_recovery
#print axioms acked_zero_verdict
#print axioms acked_zero_not_lost

#print axioms later_owed_reachable
#print axioms later_owed_held
#print axioms later_owed_old_room_fails
#print axioms later_owed_due
#print axioms later_owed_no_row
#print axioms retry3
#print axioms retry_anti_deadlock
#print axioms owed_first_reachable
#print axioms owed_first_due
#print axioms owed_first_enabled
#print axioms first_ack_only_refused
#print axioms no_hello_reachable
#print axioms no_hello_stuck

/-! ## `elicitRun`: the ACK-only server owes an ack-eliciting packet

Decision 1 part C, witness. The server run of QuicConnTrackedWitness
(`ackOnlyThree`) replayed with `elicitGap := 2` (`ecfg`; `Step` never reads
`elicitGap`, so the run is the same). After two ACK-only Initial packets
(numbers 0 and 1) nothing is acknowledged and nothing ack-eliciting is
outstanding, so `.elicit .initial` is due at `e6` (RFC 9000 section 13.2.4),
and `elicit_enabled` gives the PING. With the default gap (`cfg`, 2^14) the
same state owes nothing. -/

def ecfg : Local := { cfg with elicitGap := 2 }

theorem ecfg_valid : LocalValid ecfg := by
  simp [LocalValid, KnownVersion, ecfg, cfg]

def e0 : Machine := initial .server .aes128Gcm ecfg own cid [] [] addr true

/-- After the CRYPTO frame of Initial 0. -/
def e0f : Machine :=
  { e0 with crypto := setAt e0.crypto .initial (TlsFit.rxCrypto hello 0),
            receiveHigh := setAt e0.receiveHigh .initial (max (e0.receiveHigh .initial) (0 + hello.length)) }

noncomputable def e1 : Machine := received e0 p0 e0f
noncomputable def e2 : Machine := recordSend e1 .initial 0 39 (shdr 0) (ackTo 0)
noncomputable def e3 : Machine := flushed e2 39 addr
noncomputable def e4 : Machine := received e3 p1 e3
noncomputable def e5 : Machine := recordSend e4 .initial 1 39 (shdr 1) (ackTo 1)
noncomputable def e6 : Machine := flushed e5 39 addr

/-- `ssimp` on the states of `elicitRun`. -/
macro "esimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons, e6, e5,
  e4, e3, e2, e1, e0f, e0, ecfg, s6, received, p0, p1, cpkt, shdr, ackTo, initial,
  BurstLimit, initial_smoothed, peerMaxAckDelay,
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

theorem e0_reachable : Reachable e0 :=
  .start ecfg_valid (by simp [InitialChoice, cid, own]) (fun h => by cases h)

theorem erecv0 : ∃ out, Step e0 (.packet p0) out e1 := by
  have frames : Frames (applyGeneration e0 p0) p0 p0.frames (.ok [] e0f) := by
    have gen : applyGeneration e0 p0 = e0 := by esimp
    rw [gen]
    have insert : Insert (e0.crypto p0.space) 0 hello (TlsFit.rxCrypto hello 0) :=
      ⟨by esimp, rfl, fun i => by simp [e0, initial, TlsFit.rxCrypto, p0, cpkt]⟩
    refine .cons (by esimp) (.crypto (by esimp) insert ⟨?_, ?_⟩
      (by esimp)) .nil
    · exact AtMost.le (Nat.zero_le _) (AtMost.none fun i ⟨_, present, notFront⟩ => notFront
        ⟨Nat.zero_le _, fun j _ hj => by
          have : i < hello.length := by
            apply Classical.byContradiction
            intro ge
            exact present (by simp [TlsFit.rxCrypto]; omega)
          simp [TlsFit.rxCrypto]; omega⟩)
    · exact fun items d m => Nat.le_trans
        (TlsFit.rx_held hello items d fun i mem => ⟨(m i mem).1, (m i mem).2.2 i (m i mem).1 (by omega)⟩)
        (by esimp)
  exact ⟨_, .receive (validates := false) (migrate := false) (by esimp) (by esimp) rfl (by esimp)
    rfl (by esimp) (by esimp) (by esimp) (by esimp) (by esimp) (by esimp) rfl
    (by intro full; esimp at full) frames (fun h => by cases h) (by esimp)⟩

theorem esendA0 : Step e1 (.send .initial 0 39 (shdr 0) (ackTo 0))
    (sendOut e1 .initial 0 39 (shdr 0) (ackTo 0)) e2 := by
  refine Step.send (after := 1)
    { sending := ?_, keys := ?_, reserve := .next (by esimp) (by decide) (fun _ => rfl), skip := ?_,
      applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ inFlight => absurd inFlight (by esimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> esimp))
  all_goals first | (esimp; done) | (esimp; intro higher; (cases higher <;> simp); done) | (esimp; omega) | (esimp; exact ⟨1, by simp⟩) | (esimp; exact ⟨2, by simp⟩)

theorem esflush0 : Step e2 (.flush 39) [.datagram 39 addr] e3 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals esimp

theorem erecv1 : ∃ out, Step e3 (.packet p1) out e4 := by
  have frames : Frames (applyGeneration e3 p1) p1 p1.frames (.ok [] e3) := by
    have gen : applyGeneration e3 p1 = e3 := by esimp
    rw [gen]
    exact .cons (by esimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by esimp) (by esimp) rfl (by esimp)
    rfl (by esimp) (by esimp) (by esimp) (by esimp) (by esimp) (by esimp) rfl
    (by intro full; esimp at full) frames (fun h => by cases h) (by esimp)⟩

set_option maxHeartbeats 2000000 in
theorem esendA1 : Step e4 (.send .initial 1 39 (shdr 1) (ackTo 1))
    (sendOut e4 .initial 1 39 (shdr 1) (ackTo 1)) e5 := by
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by esimp) (by decide) (fun h => by esimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ inFlight => absurd inFlight (by esimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> esimp))
  all_goals first | (esimp; done) | (esimp; intro higher; (cases higher <;> simp); done) | (esimp; omega) | (esimp; exact ⟨1, by simp⟩) | (esimp; exact ⟨2, by simp⟩)

theorem esflush1 : Step e5 (.flush 39) [.datagram 39 addr] e6 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals esimp

theorem e6_reachable : Reachable e6 := by
  obtain ⟨_, r0⟩ := erecv0
  obtain ⟨_, r1⟩ := erecv1
  exact .step (.step (.step (.step (.step (.step e0_reachable r0) esendA0) esflush0) r1) esendA1)
    esflush1

/-- Two numbers used, none acknowledged, nothing ack-eliciting outstanding:
the PING is due (RFC 9000 section 13.2.4, `elicitGap` 2). -/
theorem elicit_due : Due e6 (.elicit .initial) := by
  refine ⟨by esimp, by esimp, by esimp, ⟨2, .inl ⟨fun k => by esimp, by esimp⟩, by esimp⟩, ?_,
    fun higher rank => by cases higher <;> esimp at rank ⊢, fun h => by cases h⟩
  rintro ⟨n, record, at_, -⟩
  esimp at at_

/-- With the default gap the same run owes no PING: `s6` is `e6` under `cfg`
(`elicitGap` 2^14). -/
theorem default_gap_not_due : ¬ Due s6 (.elicit .initial) := by
  rintro ⟨-, -, -, ⟨g, gap, le⟩, -⟩
  have conf : s6.config.elicitGap = 2^14 := by ssimp
  have nx : s6.next .initial = 2 := by ssimp
  rcases gap with ⟨-, rfl⟩ | ⟨largest, acked, -⟩
  · rw [conf, nx] at le
    omega
  · ssimp at acked

set_option maxHeartbeats 2000000 in
/-- The PING is enabled at `e6`, by `elicit_enabled` with every hypothesis
discharged on the reached state. The server's Initial packet is ack-eliciting,
so it is padded to 1200 bytes (RFC 9000 section 14.1). -/
theorem elicit_run_enabled : Enabled e6 (.elicit .initial) := by
  rcases elicit_enabled e6_reachable elicit_due (by esimp)
      ⟨by esimp, by esimp, by esimp, by esimp, by esimp, .inl (by esimp),
        ⟨[], by esimp, by esimp⟩, atMost_empty _ (fun sp k => by cases sp <;> esimp), by esimp⟩
      ⟨[], fun _ _ => by simp only [AckPath, ProbeBytes]; esimp⟩ (by esimp)
      (fun h => by esimp at h)
      ⟨fun _ => by esimp, fun _ acked _ => by esimp at acked⟩
      (fun ⟨client, _⟩ => by esimp at client) with e | spent
  · exact e
  · exfalso
    obtain ⟨spent, -⟩ := spent
    have nx : e6.next .initial = 2 := by esimp
    omega

#print axioms ecfg_valid
#print axioms e6_reachable
#print axioms elicit_due
#print axioms default_gap_not_due
#print axioms elicit_run_enabled
end QuicConnSpec.DutiesWitness
