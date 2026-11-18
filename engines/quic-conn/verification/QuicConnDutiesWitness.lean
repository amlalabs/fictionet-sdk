import QuicConnDuties
import QuicConnTrackedWitness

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
  only Initial keys built an Initial datagram of 100 bytes, which `Step.flush`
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

/-- The output of `Step.clock` at `s` for the time `now`. -/
def clockOut (s : Machine) (now : Nat) : List Effect :=
  if (s.recoveryDeadline.isSome && decide (s.recoveryDeadline.getD 0 ≤ max s.now now))
  then [.recoveryTime] else []

/-- The state after `Step.clock`. -/
def ticked (s : Machine) (now : Nat) : Machine :=
  { expirePaths s (max s.now now) with now := max s.now now }

theorem s1_now : s1.now = 0 := by ssimp

theorem s1_owed : s1.ackOwed .initial 0 = some 0 := by ssimp

theorem s1_live : Live s1.phase := by ssimp

theorem clock1 : Step s1 (.clock 1) (clockOut s1 1) (ticked s1 1) :=
  .clock (by ssimp) (by ssimp) (by simp only [IdleDue, EffectiveIdle]; ssimp)

/-! ## `stalledRun` -/

/-- The server receives the client's Initial, then the clock moves to 1. -/
noncomputable def stalledRun : Trace where
  steps := 2
  state n := if n = 0 then s0 else if n = 1 then s1 else ticked s1 1
  event n := if n = 0 then .packet p0 else .clock 1
  output n := if n = 0 then Classical.choose recv0 else clockOut s1 1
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
  exact ⟨_, _, _, sendA0, 0, 100, shdr 0, ackTo 0, rfl, by simp [sendOut],
    .ack 0 0 0 [] none, by simp [ackTo],
    by simp [Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩

/-! ## `ackTrace` -/

noncomputable def ackState : Nat → Machine
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | 5 => s5 | 6 => s6 | 7 => s7
  | 8 => s8 | 9 => s9 | _ => ticked s9 1

def ackEvent : Nat → Event
  | 0 => .packet p0 | 1 => .send .initial 0 100 (shdr 0) (ackTo 0) | 2 => .flush 100
  | 3 => .packet p1 | 4 => .send .initial 1 100 (shdr 1) (ackTo 1) | 5 => .flush 100
  | 6 => .packet p2 | 7 => .send .initial 2 100 (shdr 2) (ackTo 2) | 8 => .flush 100
  | _ => .clock 1

noncomputable def ackOutput : Nat → List Effect
  | 0 => Classical.choose recv0 | 1 => sendOut s1 .initial 0 100 (shdr 0) (ackTo 0)
  | 2 => [.datagram 100 addr]
  | 3 => Classical.choose recv1 | 4 => sendOut s4 .initial 1 100 (shdr 1) (ackTo 1)
  | 5 => [.datagram 100 addr]
  | 6 => Classical.choose recv2 | 7 => sendOut s7 .initial 2 100 (shdr 2) (ackTo 2)
  | 8 => [.datagram 100 addr]
  | _ => clockOut s9 1

theorem clock9 : Step s9 (.clock 1) (clockOut s9 1) (ticked s9 1) :=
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
    change 0 < (ticked s9 1).now; simp [ticked])

/-- The step that meets it: step 1 sends `ACK 0`. -/
theorem ack_step_named :
    Meets (ackTrace.state 1) (.ack .initial 0) (ackTrace.event 1) (ackTrace.output 1) :=
  ⟨0, 100, shdr 0, ackTo 0, rfl, by simp [ackTrace, ackOutput, sendOut], .ack 0 0 0 [] none, by simp [ackTo],
    by simp [Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩

/-! ## The old send rule built a client Initial datagram it could never flush

Before `Step.send` had `padded`, the client of `QuicConnTrackedWitness` (it
holds only Initial keys) could send its ClientHello in a 100-byte Initial
packet. `small` is that state. `Step.flush` refuses it (RFC 9000 section
14.1), and no packet can join it: `onePerLevel` stops a second Initial packet
and the client has no other keys. Every premise of that send except `padded`
holds (`send_small_if_padded`), so the old rule took it; `padded` now refuses
it (`send_small_refused`). -/

/-- The client of `QuicConnTrackedWitness` sends its ClientHello in a
100-byte Initial packet. -/
def small : Machine := recordSend c1 .initial 0 100 (hdr 0) chFrames

theorem small_datagram : small.datagram =
    [{ space := .initial, bytes := 100, eliciting := true, pathResponse := false, challenges := [],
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
  rintro ⟨space, number, after, bytes, header, frames, _, keys, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, onePerLevel, _⟩
  cases space with
  | initial => obtain ⟨q, mem, sp⟩ := small_initial; exact onePerLevel q mem sp
  | handshake => simp only [small] at keys; wsimp at keys
  | application => simp only [small] at keys; wsimp at keys

/-- Every other premise of the 100-byte send holds: `padded` is the only one
that refuses it. -/
theorem send_small_if_padded (padded : FlushOk small ∨ Coalescable small) :
    Step c1 (.send .initial 0 100 (hdr 0) chFrames) (sendOut c1 .initial 0 100 (hdr 0) chFrames)
      small := by
  refine .send (after := 1) ?_ ?_ (.next (by wsimp) (by decide) (fun _ => rfl)) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => atMost_empty _ (by wsimp))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ padded
  all_goals wsimp

/-- RFC 9000 section 14.1: the current rule refuses the 100-byte send. -/
theorem send_small_refused : ¬ ∃ out t, Step c1 (.send .initial 0 100 (hdr 0) chFrames) out t := by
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
  · rintro ⟨space, number, bytes, header, frames, out, t, h, ok⟩
    cases h with
    | send _ keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ onePerLevel =>
        cases space with
        | initial => obtain ⟨q, mem, sp⟩ := small_initial; exact onePerLevel q mem sp
        | handshake => simp only [small] at keys; wsimp at keys
        | application => simp only [small] at keys; wsimp at keys
    | exhaust _ _ => exact ok.1 rfl
    | keysExhausted _ _ => exact ok.1 rfl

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

/-- Decision 1, part B: `c3` has used Initial 0, so its next number is 1. The
client may skip one number: Initial 2 is a step. -/
theorem skip_one_taken : ∃ out t, Step c3 (.send .initial 2 1200 (hdr 2) pingFrames) out t := by
  refine ⟨sendOut c3 .initial 2 1200 (hdr 2) pingFrames, recordSend c3 .initial 2 1200 (hdr 2) pingFrames, ?_⟩
  apply Step.send (after := 3) (padded := .inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
    (reserve := .next (by wsimp) (by decide) (fun h => by wsimp at h))
    (room := fun _ _ => AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 0))
      fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
        cases sp <;> by_cases k0 : k = 0 <;> wsimp at at_ ⊢ <;> simp_all))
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
end QuicConnSpec.DutiesWitness
