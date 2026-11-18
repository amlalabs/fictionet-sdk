import QuicConnEngineSpec

/-! # Loss recovery liveness (RFC 9002)

Spec done check 6 for the connection's loss recovery: under a fair network
that eventually delivers, every ack-eliciting packet the connection sent is
eventually acknowledged or declared lost (or its number space is discarded,
or the connection ends), and the information a lost packet carried is sent
again.

The assumptions are named and stated separately:

* `AckFair` (the network and the peer): if the connection keeps sending
  ack-eliciting packets in a number space, packets of that space numbered
  beyond any bound are eventually acknowledged. This is fair-loss delivery
  of infinitely many datagrams plus a responsive peer whose ACKs are also
  eventually delivered (RFC 9000 section 13.2.1 obliges the peer to
  acknowledge).
* `LossDetection` (the recovery neighbor, RFC 9002 section 6.1): a packet
  that meets the loss conditions is declared lost unless it is acknowledged
  first, its space is discarded or the connection ends. It extends
  `RecoveryContract.unignored` (section 7.4) to packets with no earlier
  acknowledged packet, which section 6.1's definition and the Appendix A.10
  algorithm cover.
* `ElicitingRecurs` (the PTO, RFC 9002 sections 6.2.1 and 6.2.4): while a
  packet stays outstanding and the connection live, ack-eliciting packets
  keep being sent in its space. Each expiry of the probe timeout owes such a
  probe (`Step.probe`, `ProbeDuty`).

Each is met by a concrete run (`quietRun`), and `packet_resolves` does not
assume its conclusion: the network gives an acknowledgment of a *later*
packet, and the loss rules turn that into a verdict on the outstanding one.
-/

namespace QuicConnSpec.Liveness

open QuicSpec

/-- An ack-eliciting packet the connection sent, neither acknowledged nor
declared lost. -/
def Outstanding (s : Machine) (space : Space) (number : Nat) (record : Sent) : Prop :=
  s.sent space number = some record ∧ record.acknowledged = false ∧ record.lost = false ∧
    record.frames.any Eliciting = true

/-- At step `m` the packet is acknowledged or declared lost (the recovery
neighbor's notification), already marked acknowledged, forgotten with its
discarded number space, or the connection is no longer live. -/
def PacketResolved (run : Run) (m : Nat) (space : Space) (number : Nat) : Prop :=
  run.event m = .acked space number ∨ run.event m = .lost space number ∨
    ((run.state m).sent space number).any (·.acknowledged) = true ∨
    (run.state m).sent space number = none ∨ ¬ Live (run.state m).phase

/-- RFC 9002 section 6.1: "A packet is declared lost if it meets all of the
following conditions": unacknowledged and in flight, sent before an
acknowledged packet, and past the packet or time threshold
(`LossAllowed`). The recovery neighbor declares such a packet lost, unless it
is acknowledged first, its space is discarded or the connection ends. -/
def LossDetection (run : Run) (estimates : Nat → Rtt) : Prop :=
  ∀ n space number record, (run.state n).sent space number = some record →
    LossAllowed (run.state n) (estimates n) space number record →
    ∃ m, n ≤ m ∧ PacketResolved run m space number

/-- The network fairness assumption: if from `start` on the connection keeps
transmitting ack-eliciting packets in `space`, then for every bound some
packet of that space numbered at or above it is eventually acknowledged by
the peer (`peerAcked`, set when its ACK frame is processed). -/
def AckFair (run : Run) (space : Space) : Prop :=
  ∀ start, (∀ cutoff, ∃ n number bytes header frames, max start cutoff ≤ n ∧
      Effect.transmit space number bytes header frames ∈ run.output n ∧ frames.any Eliciting = true) →
    ∀ bound, ∃ m later, start ≤ m ∧ bound ≤ later ∧ (run.state m).peerAcked space later = true

/-- RFC 9002 sections 6.2.1 and 6.2.4: while the packet stays outstanding in
a live connection, the probe timeout keeps ack-eliciting packets going out in
its space. -/
def ElicitingRecurs (run : Run) (space : Space) (start number : Nat) : Prop :=
  (∀ n, start ≤ n → (∃ record, Outstanding (run.state n) space number record) ∧
      Live (run.state n).phase) →
    ∀ cutoff, ∃ n number' bytes header frames, max start cutoff ≤ n ∧
      Effect.transmit space number' bytes header frames ∈ run.output n ∧ frames.any Eliciting = true

/-! ## The sent history -/

theorem frame_sent (h : FrameStep s p f out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ t.sent space k = none := by
  cases h with
  | ackConfirms =>
      by_cases same : space = .handshake
      · subst same; right; simp [discard]
      · left; simp [discard, setAt_other _ _ _ _ same]
  | handshakeDone =>
      by_cases same : space = .handshake
      · subst same; right; simp [discard]
      · left; simp [discard, setAt_other _ _ _ _ same]
  | _ => exact .inl rfl

theorem frames_sent (h : Frames s p fs (.ok out t)) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ t.sent space k = none := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact .inl rfl
  | stop => cases result; exact .inl rfl
  | cons _ frame _ ih =>
      cases result
      rcases ih rfl with same | gone
      · rw [same]; exact frame_sent frame space k
      · exact .inr gone
  | later => cases result
  | fail => cases result

theorem acknowledge_sent (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).sent = s.sent := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_sent (s : Machine) (record : Sent) : (lose s record).sent = s.sent := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem discard_sent (s : Machine) (space other : Space) (k : Nat) :
    (discard s space).sent other k = s.sent other k ∨ (discard s space).sent other k = none := by
  by_cases same : other = space
  · subst same; right; simp [discard]
  · left; simp [discard, setAt_other _ _ _ _ same]

theorem record_send_sent (s : Machine) (sp : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) (space : Space) (k : Nat) :
    (recordSend s sp number bytes header frames).sent space k = s.sent space k ∨
      (recordSend s sp number bytes header frames).sent space k = none ∨ (space = sp ∧ k = number) := by
  by_cases here : space = sp ∧ k = number
  · exact .inr (.inr here)
  · have inner : (if Tracked s frames = true then setAt s.sent sp (setAt (s.sent sp) number
        (some ⟨bytes, s.now, s.generation, s.pathEpoch, frames, false, false, header.address⟩))
        else s.sent) space k = s.sent space k := by
      split
      · by_cases sameSpace : space = sp
        · subst sameSpace
          have : k ≠ number := fun e => here ⟨rfl, e⟩
          simp [setAt_other _ _ _ _ this]
        · simp [setAt_other _ _ _ _ sameSpace]
      · rfl
    simp only [recordSend]
    split
    · by_cases initialSpace : space = .initial
      · subst initialSpace; right; left; simp [discard]
      · left; simp only [discard, setAt_other _ _ _ _ initialSpace]; exact inner
    · left; exact inner

theorem send_sent (h : Step s (.send sp number bytes header frames) out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ t.sent space k = none ∨ (space = sp ∧ k = number ∧ s.next sp ≤ k) := by
  cases h with
  | send _ _ reserve =>
      rcases record_send_sent s sp number bytes header frames space k with same | gone | ⟨rfl, rfl⟩
      · exact .inl same
      · exact .inr (.inl gone)
      · exact .inr (.inr ⟨rfl, rfl, (reserve_strict reserve).2.1⟩)
  | exhaust => exact .inl rfl
  | keysExhausted => exact .inl rfl

theorem acked_sent (h : Step s (.acked sp number) out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ (space = sp ∧ k = number) := by
  cases h
  rw [acknowledge_sent]
  by_cases here : space = sp ∧ k = number
  · exact .inr here
  · left
    by_cases sameSpace : space = sp
    · subst sameSpace
      have : k ≠ number := fun e => here ⟨rfl, e⟩
      simp [setAt_other _ _ _ _ this]
    · simp [setAt_other _ _ _ _ sameSpace]

theorem lost_sent (h : Step s (.lost sp number) out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ (space = sp ∧ k = number) := by
  cases h
  rw [lose_sent]
  by_cases here : space = sp ∧ k = number
  · exact .inr here
  · left
    by_cases sameSpace : space = sp
    · subst sameSpace
      have : k ≠ number := fun e => here ⟨rfl, e⟩
      simp [setAt_other _ _ _ _ this]
    · simp [setAt_other _ _ _ _ sameSpace]

theorem apply_generation_sent (s : Machine) (p : Packet) : (applyGeneration s p).sent = s.sent := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

/-- RFC 9000 section 12.3 and RFC 9002 section 6.4: in one step a sent record
stays as it was, is forgotten (its space discarded or reset by a Retry),
changes only at the recovery neighbor's acknowledgment or loss notification
for it, or is the new packet the step sends, numbered at or above the
counter. -/
theorem step_sent (h : Step s event out t) (space : Space) (k : Nat) :
    t.sent space k = s.sent space k ∨ t.sent space k = none ∨
      event = .acked space k ∨ event = .lost space k ∨
      ((∃ bytes header frames, event = .send space k bytes header frames) ∧ s.next space ≤ k) := by
  by_cases isSend : ∃ sp number bytes header frames, event = .send sp number bytes header frames
  · obtain ⟨sp, number, bytes, header, frames, rfl⟩ := isSend
    rcases send_sent h space k with same | gone | ⟨rfl, rfl, bound⟩
    · exact .inl same
    · exact .inr (.inl gone)
    · exact .inr (.inr (.inr (.inr ⟨⟨bytes, header, frames, rfl⟩, bound⟩)))
  by_cases isAcked : ∃ sp number, event = .acked sp number
  · obtain ⟨sp, number, rfl⟩ := isAcked
    rcases acked_sent h space k with same | ⟨rfl, rfl⟩
    · exact .inl same
    · exact .inr (.inr (.inl rfl))
  by_cases isLost : ∃ sp number, event = .lost sp number
  · obtain ⟨sp, number, rfl⟩ := isLost
    rcases lost_sent h space k with same | ⟨rfl, rfl⟩
    · exact .inl same
    · exact .inr (.inr (.inr (.inl rfl)))
  cases h with
  | send => exact (isSend ⟨_, _, _, _, _, rfl⟩).elim
  | exhaust => exact (isSend ⟨_, _, _, _, _, rfl⟩).elim
  | keysExhausted => exact (isSend ⟨_, _, _, _, _, rfl⟩).elim
  | acked => exact (isAcked ⟨_, _, rfl⟩).elim
  | lost => exact (isLost ⟨_, _, rfl⟩).elim
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      have inner := frames_sent frames space k
      rw [apply_generation_sent] at inner
      simp only [creditNew, observePath]
      split
      · rcases discard_sent (recordReceive _ _ _) .initial space k with same | gone
        · rw [same]
          rcases inner with old | gone'
          · exact .inl old
          · exact .inr (.inl gone')
        · exact .inr (.inl gone)
      · rcases inner with old | gone'
        · exact .inl old
        · exact .inr (.inl gone')
  | completeServer =>
      rcases discard_sent _ .handshake space k with same | gone
      · exact .inl same
      · exact .inr (.inl gone)
  | retry =>
      by_cases initialSpace : space = .initial
      · subst initialSpace; right; left; simp
      · left; simp [setAt_other _ _ _ _ initialSpace]
  | _ => exact .inl rfl

theorem acked_inv (h : Step s (.acked sp number) out t) : ∃ r, s.sent sp number = some r := by
  cases h with
  | acked _ sent => exact ⟨_, sent⟩

theorem lost_inv (h : Step s (.lost sp number) out t) : ∃ r, s.sent sp number = some r := by
  cases h with
  | lost _ sent => exact ⟨_, sent⟩

theorem send_below (h : Step s (.send sp number bytes header frames) out t)
    (below : ∀ k, (s.sent sp k).isSome = true → k < s.next sp)
    (has : (t.sent sp number).isSome = true) : number < t.next sp := by
  cases h with
  | send => rw [record_send_next, setAt_same]; exact Nat.lt_succ_self _
  | exhaust => exact below number has
  | keysExhausted => exact below number has

/-- RFC 9000 section 12.3: every sent record is numbered below the space's
counter, in every state of a run. -/
theorem run_sent_below (run : Run) :
    ∀ n space k, ((run.state n).sent space k).isSome = true → k < (run.state n).next space := by
  intro n
  induction n with
  | zero =>
      intro space k h
      obtain ⟨role, aead, config, localId, original, peer, token, address, validated, _, start⟩ :=
        run.start
      rw [start] at h
      simp [initial] at h
  | succ n ih =>
      intro space k h
      rcases run.valid n with step | ⟨_, same, _empty⟩
      · have grow := step_numbers step space
        have st := step
        rcases step_sent step space k with old | gone | acked | lost | ⟨⟨bytes, header, frames, event⟩, _⟩
        · rw [old] at h; exact Nat.lt_of_lt_of_le (ih space k h) grow
        · rw [gone] at h; cases h
        · rw [acked] at st
          obtain ⟨r, hr⟩ := acked_inv st
          exact Nat.lt_of_lt_of_le (ih space k (by rw [hr]; rfl)) grow
        · rw [lost] at st
          obtain ⟨r, hr⟩ := lost_inv st
          exact Nat.lt_of_lt_of_le (ih space k (by rw [hr]; rfl)) grow
        · rw [event] at st
          exact send_below st (ih space) h
      · rw [same] at h ⊢; exact ih space k h

theorem eliciting_in_flight {frames : List Frame} (h : frames.any Eliciting = true) : InFlight frames := by
  unfold InFlight CountsInFlight
  obtain ⟨f, mem, e⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨f, mem, by simp [e]⟩

/-! ## Every outstanding packet is resolved -/

/-- RFC 9002 sections 6.1, 6.2 and 7.4 under network fairness: an
ack-eliciting packet outstanding at `start` is eventually acknowledged,
declared lost, forgotten with its discarded space, or the connection stops
being live. The network gives an acknowledgment of a packet sent at least
three numbers later (`AckFair`, fed by the PTO's sends, `ElicitingRecurs`),
and the packet threshold of section 6.1.1 then makes the outstanding packet
lost (`LossDetection`). -/
theorem packet_resolves (run : Run) (estimates : Nat → Rtt) (detect : LossDetection run estimates)
    (fair : AckFair run space) (recurs : ElicitingRecurs run space start number)
    (outstanding : Outstanding (run.state start) space number record) :
    ∃ m, start ≤ m ∧ PacketResolved run m space number := by
  classical
  apply Classical.byContradiction
  intro never
  have unresolved : ∀ m, start ≤ m → ¬ PacketResolved run m space number :=
    fun m order resolved => never ⟨m, order, resolved⟩
  have live : ∀ m, start ≤ m → Live (run.state m).phase := by
    intro m order
    apply Classical.byContradiction
    intro dead
    exact unresolved m order (.inr (.inr (.inr (.inr dead))))
  have kept : ∀ m, start ≤ m → (run.state m).sent space number = some record := by
    intro m order
    induction m with
    | zero =>
        have : start = 0 := by omega
        subst this
        exact outstanding.1
    | succ m ih =>
        by_cases first : start = m + 1
        · subst first; exact outstanding.1
        have order' : start ≤ m := by omega
        have step : Step (run.state m) (run.event m) (run.output m) (run.state (m + 1)) := by
          rcases run.valid m with step | ⟨closed, _same, _empty⟩
          · exact step
          · have := live m order'; simp [Live, closed] at this
        rcases step_sent step space number with same | gone | acked | lost | ⟨_, bound⟩
        · rw [same]; exact ih order'
        · exact (unresolved (m + 1) order (.inr (.inr (.inr (.inl gone))))).elim
        · exact (unresolved m order' (.inl acked)).elim
        · exact (unresolved m order' (.inr (.inl lost))).elim
        · have below := run_sent_below run m space number (by rw [ih order']; rfl)
          omega
  have sends := recurs (fun n order => ⟨⟨record, kept n order, outstanding.2⟩, live n order⟩)
  obtain ⟨m, later, order, big, ackedLater⟩ := fair start sends (number + 3)
  have lossOk : LossAllowed (run.state m) (estimates m) space number record :=
    ⟨outstanding.2.1, outstanding.2.2.1, eliciting_in_flight outstanding.2.2.2,
      later, by omega, ackedLater, .inl big⟩
  obtain ⟨m', order', resolved⟩ := detect m space number record (kept m order) lossOk
  exact unresolved m' (by omega) resolved

/-! ## What a lost packet carried is sent again -/

/-- RFC 9000 section 13.3 and RFC 9002 section 6.4: a loss notification for
a packet of the current congestion epoch is fed back to the stream engine,
which owns retransmission of STREAM and flow control frames (quic-streams,
`QuicStreamsRetransmission`). -/
theorem lost_feedback (h : Step s (.lost space number) out t) (sent : s.sent space number = some record)
    (current : record.epoch = s.pathEpoch) : Effect.feedback space number false ∈ out := by
  cases h with
  | lost _ sent' =>
      rw [sent] at sent'
      cases sent'
      simp [current]

/-- RFC 9000 section 13.3: "The HANDSHAKE_DONE frame MUST be retransmitted
until it is acknowledged." Losing a packet that carried it makes it pending
again, unless an earlier copy was acknowledged. -/
theorem lost_done_pending (h : Step s (.lost space number) out t) (sent : s.sent space number = some record)
    (carried : Frame.handshakeDone ∈ record.frames) (unacked : Frame.handshakeDone ∉ s.controlAcked) :
    t.donePending = true := by
  cases h with
  | lost _ sent' =>
      rw [sent] at sent'
      cases sent'
      unfold lose
      generalize record.frames = frames at carried
      have controlSame : ∀ (x : Machine) (fs : List Frame),
          (fs.foldl loseFrame x).controlAcked = x.controlAcked := by
        intro x fs
        induction fs generalizing x with
        | nil => rfl
        | cons f fs ih =>
            have h := ih (loseFrame x f)
            cases f <;> simpa [List.foldl_cons, loseFrame] using h
      have keep : ∀ (x : Machine) (fs : List Frame), Frame.handshakeDone ∉ x.controlAcked →
          (x.donePending = true ∨ Frame.handshakeDone ∈ fs) → (fs.foldl loseFrame x).donePending = true := by
        intro x fs notAcked pending
        induction fs generalizing x with
        | nil =>
            rcases pending with done | mem
            · exact done
            · cases mem
        | cons f fs ih =>
            simp only [List.foldl_cons]
            apply ih
            · cases f <;> simpa [loseFrame] using notAcked
            · rcases pending with done | mem
              · left; cases f <;> simp_all [loseFrame]
              · rcases List.mem_cons.mp mem with here | there
                · left; subst here; simp [loseFrame, notAcked]
                · right; exact there
      exact keep _ frames unacked (.inr carried)

/-- RFC 9000 section 13.3: "Data sent in CRYPTO frames is retransmitted ...
until all data has been acknowledged." A CRYPTO byte that stays
unacknowledged keeps being sent again, whatever losses occur, while the
connection keeps getting send opportunities (`SendFair`); the engine's
`CryptoDuty` is the obligation that does it. -/
theorem crypto_retransmitted (run : Run) (duties : EngineDuties run) (opportunities : SendFair run)
    (queued : offset < (run.state start).sendOffset space)
    (unresolved : ∀ n, start ≤ n → ¬ Resolved (run.state n) space offset) :
    ∀ cutoff, ∃ n number bytes header frames, max start cutoff ≤ n ∧
      Effect.transmit space number bytes header frames ∈ run.output n ∧ CarriesByte frames offset :=
  duties.crypto start space offset queued unresolved (opportunities start space offset unresolved)

/-! ## The assumptions are met -/

/-- A client that is started and only ever buffers: it sends nothing, so
every assumption holds of it. -/
def quietStart : Machine :=
  initial .client .aes128Gcm
    { maxIdleTimeout := 0, maxAckDelay := 25, activeIdLimit := 2, protocols := [],
      largeConfidentiality := false, smallPackets := false }
    [] (List.replicate 8 1) (List.replicate 8 1) [] ⟨[192, 0, 2, 1], 443⟩ false

def quietRun : Run where
  state := fun _ => quietStart
  event := fun _ => .buffer
  output := fun _ => []
  start := ⟨.client, .aes128Gcm, _, [], List.replicate 8 1, List.replicate 8 1, [],
    ⟨[192, 0, 2, 1], 443⟩, false,
    ⟨by simp [InitialChoice], by simp [LocalValid, KnownVersion], fun _ => by simp⟩, rfl⟩
  valid := fun _ => .inl (.buffer (by simp [quietStart, initial]))

example (space : Space) : AckFair quietRun space := by
  intro start sends bound
  obtain ⟨n, number, bytes, header, frames, _, mem, _⟩ := sends 0
  simp [quietRun] at mem

example (estimates : Nat → Rtt) : LossDetection quietRun estimates := by
  intro n space number record sent _
  simp [quietRun, quietStart, initial] at sent

example (space : Space) (start number : Nat) : ElicitingRecurs quietRun space start number := by
  intro outstanding
  obtain ⟨⟨record, sent, _⟩, _⟩ := outstanding start (Nat.le_refl _)
  simp [quietRun, quietStart, initial] at sent

#print axioms step_sent
#print axioms run_sent_below
#print axioms packet_resolves
#print axioms lost_feedback
#print axioms lost_done_pending
#print axioms crypto_retransmitted

end QuicConnSpec.Liveness
