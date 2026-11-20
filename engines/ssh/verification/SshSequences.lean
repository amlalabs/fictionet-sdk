import SshCapacity

/-! # No two stamped packets share keys and a sequence number

RFC 4251 section 9.3.3: "peers MUST rekey before a wrap of the sequence
numbers". RFC 4253 section 6.4 lets the sequence number wrap after 2^32
packets and never resets it, and strict KEX (draft-miller-sshm-strict-kex-01
section 3.3) resets it to zero at every NEWKEYS; either way a number may come
round again only under
other keys. The engine counts the packets stamped under its current sending
keys (`State.sentUnderKeys`) and stamps only while the count is below
`packetLimit` = 2^32: the flushes stop when only the last number is left
(`keysSpent`, `EngineStep.transportKeysSpent`, `EngineStep.serviceKeysSpent`),
that number carries the farewell DISCONNECT, and `disconnect` stamps nothing
once the count is at the limit.

This file proves the consequence for every run from `initial`: no two packets
the adapter drains carry the same epoch and sequence number
(`run_stamps_distinct`).

* `Stamped s t`: from `s` to `t` the output queue gains only packets that
  `emit` stamps while the count is below the limit, or loses entries; the
  counters move only by `emit` and by our NEWKEYS (the epoch moves up by one
  and the count restarts at zero; under strict KEX the sequence restarts at
  zero too).
* `stamped_*`: every helper the engine steps use is `Stamped`, and so is every
  engine step but the drain of the output queue (`step_stamped`).
* `Fresh H s`: the packets drained so far (`H`) and those still queued are
  pairwise apart, and each is of an older epoch or of the current one at a
  sequence number the current count has passed. `Fresh` holds at `initial`
  and every transition keeps it, a drain moving the drained packet into `H`
  (`transition_fresh`). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SshSpec.Sequences

open Ssh SshSpec

/-- The packets of an output queue, in order. -/
def stamps (os : List TransportOutput) : List Packet :=
  os.filterMap fun o => match o with
    | .packet p => some p
    | _ => none

@[simp] theorem stamps_nil : stamps [] = [] := rfl

@[simp] theorem stamps_append (a b : List TransportOutput) :
    stamps (a ++ b) = stamps a ++ stamps b :=
  List.filterMap_append

@[simp] theorem stamps_packet (p : Packet) (os : List TransportOutput) :
    stamps (.packet p :: os) = p :: stamps os := rfl

@[simp] theorem stamps_close (os : List TransportOutput) : stamps (.close :: os) = stamps os := rfl

@[simp] theorem stamps_identification (v : Identification) (os : List TransportOutput) :
    stamps (.identification v :: os) = stamps os := rfl

@[simp] theorem stamps_preamble (text : Bytes) (os : List TransportOutput) :
    stamps (.preamble text :: os) = stamps os := rfl

/-! ## How a step may change the wire -/

/-- From `s` to `t` the output queue only loses entries or gains packets that
`emit` stamps below the limit, and the counters move only with them or with
our NEWKEYS. -/
inductive Stamped : State → State → Prop where
  | keep (s t : State) (out : (stamps t.output).Sublist (stamps s.output))
      (seq : t.sendSequence = s.sendSequence) (epoch : t.sendEpoch = s.sendEpoch)
      (count : t.sentUnderKeys = s.sentUnderKeys) : Stamped s t
  | emit (s : State) (m : Message) (below : s.sentUnderKeys < packetLimit) :
      Stamped s (emit s m)
  | rekey (s t : State) (out : t.output = s.output)
      (epoch : t.sendEpoch = s.sendEpoch + 1) (count : t.sentUnderKeys = 0) : Stamped s t
  | trans (s u t : State) : Stamped s u → Stamped u t → Stamped s t

theorem Stamped.refl (s : State) : Stamped s s := .keep s s (List.Sublist.refl _) rfl rfl rfl

theorem Stamped.then {s u t : State} (a : Stamped s u) (b : Stamped u t) : Stamped s t :=
  .trans s u t a b

/-- Field updates that leave the wire alone, then a helper. -/
theorem Stamped.pre {s u t : State} (h : Stamped u t) (out : u.output = s.output)
    (seq : u.sendSequence = s.sendSequence) (epoch : u.sendEpoch = s.sendEpoch)
    (count : u.sentUnderKeys = s.sentUnderKeys) : Stamped s t :=
  (Stamped.keep s u (by rw [out]) seq epoch count).then h

/-- A state written as field updates that leave the wire alone. -/
macro "keep_wire" : tactic =>
  `(tactic| exact Stamped.keep _ _ (List.Sublist.refl _) rfl rfl rfl)

theorem stamped_stop (s : State) (r : UInt32) : Stamped s (stop s r) :=
  .keep _ _ (by simp [stop]) rfl rfl rfl

/-- RFC 4251 section 9.3.3: the farewell is stamped only below the limit. -/
theorem stamped_disconnect (s : State) (r : UInt32) : Stamped s (disconnect s r) := by
  unfold disconnect
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Stamped.emit s _ h.2).then (stamped_stop _ _)
  · exact stamped_stop _ _

theorem below_of_fresh {s : State} (h : keysSpent s = false) : s.sentUnderKeys < packetLimit := by
  have h' : ¬ (packetLimit ≤ s.sentUnderKeys + 1) := by
    intro le
    have spent : keysSpent s = true := by unfold keysSpent; exact decide_eq_true le
    rw [h] at spent
    cases spent
  omega

/-- The same, checked only by unfolding reducible definitions, so that a
helper call is never unfolded in search of a match. -/
macro "keep_fast" : tactic =>
  `(tactic| with_reducible exact Stamped.keep _ _ (List.Sublist.refl _) rfl rfl rfl)

/-- A helper `h` applied to field updates that leave the wire alone. -/
macro "after_fields " h:term : tactic =>
  `(tactic| with_reducible exact ($h).pre rfl rfl rfl rfl)

/-- One step of a helper proof: a leaf, or a split. -/
macro "stamp_step" : tactic => `(tactic| first
  | keep_fast
  | after_fields (stamped_disconnect _ _)
  | after_fields (stamped_stop _ _)
  | split
  | (dsimp only; done))

/-- What `stamp_step` leaves: states written as field updates of `putChannel`
and the like, checked by unfolding. -/
macro "stamp_rest" : tactic => `(tactic| all_goals keep_wire)

theorem stamped_beginExchange (c : Config) (s : State) : Stamped s (beginExchange c s) := by
  keep_wire

theorem stamped_putChannel (s : State) (ch : Channel) : Stamped s (putChannel s ch) := by
  keep_wire

theorem stamped_finishExchange (s : State) : Stamped s (finishExchange s) := by
  unfold finishExchange
  repeat' stamp_step
  stamp_rest

theorem stamped_receiveDh (c : Config) (s : State) (e : Int) : Stamped s (receiveDh c s e) := by
  unfold receiveDh
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_receiveKexinit (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    Stamped s (receiveKexinit c s k payload) := by
  have first : Stamped s (if s.exchange.isNone then beginExchange c s else s) := by
    split
    · keep_wire
    · exact Stamped.refl s
  unfold receiveKexinit
  try dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at first ⊢
  -- Strict KEX: the markers of the first KEXINITs leave the wire alone.
  have second : Stamped u (firstKexinitRefused u k).2 := by
    unfold firstKexinitRefused firstKexinit
    split
    · exact Stamped.refl _
    · dsimp only
      split <;> split <;> keep_wire
  generalize firstKexinitRefused u k = f at second ⊢
  obtain ⟨r, v⟩ := f
  refine first.then (second.then ?_)
  dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_receiveNewkeys (s : State) : Stamped s (receiveNewkeys s) := by
  unfold receiveNewkeys
  repeat' first
    | after_fields (stamped_finishExchange _)
    | stamp_step
  stamp_rest

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

/-- One received message's handler. -/
macro "receive_leaf" : tactic => `(tactic| first
  | keep_wire
  | after_fields (stamped_stop _ _)
  | after_fields (stamped_receiveKexinit _ _ _ _)
  | after_fields (stamped_receiveDh _ _ _)
  | after_fields (stamped_receiveNewkeys _)
  | (split <;> keep_wire))

theorem stamped_receiveMessage (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : Stamped s (receiveMessage c s p seq e) := by
  unfold receiveMessage
  cases p.message <;> dsimp only
  all_goals receive_leaf

theorem stamped_rekeyOnReceipt (c : Config) (s : State) : Stamped s (rekeyOnReceipt c s) := by
  unfold rekeyOnReceipt
  split
  · exact stamped_beginExchange _ _
  · exact Stamped.refl _

theorem stamped_receive (c : Config) (s : State) (p : Received) :
    Stamped s (SshSpec.receive c s p) := by
  unfold SshSpec.receive
  refine Stamped.then ?_ (stamped_rekeyOnReceipt _ _)
  apply receivePacket_cases c s p (Stamped s)
  · exact (stamped_disconnect _ _).pre rfl rfl rfl rfl
  · intro x _ _; keep_wire
  · exact (stamped_receiveMessage _ _ _ _ _).pre rfl rfl rfl rfl

end

/-- RFC 4253 section 7.3: our NEWKEYS moves the epoch up and restarts the count. -/
theorem stamped_sentEffects (c : Config) (s : State) (m : Message) :
    Stamped s (sentEffects c s m) := by
  cases m <;> simp only [sentEffects]
  all_goals repeat' first
    | after_fields (stamped_receiveDh _ _ _)
    | (refine Stamped.then ?_ (stamped_finishExchange _)
       exact Stamped.rekey _ _ rfl rfl rfl)
    | after_fields (stamped_putChannel _ _)
    | stamp_step
  stamp_rest

theorem stamped_tick (c : Config) (s : State) (elapsed : Nat) : Stamped s (tick c s elapsed) := by
  unfold tick
  try dsimp only
  repeat' first
    | after_fields (stamped_beginExchange _ _)
    | stamp_step
  stamp_rest

theorem stamped_transmitted (c : Config) (s : State) (epoch bytes : Nat) :
    Stamped s (transmitted c s epoch bytes) := by
  unfold transmitted
  try dsimp only
  repeat' first
    | after_fields (stamped_beginExchange _ _)
    | stamp_step
  stamp_rest

/-! ## The connection protocol's helpers -/

theorem stamped_applyRequest (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    Stamped s (applyRequest c s ch r) := by
  cases r <;> dsimp only [applyRequest] <;> keep_wire

theorem stamped_closeChannel (s : State) (ch : Channel) : Stamped s (closeChannel s ch) := by
  unfold closeChannel
  try dsimp only
  keep_wire

theorem stamped_receiveClose (s : State) (ch : Channel) : Stamped s (receiveClose s ch) := by
  unfold receiveClose
  try dsimp only
  after_fields (stamped_closeChannel _ _)

theorem stamped_receiveData (s : State) (ch : Channel) (kind : Option UInt32) (data : Bytes) :
    Stamped s (receiveData s ch kind data) := by
  unfold receiveData
  try dsimp only
  repeat' first
    | after_fields (stamped_putChannel _ _)
    | stamp_step
  stamp_rest

theorem stamped_queueChannelRequest (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (request : ChanReq) : Stamped s (queueChannelRequest c s ch reply request) := by
  unfold queueChannelRequest
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_receiveRequestReply (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    Stamped s (receiveRequestReply c s ch accepted) := by
  unfold receiveRequestReply
  try dsimp only
  repeat' first
    | after_fields (stamped_applyRequest _ _ _ _)
    | after_fields (stamped_putChannel _ _)
    | stamp_step
  stamp_rest

theorem stamped_receiveChannel (c : Config) (s : State) (ch : Channel) (m : Message) :
    Stamped s (receiveChannel c s ch m) := by
  unfold receiveChannel
  try dsimp only
  repeat' first
    | after_fields (stamped_receiveData _ _ _ _)
    | after_fields (stamped_receiveClose _ _)
    | after_fields (stamped_applyRequest _ _ _ _)
    | after_fields (stamped_queueChannelRequest _ _ _ _ _)
    | after_fields (stamped_receiveRequestReply _ _ _ _)
    | after_fields (stamped_putChannel _ _)
    | stamp_step
  stamp_rest

theorem stamped_queueGlobal (c : Config) (s : State) (reply : Bool) (request : GlobalReq) :
    Stamped s (queueGlobal c s reply request) := by
  unfold queueGlobal
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_receiveGlobalReply (c : Config) (s : State) (success : Bool) (data : Bytes) :
    Stamped s (receiveGlobalReply c s success data) := by
  unfold receiveGlobalReply
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_receiveOpen (c : Config) (s : State) (peer window maxPacket : UInt32)
    (kind : ChanType) : Stamped s (receiveOpen c s peer window maxPacket kind) := by
  unfold receiveOpen
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_receiveConfirmation (c : Config) (s : State)
    (localId peer window maxPacket : UInt32) (data : Bytes) :
    Stamped s (receiveConfirmation c s localId peer window maxPacket data) := by
  unfold receiveConfirmation
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_receiveOpenFailure (s : State) (localId reason : UInt32) :
    Stamped s (receiveOpenFailure s localId reason) := by
  unfold receiveOpenFailure
  repeat' stamp_step
  stamp_rest

theorem stamped_connectionMessage (c : Config) (s : State) (m : Message) :
    Stamped s (connectionMessage c s m) := by
  unfold connectionMessage
  repeat' first
    | with_reducible exact stamped_queueGlobal _ _ _ _
    | with_reducible exact stamped_receiveGlobalReply _ _ _ _
    | with_reducible exact stamped_receiveOpen _ _ _ _ _ _
    | with_reducible exact stamped_receiveConfirmation _ _ _ _ _ _ _
    | with_reducible exact stamped_receiveOpenFailure _ _ _
    | with_reducible exact stamped_receiveChannel _ _ _ _
    | stamp_step

/-! ## Authentication -/

theorem stamped_authReply (s : State) (m : Message) (continuation : Bool) :
    Stamped s (authReply s m continuation) := by
  keep_wire

theorem stamped_authResult (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    Stamped s (authResult c s method ok) := by
  unfold authResult authReply
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_authenticate (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) :
    Stamped s (authenticate c s user service m) := by
  unfold authenticate
  try dsimp only
  repeat' first
    | after_fields (stamped_authResult _ _ _ _)
    | after_fields (stamped_authReply _ _ _)
    | stamp_step

theorem stamped_process (c : Config) (s : State) : Stamped s (process c s) := by
  unfold process
  try dsimp only
  repeat' first
    | after_fields (stamped_authenticate _ _ _ _ _)
    | after_fields (stamped_connectionMessage _ _ _)
    | stamp_step

/-! ## Application commands -/

theorem stamped_forwardResult (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : Stamped s (forwardResult c s q accepted allocated).1 := by
  unfold forwardResult
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_answerGlobal (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    Stamped s (answerGlobal c s accepted allocated) := by
  unfold answerGlobal
  split
  · exact Stamped.refl s
  · rename_i q tail _
    have first := stamped_forwardResult c { s with globalIn := tail } q accepted allocated
    obtain ⟨⟨t, ok, data⟩, h⟩ : ∃ r, forwardResult c { s with globalIn := tail } q accepted
        allocated = r := ⟨_, rfl⟩
    rw [h] at first ⊢
    have k : Stamped s { s with globalIn := tail } := by keep_wire
    exact (k.then first).then (by keep_wire)

theorem stamped_answerRequest (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    Stamped s (answerRequest c s ch accepted) := by
  unfold answerRequest
  try dsimp only
  split
  · exact Stamped.refl s
  · rename_i q _ _
    obtain ⟨want, r⟩ := q
    split <;> cases r <;> dsimp only [applyRequest] <;> keep_wire

theorem stamped_answerOpen (c : Config) (s : State) (o : Opening) (accepted : Bool)
    (reason : UInt32) : Stamped s (answerOpen c s o accepted reason) := by
  unfold answerOpen
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_openLocal (c : Config) (s : State) (id : UInt32) (kind : ChanType) :
    Stamped s (openLocal c s id kind) := by
  unfold openLocal
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_localRequest (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (r : ChanReq) : Stamped s (localRequest c s ch reply r) := by
  unfold localRequest
  try dsimp only
  repeat' stamp_step
  stamp_rest

theorem stamped_readData (s : State) (ch : Channel) (n : Nat) : Stamped s (readData s ch n) := by
  unfold readData
  try dsimp only
  repeat' stamp_step
  stamp_rest

/-! ## Every step -/

/-- RFC 4251 section 9.3.3: every engine step but the drain of the output
queue is `Stamped`. A flush stamps only when more than the last sequence
number is left (`fresh`). -/
theorem step_stamped {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    (other : i ≠ .drainTransport) : Stamped s t := by
  cases step
  case identify => exact .keep _ _ (by simp) rfl rfl rfl
  case preamble => exact .keep _ _ (by simp) rfl rfl rfl
  case receive => exact stamped_receive _ _ _
  case transportLost => exact .keep _ _ (by simp [stop]) rfl rfl rfl
  case transportLostClosed => exact .keep _ _ (by simp) rfl rfl rfl
  case process => exact stamped_process _ _
  case flushTransport m tail _ _ _ _ head fresh _ _ _ =>
    have e : flushTransport c s = sentEffects c (emit { s with transportReady := tail } m) m := by
      simp only [flushTransport, head]
    rw [e]
    have k : Stamped s { s with transportReady := tail } := by keep_wire
    exact (k.then (Stamped.emit { s with transportReady := tail } m (below_of_fresh fresh))).then
      (stamped_sentEffects _ _ _)
  case flushService m tail _ _ _ _ head fresh _ _ _ =>
    have e : flushService c s = sentEffects c (emit { s with ready := tail } m) m := by
      simp only [flushService, head]
    rw [e]
    have k : Stamped s { s with ready := tail } := by keep_wire
    exact (k.then (Stamped.emit { s with ready := tail } m (below_of_fresh fresh))).then
      (stamped_sentEffects _ _ _)
  case splitData peer bytes tail kind _ _ _ _ _ fresh _ _ _ _ _ =>
    have k : Stamped s
        { s with ready := dataMsg peer kind (bytes.drop (splitCut c s.sendMaterial)) :: tail } := by
      keep_wire
    exact k.then (Stamped.emit _ _ (below_of_fresh fresh))
  case transmitted => exact stamped_transmitted _ _ _ _
  case tick => exact stamped_tick _ _ _
  case answerOpen => exact stamped_answerOpen _ _ _ _ _
  case answerGlobal => exact stamped_answerGlobal _ _ _ _
  case answerRequest => exact stamped_answerRequest _ _ _ _
  case openLocal => exact stamped_openLocal _ _ _ _
  case channelRequest => exact stamped_localRequest _ _ _ _ _
  case sendData => unfold sendData; keep_wire
  case closeChannel => exact stamped_closeChannel _ _
  case closeAfterExit => exact stamped_closeChannel _ _
  case read => exact stamped_readData _ _ _
  case programExit => unfold reportExit; keep_wire
  case drainTransport => exact absurd rfl other
  case excessError => after_fields (stamped_disconnect _ _)
  all_goals first
    | with_reducible exact stamped_disconnect _ _
    | keep_wire

/-- Every step only moves the epoch up, and within an epoch only moves the
count up. -/
theorem stamped_mono {s t : State} (h : Stamped s t) :
    s.sendEpoch < t.sendEpoch ∨ (t.sendEpoch = s.sendEpoch ∧ s.sentUnderKeys ≤ t.sentUnderKeys) := by
  induction h with
  | keep s t _ _ epoch count => exact Or.inr ⟨epoch, by omega⟩
  | emit s m _ => exact Or.inr ⟨rfl, by show s.sentUnderKeys ≤ s.sentUnderKeys + 1; omega⟩
  | rekey s t _ epoch _ => exact Or.inl (by omega)
  | trans s u t _ _ ih1 ih2 =>
    rcases ih1 with a | ⟨a, b⟩ <;> rcases ih2 with c | ⟨d, e⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩

/-! ## The invariant -/

/-- A packet is of an older epoch than `s`, or of the current one at a
sequence number `j` packets before the next, with `j` at most the count. -/
def Older (s : State) (p : Packet) : Prop :=
  p.epoch < s.sendEpoch ∨ (p.epoch = s.sendEpoch ∧
    ∃ j, 1 ≤ j ∧ j ≤ s.sentUnderKeys ∧ (p.sequence.toNat + j) % 4294967296 = s.sendSequence.toNat)

/-- Two packets differ in epoch or in sequence number. -/
def Apart (p q : Packet) : Prop := ¬ (p.epoch = q.epoch ∧ p.sequence = q.sequence)

/-- The packets drained so far (`H`) and those still queued in `s`. -/
structure Fresh (H : List Packet) (s : State) : Prop where
  bound : s.sentUnderKeys ≤ packetLimit
  older : ∀ p ∈ H ++ stamps s.output, Older s p
  apart : (H ++ stamps s.output).Pairwise Apart

theorem fresh_initial (c : Config) : Fresh [] (initial c) :=
  ⟨by simp [initial, packetLimit], by simp [initial], by simp [initial]⟩

theorem toNat_succ (x : UInt32) : (x + 1).toNat = (x.toNat + 1) % 4294967296 := by
  rw [UInt32.toNat_add]
  rfl

theorem stamped_fresh {s t : State} (h : Stamped s t) : ∀ H, Fresh H s → Fresh H t := by
  induction h with
  | keep s t out seq epoch count =>
    intro H f
    refine ⟨by rw [count]; exact f.bound, ?_, f.apart.sublist (List.Sublist.append_left out H)⟩
    intro p mem
    have mem' : p ∈ H ++ stamps s.output := by
      rcases List.mem_append.mp mem with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (out.subset h)
    have := f.older p mem'
    unfold Older at this ⊢
    rw [seq, epoch, count]
    exact this
  | emit s m below =>
    intro H f
    obtain ⟨bound, older, apart⟩ := f
    have hs : stamps (SshSpec.emit s m).output =
        stamps s.output ++ [⟨m, s.sendSequence, s.sendEpoch, s.sendMaterial⟩] := by
      simp [SshSpec.emit]
    have lim : packetLimit = 4294967296 := rfl
    refine ⟨?_, ?_, ?_⟩
    · show s.sentUnderKeys + 1 ≤ packetLimit
      omega
    · intro p mem
      rw [hs, ← List.append_assoc] at mem
      rcases List.mem_append.mp mem with old | new
      · rcases older p old with lt | ⟨eq, j, j1, jk, hj⟩
        · exact Or.inl lt
        · refine Or.inr ⟨eq, j + 1, by omega, by show j + 1 ≤ s.sentUnderKeys + 1; omega, ?_⟩
          show (p.sequence.toNat + (j + 1)) % 4294967296 = (s.sendSequence + 1).toNat
          rw [toNat_succ, ← hj]
          omega
      · simp only [List.mem_singleton] at new
        subst new
        refine Or.inr ⟨rfl, 1, Nat.le_refl _, by show 1 ≤ s.sentUnderKeys + 1; omega, ?_⟩
        show (s.sendSequence.toNat + 1) % 4294967296 = (s.sendSequence + 1).toNat
        rw [toNat_succ]
    · rw [hs, ← List.append_assoc, List.pairwise_append]
      refine ⟨apart, List.pairwise_singleton _ _, ?_⟩
      intro p mem q qmem
      simp only [List.mem_singleton] at qmem
      subst qmem
      rcases older p mem with lt | ⟨eq, j, j1, jk, hj⟩
      · rintro ⟨e, _⟩
        simp only at e
        omega
      · rintro ⟨_, sq⟩
        simp only at sq
        rw [sq] at hj
        have := s.sendSequence.toNat_lt
        omega
  | rekey s t out epoch count =>
    intro H f
    refine ⟨by rw [count]; exact Nat.zero_le _, ?_, by rw [out]; exact f.apart⟩
    intro p mem
    rw [out] at mem
    left
    rw [epoch]
    rcases f.older p mem with lt | ⟨eq, _⟩ <;> omega
  | trans s u t _ _ ih1 ih2 =>
    intro H f
    exact ih2 H (ih1 H f)

/-! ## Runs -/

/-- The packets an observation hands the adapter. -/
def drainedOf : Observation → List Packet
  | .transport (some (.packet p)) => [p]
  | _ => []

/-- The packets a list of observations hands the adapter, in order. -/
def drained (os : List Observation) : List Packet := (os.map drainedOf).flatten

/-- A run: the transitions taken and what each observed. -/
inductive Run (c : Config) : State → List Observation → State → Prop where
  | nil (s : State) : Run c s [] s
  | cons {s t u : State} {i : Input} {o : Observation} {os : List Observation} :
      Transition c s i o t → Run c t os u → Run c s (o :: os) u

/-- Only the drain of the output queue hands the adapter a packet. -/
theorem drained_none {s : State} {i : Input} (other : i ≠ .drainTransport) :
    drainedOf (observe s i) = [] := by
  cases i <;> simp_all [observe, drainedOf]

theorem step_fresh {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    {H : List Packet} (f : Fresh H s) : Fresh (H ++ drainedOf (observe s i)) t := by
  by_cases d : i = .drainTransport
  · subst d
    cases step with
    | drainTransport out tail head =>
      have split : H ++ stamps s.output = (H ++ drainedOf (observe s .drainTransport)) ++
          stamps tail := by
        rw [head]
        cases out <;> simp [observe, drainedOf, head]
      obtain ⟨bound, older, apart⟩ := f
      refine ⟨bound, ?_, ?_⟩
      · intro p mem
        exact older p (by rw [split]; exact mem)
      · show List.Pairwise Apart ((H ++ drainedOf (observe s .drainTransport)) ++ stamps tail)
        rw [← split]
        exact apart
  · rw [drained_none d, List.append_nil]
    exact stamped_fresh (step_stamped step d) H f

/-- The inputs whose step may omit its farewell are not the drain, and hand
the adapter nothing. -/
theorem silent_input {i : Input}
    (input : (∃ p, i = .receive p) ∨ i = .process ∨ (∃ r, i = .transportError r) ∨
      i = .invalidIdentification) : i ≠ .drainTransport := by
  rcases input with ⟨p, rfl⟩ | rfl | ⟨r, rfl⟩ | rfl <;> simp

/-- RFC 4253 section 11.1: a failure that omits its farewell restores the
sequence number; the count it leaves is at least the one before, so every
earlier packet is still behind it. -/
theorem silent_fresh {c : Config} {s t : State} {i : Input} (hs : EngineStep c s i t)
    (notDrain : i ≠ .drainTransport) {H : List Packet} (f : Fresh H s) :
    Fresh H { t with output := s.output ++ [.close], sendSequence := s.sendSequence } := by
  have st := step_stamped hs notDrain
  have ft := stamped_fresh st H f
  have mono := stamped_mono st
  obtain ⟨_, older, apart⟩ := f
  refine ⟨ft.bound, ?_, by simpa using apart⟩
  intro p mem
  have mem' : p ∈ H ++ stamps s.output := by simpa using mem
  rcases older p mem' with lt | ⟨eq, j, j1, jk, hj⟩
  · left
    show p.epoch < t.sendEpoch
    rcases mono with m | ⟨m, _⟩ <;> omega
  · rcases mono with m | ⟨m, k⟩
    · left
      show p.epoch < t.sendEpoch
      omega
    · right
      exact ⟨by show p.epoch = t.sendEpoch; omega, j, j1,
        by show j ≤ t.sentUnderKeys; omega, hj⟩

theorem transition_fresh {c : Config} {s t : State} {i : Input} {o : Observation}
    (tr : Transition c s i o t) {H : List Packet} (f : Fresh H s) : Fresh (H ++ drainedOf o) t := by
  cases tr with
  | step => exact step_fresh ‹EngineStep _ _ _ _› f
  | refused => simpa [drainedOf] using f
  | emptyTransport => simpa [drainedOf] using f
  | emptyNotice => simpa [drainedOf] using f
  | silentFailure =>
    have notDrain := silent_input ‹(∃ p, _ = Input.receive p) ∨ _›
    rw [drained_none notDrain, List.append_nil]
    exact silent_fresh ‹EngineStep _ _ _ _› notDrain f

theorem run_fresh {c : Config} {s u : State} {os : List Observation} (run : Run c s os u) :
    ∀ H, Fresh H s → Fresh (H ++ drained os) u := by
  induction run with
  | nil => intro H f; simpa [drained] using f
  | cons tr _ ih =>
    intro H f
    have := ih _ (transition_fresh tr f)
    simpa [drained, List.append_assoc] using this

/-- RFC 4251 section 9.3.3: in every run from the start, no two packets the
adapter drains carry the same epoch (set of sending keys) and sequence
number. -/
theorem run_stamps_distinct {c : Config} {s : State} {os : List Observation}
    (run : Run c (initial c) os s) :
    (drained os).Pairwise fun p q => ¬ (p.epoch = q.epoch ∧ p.sequence = q.sequence) := by
  have f := run_fresh run [] (fresh_initial c)
  have := f.apart
  simp only [List.nil_append] at this
  exact (List.pairwise_append.mp this).1

end SshSpec.Sequences

#print axioms SshSpec.Sequences.step_stamped
#print axioms SshSpec.Sequences.run_stamps_distinct
