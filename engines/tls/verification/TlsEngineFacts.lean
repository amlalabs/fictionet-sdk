import TlsEngineSpec

/-! # TLS endpoint: facts shared by the spec done checks

Lemmas about the relations of `TlsEngineSpec` that the memory, progress,
refinement and interface proofs all use. Nothing here adds a rule: every
statement is derived from the spec's own definitions.
-/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The endpoints an interface run can reach from the initial one. -/
inductive Reachable (w : Codec) (k : Crypto) (cfg : Config) : Endpoint → Prop where
  | initial : Reachable w k cfg (initial cfg)
  | step {e e' : Endpoint} {a : Action} {o : Observation} :
      Reachable w k cfg e → Transition w k cfg e a o e' → Reachable w k cfg e'

/-! ## Checks -/

theorem good_nil : Good [] := by
  intro p member
  cases member

theorem good_cons (p : Prop) (a : UInt8) (rest : Checks) :
    Good ((p, a) :: rest) ↔ p ∧ Good rest := by
  constructor
  · intro valid
    exact ⟨valid (p, a) List.mem_cons_self,
      fun q member => valid q (List.mem_cons_of_mem _ member)⟩
  · rintro ⟨first, valid⟩ q member
    rcases List.mem_cons.mp member with equal | member
    · cases equal
      exact first
    · exact valid q member

theorem good_append (xs ys : Checks) : Good (xs ++ ys) ↔ Good xs ∧ Good ys := by
  constructor
  · intro valid
    exact ⟨fun q member => valid q (List.mem_append_left _ member),
      fun q member => valid q (List.mem_append_right _ member)⟩
  · rintro ⟨left, right⟩ q member
    rcases List.mem_append.mp member with member | member
    · exact left q member
    · exact right q member

/-- The first failed check names the alert; no failed check means all hold. -/
theorem fault_eq_none (cs : Checks) : fault cs = none ↔ Good cs := by
  induction cs with
  | nil => simp [fault, good_nil]
  | cons head rest ih =>
    obtain ⟨p, a⟩ := head
    rw [good_cons]
    by_cases holds : p
    · simp [fault, holds, ih]
    · simp [fault, holds]

theorem fault_cases (cs : Checks) : Good cs ∨ ∃ a, fault cs = some a := by
  cases found : fault cs with
  | none => exact Or.inl ((fault_eq_none cs).mp found)
  | some a => exact Or.inr ⟨a, rfl⟩

theorem fault_append_good {first : Checks} (good : Good first) (rest : Checks) :
    fault (first ++ rest) = fault rest := by
  induction first with
  | nil => rfl
  | cons check tail ih =>
    obtain ⟨p, alert⟩ := check
    obtain ⟨valid, following⟩ := (good_cons p alert tail).mp good
    simp [fault, valid, ih following]

theorem fault_append_some {first : Checks} {alert : UInt8}
    (failed : fault first = some alert) (rest : Checks) : fault (first ++ rest) = some alert := by
  induction first with
  | nil => simp [fault] at failed
  | cons check tail ih =>
    obtain ⟨p, code⟩ := check
    by_cases valid : p
    · simp only [fault, ite_eq_left valid] at failed
      simpa only [List.cons_append, fault, ite_eq_left valid] using ih failed
    · simpa only [List.cons_append, fault, ite_eq_right valid] using failed

/-! ## Sending a record changes only the write counters -/

theorem SendRecord.frame {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes wire : Bytes} (sent : SendRecord w k cfg c kind bytes d wire) :
    d = c ∨ d = bumpWrite cfg c kind := by
  cases sent with
  | plain => exact Or.inl rfl
  | encrypted => exact Or.inr rfl

/-- What a state keeps when only its write counters move. -/
def SameButWrite (c d : State) : Prop :=
  d = { c with write := d.write, earlyWrite := d.earlyWrite }

theorem SameButWrite.refl (c : State) : SameButWrite c c := rfl

theorem SameButWrite.trans {a b c : State} (first : SameButWrite a b)
    (second : SameButWrite b c) : SameButWrite a c := by
  unfold SameButWrite at *
  rw [second, first]

/-- A server's alerts use its write key (section 6). -/
theorem recordTraffic_alert_server {cfg : Config} (c : State) (server : cfg.side = .server) :
    recordTraffic cfg c 21 = c.write := by
  simp [recordTraffic, server]

theorem sameButWrite_bumpWrite (cfg : Config) (c : State) (kind : UInt8) :
    SameButWrite c (bumpWrite cfg c kind) := by
  unfold SameButWrite bumpWrite
  split <;> rfl

theorem SendRecord.same {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {kind : UInt8} {bytes wire : Bytes} (sent : SendRecord w k cfg c kind bytes d wire) :
    SameButWrite c d := by
  rcases sent.frame with rfl | rfl
  · exact SameButWrite.refl _
  · exact sameButWrite_bumpWrite _ _ _

theorem SendChunks.same {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {effects : List Effect} (sent : SendChunks w k cfg c bytes d effects) :
    SameButWrite c d := by
  induction sent with
  | done => exact SameButWrite.refl _
  | more _ _ _ _ _ _ _ _ record _ ih => exact record.same.trans ih

/-! ## Held effects (RFC 8446 section 5.1) -/

/-- A property that does not read the held effects survives holding them. -/
theorem Emit.preserve {d d' : State} {effects emitted : List Effect} (P : State → Prop)
    (held : ∀ (s : State) (later : List Effect), P s → P { s with outgoing := later })
    (emit : Emit d effects d' emitted) (p : P d) : P d' := by
  cases emit
  · exact p
  · exact held _ _ p

/-- An emit hands over a prefix of the effects and holds exactly the rest. -/
theorem Emit.split {d d' : State} {effects emitted : List Effect}
    (emit : Emit d effects d' emitted) :
    ∃ later, effects = emitted ++ later ∧ d' = { d with outgoing := d'.outgoing } ∧
      (later = [] ∧ d'.outgoing = d.outgoing ∨ d'.outgoing = later) := by
  cases emit
  · exact ⟨[], by simp, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, rfl, rfl, Or.inr rfl⟩

/-- Holding effects leaves the failure flag alone. -/
theorem Emit.failed {d d' : State} {effects emitted : List Effect}
    (emit : Emit d effects d' emitted) : d'.failed = d.failed := by
  cases emit <;> rfl

/-! ## The queue after an input -/

@[simp] theorem queueAfter_nil (c d : State) (effects : List Effect) :
    queueAfter c d [] effects = effects := by
  unfold queueAfter
  split <;> simp

theorem queueAfter_of_not_fresh {c d : State} (pending effects : List Effect)
    (h : (d.failed && !c.failed) = false) : queueAfter c d pending effects = pending ++ effects := by
  simp [queueAfter, h]

/-- The queue after an input holds only what was pending or what the step
emitted. -/
theorem mem_queueAfter {c d : State} {pending effects : List Effect} {x : Effect}
    (member : x ∈ queueAfter c d pending effects) : x ∈ pending ∨ x ∈ effects := by
  unfold queueAfter at member
  split at member
  · rcases List.mem_append.mp member with h | h
    · split at h
      · exact Or.inl (List.mem_of_mem_filter h)
      · cases h
    · exact Or.inr h
  · exact List.mem_append.mp member

theorem queueAfter_length_le (c d : State) (pending effects : List Effect) :
    (queueAfter c d pending effects).length ≤ pending.length + effects.length := by
  unfold queueAfter
  split
  · split
    · simp only [List.length_append]
      have := List.length_filter_le Effect.isWire pending
      omega
    · simp
  · simp

/-! ## A fatal alert always ends in the erased state -/

theorem Abort.erased {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : d = erase c := by
  cases abort <;> rfl

theorem Abort.length_le {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : effects.length ≤ 4 := by
  cases abort <;> simp

/-- RFC 8446 sections 5.2, 5.3 and 6.2: a fatal alert can always be issued.
With an open write side the alert record is sent under the current key, or
the sequence space of that key is spent, or a record sealed before it is
still held and no alert is sent (decision 5); with a closed one there is nothing
to send. -/
theorem Abort.exists (w : Codec) (k : Crypto) (cfg : Config)
    (_framing : CodecFraming w) (aead : AeadServicesOk k) (c : State) (a : UInt8) :
    ∃ effects, Abort w k cfg c a (erase c) effects := by
  by_cases closed : c.writeClosed = true
  · exact ⟨_, Abort.closed c a closed⟩
  have open_ : c.writeClosed = false := by simpa using closed
  cases heldWire : c.outgoing.any Effect.isWire
  case true => exact ⟨_, Abort.held c a open_ heldWire⟩
  have two : (Tls.alertG.enc ⟨2, a⟩).length = 2 := rfl
  by_cases plain : (recordTraffic cfg c 21).epoch = .plaintext
  · refine ⟨_, Abort.alert c { c with outgoing := [] } a _ open_ heldWire
      (SendRecord.plain _ 21 _ 0x0303
        plain (by decide) (by omega) (by simp)
        (by simp [SendContentOk, two]))⟩
  by_cases spent : (recordTraffic cfg c 21).sequence ≥ 2 ^ 64
  · exact ⟨_, Abort.exhausted c a open_ plain (Or.inl spent)⟩
  cases known : k.suite (trafficSuite c (recordTraffic cfg c 21)) with
  | none =>
    exact ⟨_, Abort.exhausted c a open_ plain (Or.inr (by intro info found; rw [known] at found; cases found))⟩
  | some info =>
    by_cases limit : (recordTraffic cfg c 21).sequence ≥ info.recordLimit
    · refine ⟨_, Abort.exhausted c a open_ plain (Or.inr ?_)⟩
      intro other found
      rw [known] at found
      cases found
      exact limit
    · obtain ⟨expansion, sealed⟩ := aead _ info known
      have same : recordTraffic cfg { c with outgoing := [] } 21 = recordTraffic cfg c 21 := rfl
      have suite : trafficSuite { c with outgoing := [] } (recordTraffic cfg c 21) =
          trafficSuite c (recordTraffic cfg c 21) := rfl
      have innerLength : (inner 21 (Tls.alertG.enc ⟨2, a⟩) 0).length = 3 := by
        simp [inner, two]
      refine ⟨_, Abort.alert c _ a _ open_ heldWire
        (SendRecord.encrypted { c with outgoing := [] } 21 (Tls.alertG.enc ⟨2, a⟩) 0 info _
          (by rw [same, suite]; exact known) (by rw [same]; exact plain) (by decide)
          (by rw [same]; omega) (by rw [same, recordReserve_alert]; omega)
          (by rw [innerLength]; omega) ?_ rfl ?_
          (by simp [SendContentOk, two]))⟩
      · intro _ empty
        rw [empty] at two
        cases two
      · exact Nat.le_trans (Nat.le_of_eq (sealed _ _ _ _)) (by rw [innerLength]; omega)

end

end TlsEngine
