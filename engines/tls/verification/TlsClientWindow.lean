import TlsFlightEnabled
import TlsCredentialsOk
import TlsRuntime

/-! # The client's window: from the server's Finished to its own

Fable's `client_flight_enabled` decision (2026-11-18), "The client-window
invariant". This file holds the pieces that do not depend on the message
invariant:

- **The write flags never clear without a failure** (`FlagsHold.step`,
  `Reachable.flagsHold`). `.close` and `.cancel` set them (RFC 8446 section
  6.1); only a fatal error erases the state, and then `failed` is set.
- **A send uses at most 1025 records per message** (`Step.send_records`,
  `Step.sendFlight_records`). A message is under 2^24 + 4 octets (section
  4), and `Step` sends it in the fewest records of 2^14 octets (section 5.1).
-/

namespace TlsEngine

/-! ## The write flags -/

section Fields

variable (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body) (phase : Phase)

theorem commit_writeCanceled :
    (commitMessage w k cfg c s m phase).writeCanceled = c.writeCanceled := by
  rw [commitMessage_proj State.writeCanceled (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;>
    simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
      startResponse] <;>
    (repeat' split) <;> rfl

end Fields

/-- A write flag that was set is still set, or the state failed. -/
def FlagsHold (closed canceled : Bool) (c : State) : Prop :=
  (closed = true → c.writeClosed = true) ∧
    (canceled = true → c.writeCanceled = true ∨ c.failed = true)

section Holds

variable {a b : Bool}

theorem FlagsHold.erase (c : State) : FlagsHold a b (erase c) :=
  ⟨fun _ => rfl, fun _ => Or.inr rfl⟩

theorem FlagsHold.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {x : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c x d effects) : FlagsHold a b d := by
  rw [abort.erased]
  exact FlagsHold.erase c

theorem FlagsHold.same {c d : State} (same : SameButWrite c d) (h : FlagsHold a b c) :
    FlagsHold a b d := by
  rw [same]
  exact h

theorem FlagsHold.commit {w : Codec} {k : Crypto} {cfg : Config} {c : State} {s : Side}
    {m : Body} {phase : Phase} (h : FlagsHold a b c) :
    FlagsHold a b (commitMessage w k cfg c s m phase) := by
  unfold FlagsHold
  rw [commit_writeClosed, commit_writeCanceled, commit_failed]
  exact h

theorem FlagsHold.consume {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat} (h : FlagsHold a b c)
    (consumed : Consume w k cfg c bytes d effects work) : FlagsHold a b d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    exact ih h.commit
  | malformed _ _ _ _ _ _ _ _ abort => exact FlagsHold.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact FlagsHold.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact FlagsHold.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact FlagsHold.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact FlagsHold.abort abort

theorem FlagsHold.deliver {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {bytes : Bytes} {effects : List Effect}
    (h : FlagsHold a b c) (delivered : Deliver w k cfg c kind bytes d effects) :
    FlagsHold a b d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume consumed
  case fatal => exact FlagsHold.erase _
  case rejected => exact FlagsHold.abort (by assumption)
  case canceledRejected => exact FlagsHold.abort (by assumption)
  all_goals exact h

theorem FlagsHold.bumpRead {cfg : Config} {c : State} (h : FlagsHold a b c) :
    FlagsHold a b (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

theorem FlagsHold.receiveRecord {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {r : TLSPlaintext} {effects : List Effect} (h : FlagsHold a b c)
    (received : ReceiveRecord w k cfg c r d effects) : FlagsHold a b d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver delivered
  case encrypted =>
    rename_i delivered
    exact FlagsHold.deliver (FlagsHold.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h)
      delivered
  case badHeader => exact FlagsHold.abort (by assumption)
  case badMac => exact FlagsHold.abort (by assumption)
  case badInner => exact FlagsHold.abort (by assumption)
  case skipExceeded => exact FlagsHold.abort (by assumption)
  case exhausted => exact FlagsHold.abort (by assumption)
  all_goals exact h

theorem FlagsHold.localFlight {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect} (h : FlagsHold a b c)
    (flight : LocalFlight w k cfg c messages d effects) : FlagsHold a b d := by
  induction flight with
  | last => exact h.commit
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih h.commit

/-- Every step keeps the write flags it found set, or fails. -/
theorem FlagsHold.step {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect} (h : FlagsHold a b c)
    (step : Step w k cfg c input d effects) : FlagsHold a b d := by
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord received
  case malformedRecord => exact FlagsHold.abort (by assumption)
  case send =>
    rename_i chunks _ _ emit
    exact emit.preserve _ (fun _ _ h => h) (h.same chunks.same).commit
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((h.localFlight flight).same same)
  case abortNegotiation => exact FlagsHold.abort (by assumption)
  case invalidSelectedBinder => exact FlagsHold.abort (by assumption)
  case invalidSelectedBinderFlight => exact FlagsHold.abort (by assumption)
  case application =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case earlyApplication =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case close =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact ⟨fun _ => rfl, after.2⟩
  case cancelClose => exact ⟨fun _ => rfl, fun _ => Or.inl rfl⟩
  case cancel =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact ⟨after.1, fun _ => Or.inl rfl⟩
  case truncatedEnd => exact FlagsHold.erase _
  case transportFailure => exact FlagsHold.erase _
  case internalFailure => exact FlagsHold.abort (by assumption)
  all_goals exact h

/-- Every transition keeps the write flags it found set, or fails. -/
theorem FlagsHold.transition {w : Codec} {k : Crypto} {cfg : Config} {e e' : Endpoint}
    {action : Action} {o : Observation} (h : FlagsHold a b e.connection)
    (t : Transition w k cfg e action o e') : FlagsHold a b e'.connection := by
  cases t with
  | input _ _ _ _ _ step _ => exact h.step step
  | drain => exact h
  | empty => exact h

theorem FlagsHold.path {w : Codec} {k : Crypto} {cfg : Config} {e e' : Endpoint}
    {actions : List Action} {observations : List Observation} (h : FlagsHold a b e.connection)
    (path : Path w k cfg e actions observations e') : FlagsHold a b e'.connection := by
  induction path with
  | nil => exact h
  | cons t _ ih => exact ih (h.transition t)

end Holds

/-- RFC 8446 section 6.1: a closed write side stays closed, and a canceled
one stays canceled until a fatal error ends the connection. -/
theorem Step.writeClosed {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {input : Input}
    {effects : List Effect} (step : Step w k cfg c input d effects) (closed : c.writeClosed = true) :
    d.writeClosed = true :=
  ((FlagsHold.step (a := true) (b := false) ⟨fun _ => closed, fun h => (by cases h)⟩ step).1 rfl)

theorem Step.writeCanceled {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {input : Input}
    {effects : List Effect} (step : Step w k cfg c input d effects)
    (canceled : c.writeCanceled = true) : d.writeCanceled = true ∨ d.failed = true :=
  ((FlagsHold.step (a := false) (b := true) ⟨fun h => (by cases h), fun _ => Or.inl canceled⟩
    step).2 rfl)

/-! ## Records per message -/

/-- A message under 2^24 octets of body is at most 1025 records of 2^14
octets (RFC 8446 sections 4 and 5.1). -/
theorem encodable_records {w : Codec} {m : Body} (encodable : w.encodable m) :
    ((w.encode m).length + 16383) / 16384 ≤ 1025 := by
  have body := encodable.2
  rw [Codec.encode_length]
  omega

theorem flatMap_encode_length_le (w : Codec) :
    ∀ (messages : List Body), (∀ m ∈ messages, w.encodable m) →
      (messages.flatMap w.encode).length ≤ (2 ^ 24 + 3) * messages.length
  | [], _ => by simp
  | m :: rest, all => by
    have head := (all m (List.mem_cons_self ..)).2
    have tail := flatMap_encode_length_le w rest (fun x hx => all x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, List.length_append, Codec.encode_length, List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem LocalFlight.encodable {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) : ∀ m ∈ messages, w.encodable m := by
  induction flight with
  | last _ _ _ _ _ _ encodable =>
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact encodable
  | more _ _ _ _ _ _ _ _ _ _ encodable _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact encodable
    · exact ih x hx

/-- A flight of `n` messages is at most `1025 * n` records. -/
theorem flight_records {w : Codec} {messages : List Body}
    (encodable : ∀ m ∈ messages, w.encodable m) :
    ((messages.flatMap w.encode).length + 16383) / 16384 ≤ 1025 * messages.length := by
  have := flatMap_encode_length_le w messages encodable
  omega

/-! ## The words of the statement (Fable's decision, "The statement") -/

/-- RFC 8446 section 4.4.4: the client holds the server's Finished and has
not sent its own. Section 6.1: the application has not closed or canceled
the write side. -/
def ClientOwes (cfg : Config) (c : State) : Prop :=
  cfg.side = .client ∧ c.serverFinished = true ∧ c.clientFinished = false ∧
  c.failed = false ∧ c.writeClosed = false ∧ c.writeCanceled = false

/-- What an endpoint does with no arrival: hand out a queued effect,
release a held one, send. No close, no cancel, no failure. -/
inductive Own : Action → Prop
  | drain : Own .drain
  | flush : Own (.input .flush)
  | send (m : Body) : Own (.input (.send m))
  | sendFlight (ms : List Body) : Own (.input (.sendFlight ms))

/-- The message inputs of a path, in order. -/
def sends : List Action → List Input :=
  List.filterMap fun
    | .input (.send m) => some (.send m)
    | .input (.sendFlight ms) => some (.sendFlight ms)
    | _ => none

/-- RFC 8446 section 2, Figure 1: {Certificate*} {CertificateVerify*} {Finished}. -/
def ClientFlight : List Body → Prop
  | [.finished _] | [.certificate _, .finished _]
  | [.certificateVerify _, .finished _]
  | [.certificate _, .certificateVerify _, .finished _] => True
  | _ => False

#print axioms FlagsHold.step
#print axioms Step.writeClosed
#print axioms Step.writeCanceled
#print axioms encodable_records
#print axioms flight_records

end TlsEngine
