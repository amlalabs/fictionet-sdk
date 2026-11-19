import TlsRecordRefinement

/-! # Retained TLS wire bytes

Record payload bytes are bounded independently of message segmentation and
the number of operations. This complements the endpoint's effect count;
ticket, parameter, application and cryptographic state need separate bounds.
-/

namespace TlsEngine

noncomputable section

def WireBound (effects : List Effect) : Prop :=
  ∀ bytes, .wire bytes ∈ effects → bytes.length ≤ 16645

theorem WireBound.nil : WireBound [] := by simp [WireBound]

theorem WireBound.append {xs ys : List Effect} (left : WireBound xs) (right : WireBound ys) :
    WireBound (xs ++ ys) := by
  intro bytes member
  rcases List.mem_append.mp member with member | member
  · exact left bytes member
  · exact right bytes member

theorem messageEffects_wireBound (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sender : Side) (m : Body) : WireBound (messageEffects w k cfg c sender m) := by
  cases m <;> unfold messageEffects <;> split_ifs <;> simp [WireBound]

theorem compatibilityEffects_wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) (c : State) (messages : List Body) :
    WireBound (compatibilityEffects w cfg c messages) := by
  unfold compatibilityEffects
  split_ifs
  · intro bytes member
    simp only [List.mem_singleton, Effect.wire.injEq] at member
    subst bytes
    rw [supported.recordServices.recordBytes]
    decide
  · exact WireBound.nil

theorem Abort.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {a : UInt8} {effects : List Effect}
    (aborted : Abort w k cfg c a d effects) : WireBound effects := by
  cases aborted with
  | alert _ _ _ _ _ sent =>
    intro bytes member
    simp at member
    subst bytes
    exact sent.wire_length supported
  | held => simp [WireBound]
  | closed => simp [WireBound]
  | exhausted => simp [WireBound]

theorem ReceiveHandshake.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {m : Body} {rest : Bytes} {effects : List Effect}
    (accepted : ReceiveHandshake w k cfg c m rest d effects) : WireBound effects := by
  cases accepted
  exact messageEffects_wireBound _ _ _ _ _ _

theorem Consume.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {bytes : Bytes} {effects : List Effect}
    (consumed : Consume w k cfg c bytes d effects work) : WireBound effects := by
  induction consumed
  all_goals first
    | exact WireBound.nil
    | exact WireBound.append (ReceiveHandshake.wireBound (by assumption)) (by assumption)
    | exact Abort.wireBound supported (by assumption)

theorem Deliver.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {kind : UInt8} {bytes : Bytes}
    {effects : List Effect} (delivered : Deliver w k cfg c kind bytes d effects) :
    WireBound effects := by
  cases delivered
  all_goals first
    | exact Consume.wireBound supported (by assumption)
    | exact Abort.wireBound supported (by assumption)
    | simp [WireBound]

theorem ReceiveRecord.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {record : TLSPlaintext}
    {effects : List Effect} (received : ReceiveRecord w k cfg c record d effects) :
    WireBound effects := by
  cases received
  all_goals first
    | exact Deliver.wireBound supported (by assumption)
    | exact Abort.wireBound supported (by assumption)
    | exact WireBound.nil

theorem SendChunks.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {bytes : Bytes} {effects : List Effect}
    (sent : SendChunks w k cfg c bytes d effects) : WireBound effects := by
  induction sent with
  | done => exact WireBound.nil
  | more c d e chunk rest wire effects nonempty record tail ih =>
    intro bytes member
    rcases List.mem_cons.mp member with same | member
    · cases same
      exact record.wire_length supported
    · exact ih bytes member

theorem LocalFlight.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects) : WireBound effects := by
  induction flight
  · exact messageEffects_wireBound _ _ _ _ _ _
  · exact WireBound.append (messageEffects_wireBound _ _ _ _ _ _) (by assumption)

theorem WireBound.split {xs ys : List Effect} (both : WireBound (xs ++ ys)) :
    WireBound xs ∧ WireBound ys :=
  ⟨fun bytes member => both bytes (List.mem_append_left _ member),
    fun bytes member => both bytes (List.mem_append_right _ member)⟩

theorem WireBound.ofKept {c d : State} (held : WireBound c.outgoing) (kept : OutgoingKept c d) :
    WireBound d.outgoing := by
  rcases kept with same | none
  · rw [same]; exact held
  · rw [none]; exact WireBound.nil

/-- Each step's effects, and the effects it holds, are records of at most
16,645 octets when the held effects before it were. -/
theorem Step.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {input : Input} {effects : List Effect}
    (held : WireBound c.outgoing) (step : Step w k cfg c input d effects) :
    WireBound effects ∧ WireBound d.outgoing := by
  have shape := step.outgoing
  cases step
  case send =>
    have sending := ‹SendChunks _ _ _ _ _ _ _›
    have whole := (‹Emit _ _ _ _›).whole
      (by rw [commitMessage_outgoing, sending.outgoing, ‹c.outgoing = []›])
    apply WireBound.split
    rw [← whole]
    exact WireBound.append
      (WireBound.append (SendChunks.wireBound supported sending)
        (compatibilityEffects_wireBound supported _ _))
      (messageEffects_wireBound _ _ _ _ _ _)
  case sendFlight =>
    have flight := ‹LocalFlight _ _ _ _ _ _ _›
    have emit := ‹Emit _ _ _ _›
    have whole := emit.whole (by exact flight.outgoing.trans ‹c.outgoing = []›)
    apply WireBound.split
    rw [← whole]
    exact WireBound.append
      (WireBound.append (SendChunks.wireBound supported ‹SendChunks _ _ _ _ _ _ _›)
        (compatibilityEffects_wireBound supported _ _))
      (LocalFlight.wireBound flight)
  case flush =>
    have split : c.outgoing = _ ++ _ := ‹c.outgoing = _ ++ _›
    rw [split] at held
    exact held.split
  all_goals refine ⟨?_, ?_⟩
  case transportFailure.refine_1 =>
    cases c.failed <;> cases c.readClosed <;> simp [WireBound]
  all_goals first
    | exact ReceiveRecord.wireBound supported (by assumption)
    | exact Abort.wireBound supported (by assumption)
    | exact held.ofKept (OutgoingKept.abort ‹Abort _ _ _ _ _ _ _›)
    | exact held.ofKept (OutgoingKept.receiveRecord ‹_›)
    | (rcases shape with kept | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨h, _⟩ <;>
        first | exact held.ofKept kept | cases h)
    | (intro bytes member
       simp at member
       subst bytes
       first
         | exact SendRecord.wire_length supported (by assumption)
         | rw [supported.recordServices.recordBytes]; decide)
    | simp [WireBound]

theorem reachable_wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e) :
    WireBound e.output ∧ WireBound e.connection.outgoing := by
  induction reach with
  | initial => exact ⟨WireBound.nil, WireBound.nil⟩
  | step reach transition ih =>
    cases transition with
    | input c d pending effects value step fits =>
      have now := step.wireBound supported ih.2
      refine ⟨fun bytes member => ?_, now.2⟩
      rcases mem_queueAfter member with h | h
      · exact ih.1 bytes h
      · exact now.1 bytes h
    | drain c effect rest =>
      exact ⟨fun bytes member => ih.1 bytes (List.mem_cons_of_mem effect member), ih.2⟩
    | empty => exact ⟨WireBound.nil, ih.2⟩

def wireBytes (effects : List Effect) : Nat :=
  (effects.map fun effect => match effect with | .wire bytes => bytes.length | _ => 0).sum

theorem WireBound.bytes {effects : List Effect} (bounded : WireBound effects) :
    wireBytes effects ≤ effects.length * 16645 := by
  induction effects with
  | nil => simp [wireBytes]
  | cons effect rest ih =>
    have tail : WireBound rest := fun bytes member => bounded bytes (List.mem_cons_of_mem _ member)
    have previous := ih tail
    cases effect <;> simp only [wireBytes, List.map_cons, List.sum_cons, List.length_cons] at *
    all_goals first
      | (have head := bounded _ List.mem_cons_self; omega)
      | omega

/-- Wire payload bytes in the actual endpoint queue, after any input or
drain. This is not a bound on the other effect variants or connection state. -/
theorem reachable_wire_bytes {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e) :
    wireBytes e.output ≤ cfg.outputLimit * 16645 := by
  exact (reachable_wireBound supported reach).1.bytes.trans
    (Nat.mul_le_mul_right 16645 (reach.inv).2)

#print axioms reachable_wire_bytes

end

end TlsEngine
