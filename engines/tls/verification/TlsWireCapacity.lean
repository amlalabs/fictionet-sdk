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
  | alert _ _ _ _ sent =>
    intro bytes member
    simp at member
    subst bytes
    exact sent.wire_length supported
  | closed => simp [WireBound]
  | exhausted => simp [WireBound]

theorem ReceiveHandshake.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {m : Body} {rest : Bytes} {effects : List Effect}
    (accepted : ReceiveHandshake w k cfg c m rest d effects) : WireBound effects := by
  cases accepted
  exact messageEffects_wireBound _ _ _ _ _ _

theorem Consume.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {bytes : Bytes} {effects : List Effect}
    (consumed : Consume w k cfg c bytes d effects) : WireBound effects := by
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

theorem Step.wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {input : Input} {effects : List Effect}
    (step : Step w k cfg c input d effects) : WireBound effects := by
  cases step
  case transportFailure =>
    cases c.failed <;> cases c.readClosed <;> simp [WireBound]
  all_goals first
    | exact ReceiveRecord.wireBound supported (by assumption)
    | exact Abort.wireBound supported (by assumption)
    | exact WireBound.append
        (WireBound.append (SendChunks.wireBound supported (by assumption))
          (compatibilityEffects_wireBound supported _ _))
        (messageEffects_wireBound _ _ _ _ _ _)
    | exact WireBound.append
        (WireBound.append (SendChunks.wireBound supported (by assumption))
          (compatibilityEffects_wireBound supported _ _))
        (LocalFlight.wireBound (by assumption))
    | (intro bytes member
       simp at member
       subst bytes
       first
         | exact SendRecord.wire_length supported (by assumption)
         | rw [supported.recordServices.recordBytes]; decide)
    | simp [WireBound]

theorem reachable_wireBound {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {e : Endpoint} (reach : Reachable w k cfg e) :
    WireBound e.output := by
  induction reach with
  | initial => exact WireBound.nil
  | step reach transition ih =>
    cases transition with
    | input c d pending effects value step fits =>
      split
      · exact step.wireBound supported
      · exact ih.append (step.wireBound supported)
    | drain c effect rest =>
      intro bytes member
      exact ih bytes (List.mem_cons_of_mem effect member)
    | empty => exact WireBound.nil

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
  exact (reachable_wireBound supported reach).bytes.trans
    (Nat.mul_le_mul_right 16645 (reach.inv supported).2)

#print axioms reachable_wire_bytes

end

end TlsEngine
