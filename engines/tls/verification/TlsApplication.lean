import TlsWireCapacity

/-!
Application effects retain the early-data distinction. Bounds are over
actual receive records and endpoint queues, including arbitrary record
cuts at the owned transport seam.
-/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

set_option pp.structureInstances false

def NoApplication (effects : List Effect) : Prop :=
  ∀ bytes early, .application bytes early ∉ effects

theorem NoApplication.append {first second : List Effect}
    (left : NoApplication first) (right : NoApplication second) :
    NoApplication (first ++ second) := by
  intro bytes early member
  exact (List.mem_append.mp member).elim (left bytes early) (right bytes early)

theorem messageEffects_noApplication (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (sender : Side) (message : Body) :
    NoApplication (messageEffects w k cfg c sender message) := by
  cases message <;> unfold messageEffects <;> split_ifs <;> simp [NoApplication]

theorem Abort.noApplication {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {alert : UInt8} {effects : List Effect}
    (abort : Abort w k cfg c alert d effects) : NoApplication effects := by
  cases abort <;> simp [NoApplication]

theorem ReceiveHandshake.noApplication {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {message : Body} {rest : Bytes} {effects : List Effect}
    (received : ReceiveHandshake w k cfg c message rest d effects) : NoApplication effects := by
  cases received
  exact messageEffects_noApplication _ _ _ _ _ _

theorem Consume.noApplication {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect}
    (consumed : Consume w k cfg c bytes d effects work) : NoApplication effects := by
  induction consumed
  all_goals first
    | exact NoApplication.append (ReceiveHandshake.noApplication (by assumption)) (by assumption)
    | exact Abort.noApplication (by assumption)
    | simp [NoApplication]

/-- Ordinary application output requires the ordinary authentication gate.
Accepted early data remains explicitly marked, even if a caller would
prefer an untagged byte stream. -/
theorem Deliver.application_origin {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {kind : UInt8} {content bytes : Bytes} {early : Bool}
    {effects : List Effect} (delivered : Deliver w k cfg c kind content d effects)
    (member : .application bytes early ∈ effects) :
    kind = 23 ∧ bytes = content ∧ early = decide (earlyAllowed cfg c false) ∧
      (early = false → appAllowed cfg c false) := by
  cases delivered
  case handshake consumed =>
    exact False.elim (consumed.noApplication bytes early member)
  case application =>
    have checked : Good (contentChecks w cfg c 23 content) := by assumption
    simp only [List.mem_singleton, Effect.application.injEq] at member
    obtain ⟨rfl, rfl⟩ := member
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro ordinary
    have allowed := checked
      ((23 : UInt8) = 23 → appAllowed cfg c false ∨ earlyAllowed cfg c false, 10)
      (by simp [contentChecks])
    have notEarly : ¬ earlyAllowed cfg c false := by simpa using ordinary
    exact (allowed rfl).resolve_right notEarly
  case rejected rejected =>
    exact False.elim (rejected.noApplication bytes early member)
  all_goals simp at member

theorem splitInner_length {wire content : Bytes} {kind : UInt8}
    (split : splitInner wire = some (kind, content)) : content.length + 1 ≤ wire.length := by
  have shorter := (List.dropWhile_sublist (l := wire.reverse) (fun b : UInt8 => b == 0)).length_le
  unfold splitInner at split
  cases remainder : wire.reverse.dropWhile (· == 0) with
  | nil => simp [remainder] at split
  | cons found rest =>
    simp only [remainder, Option.some.injEq, Prod.mk.injEq] at split
    obtain ⟨rfl, rfl⟩ := split
    rw [remainder] at shorter
    simpa only [List.length_cons, List.length_reverse] using shorter

theorem ReceiveRecord.application_bound {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {record : TLSPlaintext} {effects : List Effect} {bytes : Bytes} {early : Bool}
    (received : ReceiveRecord w k cfg c record d effects)
    (member : .application bytes early ∈ effects) : bytes.length ≤ 16384 := by
  cases received
  case plain =>
    have checked : Good (recordChecks cfg c record) := by assumption
    have plain : (readTraffic cfg c).epoch = .plaintext := by assumption
    have origin := Deliver.application_origin (by assumption) member
    have size := checked
      ((if (readTraffic cfg c).epoch = .plaintext ∨ record.ctype = 20 then
        record.fragment.length ≤ 16384 else record.fragment.length ≤ 16640), 22)
      (by simp [recordChecks])
    rw [origin.2.1]
    simpa only [plain, true_or, ite_true] using size
  case encrypted =>
    have origin := Deliver.application_origin (by assumption) member
    have length := splitInner_length (by assumption)
    rw [origin.2.1]
    omega
  case handshakeAlert =>
    have origin := Deliver.application_origin (by assumption) member
    cases origin.1
  all_goals first
    | exact False.elim ((Abort.noApplication (by assumption)) bytes early member)
    | simp at member

def ApplicationBound (effects : List Effect) : Prop :=
  ∀ bytes early, .application bytes early ∈ effects → bytes.length ≤ 16384

theorem NoApplication.bound {effects : List Effect} (none : NoApplication effects) :
    ApplicationBound effects := by
  intro bytes early member
  exact False.elim (none bytes early member)

theorem ApplicationBound.append {first second : List Effect}
    (left : ApplicationBound first) (right : ApplicationBound second) :
    ApplicationBound (first ++ second) := by
  intro bytes early member
  exact (List.mem_append.mp member).elim (left bytes early) (right bytes early)

theorem SendChunks.noApplication {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect}
    (sent : SendChunks w k cfg c bytes d effects) : NoApplication effects := by
  induction sent with
  | done => simp [NoApplication]
  | more c d e chunk rest wire effects nonempty record tail ih =>
    intro bytes early member
    exact ih bytes early (by simpa using member)

theorem LocalFlight.noApplication {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {messages : List Body} {effects : List Effect}
    (sent : LocalFlight w k cfg c messages d effects) : NoApplication effects := by
  induction sent
  · exact messageEffects_noApplication _ _ _ _ _ _
  · exact NoApplication.append (messageEffects_noApplication _ _ _ _ _ _) (by assumption)

theorem compatibilityEffects_noApplication (w : Codec) (cfg : Config) (c : State)
    (messages : List Body) : NoApplication (compatibilityEffects w cfg c messages) := by
  unfold compatibilityEffects
  split_ifs <;> simp [NoApplication]

theorem ApplicationBound.split {xs ys : List Effect} (both : ApplicationBound (xs ++ ys)) :
    ApplicationBound xs ∧ ApplicationBound ys :=
  ⟨fun bytes early member => both bytes early (List.mem_append_left _ member),
    fun bytes early member => both bytes early (List.mem_append_right _ member)⟩

theorem ApplicationBound.nil : ApplicationBound [] := by simp [ApplicationBound]

theorem ApplicationBound.ofKept {c d : State} (held : ApplicationBound c.outgoing)
    (kept : OutgoingKept c d) : ApplicationBound d.outgoing := by
  rcases kept with same | none
  · rw [same]; exact held
  · rw [none]; exact ApplicationBound.nil

theorem Step.applicationBound {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {input : Input} {effects : List Effect}
    (held : ApplicationBound c.outgoing) (step : Step w k cfg c input d effects) :
    ApplicationBound effects ∧ ApplicationBound d.outgoing := by
  have shape := step.outgoing
  cases step
  case send =>
    have sending := ‹SendChunks _ _ _ _ _ _ _›
    have whole := (‹Emit _ _ _ _›).whole
      (by rw [commitMessage_outgoing, sending.outgoing, ‹c.outgoing = []›])
    apply ApplicationBound.split
    rw [← whole]
    exact (NoApplication.append
      (NoApplication.append (SendChunks.noApplication sending)
        (compatibilityEffects_noApplication _ _ _ _))
      (messageEffects_noApplication _ _ _ _ _ _)).bound
  case sendFlight =>
    have flight := ‹LocalFlight _ _ _ _ _ _ _›
    have emit := ‹Emit _ _ _ _›
    have whole := emit.whole (by exact flight.outgoing.trans ‹c.outgoing = []›)
    apply ApplicationBound.split
    rw [← whole]
    exact (NoApplication.append
      (NoApplication.append (SendChunks.noApplication ‹SendChunks _ _ _ _ _ _ _›)
        (compatibilityEffects_noApplication _ _ _ _))
      (LocalFlight.noApplication flight)).bound
  case flush =>
    have split : c.outgoing = _ ++ _ := ‹c.outgoing = _ ++ _›
    rw [split] at held
    exact held.split
  all_goals refine ⟨?_, ?_⟩
  case receive.refine_1 =>
    intro bytes early member
    exact (‹ReceiveRecord _ _ _ _ _ _ _›).application_bound member
  case transportFailure.refine_1 =>
    cases c.failed <;> cases c.readClosed <;> simp [ApplicationBound]
  all_goals first
    | exact (Abort.noApplication (by assumption)).bound
    | exact held.ofKept (OutgoingKept.abort ‹Abort _ _ _ _ _ _ _›)
    | exact held.ofKept (OutgoingKept.receiveRecord ‹_›)
    | (rcases shape with kept | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨h, _⟩ <;>
        first | exact held.ofKept kept | cases h)
    | simp [ApplicationBound]

theorem reachable_applicationBound {w : Codec} {k : Crypto} {cfg : Config}
    {endpoint : Endpoint} (reach : Reachable w k cfg endpoint) :
    ApplicationBound endpoint.output ∧ ApplicationBound endpoint.connection.outgoing := by
  induction reach with
  | initial => exact ⟨by simp [ApplicationBound, initial], ApplicationBound.nil⟩
  | step reach transition ih =>
    cases transition with
    | input c d pending effects value step fits =>
      have now := step.applicationBound ih.2
      refine ⟨?_, now.2⟩
      split
      · exact now.1
      · exact ih.1.append now.1
    | drain c effect rest =>
      exact ⟨fun bytes early member => ih.1 bytes early (List.mem_cons_of_mem effect member), ih.2⟩
    | empty => exact ⟨by simp [ApplicationBound], ih.2⟩

theorem ReceiveRecord.ordinary_authenticated {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {record : TLSPlaintext} {effects : List Effect} {bytes : Bytes}
    (received : ReceiveRecord w k cfg c record d effects)
    (member : .application bytes false ∈ effects) : appAllowed cfg c false := by
  cases received
  case plain =>
    exact (Deliver.application_origin (by assumption) member).2.2.2 rfl
  case encrypted =>
    have allowed := (Deliver.application_origin (by assumption) member).2.2.2 rfl
    unfold bumpRead at allowed
    split at allowed <;> simpa only [appAllowed] using allowed
  case handshakeAlert =>
    have origin := Deliver.application_origin (by assumption) member
    cases origin.1
  all_goals first
    | exact False.elim ((Abort.noApplication (by assumption)) bytes false member)
    | simp at member

def applicationBytes (effects : List Effect) : Nat :=
  (effects.map fun effect => match effect with
    | .application bytes _ => bytes.length | _ => 0).sum

theorem ApplicationBound.bytes {effects : List Effect} (bounded : ApplicationBound effects) :
    applicationBytes effects ≤ effects.length * 16384 := by
  induction effects with
  | nil => simp [applicationBytes]
  | cons effect rest ih =>
    have tail : ApplicationBound rest :=
      fun bytes early member => bounded bytes early (List.mem_cons_of_mem _ member)
    have previous := ih tail
    cases effect <;>
      simp only [applicationBytes, List.map_cons, List.sum_cons, List.length_cons] at *
    all_goals first
      | (have head := bounded _ _ List.mem_cons_self; omega)
      | omega

/-- Only application payload in the real output queue is counted here.
The backing allocation and the other variants have separate obligations. -/
theorem reachable_application_bytes {w : Codec} {k : Crypto} {cfg : Config}
    {endpoint : Endpoint}
    (reach : Reachable w k cfg endpoint) :
    applicationBytes endpoint.output ≤ cfg.outputLimit * 16384 := by
  exact (reachable_applicationBound reach).1.bytes.trans
    (Nat.mul_le_mul_right 16384 (reach.inv).2)

#print axioms Deliver.application_origin
#print axioms ReceiveRecord.application_bound
#print axioms ReceiveRecord.ordinary_authenticated
#print axioms Step.applicationBound
#print axioms reachable_applicationBound
#print axioms reachable_application_bytes

end

end TlsEngine

