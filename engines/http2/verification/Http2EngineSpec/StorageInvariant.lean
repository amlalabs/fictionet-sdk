import Http2EngineSpec.StorageMemory
import Http2EngineSpec.Refines

namespace Http2Spec.Records

theorem Within.default_above [Inhabited V] {high : Nat} {records : Records V}
    (within : Within high records) (id : Nat) (beyond : high < id) : records id = default := by
  cases records with
  | arbitrary read => cases within
  | finite rows =>
    change rows.getD id default = default
    apply Std.ExtTreeMap.getD_eq_fallback
    intro member
    have bound := (within id (Std.ExtTreeMap.mem_keys.mpr member)).1
    omega

end Http2Spec.Records

namespace Http2Spec.Interface.StorageInvariant

def high (connection : Connection) : Nat := max connection.localHigh connection.remoteHigh

/-- All stream records are finite, nondefault rows on established identifiers. -/
def Stored (connection : Connection) : Prop := Records.Within (high connection) connection.streams

theorem Stored.same {c next : Connection} (stored : Stored c)
    (localHigh : next.localHigh = c.localHigh) (remoteHigh : next.remoteHigh = c.remoteHigh)
    (streams : next.streams = c.streams) : Stored next := by
  unfold Stored high
  rw [localHigh, remoteHigh, streams]
  exact stored

theorem Stored.changed {c next : Connection} (stored : Stored c) (update : Nat → Stream → Stream)
    (localHigh : next.localHigh = c.localHigh) (remoteHigh : next.remoteHigh = c.remoteHigh)
    (streams : next.streams = c.streams.change update) : Stored next := by
  unfold Stored high
  rw [localHigh, remoteHigh, streams]
  exact Records.Within.change stored update

theorem Stored.put {c : Connection} (stored : Stored c) (id : Nat) (stream : Stream)
    (valid : stream ≠ ({} : Stream) → id ≤ high c) : Stored (Put c id stream) := by
  exact Records.Within.put stored (Nat.le_refl _) id stream valid

theorem Stored.establish {c : Connection} (stored : Stored c) (id : Nat) (stream : Stream) :
    Stored (Establish c id stream) := by
  unfold Establish
  split <;> apply Records.Within.put stored
  all_goals simp only [high, Put]
  all_goals intros
  all_goals omega

theorem Stored.lookup_above {c : Connection} (stored : Stored c) (id : Nat)
    (beyond : high c < id) : Lookup c id = ({} : Stream) := by
  have erased := Records.Within.default_above stored id beyond
  unfold Lookup
  rw [erased]
  have localBound : c.localHigh < id := by unfold high at beyond; omega
  have remoteBound : c.remoteHigh < id := by unfold high at beyond; omega
  by_cases side : Local c id = true
  · simp [side, Nat.not_le.mpr localBound]
  · simp [side, Nat.not_le.mpr remoteBound]

theorem Stored.known_id {c : Connection} (stored : Stored c) (id : Nat)
    (known : Lookup c id ≠ ({} : Stream)) : id ≤ high c := by
  by_contra above
  exact known (stored.lookup_above id (by omega))

theorem Stored.put_known {c : Connection} (stored : Stored c) (id : Nat) (stream : Stream)
    (known : Lookup c id ≠ ({} : Stream)) : Stored (Put c id stream) :=
  stored.put id stream (fun _ => stored.known_id id known)

theorem establish_covers (c : Connection) (id : Nat) (stream : Stream) :
    id ≤ high (Establish c id stream) := by
  unfold Establish
  split <;> simp only [high, Put] <;> omega

theorem reset_covers (c : Connection) (id : Nat) (code : ErrorCode) (send : Bool) :
    id ≤ high (Reset c id code send).2 := by
  unfold Reset
  dsimp only
  exact establish_covers _ id _

theorem Stored.fail {c : Connection} (stored : Stored c) (code : ErrorCode) :
    Stored (Fail c code).2 := stored.same rfl rfl rfl

theorem Stored.debit {c : Connection} (stored : Stored c) (direction : Direction) (message : Message) :
    Stored (DebitConnection c direction message) := by
  unfold DebitConnection
  split
  · split <;> exact stored.same rfl rfl rfl
  · exact stored

theorem Stored.discard {c : Connection} (stored : Stored c) (message : Message) :
    Stored (DiscardData c message) := by
  unfold DiscardData
  split
  · exact stored.same rfl rfl rfl
  · exact stored

theorem Stored.reset {c : Connection} (stored : Stored c) (id : Nat) (code : ErrorCode)
    (send : Bool) : Stored (Reset c id code send).2 := by
  unfold Reset
  dsimp only
  apply Stored.establish
  exact stored.same rfl rfl rfl

theorem Stored.receiveGoaway {c : Connection} (stored : Stored c) (last : Nat)
    (code : ErrorCode) : Stored (ReceiveGoaway c last code).2 :=
  Records.Within.change stored _

theorem Stored.settingsWindow {c : Connection} (stored : Stored c) (size : Nat) :
    Stored (SettingsWindow c size) := Records.Within.change stored _

theorem Stored.localWindow {c : Connection} (stored : Stored c) (delta : Int) :
    Stored (LocalWindow c delta) := Records.Within.change stored _

theorem Stored.applySetting {c next : Connection} (stored : Stored c) (setting : Http2Spec.Setting)
    (applied : ApplySetting c setting = .ok next) : Stored next := by
  cases setting <;> simp only [ApplySetting] at applied
  all_goals repeat' split at applied
  all_goals cases applied
  all_goals first | exact stored | exact stored.settingsWindow _

theorem Stored.applySettings {c next : Connection} (stored : Stored c) (settings : List Http2Spec.Setting)
    (applied : ApplySettings c settings = .ok next) : Stored next := by
  induction settings generalizing c with
  | nil => cases applied; exact stored
  | cons setting settings ih =>
    simp only [ApplySettings] at applied
    cases single : ApplySetting c setting with
    | error code => simp [single] at applied
    | ok mid =>
      simp only [single] at applied
      exact ih (stored.applySetting setting single) applied

theorem Stored.receiveSettings {c : Connection} (stored : Stored c) (settings : List Http2Spec.Setting) :
    Stored (ReceiveSettings c settings).2 := by
  unfold ReceiveSettings
  split
  · rename_i mid applied
    exact (stored.applySettings settings applied).same rfl rfl rfl
  · exact stored.fail _

theorem Stored.receiveAck {c : Connection} (stored : Stored c) : Stored (ReceiveAck c).2 := by
  unfold ReceiveAck
  split
  · exact stored
  · split <;> exact Records.Within.change stored _

theorem stored_ite {condition : Prop} [Decidable condition] {left right : Output × Connection}
    (yes : condition → Stored left.2) (no : ¬condition → Stored right.2) :
    Stored (if condition then left else right).2 := by
  by_cases chosen : condition
  · simpa only [chosen, ↓reduceIte] using yes chosen
  · simpa only [chosen, ↓reduceIte] using no chosen

macro "stored_split" : tactic => `(tactic| repeat' (apply stored_ite <;> intro _))

section

attribute [local irreducible] Stored

set_option maxHeartbeats 4000000 in
theorem Stored.acceptFrame {c : Connection} (stored : Stored c) (direction : Direction)
    (id : Nat) (message : Message) : Stored (AcceptFrame c direction id message).2 := by
  cases direction <;> cases message <;>
    dsimp only [AcceptFrame, Id.run, Pure.pure] <;> stored_split
  all_goals first
    | exact stored
    | exact stored.same rfl rfl rfl
    | exact stored.receiveGoaway _ _
    | exact stored.receiveSettings _
    | exact stored.receiveAck
    | (apply Stored.changed stored _ <;> rfl)
    | exact stored.reset _ _ _
    | (apply Stored.establish; exact stored)
    | (apply Stored.establish; exact stored.debit _ _)
    | (apply stored.put_known
       intro erased
       simp [erased] at *)

end

@[simp] theorem high_debit (c : Connection) (direction : Direction) (message : Message) :
    high (DebitConnection c direction message) = high c := by
  cases message <;> cases direction <;> rfl

@[simp] theorem high_discard (c : Connection) (message : Message) :
    high (DiscardData c message) = high c := by cases message <;> rfl

theorem bound_ite {id : Nat} {condition : Prop} [Decidable condition]
    {left right : Output × Connection}
    (yes : condition → id ≤ high left.2) (no : ¬condition → id ≤ high right.2) :
    id ≤ high (if condition then left else right).2 := by
  by_cases chosen : condition
  · simpa only [chosen, ↓reduceIte] using yes chosen
  · simpa only [chosen, ↓reduceIte] using no chosen

macro "bound_split" : tactic => `(tactic| repeat' (apply bound_ite <;> intro _))

theorem Stored.accept_headers_covers {c : Connection} (stored : Stored c)
    (direction : Direction) (id : Nat) (last : Bool) :
    id ≤ high (AcceptFrame c direction id (.headers last)).2 := by
  cases direction <;> dsimp only [AcceptFrame, Id.run, Pure.pure] <;> bound_split
  all_goals first
    | exact establish_covers _ id _
    | (have zero : id = 0 := by simpa only [beq_iff_eq] using ‹(id == 0) = true›
       subst id
       exact Nat.zero_le _)
    | (have known : Lookup c id ≠ ({} : Stream) := by
         intro erased
         simp [erased, RfcState] at *
       simpa only [high_debit, high_discard] using stored.known_id id known)

set_option maxHeartbeats 4000000 in
theorem headers_receive_not_blocked (c : Connection) (id : Nat) (last : Bool) :
    FrameError c .receive id (.headers last) ≠ some .blocked := by
  have transition (state : Http2Spec.State) :
      Transition state .receive (.headers last) ≠ .blocked := by
    cases state <;> simp [Transition, HeadersTransition, Forbidden, RfcState]
  have result : Refines.Res (fun output => output ≠ some .blocked)
      (FrameError c .receive id (.headers last)) := by
    simp only [FrameError, Id.run]
    fe_cases
    all_goals unfold Refines.Res
    all_goals dsimp only [Pure.pure]
    all_goals first
      | (intro impossible; cases impossible; done)
      | (exfalso; simp_all)
  exact result

theorem Stored.closed {c : Connection} (stored : Stored c) (choice : Choice) (id : Nat)
    (message : Message) (closed : RfcState (Lookup c id).state = .closed) :
    Stored (Closed choice c id message).2 := by
  have bound : id ≤ high c := stored.known_id id (by
    intro erased
    simp [erased, RfcState] at closed)
  unfold Closed
  split
  · exact stored.acceptFrame _ _ _
  · apply ((stored.debit .receive message).discard message).put
    intro _
    simpa using bound
  · exact stored.fail _
  · exact stored.fail _

theorem Stored.closed_headers_covers {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (closed : RfcState (Lookup c id).state = .closed) :
    id ≤ high (Closed choice c id (.headers last)).2 := by
  have oldBound : id ≤ high c := stored.known_id id (by
    intro erased
    simp [erased, RfcState] at closed)
  unfold Closed
  split
  · exact stored.accept_headers_covers _ id last
  · change id ≤ high (DiscardData (DebitConnection c .receive (.headers last)) (.headers last))
    simpa only [high_debit, high_discard] using oldBound
  · exact oldBound
  · exact oldBound

theorem Stored.handleFrame {c : Connection} (stored : Stored c) (choice : Choice)
    (direction : Direction) (id : Nat) (message : Message) :
    Stored (HandleFrame choice c direction id message).2 := by
  unfold HandleFrame
  apply stored_ite <;> intro _
  · exact stored.fail _
  apply stored_ite <;> intro _
  · exact (stored.debit direction message).discard message
  generalize decision : FrameError c direction id message = fault
  cases fault with
  | none =>
    dsimp only
    apply stored_ite <;> intro guard
    · apply stored.closed choice id message
      simp only [Bool.and_eq_true, beq_iff_eq] at guard
      exact guard.2
    · exact stored.acceptFrame direction id message
  | some fault =>
    cases fault with
    | blocked => exact stored
    | connection code => exact stored.fail code
    | stream code =>
      dsimp only
      split
      · exact stored.fail code
      · apply stored_ite <;> intro _
        · exact stored.fail _
        · have kept := ((stored.debit direction message).discard message).reset
            id (StreamCode choice code) true
          cases result : Reset (DiscardData (DebitConnection c direction message) message)
              id (StreamCode choice code) true with
          | mk output next =>
            rw [result] at kept
            exact kept

theorem Stored.handled_headers_covers {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (reading : Ignored c .receive id (.headers last) = false)
    (healthy : (HandleFrame choice c .receive id (.headers last)).2.failure.isNone = true) :
    id ≤ high (HandleFrame choice c .receive id (.headers last)).2 := by
  cases decision : FrameError c .receive id (.headers last) with
  | none =>
    simp only [HandleFrame, Bool.false_eq_true, Bool.and_false, ↓reduceIte,
      reading, decision]
    apply bound_ite <;> intro closed
    · apply stored.closed_headers_covers choice id last
      simp only [Bool.and_eq_true, beq_iff_eq] at closed
      exact closed.2
    · exact stored.accept_headers_covers _ id last
  | some fault =>
    cases fault with
    | blocked => exact False.elim (headers_receive_not_blocked c id last decision)
    | connection code => simp [HandleFrame, reading, decision, Fail] at healthy
    | stream code =>
      by_cases escalated : choice.escalate = true
      · simp [HandleFrame, reading, decision, escalated, Fail] at healthy
      · have covers :=
          reset_covers (DiscardData (DebitConnection c .receive (.headers last)) (.headers last))
            id (StreamCode choice code) true
        cases result : Reset (DiscardData (DebitConnection c .receive (.headers last)) (.headers last))
            id (StreamCode choice code) true with
        | mk output next =>
          rw [result] at covers
          simpa [HandleFrame, reading, decision, escalated, result] using covers

theorem Stored.protocolFault {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) : Stored (ProtocolFault choice c id last).2 := by
  unfold ProtocolFault
  dsimp only
  apply stored_ite <;> intro guard
  · exact stored.closed choice id _ (by simpa only [beq_iff_eq] using guard)
  apply stored_ite <;> intro _
  · exact stored.fail _
  apply stored_ite <;> intro _
  · exact (stored.establish id _).reset _ _ _
  · exact stored.reset _ _ _

theorem Stored.malformedHeaders {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) : Stored (MalformedHeaders choice c id last).2 := by
  unfold MalformedHeaders
  apply stored_ite <;> intro _
  · exact stored
  split
  · exact stored.handleFrame choice _ id _
  · exact stored.protocolFault choice id last

theorem Stored.malformedPromise {c : Connection} (stored : Stored c) (choice : Choice)
    (id promised : Nat) : Stored (MalformedPromise choice c id promised).2 := by
  unfold MalformedPromise
  generalize result : HandleFrame choice c .receive id (.pushPromise promised) = stepped
  obtain ⟨output, next⟩ := stepped
  have kept := stored.handleFrame choice .receive id (.pushPromise promised)
  rw [result] at kept
  dsimp only at kept ⊢
  apply stored_ite <;> intro _
  · apply stored_ite <;> intro _
    · exact kept.fail _
    · exact kept.reset _ _ _
  · exact kept

theorem Stored.response_above_error {c : Connection} (stored : Stored c) (id : Nat) (last : Bool)
    (client : c.role = .client) (beyond : high c < id) :
    FrameError c .receive id (.headers last) = some (.connection .protocolError) := by
  have raw := Records.Within.default_above stored id beyond
  have looked := stored.lookup_above id beyond
  have nonzero : id ≠ 0 := by omega
  simp [FrameError, Id.run, Pure.pure, raw, looked, client, nonzero, Scope, Transition,
    HeadersTransition, SequenceAllowed, RfcState]

theorem Stored.response_id {c : Connection} (stored : Stored c) (id : Nat) (last : Bool)
    (client : c.role = .client) (accepted : FrameError c .receive id (.headers last) = none) :
    id ≤ high c := by
  by_contra above
  rw [stored.response_above_error id last client (by omega)] at accepted
  cases accepted

theorem Stored.response_above_handle {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (client : c.role = .client) (beyond : high c < id)
    (reading : Ignored c .receive id (.headers last) = false) :
    HandleFrame choice c .receive id (.headers last) = Fail c .protocolError := by
  simp [HandleFrame, reading, stored.response_above_error id last client beyond]

theorem Stored.response_above_malformed {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (client : c.role = .client) (beyond : high c < id)
    (reading : Ignored c .receive id (.headers last) = false) :
    MalformedHeaders choice c id last = Fail c .protocolError := by
  simp [MalformedHeaders, reading, stored.response_above_error id last client beyond,
    stored.response_above_handle choice id last client beyond reading]

theorem Stored.response_above_sized {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (size : Nat) (client : c.role = .client) (beyond : high c < id)
    (reading : Ignored c .receive id (.headers last) = false) :
    Sized choice c id last size = Fail c .protocolError := by
  have erased := stored.lookup_above id beyond
  simp [Sized, erased,
    stored.response_above_handle choice id last client beyond reading,
    stored.response_above_malformed choice id last client beyond reading, Fail]

theorem Stored.informational {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (status : Nat) : Stored (Informational choice c id last status).2 := by
  unfold Informational
  dsimp only
  apply stored_ite <;> intro _
  · exact stored
  apply stored_ite <;> intro malformed
  · exact stored.malformedHeaders choice id last
  split
  · exact stored.handleFrame choice _ id _
  · rename_i accepted
    apply stored_ite <;> intro closed
    · exact stored.closed choice id _ (by simpa only [beq_iff_eq] using closed)
    · apply stored.put
      intro _
      have client : c.role = .client := by cases role : c.role <;> simp_all
      exact stored.response_id id false client accepted

theorem Stored.sized {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (size : Nat) : Stored (Sized choice c id last size).2 := by
  unfold Sized
  dsimp only
  apply stored_ite <;> intro _
  · exact stored.handleFrame choice _ id _
  apply stored_ite <;> intro _
  · exact stored.malformedHeaders choice id last
  generalize result : HandleFrame choice c .receive id (.headers last) = stepped
  obtain ⟨output, next⟩ := stepped
  have kept := stored.handleFrame choice .receive id (.headers last)
  rw [result] at kept
  dsimp only at kept ⊢
  apply stored_ite <;> intro enabled
  · apply kept.put_known
    intro erased
    simp [erased] at enabled
  · exact kept

theorem Stored.protocolFault_covers {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool)
    (healthy : (ProtocolFault choice c id last).2.failure.isNone = true) :
    id ≤ high (ProtocolFault choice c id last).2 := by
  unfold ProtocolFault at healthy ⊢
  dsimp only at healthy ⊢
  apply bound_ite <;> intro closed
  · exact stored.closed_headers_covers choice id last (by simpa only [beq_iff_eq] using closed)
  · simp only [closed, ↓reduceIte] at healthy
    apply bound_ite <;> intro escalated
    · simp [escalated, Fail] at healthy
    · apply bound_ite <;> intro _
      · exact reset_covers _ id _ _
      · exact reset_covers _ id _ _

theorem Stored.malformedHeaders_covers {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (reading : Ignored c .receive id (.headers last) = false)
    (healthy : (MalformedHeaders choice c id last).2.failure.isNone = true) :
    id ≤ high (MalformedHeaders choice c id last).2 := by
  unfold MalformedHeaders at healthy ⊢
  simp only [reading, Bool.false_eq_true, ↓reduceIte] at healthy ⊢
  cases decision : FrameError c .receive id (.headers last) <;>
    simp only [decision] at healthy ⊢
  · exact stored.protocolFault_covers choice id last healthy
  · exact stored.handled_headers_covers choice id last reading healthy

theorem Stored.sized_covers {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (size : Nat)
    (reading : Ignored c .receive id (.headers last) = false)
    (healthy : (Sized choice c id last size).2.failure.isNone = true) :
    id ≤ high (Sized choice c id last size).2 := by
  unfold Sized at healthy ⊢
  dsimp only at healthy ⊢
  apply bound_ite <;> intro initial
  · simp only [initial, ↓reduceIte] at healthy
    exact stored.handled_headers_covers choice id last reading healthy
  · simp only [initial, ↓reduceIte] at healthy
    apply bound_ite <;> intro malformed
    · simp only [malformed, ↓reduceIte] at healthy
      exact stored.malformedHeaders_covers choice id last reading healthy
    · simp only [malformed, ↓reduceIte] at healthy
      generalize result : HandleFrame choice c .receive id (.headers last) = pair at healthy ⊢
      obtain ⟨out, next⟩ := pair
      dsimp only at healthy ⊢
      have covers (alive : next.failure.isNone = true) : id ≤ high next := by
        have original := stored.handled_headers_covers choice id last reading
        rw [result] at original
        exact original alive
      apply bound_ite <;> intro written
      · change id ≤ high next
        exact covers (by simpa only [written, Bool.false_eq_true, ↓reduceIte, Put] using healthy)
      · exact covers (by simpa only [written, Bool.false_eq_true, ↓reduceIte, Put] using healthy)

structure HeadResult (before : Connection) (id : Nat) (last : Bool) (result : Output × Connection) : Prop where
  stored : Stored result.2
  covers : Ignored before .receive id (.headers last) = false →
    result.2.failure.isNone = true → id ≤ high result.2

theorem HeadResult.put {before : Connection} {id : Nat} {last : Bool}
    {result : Output × Connection} (good : HeadResult before id last result) (stream : Stream)
    (reading : Ignored before .receive id (.headers last) = false)
    (healthy : result.2.failure.isNone = true) : Stored (Put result.2 id stream) :=
  good.stored.put id stream (fun _ => good.covers reading healthy)

theorem Stored.handledHead {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) : HeadResult c id last (HandleFrame choice c .receive id (.headers last)) :=
  ⟨stored.handleFrame choice _ id _, stored.handled_headers_covers choice id last⟩

theorem Stored.sizedHead {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (size : Nat) : HeadResult c id last (Sized choice c id last size) :=
  ⟨stored.sized choice id last size, stored.sized_covers choice id last size⟩

theorem Stored.semanticHeaders {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (last : Bool) (fields : Fields) : Stored (SemanticHeaders choice c id last fields).2 := by
  unfold SemanticHeaders
  dsimp only
  split
  · apply stored_ite <;> intro _
    · exact stored.malformedHeaders choice id last
    · rename_i length _
      have good : HeadResult c id last (match length with
          | none => HandleFrame choice c .receive id (.headers last)
          | some size => Sized choice c id last size) := by
        cases length
        · exact stored.handledHead choice id last
        · exact stored.sizedHead choice id last _
      apply stored_ite <;> intro refused
      · exact good.stored
      · apply good.put
        · cases ignored : Ignored c .receive id (.headers last) <;> simp_all
        · apply Option.isSome_eq_false_iff.mp
          apply Bool.eq_false_iff.mpr
          intro present
          apply refused
          exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr present)))
  · apply stored_ite <;> intro _
    · exact stored.malformedHeaders choice id last
    apply stored_ite <;> intro _
    · exact stored.informational choice id last _
    rename_i length _ _
    have good : ∀ empty : Bool, HeadResult c id last
        (if empty then HandleFrame choice c .receive id (.headers last)
        else match length with
          | none => HandleFrame choice c .receive id (.headers last)
          | some size => Sized choice c id last size) := by
      intro empty
      by_cases chosen : empty = true
      · simpa only [chosen, ↓reduceIte] using stored.handledHead choice id last
      · simp only [chosen]
        cases length
        · exact stored.handledHead choice id last
        · exact stored.sizedHead choice id last _
    apply stored_ite <;> intro refused
    · exact (good _).stored
    · apply (good _).put
      · cases ignored : Ignored c .receive id (.headers last) <;> simp_all
      · apply Option.isSome_eq_false_iff.mp
        apply Bool.eq_false_iff.mpr
        intro present
        apply refused
        exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr
          (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr present)))))
  · apply stored_ite <;> intro _
    · exact stored.malformedHeaders choice id last
    · exact stored.handleFrame choice _ id _
  · exact stored.malformedHeaders choice id last

structure SentHead (id : Nat) (result : Output × Connection) : Prop where
  stored : Stored result.2
  covers : result.1.wire.isEmpty = false → id ≤ high result.2

theorem Stored.sentHead {c : Connection} (stored : Stored c) (id : Nat) (last : Bool) :
    SentHead id (HandleFrame {} c .send id (.headers last)) := by
  refine ⟨stored.handleFrame {} .send id (.headers last), ?_⟩
  intro nonempty
  have accepted := Refines.handle_send_none nonempty
  simpa [HandleFrame, Ignored, accepted] using stored.accept_headers_covers .send id last

theorem SentHead.put {id : Nat} {result : Output × Connection}
    (good : SentHead id result) (stream : Stream) (nonempty : result.1.wire.isEmpty = false) :
    SentHead id (result.1, Put result.2 id stream) := by
  refine ⟨good.stored.put id stream (fun _ => good.covers nonempty), ?_⟩
  intro _
  exact good.covers nonempty

theorem sent_ite {id : Nat} {condition : Prop} [Decidable condition]
    {left right : Output × Connection}
    (yes : condition → SentHead id left) (no : ¬condition → SentHead id right) :
    SentHead id (if condition then left else right) := by
  by_cases chosen : condition
  · simpa only [chosen, ↓reduceIte] using yes chosen
  · simpa only [chosen, ↓reduceIte] using no chosen

theorem Stored.sendHeaders {c : Connection} (stored : Stored c) (id : Nat) (last : Bool)
    (fields : Fields) : Stored (SendHeaders c id last fields).2 := by
  have send : ∀ (length : Option Nat) (empty tunnel : Bool),
      SentHead id (if (last && !empty && !tunnel && length.any (· != 0)) = true then
        (({} : Output), c) else
        if (HandleFrame {} c .send id (.headers last)).1.wire.isEmpty = true then
          HandleFrame {} c .send id (.headers last)
        else ((HandleFrame {} c .send id (.headers last)).1,
          Put (HandleFrame {} c .send id (.headers last)).2 id
            { Lookup (HandleFrame {} c .send id (.headers last)).2 id with
              sendDeclared := if empty || tunnel then none else length.map capLength
              sendNoContent := empty
              tunnel := tunnel })) := by
    intro length empty tunnel
    have good := stored.sentHead id last
    apply sent_ite <;> intro _
    · exact ⟨stored, by simp⟩
    apply sent_ite <;> intro noRoom
    · exact good
    · exact good.put _ (Bool.eq_false_iff.mpr noRoom)
  unfold SendHeaders
  dsimp only
  split
  · apply stored_ite <;> intro _
    · exact stored
    · rename_i length _
      have good := send length false false
      apply stored_ite <;> intro noRoom
      · exact good.stored
      · exact (good.put _ (Bool.eq_false_iff.mpr noRoom)).stored
  · apply stored_ite <;> intro _
    · exact stored
    apply stored_ite <;> intro _
    · apply stored_ite <;> intro _
      · exact stored
      · exact stored.handleFrame {} .send id (.interim _)
    apply stored_ite <;> intro _
    · exact stored
    · exact (send _ _ _).stored
  · apply stored_ite <;> intro _
    · exact stored
    · exact stored.handleFrame {} .send id (.headers last)
  · exact stored

theorem accept_promise_covers (c : Connection) (direction : Direction) (parent promised : Nat)
    (nonzero : parent ≠ 0) :
    promised ≤ high (AcceptFrame c direction parent (.pushPromise promised)).2 := by
  have notZero : (parent == 0) = false := by simp [nonzero]
  dsimp only [AcceptFrame, Id.run, Pure.pure]
  simp only [notZero, Bool.false_eq_true, ↓reduceIte, ite_self]
  exact establish_covers _ promised _

/-- A newly submitted PUSH_PROMISE can cause metadata on the promised stream
    only after the actual kernel committed that transmission. -/
theorem sent_promise_covers (c : Connection) (parent promised : Nat)
    (member : Wire.frame parent (.pushPromise promised) ∈
      (Advance {} c (.frame .send parent (.pushPromise promised))).1.wire) :
    promised ≤ high (Advance {} c (.frame .send parent (.pushPromise promised))).2 := by
  by_cases failed : c.failure.isSome = true
  · simp [Advance, failed] at member
  by_cases closed : c.transportClosed = true
  · simp [Advance, failed, closed] at member
  have actual : Advance {} c (.frame .send parent (.pushPromise promised)) =
      HandleFrame {} c .send parent (.pushPromise promised) := by
    simp [Advance, failed, closed, Assemble]
  rw [actual] at member ⊢
  have nonempty : (HandleFrame {} c .send parent (.pushPromise promised)).1.wire.isEmpty = false := by
    cases queue : (HandleFrame {} c .send parent (.pushPromise promised)).1.wire <;> simp_all
  have accepted := Refines.handle_send_none nonempty
  have positive := Refines.frameError_none_pos c .send parent (.pushPromise promised) trivial accepted
  simpa [HandleFrame, Ignored, accepted] using
    accept_promise_covers c .send parent promised (Nat.ne_of_gt positive)

def PromiseFor (promised parent : Nat) (result : Output × Connection) : Prop :=
  result.1.events.contains (.promised promised parent) = true → promised ≤ high result.2

theorem promise_ite {promised parent : Nat} {condition : Prop} [Decidable condition]
    {left right : Output × Connection}
    (yes : condition → PromiseFor promised parent left)
    (no : ¬condition → PromiseFor promised parent right) :
    PromiseFor promised parent (if condition then left else right) := by
  by_cases chosen : condition
  · simpa only [chosen, ↓reduceIte] using yes chosen
  · simpa only [chosen, ↓reduceIte] using no chosen

theorem promise_fail (c : Connection) (code : ErrorCode) (promised parent : Nat) :
    PromiseFor promised parent (Fail c code) := by
  intro member
  simp [Fail] at member

theorem promise_reset (c : Connection) (id : Nat) (code : ErrorCode) (send : Bool)
    (promised parent : Nat) : PromiseFor promised parent (Reset c id code send) := by
  intro member
  simp only [Reset] at member
  split at member <;> simp at member

theorem promise_accept (c : Connection) (direction : Direction) (parent promised : Nat) :
    PromiseFor promised parent (AcceptFrame c direction parent (.pushPromise promised)) := by
  intro member
  by_cases zero : parent = 0
  · simp [AcceptFrame, zero] at member
  · exact accept_promise_covers c direction parent promised zero

theorem promise_closed (choice : Choice) (c : Connection) (parent promised : Nat) :
    PromiseFor promised parent (Closed choice c parent (.pushPromise promised)) := by
  unfold Closed
  split
  · exact promise_accept c .receive parent promised
  · intro member; simp at member
  · exact promise_fail c _ promised parent
  · exact promise_fail c _ promised parent

theorem promise_handle (choice : Choice) (c : Connection) (parent promised : Nat) :
    PromiseFor promised parent (HandleFrame choice c .receive parent (.pushPromise promised)) := by
  unfold HandleFrame
  apply promise_ite <;> intro _
  · exact promise_fail c _ promised parent
  apply promise_ite <;> intro _
  · intro member; simp at member
  generalize decision : FrameError c .receive parent (.pushPromise promised) = fault
  cases fault with
  | none =>
    dsimp only
    apply promise_ite <;> intro _
    · exact promise_closed choice c parent promised
    · exact promise_accept c .receive parent promised
  | some fault =>
    cases fault with
    | blocked => intro member; simp at member
    | connection code => exact promise_fail c code promised parent
    | stream code =>
      dsimp only
      apply promise_ite <;> intro _
      · exact promise_fail c _ promised parent
      · exact promise_reset
          (DiscardData (DebitConnection c .receive (.pushPromise promised)) (.pushPromise promised))
            parent (StreamCode choice code) true promised parent

section

attribute [local irreducible] Stored

set_option maxHeartbeats 4000000 in
theorem Stored.complete {c : Connection} (stored : Stored c) (choice : Choice) (id : Nat)
    (block : Block) (fields : Fields) : Stored (Complete choice c id block fields).2 := by
  cases block <;> cases fields <;> dsimp only [Complete]
  all_goals
    try
      first
      | exact stored
      | exact stored.handleFrame choice _ id _
      | exact stored.sized choice id _ _
      | exact stored.informational choice id _ _
      | exact stored.malformedHeaders choice id _
      | exact stored.malformedPromise choice id _
      | exact stored.semanticHeaders choice id _ _
  all_goals
    apply stored_ite <;> intro _
    · exact stored.malformedPromise choice id _
    · rename_i promised head connect length _
      have kept := stored.handleFrame choice .receive id (.pushPromise promised)
      have covers := promise_handle choice c id promised
      generalize result : HandleFrame choice c .receive id (.pushPromise promised) = pair at kept covers ⊢
      obtain ⟨out, next⟩ := pair
      dsimp only at kept covers ⊢
      apply stored_ite <;> intro indicated
      · apply kept.put
        intro _
        apply covers
        exact (Bool.and_eq_true_iff.mp indicated).2
      · exact kept

set_option maxHeartbeats 4000000 in
theorem Stored.assemble {c : Connection} (stored : Stored c) (choice : Choice)
    (direction : Direction) (id : Nat) (message : Message) :
    Stored (Assemble choice c direction id message).2 := by
  unfold Assemble
  apply stored_ite <;> intro _
  · exact stored.handleFrame {} direction id message
  cases block : c.block with
  | some pending =>
    cases message <;> dsimp only
    all_goals try exact stored.fail _
    all_goals
      rename_i fields
      apply stored_ite <;> intro _
      · cases fields <;> dsimp only
        all_goals first
          | exact stored
          | (apply Stored.complete; exact stored.same rfl rfl rfl)
      · exact stored.fail _
  | none =>
    cases message <;> dsimp only
    all_goals
      try
        first
        | exact stored.fail _
        | exact stored.informational choice id _ _
        | exact stored.handleFrame choice _ id _
    all_goals
      first
      | (apply stored_ite
         · intro _
           apply stored_ite
           · intro _; exact stored.fail _
           · intro _; exact stored.reset _ _ _
         · intro _; exact stored)
      | (split
         all_goals
           first
           | exact stored.complete choice id _ _
           | (apply stored_ite
              · intro _; exact stored.fail _
              · intro _; exact stored.same rfl rfl rfl))

set_option maxHeartbeats 4000000 in
theorem Stored.sizeError {c : Connection} (stored : Stored c) (choice : Choice)
    (id : Nat) (fault : SizeFault) : Stored (SizeError choice c id fault).2 := by
  unfold SizeError
  dsimp only
  stored_split
  all_goals
    try
      first
      | exact stored.fail _
      | (apply Stored.reset; exact (stored.debit .receive _).discard _)
  all_goals
    apply Stored.put
    · exact (stored.debit .receive _).discard _
    · intro _
      have known : Lookup c id ≠ ({} : Stream) := by
        intro erased
        simp [erased, RfcState] at *
      simpa only [high_debit, high_discard] using stored.known_id id known

end

theorem Stored.shutdown {c : Connection} (stored : Stored c) (last : Nat) :
    Stored (Shutdown c last).2 := Records.Within.change stored _

theorem Stored.transportLost {c : Connection} (stored : Stored c) :
    Stored (TransportLost c).2 := Records.Within.change stored _

section

attribute [local irreducible] Stored

set_option maxHeartbeats 4000000 in
theorem Stored.advance {c : Connection} (stored : Stored c) (choice : Choice) (input : Http2Spec.Input) :
    Stored (Advance choice c input).2 := by
  unfold Advance
  apply stored_ite <;> intro _
  · exact stored
  cases input with
  | frame direction id message =>
    dsimp only
    apply stored_ite <;> intro _
    · apply stored_ite <;> intro _
      · exact stored
      · exact stored.assemble choice direction id message
    apply stored_ite <;> intro _
    · exact stored
    apply stored_ite <;> intro _
    · exact stored.assemble choice direction id message
    split
    · apply Stored.assemble
      exact stored.same rfl rfl rfl
    · exact stored.fail _
  | sizeError id fault =>
    dsimp only
    apply stored_ite <;> intro _
    · exact stored
    apply stored_ite <;> intro _
    · exact stored.fail _
    · exact stored.sizeError choice id fault
  | settings values =>
    dsimp only
    apply stored_ite <;> intro _
    · apply stored_ite <;> intro _ <;> exact stored.same rfl rfl rfl
    · exact stored
  | deliver id bytes =>
    dsimp only
    apply stored_ite <;> intro delivered
    · apply Stored.put_known
      · exact stored.same rfl rfl rfl
      · change Lookup c id ≠ ({} : Stream)
        intro erased
        simp [erased] at delivered
        omega
    · exact stored
  | endStream id =>
    dsimp only
    apply stored_ite <;> intro delivered
    · apply stored.put_known
      intro erased
      simp [erased] at delivered
    · exact stored
  | closed id =>
    dsimp only
    apply stored_ite <;> intro delivered
    · apply stored.put_known
      intro erased
      simp [erased] at delivered
    · exact stored
  | connectionError code => exact stored.fail code
  | shutdown last =>
    dsimp only
    apply stored_ite <;> intro _
    · exact stored.shutdown last
    · exact stored
  | finish =>
    dsimp only
    apply stored_ite <;> intro _
    · split <;> exact stored.same rfl rfl rfl
    · exact stored
  | pause => exact stored
  | sendHeaders id last fields =>
    dsimp only
    apply stored_ite <;> intro _
    · exact stored
    · exact stored.sendHeaders id last fields
  | tick milliseconds => exact stored.same rfl rfl rfl
  | settingsTimeout =>
    dsimp only
    apply stored_ite <;> intro _
    · exact stored.fail _
    · exact stored
  | transportLost =>
    dsimp only
    apply stored_ite <;> intro _
    · exact stored
    · exact stored.transportLost
  | terminate =>
    dsimp only
    apply stored_ite <;> intro _
    · exact stored
    · exact stored.transportLost.same rfl rfl rfl
  | tunnelConnected id =>
    dsimp only
    apply stored_ite <;> intro connected
    · apply stored.put_known
      intro erased
      simp [erased] at connected
    · exact stored
  | tunnelFailed id =>
    dsimp only
    apply stored_ite <;> intro _
    · exact stored.reset id .connectError true
    · exact stored

end

#print axioms Stored.complete
#print axioms Stored.assemble
#print axioms Stored.sizeError
#print axioms Stored.advance
#print axioms sent_promise_covers

end Http2Spec.Interface.StorageInvariant
