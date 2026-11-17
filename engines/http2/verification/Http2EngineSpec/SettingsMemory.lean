import Http2EngineSpec.SettingsKernel

namespace Http2Spec.Interface.SettingsMemory

open HpackMemory

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem replaceNoticeError_within (selected : Option ErrorCode) (note : Notice)
    (within : NoticeWithin Limit note) : NoticeWithin Limit (replaceNoticeError selected note) := by
  cases event : note.event <;> first
    | (simp [NoticeWithin, replaceNoticeError, event]; done)
    | simpa [NoticeWithin, replaceNoticeError, event] using within

theorem state_ite {p : Prop} [Decidable p] {a b : State}
    (ha : p → StateWithin a) (hb : ¬p → StateWithin b) :
    StateWithin (if p then a else b) := by
  split <;> first | apply ha; assumption | apply hb; assumption

def paddingErrorFor (options : Options) (input : Input) : Bool :=
  options.rejectNonzeroPadding && (match input with
    | .receive (.data _ _ p _) _ | .receive (.headers _ _ _ p _ _) _ |
      .receive (.pushPromise _ _ p _ _) _ => p.any (fun (bs : Bytes) => bs.any (· != 0))
    | _ => false)

def overloadedFor (s : State) (input : Input) : Bool := match input with
  | .receive f decoded =>
    s.wire.length + s.events.length + s.processFields.length + s.fragments.length ≥ s.outputLimit ||
    (s.fragments.map fragmentSize).sum + fragmentSize f > s.blockLimit ||
    decoded.any (fun (fs : List Field) => (fs.map (fun field => field.name.length + field.value.length + 32)).sum > s.blockLimit)
  | _ => false

theorem rejectedHead_within (s base : State) (input : Input) (note : Notice)
    (member : note ∈ (rejectedHead s base input).toList) : NoticeWithin tableLimit note := by
  cases range : headerRange s input with
  | none => simp [rejectedHead, range] at member
  | some r =>
    rcases r with ⟨id, last, complete, octets⟩
    simp only [rejectedHead, range, Option.bind_eq_bind, Option.bind_some] at member
    split at member
    · simp at member
    · simp only [Option.toList_some, List.mem_singleton] at member
      subst note
      trivial

theorem attempted_within (options : Options) (s : State) (input : Input) (h : StateWithin s) :
    StateWithin (attempted options s input) := by
  classical
  unfold attempted
  split
  all_goals first
    | (apply baseAdvance_within; exact h)
    | skip
  try dsimp only
  apply state_ite <;> intro _
  · exact h
  · have hb := baseAdvance_within options.receiver
        { s with wire := [], events := [], processFields := [] } input ⟨h.1, by simp⟩
    set base := baseAdvance options.receiver
      { s with wire := [], events := [], processFields := [] } input with baseEq
    change StateWithin base at hb
    let paddingError := paddingErrorFor options input
    let overloaded := overloadedFor s input
    let safeBatch : State :=
      if (paddingError || overloaded) && s.engine.failure.isNone && !s.engine.transportClosed then
        { s with
          engine := (Fail s.engine (if paddingError then .protocolError else .enhanceYourCalm)).2
          wire := (Fail s.engine (if paddingError then .protocolError else .enhanceYourCalm)).1.wire.map
            (transmission input)
          events := (Fail s.engine (if paddingError then .protocolError else .enhanceYourCalm)).1.events.map
            (fun event => Notice.mk event none [])
          processFields := [] }
      else base
    have hp : StateWithin safeBatch := by
      dsimp only [safeBatch]
      apply state_ite <;> intro _
      · have failure := good_fail s.engine (if paddingError then .protocolError else .enhanceYourCalm) h.1
        refine ⟨failure.1, ?_⟩
        intro note member
        obtain ⟨event, inFailure, rfl⟩ := List.mem_map.mp member
        have valid := failure.2 event inFailure
        cases event <;> exact valid
      · exact hb
    refine ⟨hp.1.same rfl rfl rfl rfl, ?_⟩
    · intro note member
      rcases List.mem_append.mp member with ordinary | rejected
      · rcases List.mem_append.mp ordinary with old | mapped
        · exact h.2 note old
        · obtain ⟨original, inProtected, rfl⟩ := List.mem_map.mp mapped
          apply replaceNoticeError_within
          exact hp.2 original inProtected
      · exact rejectedHead_within _ _ _ _ rejected

theorem overflowed_within (s : State) (h : StateWithin s) (rejected : Option (Nat × Nat) := none) :
    StateWithin (overflowed s rejected) := by
  refine ⟨h.1.same rfl rfl rfl rfl, ?_⟩
  intro note member
  rcases List.mem_append.mp member with old | fresh
  · exact h.2 note old
  · obtain ⟨event, inFailure, rfl⟩ := List.mem_map.mp fresh
    have valid := (good_fail s.engine .enhanceYourCalm h.1).2 event inFailure
    cases event <;> try exact valid
    rcases rejected with _ | ⟨id, octets⟩ <;> trivial

theorem proposed_within (options : Options) (s : State) (input : Input) (h : StateWithin s) :
    StateWithin (proposed options s input) := by
  unfold proposed
  repeat' apply state_ite <;> intro _
  all_goals first | exact overflowed_within s h _ | exact h | exact attempted_within options s input h

theorem sweep_within (s : State) (h : StateWithin s) : StateWithin (sweep s) :=
  ⟨h.1.same rfl rfl rfl rfl, h.2⟩

theorem advance_within (options : Options) (s : State) (input : Input) (h : StateWithin s) :
    StateWithin (advance options s input) := by
  unfold advance
  split
  · exact sweep_within _ (proposed_within options s input h)
  · exact h

theorem start_within (cfg : Config) (s : State) (started : cfg.start = some s) :
    StateWithin s := by
  have metadata := Histories.start_settings_bounded cfg s started
  unfold Config.start initial at started
  split at started
  · rename_i valid
    have settingsValid : cfg.ours.Valid = true := by
      by_cases checked : cfg.ours.Valid = true
      · exact checked
      · have invalid := Bool.eq_false_iff.mpr checked
        simp [invalid] at valid
    cases started
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, metadata⟩, ?_⟩
    · change 4096 ≤ 4294967295
      omega
    · intro v member
      simp only [Initial, List.mem_singleton] at member
      cases member
      exact valid_header cfg.ours settingsValid
    · intro entries member
      simp only [Initial, List.mem_singleton] at member
      cases member
      exact entries_within cfg.role cfg.ours (valid_header cfg.ours settingsValid)
    · intro v waiting
      cases waiting
    · change 16384 ≤ MaxFrame
      decide
    · simp
  · cases started

/-- RFC 9113 section 6.5: every snapshot and stored instruction that can
    later change the HPACK decoder remains within the 32-bit wire range.
    Every queued instruction notice has the same bound. -/
theorem reachable_settings_state_within {σ : Type} (e : Engine σ) (ob : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) : StateWithin (e.view s) := by
  induction reachable with
  | start s started =>
    have agreement := ob.start cfg
    rw [started] at agreement
    exact start_within cfg (e.view s) agreement.symm
  | step s input reachable ih =>
    obtain ⟨options, _, advanced⟩ := ob.step cfg s input reachable
    rw [← advanced]
    exact advance_within options (e.view s) input ih

/-- Every newly queued HPACK table-size instruction has a wire-sized
    value, for every direct step from every reachable engine state. -/
theorem reachable_settings_notices_within {σ : Type} (e : Engine σ) (ob : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) (input : Input) :
    ∀ note ∈ newNotices (e.view s) (e.view (e.step s input).2) input,
      NoticeWithin HpackMemory.tableLimit note := by
  have next := reachable_settings_state_within e ob cfg (e.step s input).2
    (.step s input reachable)
  intro note member
  exact next.2 note (List.mem_of_mem_drop member)

/-- Pending frame snapshots, timestamps and original ordered instruction
    lists obey the existing native SETTINGS budget at every reachable state.
    This is a consequence of the transition walk, not an engine premise. -/
theorem reachable_settings_counts {σ : Type} (e : Engine σ) (ob : Obligations e)
    (cfg : Config) (s : σ) (reachable : e.Reachable cfg s) :
    (e.view s).engine.unacked.length ≤ (e.view s).engine.settingsLimit ∧
    (e.view s).engine.settingsSentAt.length = (e.view s).engine.unacked.length ∧
    (e.view s).engine.unackedEntries.length = (e.view s).engine.unacked.length ∧
    (∀ entries ∈ (e.view s).engine.unackedEntries, 6 * entries.length ≤ MaxFrame) := by
  have bound := (reachable_settings_state_within e ob cfg s reachable).1.metadata
  exact ⟨bound.settings, bound.timestamps, bound.entries, bound.entrySizes⟩

#print axioms good_advance
#print axioms advance_within
#print axioms reachable_settings_state_within
#print axioms reachable_settings_notices_within
#print axioms reachable_settings_counts

end Http2Spec.Interface.SettingsMemory
