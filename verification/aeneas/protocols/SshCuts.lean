import SshProofs

open Aeneas Aeneas.Std Result
open fictionet_protocols

namespace SshCuts

noncomputable section
set_option linter.unusedSimpArgs false

private def bytes : fictionet_core.Source (List U8) U8 where
  ready := fictionet_core.Source.ready.default U8
  skip := fictionet_core.Source.skip.default U8
  next input := match input with
    | [] => ok (none, [])
    | byte :: rest => ok (some byte, rest)

private def advance (s : ssh.ReadOctets) (byte : U8) : Result ssh.ReadOctets := do
  let (result, state) ← ssh.ReadOctets.impl.byte s byte
  match result with
  | .Ok _ => ok state
  | .Err error => ok { state with done := true, out := some (.Err error) }

private def feed : List U8 → ssh.ReadOctets → Result ssh.ReadOctets
  | [], s => ok s
  | byte :: rest, s =>
    if s.done then ok s else do
      let state ← advance s byte
      feed rest state

private theorem bind_ext {α β : Type} (m : Result α) (f g : α → Result β)
    (h : ∀ x, f x = g x) : Std.bind m f = Std.bind m g := by
  rw [funext h]

private theorem feed_stopped (input : List U8) (s : ssh.ReadOctets)
    (stopped : s.done = true) : feed input s = ok s := by
  cases input <;> simp [feed, stopped]

private theorem feed_append (front back : List U8) (s : ssh.ReadOctets) :
    feed (front ++ back) s = (do let state ← feed front s; feed back state) := by
  induction front generalizing s with
  | nil => simp [feed]
  | cons byte rest ih =>
    by_cases stopped : s.done = true
    · simp [feed, stopped, feed_stopped back s stopped]
    · simp only [List.cons_append, feed, stopped, Bool.false_eq_true, ↓reduceIte]
      rw [Std.bind_assoc]
      exact bind_ext _ _ _ (fun state => ih state)

private def loopState (s : ssh.ReadOctets) (input : List U8) (did : Bool) :
    Result ssh.ReadOctets := do
  let (state, length, header, limit, done, out, _, _) ←
    ssh.ReadOctets.Insts.Fictionet_coreSMU8.step_loop bytes s input did
  ok { state, length, header, limit, done, out }

private theorem loop_feed (input : List U8) (s : ssh.ReadOctets) (did : Bool) :
    loopState s input did = feed input s := by
  induction input generalizing s did with
  | nil =>
    unfold loopState
    rw [ssh.ReadOctets.Insts.Fictionet_coreSMU8.step_loop]
    cases hd : s.done <;> simp [bytes, hd, feed] <;> cases s <;> simp_all
  | cons byte rest ih =>
    unfold loopState
    rw [ssh.ReadOctets.Insts.Fictionet_coreSMU8.step_loop]
    by_cases hd : s.done = true
    · simp [hd, feed]
      cases s
      simp_all
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, bytes, bind_ok, feed, advance,
        uncurry_apply_pair]
      simp only [Std.bind_assoc]
      apply bind_ext
      intro result
      rcases result with ⟨result, state⟩
      cases result <;> simpa [loopState, bind_ok, bytes] using ih _ true

/-- Run the actual translated string machine on a finite source, keeping
the complete parser state, including pending values and spans. -/
def step (s : ssh.ReadOctets) (now : fictionet_core.Time) (input : List U8) :
    Result ssh.ReadOctets := do
  let (_, state, _) ← ssh.ReadOctets.Insts.Fictionet_coreSMU8.step bytes s now input
  ok state

private theorem step_feed (s : ssh.ReadOctets) (now : fictionet_core.Time)
    (input : List U8) : step s now input = feed input s := by
  unfold step ssh.ReadOctets.Insts.Fictionet_coreSMU8.step
  rw [Std.bind_assoc]
  have h := loop_feed input s false
  unfold loopState at h
  rw [← h]
  apply bind_ext
  intro result
  rcases result with ⟨state, length, header, limit, done, out, rest, did⟩
  cases did <;> simp

/-- RFC 4251 section 5: any two pieces give the same complete string
parser state as their concatenation, including errors and output spans.
The time supplied to either call has no effect on the parse. -/
theorem string_cut (s : ssh.ReadOctets) (first second : fictionet_core.Time)
    (front back : List U8) :
    step s first (front ++ back) =
      (do let state ← step s first front; step state second back) := by
  simp only [step_feed]
  exact feed_append front back s

private theorem feed_total (input : List U8) (s : ssh.ReadOctets)
    (kind : s.state.kind = .Binary ∨ s.state.kind = .Mpint) :
    ∃ state, feed input s = ok state ∧ state.state.kind = s.state.kind := by
  induction input generalizing s with
  | nil => exact ⟨s, rfl, rfl⟩
  | cons byte rest ih =>
    by_cases stopped : s.done = true
    · exact ⟨s, feed_stopped _ _ stopped, rfl⟩
    · obtain ⟨result, state, hbyte, hkind⟩ := SshProofs.string_byte_total s byte kind
      have state_kind : state.state.kind = .Binary ∨ state.state.kind = .Mpint := by
        simpa only [hkind] using kind
      cases result with
      | Ok _ =>
        obtain ⟨last, hfeed, hlast⟩ := ih state state_kind
        refine ⟨last, ?_, hlast.trans hkind⟩
        simp [feed, stopped, advance, hbyte, hfeed]
      | Err error =>
        let failed := { state with done := true, out := some (.Err error) }
        refine ⟨failed, ?_, hkind⟩
        simp [feed, stopped, advance, hbyte, feed_stopped rest failed rfl]
        exact feed_stopped rest failed rfl

/-- RFC 4251 section 5: binary-string and mpint machine steps on every
finite byte source return normally, even when the wire data is malformed. -/
theorem string_step_total (s : ssh.ReadOctets) (now : fictionet_core.Time)
    (input : List U8) (kind : s.state.kind = .Binary ∨ s.state.kind = .Mpint) :
    ∃ schedule state remaining,
      ssh.ReadOctets.Insts.Fictionet_coreSMU8.step bytes s now input =
        ok (schedule, state, remaining) ∧ state.state.kind = s.state.kind := by
  obtain ⟨state, hfeed, hkind⟩ := feed_total input s kind
  have hstep : step s now input = ok state := by
    simpa only [step_feed] using hfeed
  unfold step at hstep
  have total : ∃ output,
      ssh.ReadOctets.Insts.Fictionet_coreSMU8.step bytes s now input = ok output := by
    cases hresult : ssh.ReadOctets.Insts.Fictionet_coreSMU8.step bytes s now input <;>
      simp_all [hresult]
  obtain ⟨⟨schedule, found, remaining⟩, hreturn⟩ := total
  simp only [hreturn, bind_ok, uncurry_apply_pair, ok.injEq] at hstep
  exact ⟨schedule, found, remaining, hreturn, hstep ▸ hkind⟩

#print axioms string_cut
#print axioms string_step_total

namespace Lines

private def advance (s : ssh.Lines) (byte : U8) : Result ssh.Lines := do
  let (result, state) ← ssh.Lines.impl.byte s byte
  match result with
  | .Ok _ => ok state
  | .Err error => ok { state with done := true, out := some (.Err error) }

private def feed : List U8 → ssh.Lines → Result ssh.Lines
  | [], s => ok s
  | byte :: rest, s =>
    if s.done then ok s else do
      let state ← advance s byte
      feed rest state

private theorem feed_stopped (input : List U8) (s : ssh.Lines)
    (stopped : s.done = true) : feed input s = ok s := by
  cases input <;> simp [feed, stopped]

private theorem feed_append (front back : List U8) (s : ssh.Lines) :
    feed (front ++ back) s = (do let state ← feed front s; feed back state) := by
  induction front generalizing s with
  | nil => simp [feed]
  | cons byte rest ih =>
    by_cases stopped : s.done = true
    · simp [feed, stopped, feed_stopped back s stopped]
    · simp only [List.cons_append, feed, stopped, Bool.false_eq_true, ↓reduceIte]
      rw [Std.bind_assoc]
      exact bind_ext _ _ _ (fun state => ih state)

private def loopState (s : ssh.Lines) (input : List U8) (did : Bool) :
    Result ssh.Lines := do
  let (used, identification, protocol, software, comments, protocol_matches,
      carriage, done, out, _, _) ←
    ssh.Lines.Insts.Fictionet_coreSMU8.step_loop bytes s input did
  ok (ssh.Lines.mk used identification protocol software comments protocol_matches
    carriage done out)

private theorem loop_feed (input : List U8) (s : ssh.Lines) (did : Bool) :
    loopState s input did = feed input s := by
  induction input generalizing s did with
  | nil =>
    unfold loopState
    rw [ssh.Lines.Insts.Fictionet_coreSMU8.step_loop]
    cases hd : s.done <;> simp [bytes, hd, feed] <;> cases s <;> simp_all
  | cons byte rest ih =>
    unfold loopState
    rw [ssh.Lines.Insts.Fictionet_coreSMU8.step_loop]
    by_cases hd : s.done = true
    · simp [hd, feed]
      cases s
      simp_all
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, bytes, bind_ok, feed, advance,
        uncurry_apply_pair]
      simp only [Std.bind_assoc]
      apply bind_ext
      intro result
      rcases result with ⟨result, state⟩
      cases result <;> simpa [loopState, bind_ok, bytes] using ih _ true

/-- The actual line machine, with scheduling and the unused input projected
away and the complete parser state retained. -/
def step (s : ssh.Lines) (now : fictionet_core.Time) (input : List U8) :
    Result ssh.Lines := do
  let (_, state, _) ← ssh.Lines.Insts.Fictionet_coreSMU8.step bytes s now input
  ok state

private theorem step_feed (s : ssh.Lines) (now : fictionet_core.Time)
    (input : List U8) : step s now input = feed input s := by
  unfold step ssh.Lines.Insts.Fictionet_coreSMU8.step
  rw [Std.bind_assoc]
  have h := loop_feed input s false
  unfold loopState at h
  rw [← h]
  apply bind_ext
  intro result
  rcases result with ⟨used, identification, protocol, software, comments,
    protocol_matches, carriage, done, out, rest, did⟩
  cases did <;> simp

/-- RFC 4253 section 4.2: splitting an identification or banner line
preserves the complete parser state, pending result, and all spans. -/
theorem line_cut (s : ssh.Lines) (first second : fictionet_core.Time)
    (front back : List U8) :
    step s first (front ++ back) =
      (do let state ← step s first front; step state second back) := by
  simp only [step_feed]
  exact feed_append front back s

#print axioms line_cut

end Lines

end
end SshCuts
