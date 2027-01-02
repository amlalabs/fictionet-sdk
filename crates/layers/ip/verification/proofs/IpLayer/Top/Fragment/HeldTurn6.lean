import IpLayer.Lemmas.V6.Reasm.Turns6
import IpLayer.Top.Fragment.Steps6
import IpLayer.Top.Runs.EvolvedStep

/-! # The steps between two fragments, with a finished reassembly still held

A packet put together from fragments that is a fragment itself is kept as one. The rules have its reassembly until
then, and end the reassemblies that are due before it with that one held (`HeldAt.run`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {k : Key} {r : Reassembly} {stx stx' sty sty' : IpEvolvedState} {t : Nat}

/-- `stx` is `sty` with the finished reassembly `r` of `k` still in it, held in one of the slots. -/
structure HeldAt (k : Key) (r : Reassembly) (stx sty : IpEvolvedState) : Prop where
  held : WithHeld k r stx.q sty.q
  same : stx = { sty with q := stx.q }
  fits : stx.q.reasm.length ≤ stx.q.slots

/-- Without `r` a slot is free. -/
theorem HeldAt.free (h : HeldAt k r stx sty) : sty.q.reasm.length < sty.q.slots := by
  have fewer : sty.q.reasm.length < stx.q.reasm.length := by
    rw [← h.held.rest]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨_, h.held.mem, by simp⟩
  have slots : stx.q.slots = sty.q.slots := by rw [h.held.state_eq]
  exact slots ▸ fewer.trans_le h.fits

/-- The events of the rules between two fragments that lose no message. -/
def QuietEv (t : Nat) (ev : Whole.Ev) : Prop :=
  (∃ now four six, ev = .age now four six) ∨ (∃ now f, ev = .outTooBig now f) ∨
    (∃ k owe, ev = .expireReasm4 t k owe) ∨ ∃ k owe, ev = .expireReasm6 t k owe

theorem QuietEv.ordinary {ev : Whole.Ev} (quiet : QuietEv t ev) :
    ¬ ev.Reconfig ∧ hasTakenRule ev = false ∧ ev.readsIds4 = false := by
  rcases quiet with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨id, rfl, rfl⟩

theorem QuietEv.not_own {ev : Whole.Ev} (quiet : QuietEv t ev) : ¬ ev.OwnArm := by
  rcases quiet with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact id

/-- Such an event moves no default route. -/
theorem QuietEv.after {ev : Whole.Ev} (quiet : QuietEv t ev) {st : IpEvolvedState} {q : Whole.State} :
    st.after ev q = { st with q } := by
  rcases quiet with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem Between.quietEv {ev : Whole.Ev} {e : IpNativeRoutedEv} (between : Between t e)
    (is : e = .evolved (.normal ev) ∨ (∃ at_ address four six, e = .evolved (.taken ev at_ address four six)) ∨
      ∃ at_ four six, e = .evolved (.routed ev at_ four six)) :
    QuietEv t ev ∨ ∃ k no, e = .evolved (.normal (.refused (.ended t k) no)) := by
  rcases is with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases ev <;> first
    | exact between.elim
    | exact .inl (.inl ⟨_, _, _, rfl⟩)
    | exact .inl (.inr (.inl ⟨_, _, rfl⟩))
    | exact .inl (.inr (.inr (.inl (by obtain rfl := between; exact ⟨_, _, rfl⟩))))
    | exact .inl (.inr (.inr (.inr (by obtain rfl := between; exact ⟨_, _, rfl⟩))))
    | rename_i lost _; cases lost <;> first
        | exact between.elim
        | obtain rfl := between; exact .inr ⟨_, _, rfl⟩

/-- What a step of the rules between two fragments does without `r`, it does with `r` held. -/
private theorem _root_.IpLayerV6.WithHeld.quiet {cfg : HostConfig} {ch : Choices} {qx qy qy' : Whole.State}
    (h : WithHeld k r qx qy) {ev : Whole.Ev}
    (quiet : QuietEv t ev)
    (step : Whole.Step cfg ch qy ev qy') :
    ∃ qx', Whole.Step cfg ch qx ev qx' ∧ WithHeld k r qx' qy' ∧ qx'.reasm.length ≤ qx.reasm.length ∧
      qx'.slots = qx.slots := by
  rcases quiet with ⟨now, four, six, rfl⟩ | ⟨now, f, rfl⟩ | expiry
  · obtain ⟨same, member, rest, none_⟩ := h
    rw [same]
    obtain ⟨drops4, drops6, rfl⟩ := step
    exact ⟨_, ⟨drops4, drops6, rfl⟩, ⟨rfl, member, rest, none_⟩, le_rfl, rfl⟩
  · obtain ⟨same, member, rest, none_⟩ := h
    rw [same]
    obtain ⟨left, owed, long, over, rfl⟩ := step
    exact ⟨_, ⟨left, owed, long, over, rfl⟩, ⟨rfl, member, rest, none_⟩, le_rfl, rfl⟩
  · obtain ⟨qx', lifted, held⟩ := h.expiry (grows := False)
      (expiry.elim (fun ⟨k, owe, is⟩ => ⟨k, .inl ⟨owe, is⟩⟩) fun ⟨k, owe, is⟩ => ⟨k, .inr (.inl ⟨owe, is⟩)⟩) (.inl step)
    exact ⟨qx', lifted.kept (by rcases expiry with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl), held⟩

/-- The Time Exceeded that the memory refused was due with `r` held too: the reassembly that ended is another one. -/
private theorem HeldAt.due (h : HeldAt k r stx sty) {k' : Key} {no : Machines.Storage.Refusal}
    (step : IpNativeRoutedStep c₀ sty (.evolved (.normal (.refused (.ended t k') no))) sty')
    (reason : Reasoned6 c₀ sty (.evolved (.normal (.refused (.ended t k') no)))) :
    Reasoned6 c₀ stx (.evolved (.normal (.refused (.ended t k') no))) := by
  obtain ⟨⟨state, -, rest, -⟩, same, -⟩ := h
  obtain ⟨⟨⟨-, _, went, -⟩, -⟩, -⟩ := step
  obtain ⟨-, -, ⟨_, _, there, -⟩, -⟩ := went.silentHost rfl
  intro r' z inside
  rw [← rest] at there
  have due := reason r' z (by rw [← rest]; exact List.mem_filter.mpr ⟨inside, (List.mem_filter.mp there).2⟩)
  rw [same, state]
  exact due

/-- The reason a step has without `r` is its reason with `r` held, and its messages go by the same routes. -/
private theorem HeldAt.reasoned (h : HeldAt k r stx sty) {e : IpNativeRoutedEv} (between : Between t e)
    (step : ReasonedStep c₀ sty e sty') {stx' : IpEvolvedState} (owed : stx'.q.owed = sty'.q.owed) :
    Reasoned6 c₀ stx e ∧ OwedByRoute c₀ stx stx' e := by
  obtain ⟨moved, reason, goes⟩ := step
  have due {k' no} := h.due (c₀ := c₀) (sty' := sty') (t := t) (k' := k') (no := no)
  obtain ⟨⟨state, -, rest, -⟩, same, -⟩ := h
  have before : stx.q.owed = sty.q.owed := by rw [state]
  refine ⟨?_, fun ev address rule more made f inside => ?_⟩
  · by_cases loss : ∃ k' no, e = .evolved (.normal (.refused (.ended t k') no))
    · obtain ⟨_, _, rfl⟩ := loss
      exact due moved reason
    clear due moved
    unfold Reasoned6 at reason ⊢
    unfold Between at between
    rw [same, state]
    revert reason between
    cases e with
    | orderedExpire4 => exact fun _ _ => trivial
    | routedRedirect4 => exact fun _ _ => trivial
    | inHost => exact fun between => between.elim
    | evolved ev =>
      cases ev <;> try exact fun _ _ => trivial
      all_goals
        rename Whole.Ev => ev
        dsimp only [IpNativeRoutedEv.rule]
        cases ev <;> intro between reason <;> first
          | exact between.elim
          | rename_i lost _; cases lost <;> first
              | exact between.elim
              | obtain rfl := between; exact (loss ⟨_, _, rfl⟩).elim
          | trivial
          | revert reason
      all_goals
        intro reason
        rename Option StackBoundary.Frame => owe
        cases owe with
        | some => trivial
        | none =>
          obtain ⟨r', member, quiet⟩ := reason
          rw [← rest] at member
          exact ⟨r', (List.mem_filter.mp member).1, quiet⟩
  · obtain ⟨now, clock, hop⟩ := goes ev address rule more (by rw [← owed, made, before]) f inside
    rw [same, state]
    exact ⟨now, clock, hop⟩

/-- One step of IP's record between two fragments. -/
theorem HeldAt.step (h : HeldAt k r stx sty) {e : IpNativeRoutedEv} (between : Between t e)
    (step : ReasonedStep c₀ sty e sty') : ∃ stx', ReasonedStep c₀ stx e stx' ∧ HeldAt k r stx' sty' := by
  suffices lifted : ∃ stx', IpNativeRoutedStep c₀ stx e stx' ∧ HeldAt k r stx' sty' by
    obtain ⟨stx', moved, held⟩ := lifted
    exact ⟨stx', ⟨moved, h.reasoned between step (by rw [held.held.state_eq])⟩, held⟩
  obtain ⟨moved, -, -⟩ := step
  obtain ⟨held, same, fits⟩ := h
  cases e with
  | routedRedirect4 | inHost => exact between.elim
  | orderedExpire4 now k' owe =>
    obtain ⟨state, member, rest, none_⟩ := held
    obtain ⟨r', there, key, due, unfinished, why, rfl⟩ := moved
    obtain ⟨there, apart⟩ := List.mem_filter.mp (rest ▸ there)
    obtain ⟨stays, others⟩ := without_other member rest (of_decide_eq_true apart)
    refine ⟨{ sty with q := { sty.q with
        owed := sty.q.owed ++ owe, reasm := stx.q.reasm.filter fun p => decide (p.1 ≠ k'), held := some k } },
      ?_, ⟨⟨rfl, stays, others, by simp [none_]⟩, rfl, (List.length_filter_le _ _).trans (by rw [state] at fits; exact fits)⟩⟩
    rw [same, state]
    exact ⟨r', there, key, due, unfinished, why, by simp [Ne.symm (of_decide_eq_true apart)]⟩
  | evolved ev =>
    obtain ⟨step, untimed, named⟩ := moved
    have there {k' : Key} {r' : Reassembly} (inside : (k', r') ∈ sty.q.reasm) : (k', r') ∈ stx.q.reasm :=
      (List.mem_filter.mp (held.rest ▸ inside)).1
    have ends {qx' : Whole.State} (fewer : qx'.reasm.length ≤ stx.q.reasm.length ∧ qx'.slots = stx.q.slots) :
        qx'.reasm.length ≤ qx'.slots := fewer.2 ▸ fewer.1.trans fits
    have state := held.state_eq
    cases ev with
    | normal ev =>
      obtain ⟨⟨silent, q', went, rfl⟩, -⟩ := step
      rcases between.quietEv (.inl rfl) with quiet | ⟨k', no, is⟩
      swap
      · cases is
        obtain ⟨grown, loses⟩ := went.silentHost rfl
        obtain ⟨qx', lifted, held', fewer⟩ := held.expiry ⟨k', .inr (.inr ⟨no, rfl⟩)⟩ (.inr ⟨_, _, rfl, grown, loses⟩)
        refine ⟨{ sty with q := qx' }, ⟨?_, untimed, trivial⟩, held', rfl, ends fewer⟩
        have moved := IpEvolvedStep.loses (c₀ := c₀) (st := stx) (by rw [same, state] at lifted ⊢; exact lifted.loses.2)
        rw [same] at moved; rw [same]; exact moved
      rw [quiet.after]
      obtain ⟨qx', lifted, held', fewer⟩ := held.quiet quiet (takenStep_plain quiet.ordinary.2.1
        ((went.silentHost quiet.ordinary.2.2).taken quiet.ordinary.1))
      refine ⟨{ sty with q := qx' }, ⟨?_, untimed, trivial⟩, held', rfl, ends fewer⟩
      have moved := IpEvolvedStep.normal (c₀ := c₀) (st := stx) silent qx' quiet.ordinary.1
        (by rw [same, state] at lifted ⊢; exact lifted)
      rw [quiet.after, same] at moved; rw [same]; exact moved
    | routed ev at_ four six =>
      obtain ⟨silent, ordinary, clock, four_, six_, q', went, rfl⟩ := step
      have quiet := (between.quietEv (.inr (.inr ⟨_, _, _, rfl⟩))).resolve_right nofun
      rw [quiet.after]
      obtain ⟨qx', lifted, held', fewer⟩ := held.quiet quiet (went.silentStep ordinary quiet.ordinary.2.2)
      refine ⟨{ sty with q := qx' }, ⟨⟨silent, ordinary, ?_, ?_, ?_, qx', ?_, ?_⟩, untimed, trivial⟩, held', rfl, ends fewer⟩
      · rw [state]; exact clock
      · rw [same]; exact four_
      · rw [same]; exact six_
      · rw [same, state] at lifted ⊢; exact .of_step lifted
      · rw [quiet.after, same]
    | taken ev at_ address four six =>
      obtain ⟨-, ordinary, clock, takes, four_, six_, q', went, rfl⟩ := step
      have quiet := (between.quietEv (.inr (.inl ⟨_, _, _, _, rfl⟩))).resolve_right nofun
      rw [quiet.after]
      obtain ⟨qx', lifted, held', fewer⟩ := held.quiet quiet
        ((went.plain quiet.ordinary.2.1).silentStep ordinary quiet.ordinary.2.2)
      refine ⟨{ sty with q := qx' }, ⟨⟨(absurd · quiet.not_own), ordinary, ?_, ?_, ?_, ?_, qx', ?_, ?_⟩,
        untimed, ?_⟩, held', rfl, ends fewer⟩
      · rw [state]; exact clock
      · rw [same, state]; exact { takes with }
      · rw [same]; exact four_
      · rw [same]; exact six_
      · rw [same, state] at lifted ⊢
        refine .of_taken ?_
        rcases quiet with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact lifted
      · rw [quiet.after, same]
      · rcases quiet with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> try trivial
        obtain ⟨time, r', z, inside, about⟩ := named
        refine ⟨time, r', z, there inside, ?_⟩
        rw [same, state]; exact about
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step
      exact between.elim
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _⟩ := step
      exact between.elim
    | _ => exact between.elim

/-- What it does to the counters. -/
private theorem HeldAt.ids {i i' : Ids4} (h : HeldAt k r stx sty) (h' : HeldAt k r stx' sty') {e : IpNativeRoutedEv}
    (ids : RoutedIds c₀ sty i e sty' i') : RoutedIds c₀ stx i e stx' i' := by
  rw [h.same, h.held.state_eq, h'.same, h'.held.state_eq]
  cases e with
  | evolved e => cases e <;> exact ids
  | _ => exact ids

/-- A run of them. -/
theorem HeldAt.run {i i' : Ids4} (h : HeldAt k r stx sty) {es : List IpNativeRoutedEv}
    (run : ReasonedRun c₀ sty i es sty' i') (between : ∀ e ∈ es, Between t e) :
    ∃ stx', ReasonedRun c₀ stx i es stx' i' ∧ HeldAt k r stx' sty' := by
  induction run with
  | nil => exact ⟨stx, .nil, h⟩
  | snoc _ step ids ih =>
    obtain ⟨mid, ran, held⟩ := ih fun e inside => between e (List.mem_append_left _ inside)
    obtain ⟨stx', last, held'⟩ := held.step (between _ (List.mem_append_right _ List.mem_cons_self)) step
    exact ⟨stx', ran.snoc last (held.ids held' ids), held'⟩
  | idle _ idle ih => obtain ⟨stx', ran, held⟩ := ih between; exact ⟨stx', ran.idle idle, held⟩

end IpLayerTop
