import StackProofs.Top.Accept.HopSolicited

/-! # A neighbor was asked before a call, or its timer started in it

All that a call puts on Link's record has one time. So after a call the solicitations that Link counts for a neighbor are from
before it, or the neighbor's timer started at the time of the call (`solicits_earlier`), and does not run out in it. -/

open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace StackAccept

section Later

variable {c : Config} {n n' : NdState} {t T : Nat} {a b : Ip6}

/-- The timer of the neighbor `a` started at `T` or later, and it is no timer of zero length. -/
def StartedBy (T : Nat) (a : Ip6) (n : NdState) : Prop := T ≤ n.since a ∧ 0 < n.vars.retransTimer

@[local grind .] private theorem act_later {acts cap} (was : StartedBy T a n) : StartedBy T a (n.act b acts cap) := was

@[local grind .] private theorem tell_later {cap d} (was : StartedBy T a n) : StartedBy T a (n.tell cap d) := by
  unfold NdState.tell; split <;> exact was

@[local grind .] private theorem set_later {e confirmed} (late : T ≤ t) (was : StartedBy T a n) :
    StartedBy T a (n.setEntry t b e confirmed) :=
  ⟨by dsimp only [NdState.setEntry]; split <;> [exact late; exact was.1], was.2⟩

@[local grind .] private theorem seen_later {e confirmed} (late : T ≤ t) (was : StartedBy T a n) :
    StartedBy T a (n.setObservedEntry t b e confirmed) := set_later late was

@[local grind .] private theorem observe_later {e declined} (late : T ≤ t) (was : StartedBy T a n) :
    StartedBy T a (n.observe t b e declined) := by
  cases declined <;> [exact seen_later late was; exact was]

private theorem nud_later {ev router} (late : T ≤ t) (was : StartedBy T a n) :
    StartedBy T a (n.afterNud c t b ev router) := by
  have applied : StartedBy T a (n.applyNud c.resolutionOwedUp t b ev) := by
    unfold NdState.applyNud
    dsimp only
    split
    · exact was
    · have entry := set_later (b := b) (e := (nudStep (n.cache b) ev).1) (confirmed := false) late was
      cases ev <;> split <;> first
        | exact entry
        | exact ⟨by dsimp only; split <;> [exact late; exact entry.1], entry.2⟩
  have passed : StartedBy T a (n.passedNud c t b ev) := by
    unfold NdState.passedNud; dsimp only; split <;> exact applied
  unfold NdState.afterNud
  dsimp only
  split <;> [exact tell_later passed; exact passed]

private theorem changed_later {cap d} (changed : n.RoutersChanged cap d n') (was : StartedBy T a n) : StartedBy T a n' := by
  obtain ⟨-, rfl⟩ := changed; split <;> [exact was; exact tell_later was]

private theorem ends_later {v} (ends_ : n.Ends c b v n') (was : StartedBy T a n) : StartedBy T a n' := by
  obtain ⟨_, _, -, rfl⟩ := ends_; exact was

private theorem ra_timer {v : Variables} {hop reachable retrans maxMtu sample : Nat} {mtus : List Nat}
    (some_ : 0 < v.retransTimer) :
    0 < (raVariables v hop reachable retrans mtus maxMtu sample).retransTimer := by
  unfold raVariables; grind

private theorem accepts_later {ip icmp body os declined selected}
    (accepts : Accepts c n t ip icmp body os n' declined selected) (late : T ≤ t) (was : StartedBy T a n) :
    StartedBy T a n' := by
  unfold Accepts at accepts
  cases body with
  | ns target =>
    have seen := observe_later (b := ip.src) (e := nsLearn ip.src (slla os) (n.cache ip.src)) (declined := declined) late was
    dsimp only [NdState.WithObservation] at accepts
    repeat' split at accepts
    all_goals first
      | exact accepts.elim
      | exact ends_later accepts was
      | (subst accepts; exact was)
      | (obtain ⟨-, rfl⟩ := accepts; exact seen)
  | na router solicited override target =>
    have seen := seen_later (b := target) (e := (naUpdate router solicited override (tlla os) (n.cache target)).1)
      (confirmed := solicited && (naUpdate router solicited override (tlla os) (n.cache target)).1.any (·.reach == .reachable))
      late was
    dsimp only at accepts
    repeat' split at accepts
    all_goals first
      | exact accepts.elim
      | exact ends_later accepts was
      | (subst accepts; first | exact was | exact seen)
      | exact changed_later accepts seen
  | ra =>
    have seen := observe_later (b := ip.src) (e := raLearn (slla os) (n.cache ip.src)) (declined := declined) late was
    obtain ⟨_, _, -, rfl, -, ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := accepts
    all_goals repeat' split
    all_goals first | exact tell_later ⟨seen.1, ra_timer was.2⟩ | exact ⟨seen.1, ra_timer was.2⟩
  | redirect target destination =>
    obtain ⟨-, rfl⟩ := accepts
    exact observe_later (b := target) (e := redirectLearn target destination (tlla os) (n.cache target))
      (declined := declined) late was
  | rs =>
    dsimp only at accepts
    split at accepts <;> [exact accepts.elim; (subst accepts; exact was)]

/-- An event at `T` or later leaves a timer that started at `T` or later. -/
private theorem step_later {q q' : State} {e : Ev} (step : Step c q e q')
    (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped) (late : ∀ t, (rfc c).time e = some t → T ≤ t)
    (was : StartedBy T a q.nd) : StartedBy T a q'.nd := by
  cases e with
  | nd b f t ip icmp out disables declined router =>
    obtain ⟨-, -, -, -, -, _, -, step⟩ := step
    cases out with
    | accept => obtain ⟨_, accepts, -, rfl⟩ := step; have kept := accepts_later accepts (late t rfl) was; exact kept
    | _ => grind [State.at, StartedBy]
  | dadEnd => obtain ⟨-, _, -, -, _, _, ends_, -, rfl⟩ := step; have kept := ends_later ends_ was; exact kept
  | nud t => obtain ⟨-, -, -, _, -, -, rfl⟩ := step; exact nud_later (late t rfl) was
  | ns t target =>
    obtain ⟨-, -, -, -, -, -, -, _, -, rfl⟩ := step
    exact ⟨by dsimp only; split <;> [exact late t rfl; exact was.1], was.2⟩
  | evict t claim b =>
    obtain ⟨-, -, -, -, _, -, step⟩ := step
    have gone := set_later (b := b) (e := none) (confirmed := false) (late t rfl) was
    cases claim <;> dsimp only [EvictClaim.Removes] at step
    case' peer | send => rcases step with step | step
    case' router => rcases step with step | step | step
    all_goals first
      | (obtain ⟨-, -, rfl⟩ := step; exact was)
      | (obtain ⟨_, -, -, rfl⟩ := step; exact gone)
      | (obtain ⟨_, -, -, -, rfl⟩ := step; exact gone)
      | (obtain ⟨_, -, -, -, -, rfl⟩ := step; exact gone)
  | collect t b =>
    obtain ⟨-, -, _, _, -, -, -, rfl⟩ := step
    exact set_later (b := b) (e := none) (confirmed := false) (late t rfl) was
  | collectRouter => obtain ⟨-, -, _, -, _, changed, rfl⟩ := step; have kept := changed_later changed was; exact kept
  | routerExpires => obtain ⟨-, _, -, -, _, -, _, changed, rfl⟩ := step; have kept := changed_later changed was; exact kept
  | nsEnds t b =>
    have gone := set_later (b := b) (e := none) (confirmed := false) (late t rfl) was
    obtain ⟨-, -, -, -, -, -, _, -, _, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := step <;> exact gone
  | resolve t b =>
    obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step
    exact set_later (b := b) (e := (nudStep none (.send (q.nd.routers b).isSome)).1) (confirmed := false) (late t rfl) was
  | send6 t f hop =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, step⟩ := step
    dsimp only at step
    split at step
    · subst step; split <;> exact was
    · obtain ⟨en, _, known, -, -, -, rfl⟩ := step
      have kept := set_later (b := hop) (e := (nudStep (some en) (.send en.isRouter)).1) (confirmed := false) (late t rfl) was
      split <;> exact kept
  | confirm t => obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step <;> [exact seen_later (late t rfl) was; exact was]
  | deviceRefusedOwn => exact absurd rfl (told _ _)
  | up =>
    obtain ⟨_, _, step⟩ := step
    dsimp only at step
    grind [StartedBy]
  | nsUnsendable =>
    have late := late _ rfl
    dsimp only [Step] at step
    grind [State.at, StartedBy]
  | age => obtain ⟨-, -, _, -, rfl⟩ := step; exact was
  | request => obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step <;> exact was
  | address4 rq =>
    cases rq <;> dsimp only [Step] at step <;> subst step
    · split <;> exact was
    · exact was
  | _ => dsimp only [Step] at step; try casesm* _ ∧ _, ∃ _, _
         subst_vars; exact was

end Later

variable {c : Config} {l part : List LinkEvent} {x : LinkHost} {T : Nat} {a : Ip6}

private theorem link_later {q q' : LinkHost} {e : LinkEvent} (step : LinkStep c q e q')
    (told : ∀ why dropped, e ≠ .rule (.deviceRefusedOwn why dropped)) (late : ∀ t, (linkForm c).time e = some t → T ≤ t)
    (was : StartedBy T a q.state.nd) : StartedBy T a q'.state.nd := by
  cases e with
  | rule => obtain ⟨-, _, step, rfl⟩ := step; exact step_later step (fun _ _ is => told _ _ (congrArg _ is)) late was
  | address4 | address6 => obtain ⟨_, step, rfl⟩ := step; exact step_later step nofun late was
  | broadcasts | station | neighbour => cases step; exact was
  | dropped => obtain ⟨-, rfl⟩ := step; exact was

/-- The retransmission timer never has zero length. -/
private theorem timer_runs (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) l x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ l) (timer : 0 < c.vars₀.retransTimer) :
    0 < x.state.nd.vars.retransTimer := by
  induction runs with
  | nil first => cases first; exact timer
  | snoc _ step ih =>
    exact (link_later (a := default) step (fun why dropped is => told why dropped (by simp [is])) (fun _ _ => Nat.zero_le _)
      ⟨Nat.zero_le _, ih fun _ _ mem => told _ _ (List.mem_append_left _ mem)⟩).2

/-- **After a call, whose events `part` all have the time `T`**, the solicitations that Link counts for `a` were made before the
call, or the timer of `a` started in it. -/
theorem solicits_earlier (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) (l ++ part) x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ l ++ part) (plain : PlainSolicits l)
    (timer : 0 < c.vars₀.retransTimer) (at_ : (linkForm c).At T part) :
    (∃ wires : List _root_.Link.Bytes, (wires.map .frame).Sublist ((linkForm c).madeDown l) ∧
      solicits x.state.nd a ≤ wires.length ∧ ∀ wire ∈ wires, c.bareIp = false ∧ SolicitationFor wire a.toList) ∨
      StartedBy T a x.state.nd := by
  induction part using List.reverseRecOn generalizing x with
  | nil => rw [List.append_nil] at runs told; exact .inl (solicits_made runs told plain a)
  | append_singleton part e ih =>
    rw [← List.append_assoc] at runs told
    generalize whole : l ++ part ++ [e] = log at runs
    cases runs with
    | nil => simp at whole
    | snoc ran step => ?_
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    cases same
    have late t (is : (linkForm c).time e = some t) : T = t := (at_ e (by simp) t is).symm
    have started := link_later (a := a) step (fun why dropped is => told why dropped (by simp [is])) fun t is => (late t is).le
    have earlier why dropped mem := told why dropped (List.mem_append_left _ mem)
    refine (ih ran earlier fun e mem => at_ e (List.mem_append_left _ mem)).elim
      (fun ⟨wires, made, count, asks⟩ => ?_) (.inr ∘ started)
    have timed := timer_runs ran earlier timer
    suffices less : solicits x.state.nd a ≤ solicits _ a ∨ StartedBy T a x.state.nd from
      less.imp_left fun less => ⟨wires, made, less.trans count, asks⟩
    cases e with
    | rule e =>
      obtain ⟨-, state, step, rfl⟩ := step
      rcases step_solicits (a := a) step (fun why dropped is => told why dropped (by simp [is])) with
        less | ⟨-, -, t, _, _, _, _, _, _, rfl, -⟩
      · exact .inl less
      · obtain ⟨-, -, -, -, -, -, -, _, -, rfl⟩ := step
        exact .inr ⟨by simp [late t rfl], timed⟩
    | address4 | address6 =>
      obtain ⟨state, step, rfl⟩ := step
      exact (step_solicits step (by simp)).imp_right fun ⟨_, _, _, _, _, _, _, _, _, no, _⟩ => nomatch no
    | broadcasts | station | neighbour => cases step; exact .inl le_rfl
    | dropped => obtain ⟨-, rfl⟩ := step; exact .inl le_rfl

end StackAccept
