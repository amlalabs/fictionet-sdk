import StackProofs.Top.Accept.HopRequested

/-! # A failed ARP lookup was asked for and is told

After a lookup of an IPv4 hop failed, Link holds the next one back for a while (`failed4`). It had asked for the hop in a
frame it made, and it told IP that the hop is unreachable or still owes IP that (`cooled_hop`). -/

open Aeneas Aeneas.Std
open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace StackAccept

section Owed

variable {n n' : NdState} {c : Config}

@[local grind .] private theorem push_keeps {cap : Option Nat} {owed more : List Up} {u : Up} (old : u ∈ owed) :
    u ∈ pushOwedUp cap owed more := by
  unfold pushOwedUp; split
  · exact old
  · exact List.mem_append_left _ old

@[local grind .] private theorem act_keeps {a acts cap u} (old : u ∈ n.owedUp) : u ∈ (n.act a acts cap).owedUp :=
  push_keeps old

@[local grind .] private theorem tell_keeps {cap d u} (old : u ∈ n.owedUp) : u ∈ (n.tell cap d).owedUp := by
  unfold NdState.tell; split
  · exact old
  · exact List.mem_append_left _ old

@[local grind =] private theorem set_owed {t a e confirmed} : (n.setEntry t a e confirmed).owedUp = n.owedUp := rfl

@[local grind =] private theorem seen_owed {t a e confirmed} : (n.setObservedEntry t a e confirmed).owedUp = n.owedUp := rfl

@[local grind =] private theorem observe_owed {t a e declined} : (n.observe t a e declined).owedUp = n.owedUp := by
  cases declined <;> rfl

private theorem nud_keeps {t a ev router u} (old : u ∈ n.owedUp) : u ∈ (n.afterNud c t a ev router).owedUp := by
  unfold NdState.afterNud NdState.passedNud NdState.applyNud
  grind

private theorem changed_keeps {cap d u} (changed : n.RoutersChanged cap d n') (old : u ∈ n.owedUp) : u ∈ n'.owedUp := by
  grind [NdState.RoutersChanged]
local grind_pattern changed_keeps => n.RoutersChanged cap d n', u ∈ n'.owedUp

private theorem ends_keeps {a v u} (ends : n.Ends c a v n') (old : u ∈ n.owedUp) : u ∈ n'.owedUp := by
  obtain ⟨_, _, -, rfl⟩ := ends; exact push_keeps old
local grind_pattern ends_keeps => n.Ends c a v n', u ∈ n'.owedUp

private theorem accepts_keeps {t ip icmp body os declined selected u}
    (accepts : Accepts c n t ip icmp body os n' declined selected) (old : u ∈ n.owedUp) : u ∈ n'.owedUp := by
  unfold Accepts NdState.WithObservation at accepts
  cases body with
  | ns | na =>
    dsimp only at accepts
    repeat' split at accepts
    all_goals first | exact accepts.elim | (subst accepts; grind [NdState.setTest]) | grind [NdState.setTest]
  | ra =>
    obtain ⟨_, _, -, -, -, accepts⟩ := accepts
    dsimp only at accepts
    grind
  | redirect => obtain ⟨-, rfl⟩ := accepts; grind
  | rs => split at accepts <;> grind

/-- What Link owes IP it still owes after an event, or the event handed it up. -/
theorem step_owed {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q') {u : Up} (old : u ∈ q.nd.owedUp) :
    u ∈ q'.nd.owedUp ∨ u ∈ (_root_.Link.Calls.rfc c).up e := by
  cases e with
  | up told selected =>
    obtain ⟨pre, post, owed, step⟩ := step
    rw [owed] at old
    by_cases is : u = told
    · exact .inr (List.mem_singleton.mpr is)
    have kept : u ∈ pre ++ post := by simpa [is] using old
    dsimp only at step
    grind
  | nd b f t ip icmp out disables declined router =>
    obtain ⟨-, -, -, -, -, m, -, step⟩ := step
    cases out with
    | accept => obtain ⟨_, accepts, -, rfl⟩ := step; left; have kept := accepts_keeps accepts old; exact kept
    | _ => grind [State.at]
  | dadEnd => obtain ⟨-, _, -, -, _, _, ends, -, rfl⟩ := step; left; have kept := ends_keeps ends old; exact kept
  | nud => obtain ⟨-, -, -, _, -, -, rfl⟩ := step; exact .inl (nud_keeps old)
  | evict t claim =>
    obtain ⟨-, -, -, -, _, -, step⟩ := step
    left
    cases claim <;> simp only [EvictClaim.Removes] at step <;> grind [State.at]
  | collectRouter => obtain ⟨-, -, _, -, _, changed, rfl⟩ := step; exact .inl (changed_keeps changed old)
  | routerExpires => obtain ⟨-, _, -, -, _, -, _, changed, rfl⟩ := step; exact .inl (changed_keeps changed old)
  | address4 rq => cases rq <;> simp only [_root_.Link.Calls.Step] at step <;> grind
  | deviceRefusedOwn f dropped =>
    left
    cases dropped <;> simp only [_root_.Link.Calls.Step, StepOwn] at step <;> grind [State.at]
  | arpResolutionFailed => obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := step; exact .inl (List.mem_append_left _ old)
  | resolve => obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step; left; dsimp only; exact act_keeps old
  | send6 =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, step⟩ := step
    dsimp only at step
    left; split_ifs at step <;> grind [State.at]
  | age => obtain ⟨-, -, _, -, rfl⟩ := step; exact .inl (push_keeps old)
  | request =>
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact .inl old
    · left; dsimp only; grind
  | confirm =>
    obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · left; dsimp only; exact act_keeps old
    · exact .inl old
  | _ => dsimp only [_root_.Link.Calls.Step] at step; try casesm* _ ∧ _, ∃ _, _
         subst_vars; exact .inl old

end Owed

/-- A hop whose lookup failed: it was so before, or the event ends three requests that nobody answered, and tells IP. -/
theorem step_cooled {c : Config} {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q')
    {row : _root_.Link.Bytes × Nat} (cools : row ∈ q'.failed4) :
    row ∈ q.failed4 ∨ row.1.length = 4 ∧ .unreachable row.1 ∈ q'.nd.owedUp ∧ ∃ t, (row.1, t) ∈ q.arp.unanswered := by
  cases e with
  | arpResolutionFailed hop =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, four, -, -, -, ⟨three, -⟩, -, -, rfl⟩ := step
    rcases List.mem_cons.mp cools with rfl | old
    · obtain ⟨t, some_⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) three)
      obtain ⟨⟨_, _⟩, here, rfl⟩ := List.mem_map.mp some_
      obtain ⟨among, is⟩ := List.mem_filter.mp here
      obtain ⟨rfl, -⟩ := of_decide_eq_true is
      exact .inr ⟨four, by simp, _, among⟩
    · exact .inl (List.mem_of_mem_filter old)
  | evict t claim =>
    obtain ⟨-, -, -, -, _, -, step⟩ := step
    left
    cases claim <;> simp only [EvictClaim.Removes, State.at] at step <;> grind
  | deviceRefusedOwn f dropped =>
    left
    cases dropped <;> simp only [_root_.Link.Calls.Step, StepOwn, State.at] at step <;> grind
  | _ => left; simp only [_root_.Link.Calls.Step, State.at] at step; grind

/-- What Link's record says of a hop: a request for it was made, and it was told as unreachable, or that is still owed. -/
structure LookupFailed (c : Config) (log : List LinkEvent) (x : LinkHost) (hop : _root_.Link.Bytes) : Prop where
  four : hop.length = 4
  told : .unreachable hop ∈ x.state.nd.owedUp ∨ ∃ e ∈ log, .unreachable hop ∈ (linkForm c).up e
  asked : c.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkForm c).madeDown log ∧ RequestFor wire hop

/-- What Link owes IP it still owes after an event of its record, or the event handed it up. -/
private theorem link_owed {c : Config} {q q' : LinkHost} {e : LinkEvent} (step : LinkStep c q e q') {u : Up}
    (old : u ∈ q.state.nd.owedUp) : u ∈ q'.state.nd.owedUp ∨ u ∈ (linkForm c).up e := by
  cases e with
  | rule => obtain ⟨-, _, step, rfl⟩ := step; exact step_owed step old
  | address4 | address6 =>
    obtain ⟨_, step, rfl⟩ := step
    exact .inl ((step_owed step old).resolve_right (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]))
  | broadcasts | neighbour | station => cases step; exact .inl old
  | dropped => obtain ⟨-, rfl⟩ := step; exact .inl old

private theorem made_more {c : Config} {log : List LinkEvent} (e : LinkEvent) {hop : _root_.Link.Bytes}
    (was : c.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkForm c).madeDown log ∧ RequestFor wire hop) :
    c.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkForm c).madeDown (log ++ [e]) ∧ RequestFor wire hop := by
  obtain ⟨ether, wire, made, asks⟩ := was
  exact ⟨ether, wire, by unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; exact List.mem_append_left _ made, asks⟩

/-- It stays said. -/
theorem LookupFailed.step {c : Config} {log : List LinkEvent} {q q' : LinkHost} {e : LinkEvent}
    {hop : _root_.Link.Bytes} (failed : LookupFailed c log q hop) (step : LinkStep c q e q') :
    LookupFailed c (log ++ [e]) q' hop where
  four := failed.four
  told := failed.told.elim (fun owed => (link_owed step owed).imp_right fun up => ⟨e, by simp, up⟩)
    fun ⟨e, mem, up⟩ => .inr ⟨e, List.mem_append_left _ mem, up⟩
  asked := made_more e failed.asked

/-- **A hop whose lookup failed was asked for, and IP is told.** -/
theorem cooled_hop {c : Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x)
    (none_ : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log) {row : _root_.Link.Bytes × Nat}
    (cools : row ∈ x.state.failed4) : LookupFailed c log x row.1 := by
  induction runs with
  | nil first => cases first; cases cools
  | @snoc log q q' e ran step ih =>
    have earlier why dropped (mem : .rule (.deviceRefusedOwn why dropped) ∈ log) : False :=
      none_ why dropped (List.mem_append_left _ mem)
    have old (cools : row ∈ q.state.failed4) : LookupFailed c (log ++ [e]) q' row.1 := (ih earlier cools).step step
    cases e with
    | rule | address4 | address6 =>
      obtain ⟨_, stepped, rfl⟩ : ∃ state, _root_.Link.Calls.Step (q.settings c) q.state _ state ∧
          q' = { q with state } := by first | exact step.2 | exact step
      rcases step_cooled stepped cools with was | ⟨four, owed, t, open_⟩
      · exact old was
      · exact ⟨four, .inl owed, made_more _ (unanswered_made ran earlier (row := (row.1, t)) open_ four)⟩
    | broadcasts | neighbour => cases step; exact old (List.mem_of_mem_filter cools)
    | station => cases step; exact old cools
    | dropped => obtain ⟨-, rfl⟩ := id step; exact old cools

#print axioms cooled_hop

end StackAccept
