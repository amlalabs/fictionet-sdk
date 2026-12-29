import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Record.SameTactic

/-! # `discovery::Link::sending6` and `resolve6`, the steps they take -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore
open LinkLayerTop (bind_pair_ok_elim)

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The next hop of a destination remembered, or nothing. -/
inductive Sending6Dest (s : lm.State) (address destination : U128) : lm.State → Prop
  | remembered {n : lm.NdState} (run : nd.Nd.set_dest lm.mem s.nd destination address = ok n) :
      Sending6Dest s address destination { s with nd := n }
  | passed : Sending6Dest s address destination s

/-- The timer of a REACHABLE entry that owes no solicitation, before the entry is used. -/
inductive Sending6Timer (s : lm.State) (now : U64) (row : nd.Neighbour6) : lm.State → Prop
  | reachable {s' : lm.State} (state : row.entry.reach = .Reachable) (idle : row.want_ns = .Nothing)
      (run : discovery.Link.neighbour_timer lm.mem s now row = ok s') : Sending6Timer s now row s'
  | passed : Sending6Timer s now row s

/-- A STALE entry that is used enters DELAY. -/
inductive Sending6Use (s : lm.State) (now : U64) (address : U128) (row : nd.Neighbour6) : lm.State → Prop
  | stale {after : Option nd.Entry} {actions : nd.Actions} {s' : lm.State} (state : row.entry.reach = .Stale)
      (step : nd.nud_step (some row.entry) (.Send row.entry.router) = ok (after, actions))
      (run : discovery.Link.apply6 lm.mem s now address after actions .No = ok s') : Sending6Use s now address row s'
  | passed : Sending6Use s now address row s

/-- `sending6` on the link `s1` it remembers the next hop in. -/
inductive Sending6Run (s1 : lm.State) (now : U64) (address : U128) : lm.State → Prop
  | unheld : Sending6Run s1 now address s1
  | held {at_ : Usize} {row used : nd.Neighbour6} {s2 s' : lm.State} (place : nd.Nd.place lm.mem s1.nd address = ok at_)
      (read : s1.nd.cache.val[at_.val]? = some row) (timer : Sending6Timer s1 now row s2)
      (reread : s2.nd.cache.val[at_.val]? = some used) (use : Sending6Use s2 now address used s') :
      Sending6Run s1 now address s'

theorem sending6_steps {s s' : lm.State} {now : U64} {address destination : U128}
    (run : discovery.Link.sending6 lm.mem s now address destination = ok s') :
    ∃ s1, Sending6Dest s address destination s1 ∧ Sending6Run s1 now address s' := by
  unfold discovery.Link.sending6 at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain rfl := Library.ok_inj run
    exact ⟨_, .passed, .unheld⟩
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨s1, dest, run⟩ := Library.bind_ok_inv run
  refine ⟨s1, ?_, ?_⟩
  · split at dest
    · obtain ⟨n, set, dest⟩ := Library.bind_ok_inv dest
      obtain rfl := Library.ok_inj dest
      exact .remembered set
    · obtain rfl := Library.ok_inj dest
      exact .passed
  obtain ⟨at_, place, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain rfl := Library.ok_inj run
    exact .unheld
  obtain ⟨_, slice, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans slice)
  obtain ⟨row, index, run⟩ := Library.bind_ok_inv run
  obtain ⟨r, reachable, reach, run⟩ := bind_pair_ok_elim run
  obtain ⟨w, idle, want, run⟩ := bind_pair_ok_elim run
  obtain ⟨s2, timer, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, slice, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans slice)
  obtain ⟨used, index', run⟩ := Library.bind_ok_inv run
  obtain ⟨r', stale, reach', run⟩ := bind_pair_ok_elim run
  refine .held (s2 := s2) place (cache_index_bounds _ _ _ index).2 ?_
    (cache_index_bounds _ _ _ index').2 ?_
  · obtain ⟨rfl, isReachable⟩ : row.entry.reach = r ∧ (reachable = true → r = .Reachable) := by
      cases state : row.entry.reach <;> simp only [state, ok.injEq, Prod.mk.injEq] at reach <;> simp [← reach.1, ← reach.2]
    obtain ⟨rfl, isIdle⟩ : row.want_ns = w ∧ (idle = true → w = .Nothing) := by
      cases state : row.want_ns <;> simp only [state, ok.injEq, Prod.mk.injEq] at want <;> simp [← want.1, ← want.2]
    split at timer
    · rename_i both
      rw [Bool.and_eq_true] at both
      exact .reachable (isReachable both.1) (isIdle both.2) timer
    · obtain rfl := Library.ok_inj timer
      exact .passed
  · obtain ⟨rfl, isStale⟩ : used.entry.reach = r' ∧ (stale = true → r' = .Stale) := by
      cases state : used.entry.reach <;> simp only [state, ok.injEq, Prod.mk.injEq] at reach' <;> simp [← reach'.1, ← reach'.2]
    split at run
    · rename_i isOne
      obtain ⟨after, actions, step, run⟩ := bind_pair_ok_elim run
      exact .stale (isStale isOne) step run
    · obtain rfl := Library.ok_inj run
      exact .passed

/-- `resolve6` changes nothing for an address that is not looked up. For another it runs the timers that are due and
then looks the address up. -/
theorem resolve6_run {s s' : lm.State} {now : U64} {address : U128}
    (run : discovery.Link.resolve6 lm.mem s now address = ok s') :
    s' = s ∧ (Link.ipv6_disabled lm.mem s = ok true ∨ address = 0#u128 ∨ address = 1#u128 ∨
        nd.is_multicast address = ok true) ∨
      ∃ timed, (if now ≥ s.due then discovery.Link.timers lm.mem s now else ok s) = ok timed ∧
        discovery.Link.resolve6_now lm.mem timed now address = ok s' := by
  unfold discovery.Link.resolve6 at run
  obtain ⟨_, disabled, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, group, run⟩ := Library.bind_ok_inv run
  split at run
  · rename_i stops
    simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] at stops
    refine .inl ⟨(Library.ok_inj run).symm, ?_⟩
    rcases stops with rfl | zero | one | rfl
    exacts [.inl disabled, .inr (.inl zero), .inr (.inr (.inl one)), .inr (.inr (.inr group))]
  · exact .inr (Library.bind_ok_inv run)

/-- `resolve6` changes nothing, or runs the timers that are due and then looks the address up. -/
theorem resolve6_steps {s s' : lm.State} {now : U64} {address : U128}
    (run : discovery.Link.resolve6 lm.mem s now address = ok s') :
    s' = s ∨ ∃ timed, (if now ≥ s.due then discovery.Link.timers lm.mem s now else ok s) = ok timed ∧
      discovery.Link.resolve6_now lm.mem timed now address = ok s' :=
  (resolve6_run run).imp_left And.left

end LinkEffect
