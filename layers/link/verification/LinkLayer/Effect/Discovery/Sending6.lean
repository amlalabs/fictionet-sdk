import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Record.SameTactic

/-! # `discovery::Link::sending6`, `resolve6_now` and `resolve6`, the steps they take -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore
open LinkLayerTop (bind_pair_ok_elim)

set_option autoImplicit false

namespace LinkEffect

/-- The next hop of a destination remembered, or nothing. -/
inductive Sending6Dest (s : ArrayLink) (address destination : U128) : ArrayLink → Prop
  | remembered {n : ArrayNd} (run : nd.Nd.set_dest Mem s.nd destination address = ok n) :
      Sending6Dest s address destination { s with nd := n }
  | passed : Sending6Dest s address destination s

/-- The timer of a REACHABLE entry that owes no solicitation, before the entry is used. -/
inductive Sending6Timer (s : ArrayLink) (now : U64) (row : nd.Neighbour6) : ArrayLink → Prop
  | reachable {s' : ArrayLink} (state : row.entry.reach = .Reachable) (idle : row.want_ns = .Nothing)
      (run : discovery.Link.neighbour_timer Mem s now row = ok s') : Sending6Timer s now row s'
  | passed : Sending6Timer s now row s

/-- A STALE entry that is used enters DELAY. -/
inductive Sending6Use (s : ArrayLink) (now : U64) (address : U128) (row : nd.Neighbour6) : ArrayLink → Prop
  | stale {after : Option nd.Entry} {actions : nd.Actions} {s' : ArrayLink} (state : row.entry.reach = .Stale)
      (step : nd.nud_step (some row.entry) (.Send row.entry.router) = ok (after, actions))
      (run : discovery.Link.apply6 Mem s now address after actions .No = ok s') : Sending6Use s now address row s'
  | passed : Sending6Use s now address row s

/-- `sending6` on the link `s1` it remembers the next hop in. -/
inductive Sending6Run (s1 : ArrayLink) (now : U64) (address : U128) : ArrayLink → Prop
  | unheld : Sending6Run s1 now address s1
  | held {at_ : Usize} {row used : nd.Neighbour6} {s2 s' : ArrayLink} (place : nd.Nd.place Mem s1.nd address = ok at_)
      (read : s1.nd.cache.val[at_.val]? = some row) (timer : Sending6Timer s1 now row s2)
      (reread : s2.nd.cache.val[at_.val]? = some used) (use : Sending6Use s2 now address used s') :
      Sending6Run s1 now address s'

theorem sending6_steps {s s' : ArrayLink} {now : U64} {address destination : U128}
    (run : discovery.Link.sending6 Mem s now address destination = ok s') :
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
  obtain rfl := Library.ok_inj slice
  obtain ⟨row, index, run⟩ := Library.bind_ok_inv run
  obtain ⟨r, reachable, reach, run⟩ := bind_pair_ok_elim run
  obtain ⟨w, idle, want, run⟩ := bind_pair_ok_elim run
  obtain ⟨s2, timer, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, slice, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj slice
  obtain ⟨used, index', run⟩ := Library.bind_ok_inv run
  obtain ⟨r', stale, reach', run⟩ := bind_pair_ok_elim run
  refine .held (s2 := s2) place (LinkLayerResCap.slice_index_ok_bounds _ _ _ index).2 ?_
    (LinkLayerResCap.slice_index_ok_bounds _ _ _ index').2 ?_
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

/-- The entry a new lookup starts with. -/
def lookupEntry (listed : Bool) : nd.Entry :=
  { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := if listed then .Yes else .No }

/-- What a new lookup asks for: a multicast solicitation. -/
def lookupActions : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }

/-- A lookup starts for an address without an entry, when it finds a place. -/
inductive Lookup6 (s : ArrayLink) (now : U64) (address : U128) : ArrayLink → Prop
  | active (unlisted : nd.Nd.is_router Mem s.nd address = ok false) : Lookup6 s now address s
  | full {claim : nd.Claim} (victim : nd.Nd.victim Mem s.nd claim = ok 8#usize) : Lookup6 s now address s
  | starts {listed : Bool} {s' : ArrayLink}
      (run : discovery.Link.apply6 Mem s now address (some (lookupEntry listed)) lookupActions .No = ok s') :
      Lookup6 s now address s'

/-- `resolve6_now`: an address without an entry is looked up, and so is one with a STALE entry, whose place is
emptied first. -/
inductive Resolve6Now (s : ArrayLink) (now : U64) (address : U128) : ArrayLink → Prop
  | stays : Resolve6Now s now address s
  | unheld {at_ : Usize} {s' : ArrayLink} (held : address ≠ 0#u128) (place : nd.Nd.place Mem s.nd address = ok at_)
      (missing : ¬ at_ < 8#usize) (look : Lookup6 s now address s') : Resolve6Now s now address s'
  | stale {at_ : Usize} {row : nd.Neighbour6} {s1 s2 s' : ArrayLink} (held : address ≠ 0#u128)
      (serial : s.resolution_serial ≠ core.num.U64.MAX) (place : nd.Nd.place Mem s.nd address = ok at_)
      (read : s.nd.cache.val[at_.val]? = some row) (state : row.entry.reach = .Stale)
      (note : discovery.Link.note_ns_evicted Mem s row.ns_spaced_from = ok s1)
      (write : s2.nd.cache.val = s1.nd.cache.val.set at_.val nd.NO_NEIGHBOUR6)
      (kept : LinkRecord.Keeps [.ndCache] s1 s2) (look : Lookup6 s2 now address s') : Resolve6Now s now address s'

private theorem lookup6 {s s' : ArrayLink} {now : U64} {address : U128} {len : Usize} (size : len = 8#usize)
    (run : (do
      let listed ← nd.Nd.is_router Mem s.nd address
      let active ← nd.Nd.active_count Mem s.nd
      let more ← active + 1#usize
      if (¬ listed) && (more >= len) then ok s
      else
        let claim ← discovery.Link.claim_of Mem s address .Multicast
        let place ← nd.Nd.victim Mem s.nd claim
        if place = len then ok s
        else
          let router ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
          let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
          discovery.Link.apply6 Mem s now address after1 actions discovery.Confirmed.No) = ok s') :
    Lookup6 s now address s' := by
  subst size
  obtain ⟨listed, router, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · rename_i no
    obtain rfl := Library.ok_inj run
    cases listed with
    | true => simp at no
    | false => exact .active router
  obtain ⟨claim, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨place, victim, run⟩ := Library.bind_ok_inv run
  split at run
  · rename_i none_
    obtain rfl := Library.ok_inj run
    exact .full (none_ ▸ victim)
  · refine .starts (listed := listed) ?_
    cases listed <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, nud_step_none_send, Std.uncurry_apply_pair] at run <;>
      exact run

theorem resolve6_now_steps {s s' : ArrayLink} {now : U64} {address : U128}
    (run : discovery.Link.resolve6_now Mem s now address = ok s') : Resolve6Now s now address s' := by
  unfold discovery.Link.resolve6_now at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain rfl := Library.ok_inj run
    exact .stays
  rename_i askable
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at askable
  obtain ⟨⟨⟨serial, held⟩, -⟩, -⟩ := askable
  obtain ⟨at_, place, run⟩ := Library.bind_ok_inv run
  rw [cache_len_eq, Std.bind_ok] at run
  split at run
  · obtain ⟨_, slice, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj slice
    obtain ⟨row, index, run⟩ := Library.bind_ok_inv run
    obtain ⟨stale, state, run⟩ := Library.bind_ok_inv run
    have isStale : stale = true → row.entry.reach = .Stale := by
      cases is : row.entry.reach <;> simp only [is, ok.injEq] at state <;> simp [← state]
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    rw [Std.bind_ok] at run
    split at run
    · rename_i idle
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨s1, note, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, asMut, run⟩ := bind_pair_ok_elim run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut)
        obtain ⟨rows, clear, run⟩ := Library.bind_ok_inv run
        refine .stale (s2 := { s1 with nd := { s1.nd with cache := arrayMutBack s1.nd.cache rows } }) held serial place
          (LinkLayerResCap.slice_index_ok_bounds _ _ _ index).2 ?_ note
          (LinkLayerResCap.slice_update_ok_bounds _ _ _ _ clear).2 (by frame_same) (lookup6 rfl ?_)
        · simp only [Bool.and_eq_true] at idle
          exact isStale idle.1.1.1
        · simp only [cache_len_eq, Std.bind_ok] at run
          exact run
      · obtain rfl := Library.ok_inj run
        exact .stays
    · obtain rfl := Library.ok_inj run
      exact .stays
  · rename_i missing
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain rfl := Library.ok_inj run
      exact .stays
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · exact .unheld held place missing (lookup6 rfl run)
    · obtain rfl := Library.ok_inj run
      exact .stays

/-- `resolve6` changes nothing, or runs the timers that are due and then looks the address up. -/
theorem resolve6_steps {s s' : ArrayLink} {now : U64} {address : U128}
    (run : discovery.Link.resolve6 Mem s now address = ok s') :
    s' = s ∨ ∃ timed, (if now ≥ s.due then discovery.Link.timers Mem s now else ok s) = ok timed ∧
      discovery.Link.resolve6_now Mem timed now address = ok s' := by
  unfold discovery.Link.resolve6 at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · exact .inl (Library.ok_inj run).symm
  · exact .inr (Library.bind_ok_inv run)

end LinkEffect
