import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Lemmas.ResCap.Helpers

/-! # The row whose timer runs keeps its neighbor or becomes empty -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerResCap LinkEffect

set_option autoImplicit false

namespace LinkLayerNdCore

/-- `apply6` for an address the cache holds, with no router removed: it finds the address's place. -/
theorem apply6_held_settle {s s1 : ArrayLink} {slot : Nat} {row : nd.Neighbour6} {actions : nd.Actions} {at_ len : Usize}
    (distinct : CacheNodup s) (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (keeps : actions.routers = .Keep) (settle : Apply6Settle Mem s row.address actions s1 at_ len) :
    s1 = s ∧ at_.val = slot ∧ slot < 8 ∧ len.val = 8 := by
  have eight : slot < 8 := by simpa using (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨routers, _, place, size⟩ := settle
  cases routers with
  | remove removed => rw [keeps] at removed; cases removed
  | keep =>
    rw [cache_len_eq, ok.injEq] at size
    rw [place_eq_of_nodup distinct eight read rfl held, ok.injEq] at place
    exact ⟨rfl, by rw [← place]; simp, eight, by rw [← size]; rfl⟩

variable {s s' : ArrayLink} {now : U64} {slot : Nat} {row : nd.Neighbour6}

/-- `apply6` for an address the cache holds, with no router removed, leaves a row of that address or an empty one. -/
theorem apply6_row {after : Option nd.Entry} {actions : nd.Actions} (distinct : CacheNodup s)
    (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128) (keeps : actions.routers = .Keep)
    (run : discovery.Link.apply6 Mem s now row.address after actions .No = ok s') :
    ∃ new, s'.nd.cache.val[slot]? = some new ∧ (new.address = row.address ∨ new = nd.NO_NEIGHBOUR6) := by
  have inside := (List.getElem?_eq_some_iff.mp read).1
  cases (apply6_effect Mem _ _ _ _ _ _ _).mp run with
  | unreachable routers _ fail =>
    cases routers with
    | remove removed => rw [keeps] at removed; cases removed
    | keep =>
      rcases fail_resolution6_steps distinct (by simpa using inside) read rfl held fail with
        rfl | ⟨s1, s2, mid, _, queued, dropped, -, marked, passed⟩
      · exact ⟨row, read, .inl rfl⟩
      · have cache : s2.nd = s.nd := (drop_owed_na_to_keeps_parts Mem dropped).nd.trans (queue_up_keeps_parts Mem queued).nd
        rw [(pass_router_keeps_parts Mem passed).nd_cache, marked, cache, List.getElem?_set_self inside]
        exact ⟨_, rfl, .inl rfl⟩
  | kept settle rest =>
    obtain ⟨rfl, rfl, eight, size⟩ := apply6_held_settle distinct read held keeps settle
    cases rest with
    | full missing | evictRefused missing | fresh missing =>
      exact absurd (congrArg UScalar.val missing) (by omega)
    | absent => exact ⟨row, read, .inl rfl⟩
    | forget _ forgotten =>
      obtain ⟨_, _, emptied, _⟩ := forget6_fields forgotten
      rw [emptied, List.getElem?_set_self inside]
      exact ⟨_, rfl, .inr rfl⟩
    | update _ place =>
      have cache : s'.nd.cache.val = _ := (finish_apply6_cache_update place.finish).cache_set
      rw [cache, List.getElem?_set_self (by simpa using eight)]
      exact ⟨_, rfl, .inl rfl⟩

/-- The timer of a failed row of the cache empties its place. -/
theorem failed_timer (distinct : CacheNodup s) (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (failed : row.failed = true) (run : discovery.Link.neighbour_timer Mem s now row = ok s') :
    s'.nd.cache.val = s.nd.cache.val.set slot nd.NO_NEIGHBOUR6 ∧ LinkRecord.Keeps [.ndCache, .ndNsUnheld] s s' := by
  have inside : slot < 8 := by simpa using (List.getElem?_eq_some_iff.mp read).1
  rw [neighbour_timer_forgets s now (place_eq_of_nodup distinct inside read rfl held) (by simpa using inside) failed] at run
  obtain ⟨_, -, emptied, kept⟩ := forget6_fields run
  exact ⟨by simpa using emptied, kept⟩

theorem neighbour_timer_row (distinct : CacheNodup s) (read : s.nd.cache.val[slot]? = some row)
    (held : row.address ≠ 0#u128) (run : discovery.Link.neighbour_timer Mem s now row = ok s') :
    ∃ new, s'.nd.cache.val[slot]? = some new ∧ (new.address = row.address ∨ new = nd.NO_NEIGHBOUR6) := by
  have same (stays : ok s = ok s') :
      ∃ new, s'.nd.cache.val[slot]? = some new ∧ (new.address = row.address ∨ new = nd.NO_NEIGHBOUR6) :=
    Library.ok_inj stays ▸ ⟨row, read, .inl rfl⟩
  by_cases failed : row.failed = true
  · rw [(failed_timer distinct read held failed run).1, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
    exact ⟨_, rfl, .inr rfl⟩
  unfold discovery.Link.neighbour_timer at run
  rw [ite_eq_right failed] at run
  cases reach : row.entry.reach <;> simp only [reach] at run
  case Stale => exact same run
  all_goals
    obtain ⟨over, -, run⟩ := Library.bind_ok_inv run
    split at run
    case isFalse => exact same run
    obtain ⟨⟨after, actions⟩, step, run⟩ := Library.bind_ok_inv run
    refine apply6_row distinct read held ?_ run
  case Reachable.isTrue =>
    rw [nud_step_reachable_timeout reach] at step
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
    simp [no_actions_eq]
  case Delay.isTrue =>
    rw [nud_step_delay_timeout reach] at step
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
    simp [no_actions_eq]
  all_goals
    cases (nud_step_effect _ _ _).mp step with
    | retrans again =>
      cases retrans_timeout_to_run _ _ _ again with
      | incompleteResend _ _ solicit | probeResend _ _ solicit =>
        rw [soliciting_eq, ok.injEq] at solicit
        subst solicit
        simp [no_actions_eq]
      | _ => simp [no_actions_eq]

end LinkLayerNdCore
