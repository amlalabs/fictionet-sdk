import DnsEngine.Lemmas.Responder.Rate.Debt

/-! # Which replies are held back

The clauses `spares` and `recovers` of `LimitsReplies`, for the rate limit that runs. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address)
open responder.rate (Account Config Verdict)
open DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsRate

variable {settings : Config} {keep : Address → Address} {accounts : Nat} {asked after calls : List Asked} {rows : List Account}
  {one start : Asked}

private theorem own_last : own settings (networkOf settings one.client.address) (asked ++ [one]) =
    own settings (networkOf settings one.client.address) asked ++ [one] := by
  simp [own]

private theorem Owes.earlier {account : Account} (owes : Owes settings calls account) (forward : Forward (calls ++ [one])) :
    account.second.val ≤ one.second := by
  obtain ⟨isLast, full, member, -⟩ := owes
  rw [isLast _ (List.getLast?_eq_some_getLast (List.ne_nil_of_mem member))]
  exact (List.pairwise_append.mp forward).2.2 _ (List.getLast_mem _) one (by simp)

/-- While the clock goes forward, every account owes what its network asked for. -/
private theorem owes_lasts : Lasts settings fun calls account => Forward calls → Owes settings calls account where
  full counted _ := owes_full counted
  earned before sound counted forward :=
    have owes := before (forward.sublist (List.sublist_append_left _ _))
    owes_earned owes sound counted (owes.earlier forward)

theorem Story.spares (keeps : Keeps settings keep) (story : Story settings keep accounts (asked ++ [one]) rows) (forward : Forward (asked ++ [one]))
    (held : one.verdict ≠ .Send) :
    let since first := askedSince settings (networkOf settings one.client.address) first (asked ++ [one])
    ∃ full ≤ one.second, allowed settings full one.second < since full ∧ ∀ first ≤ one.second, full ≤ first →
      allowed settings first one.second < since first + settings.responses_per_second.val * settings.window_s.val := by
  obtain ⟨row, owes, short⟩ := story.held keeps owes_lasts held
  obtain ⟨isNow, full, -, early, owed, all⟩ := owes (forward.sublist List.filter_sublist)
  rw [isNow one (by simp [own_last])] at early owed all
  simp only [askedSince_eq]
  refine ⟨full.second, early, ?_, fun first inTime late => ?_⟩ <;> zify
  · rw [allowed_eq early]
    omega
  · have := all first inTime late
    rw [allowed_eq inTime]
    omega

/-- The last call is where the part begins, or it is one after that. -/
private theorem split_last {before : List Asked} (whole : calls ++ [one] = before ++ start :: after) :
    (start = one ∧ after = []) ∨ ∃ rest, after = rest ++ [one] ∧ calls = before ++ start :: rest := by
  rcases List.eq_nil_or_concat after with rfl | ⟨rest, last, rfl⟩
  · exact .inl ⟨((List.append_singleton_inj.mp whole).2).symm, rfl⟩
  · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp (whole.trans (by simp : _ = (before ++ start :: rest) ++ [last]))
    exact .inr ⟨rest, by simp, rfl⟩

/-- What is known of an account from any call of its network on. -/
private theorem owesFrom_lasts : Lasts settings fun calls account => ∀ before start after, calls = before ++ start :: after →
    Forward (start :: after) → Owes settings (start :: after) account ∨ OwesFrom settings start.second (start :: after) account where
  full counted before start after whole forward := by
    rcases split_last whole with ⟨rfl, rfl⟩ | ⟨rest, rfl, rfl⟩
    · exact .inl (owes_full (calls := []) counted)
    · exact .inl (owes_full (calls := start :: rest) counted)
  earned earlier sound counted before start after whole forward := by
    rcases split_last whole with ⟨rfl, rfl⟩ | ⟨rest, rfl, rfl⟩
    · exact .inr (owesFrom_start counted)
    · refine (earlier before start rest rfl (forward.sublist (List.sublist_append_left (start :: rest) _))).imp (fun owes => ?_) fun owes => ?_
      · exact owes_earned owes sound counted (owes.earlier forward)
      · exact owesFrom_earned owes counted (List.rel_of_pairwise_cons forward (by simp))

theorem Story.recovers (keeps : Keeps settings keep) (story : Story settings keep accounts (asked ++ start :: after ++ [one]) rows)
    (forward : Forward (start :: after ++ [one])) (same : networkOf settings start.client.address = networkOf settings one.client.address)
    (held : one.verdict ≠ .Send) :
    let since first := askedSince settings (networkOf settings one.client.address) first (start :: after ++ [one])
    settings.responses_per_second.val * (one.second - start.second) <
        since start.second + settings.responses_per_second.val * (settings.window_s.val + 5) ∨
      ∃ first ≤ one.second, start.second ≤ first ∧ allowed settings first one.second < since first := by
  obtain ⟨row, owes, short⟩ := story.held keeps owesFrom_lasts held
  have part : own settings (networkOf settings one.client.address) (start :: after ++ [one]) =
      start :: (own settings (networkOf settings one.client.address) after ++ [one]) := by
    simp [own, same]
  have forward' := forward.sublist
    (List.filter_sublist (p := fun other => networkOf settings other.client.address = networkOf settings one.client.address))
  simp only [askedSince_eq]
  rw [← own, part] at forward'
  rw [part]
  rcases owes (own settings (networkOf settings one.client.address) asked) start _ (by simp [own, same]) forward' with owes | owes
  · obtain ⟨isLast, full, member, early, owed, -⟩ := owes
    rw [isLast one (by rw [← List.cons_append]; exact List.getLast?_concat)] at early owed
    refine .inr ⟨full.second, early, ?_, ?_⟩
    · exact (List.mem_cons.mp member).elim (fun same => same ▸ le_rfl) (List.rel_of_pairwise_cons forward')
    · zify
      rw [allowed_eq early]
      omega
  · have now_ := owes.1 one (by simp)
    have started := List.rel_of_pairwise_cons forward' (a' := one) (by simp)
    have := owes.2
    have := earned_nonneg settings (seconds := row.second.val - one.second) (by omega)
    left
    zify [started]
    linarith

end DnsRate
