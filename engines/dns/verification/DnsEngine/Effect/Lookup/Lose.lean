import FictionetEngineDns
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Remove
import DnsEngine.Effect.Table.Tests
import DnsEngine.Record.Resolver

/-! # `lookup::lose`, the one place proofs read it

`loseConnection` for one lookup: when a live transmission is on connection
`key`, those transmissions leave the table (`table::remove`) and the lookup
is due at `now`; otherwise nothing changes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

private theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

open DnsResolverRecord DnsEffect.Table

/-- What `lose` does. -/
inductive Lose (p : Pending S A) (key now : U64) : Pending S A → Prop
  | keep (any : table.any table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts
        p.attempt_count key = ok false) : Lose p key now p
  | drop {c : Usize} {rows : Array Attempt A}
      (any : table.any table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts
        p.attempt_count key = ok true)
      (rm : table.remove Attempt.Insts.CoreMarkerCopy
        table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count key =
          ok (c, rows)) :
      Lose p key now { p with attempts := rows, attempt_count := c, next := now }

/-- The effect of `lookup::lose`. -/
theorem lose_effect (p p' : Pending S A) (key now : U64) :
    lookup.lose p key now = ok p' ↔ Lose p key now p' := by
  unfold lookup.lose
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h
      exact .keep hb
    · simp only [↓reduceIte] at h
      obtain ⟨⟨c, rows⟩, hrm, h⟩ := bind_ok_inv h
      change (ok { p with attempts := rows, attempt_count := c, next := now } : Result _) = ok p' at h
      rw [ok.injEq] at h
      subst h
      exact .drop hb hrm
  · intro h
    cases h with
    | keep any => rw [any, bind_ok]; rfl
    | drop any rm => rw [any, bind_ok]; simp only [↓reduceIte, rm, bind_ok]; rfl

/-- `lose` changes only the transmissions and the due time. -/
theorem Lose.frame {p p' : Pending S A} {key now : U64} (h : Lose p key now p') :
    ∀ k, k ∉ [PendingPart.attempts, PendingPart.attempt_count, PendingPart.next] → k.Same p p' := by
  cases h with
  | keep _ => exact fun k _ => PendingPart.same_of_eq rfl k
  | drop _ _ => pending_same

private theorem onTcp_any (p : Pending S A) (key : U64) (isTcp : Attempt → Bool)
    (h : ∀ a ∈ live p.attempts p.attempt_count, Route.is_tcp a.route key = ok (isTcp a)) :
    table.any table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count
      key = ok ((live p.attempts p.attempt_count).any isTcp) :=
  any_eq _ _ _ _ isTcp (fun a ha => h a ha)

/-- For a `Route::is_tcp` that answers `isTcp` on the live transmissions:
without one on the connection, `lose` keeps the lookup. -/
theorem lose_keep (p : Pending S A) (key now : U64) (isTcp : Attempt → Bool)
    (h : ∀ a ∈ live p.attempts p.attempt_count, Route.is_tcp a.route key = ok (isTcp a))
    (none : (live p.attempts p.attempt_count).any isTcp = false) :
    lookup.lose p key now = ok p :=
  (lose_effect p p key now).mpr (.keep (by rw [onTcp_any p key isTcp h, none]))

/-- For a `Route::is_tcp` that answers `isTcp` on the live transmissions:
with one on the connection, `lose` keeps the others in order and makes the
lookup due at `now`. -/
theorem lose_drop (p : Pending S A) (key now : U64) (isTcp : Attempt → Bool)
    (h : ∀ a ∈ live p.attempts p.attempt_count, Route.is_tcp a.route key = ok (isTcp a))
    (some : (live p.attempts p.attempt_count).any isTcp = true) :
    ∃ c : Usize, lookup.lose p key now =
        ok { p with
          attempts := removed p.attempts p.attempt_count isTcp
          attempt_count := c
          next := now } ∧
      c.val = (kept p.attempts p.attempt_count isTcp).length := by
  obtain ⟨c, hrm, hc⟩ := remove_spec Attempt.Insts.CoreMarkerCopy
    table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count key isTcp
    (fun a ha => h a ha)
  refine ⟨c, (lose_effect p _ key now).mpr (.drop ?_ hrm), hc⟩
  rw [onTcp_any p key isTcp h, some]

end DnsEffect.Lookup
