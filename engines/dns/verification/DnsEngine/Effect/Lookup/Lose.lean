import FictionetEngineDns
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Table.Remove
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind

/-! # `lookup::lose`, the one place proofs read it

`loseConnection` for one lookup: when a live transmission is on connection
`key`, those transmissions leave the table (`table::remove`) and the lookup
is due at `now`; otherwise nothing changes.

`lose_effect` states what it does; this file is the only one that unfolds
`lookup.lose`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Lookup

variable {S A : Usize}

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
    ∀ k, k ∉ [PendingPart.attempts, PendingPart.attemptCount, PendingPart.next] → k.Same p p' := by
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

end DnsEffect.Lookup
