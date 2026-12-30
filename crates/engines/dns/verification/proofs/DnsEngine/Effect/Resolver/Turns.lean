import DnsEngine.Effect.Resolver.Fault

/-! # The loops that change a lookup after a reply return -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

@[step]
theorem follow_loop_returns (servers : Slice lookup.ServerRow) (now : U64) (i : Usize) :
    lookup.follow_loop servers now i ⦃ _ => True ⦄ := by
  unfold lookup.follow_loop
  step*
termination_by servers.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem one_left_returns (servers : Slice lookup.ServerRow) (i : Usize) :
    lookup.one_left_loop servers i ⦃ _ => True ⦄ := by
  unfold lookup.one_left_loop
  step*
termination_by servers.length - i.val
decreasing_by scalar_decr_tac

private theorem leave_loop_returns (own : Slice lookup.Attempt) (count i : Usize)
    (few : count.val ≤ own.length) (pos : 0 < i.val) :
    lookup.leave_loop own count i ⦃ _ => True ⦄ := by
  unfold lookup.leave_loop
  step*
termination_by count.val - i.val
decreasing_by scalar_decr_tac

/-- `leave`: the queries that are left are among those that were there. -/
theorem leave_returns {row : lookup.LookupRow} {own : Slice lookup.Attempt} {gone : Usize}
    (few : row.attempts.val ≤ own.length) (there : gone.val < row.attempts.val) :
    lookup.leave row own gone ⦃ row' own' => own'.val.length = own.val.length ∧
      ∃ left, left.val ≤ row.attempts.val ∧ row' = { row with attempts := left } ∧
        ∀ a ∈ own'.val.take left.val, a ∈ own.val.take row.attempts.val ⦄ := by
  suffices ∃ out, lookup.leave row own gone = ok out by
    obtain ⟨⟨row', own'⟩, run⟩ := this
    obtain ⟨left, less, is_, long, same⟩ := leave_ok run there
    rw [run, WP.spec_ok]
    exact ⟨long, left, by omega, is_, fun a member => List.mem_of_mem_eraseIdx (same ▸ member)⟩
  refine (ok_of_spec (Q := fun _ => True) ?_).imp fun _ => And.left
  unfold lookup.leave
  step as ⟨next, next_⟩
  step with leave_loop_returns own row.attempts next few (by omega) as ⟨after⟩
  step*

end DnsResolver
