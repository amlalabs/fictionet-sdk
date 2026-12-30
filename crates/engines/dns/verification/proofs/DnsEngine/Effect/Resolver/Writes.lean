import DnsEngine.Effect.Resolver.Again
import DnsEngine.Effect.Resolver.Scans
import DnsEngine.Effect.Resolver.Send

/-! # The writes to one lookup return -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {row : lookup.LookupRow}

theorem spend_returns (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (inside : slot.val < t.lookups.length) :
    resolver.Resolver.spend mem r slot ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.spend
  step with view_returns lawful.lookups tables.lookups
  step*

private theorem new_round_loop_returns (servers : Slice lookup.ServerRow) (i : Usize) :
    lookup.new_round_loop servers i ⦃ _ => True ⦄ := by
  unfold lookup.new_round_loop
  step*
termination_by servers.length - i.val
decreasing_by simp [*]; scalar_tac

theorem new_round_returns (servers : Slice lookup.ServerRow) :
    lookup.new_round servers ⦃ after => after.val = servers.val.map fresh ⦄ := by
  obtain ⟨after, run, -⟩ := ok_of_spec (new_round_loop_returns servers 0#usize)
  have run : lookup.new_round servers = ok after := run
  simpa [run] using new_round_ok run

theorem record_returns {servers : Slice lookup.ServerRow} {attempts : Slice lookup.Attempt}
    {a : lookup.Attempt} {wait : U64} {sends : U32} (room : row.attempts.val < attempts.length)
    (left : 0 < row.remaining.val) (late : a.sent.val + wait.val ≤ U64.max)
    (may : MayAsk row servers sends a.server) :
    lookup.record row servers attempts a wait sends ⦃ _ => True ⦄ := by
  obtain ⟨s, at_, may⟩ := may
  unfold lookup.record
  step*
  have start : (if b then lookup.new_round servers else ok servers)
      ⦃ started => ∃ s', started.val[a.server.val]? = some s' ∧
        askable row.tcp sends s' = true ⦄ := by
    split
    · step with new_round_returns servers as ⟨after, after_⟩
      exact ⟨fresh s, by simp [after_, at_], by simpa [askable, fresh] using may⟩
    · simpa using ⟨s, at_, may⟩
  step with start as ⟨started, s', at', may⟩
  obtain ⟨inside, is_⟩ := List.getElem?_eq_some_iff.mp at'
  step as ⟨server, back, server_⟩
  obtain rfl := server_.trans is_
  simp only [askable, Bool.and_eq_true, decide_eq_true_eq] at may
  cases tcp : row.tcp <;> simp only [tcp, Bool.false_eq_true, ↓reduceIte] at may ⊢ <;> step*

end DnsResolver
