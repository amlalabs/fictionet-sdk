import DnsEngine.Record.Resolver.Shape
import Millis

/-! # The clock and the next time to wake -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P}

theorem now_total (shaped : Shaped mem r) : resolver.Resolver.impl.now mem r ⦃ _ => True ⦄ := by
  obtain ⟨t, -, shape⟩ := shaped
  have := shape.now
  unfold resolver.Resolver.impl.now
  step as ⟨ms⟩
  obtain ⟨_, run, -⟩ := Machines.from_millis_spec ms
  simp [run]

@[local step]
private theorem earlier_returns (wake : Option U64) (at_ : U64) :
    resolver.earlier wake at_ ⦃ _ => True ⦄ := by
  unfold resolver.earlier
  cases wake <;> step*

@[local step]
private theorem wake_rows (now : U64) (draw : Option Draw) (wake : Option U64)
    (rows : Slice lookup.LookupRow) (i : Usize) :
    resolver.Resolver.wake_loop0 now draw wake rows i ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.wake_loop0
  step*
  cases lr.state <;> simp only [bind_ok] <;>
    refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun _ _ => ?_ <;> step*
termination_by rows.length - i.val
decreasing_by all_goals scalar_decr_tac

@[local step]
private theorem wake_links (wake : Option U64)
    (links : Slice connections.ConnectionRow) (i : Usize) :
    resolver.Resolver.wake_loop1 wake links i ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.wake_loop1
  step*
  cases cr.link <;> step*
termination_by links.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem wake_total (shaped : Shaped mem r) : resolver.Resolver.wake mem r ⦃ _ => True ⦄ := by
  obtain ⟨t, tables, -⟩ := shaped
  unfold resolver.Resolver.wake
  simp only [tables.lookups, tables.connections, bind_ok, lift]
  step as ⟨rows⟩
  step as ⟨wake⟩
  cases wake with
  | none => simp
  | some at_ =>
    obtain ⟨_, run, -⟩ := Machines.from_millis_spec (core.num.U64.saturating_add r.opened at_)
    simp [run]

end DnsResolver
