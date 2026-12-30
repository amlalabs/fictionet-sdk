import DnsEngine.Record.Resolver.Shape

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
  step*

@[local step]
private theorem earliest_returns (a b : Option fictionet_core.Time) :
    fictionet_core.Time.earliest a b ⦃ _ => True ⦄ := by
  unfold fictionet_core.Time.earliest
  cases a <;> cases b <;> step*

@[local step]
private theorem wake_rows (now : U64) (draw : Option Draw) (wake : Option fictionet_core.Time)
    (rows : Slice lookup.LookupRow) (i : Usize) :
    resolver.Resolver.wake_loop0 now draw wake rows i ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.wake_loop0
  step*
  cases lr.state <;> simp only [bind_ok] <;>
    refine WP.spec_bind (Pₘ := fun _ => True) (by split <;> step*) fun _ _ => ?_ <;> step*
termination_by rows.length - i.val
decreasing_by all_goals scalar_decr_tac

@[local step]
private theorem wake_links (wake : Option fictionet_core.Time)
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
  step*

end DnsResolver
