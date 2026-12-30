import DnsEngine.Effect.Resolver.Own
import DnsEngine.Effect.Resolver.Reads

/-! # The searches over all lookups return -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

/-- A row that was read is one of the table. -/
theorem at_row {α : Type} {rows : Slice α} {slot : Usize} {row : α}
    (inside : slot < Slice.len rows) (is_ : row = rows.val[slot.val]'(by simpa using inside)) :
    rows.val[slot.val]? = some row :=
  is_ ▸ List.getElem?_eq_getElem _

section

variable (tables : TablesOf mem r t) (shape : Shape r t)
include tables shape

private theorem id_taken_loop_returns (key : U64) (id : U16) (i : Usize) :
    resolver.Resolver.id_taken_loop mem r.opened r.now r.draw r.oldest r.settings r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports key id t.lookups i
      ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.id_taken_loop
  step*
  have at_ := at_row ‹_› lr_post
  cases lr.state <;> step*
  step with attempts_of_returns tables shape at_
  step*
termination_by t.lookups.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem id_taken_returns (key : U64) (id : U16) :
    resolver.Resolver.id_taken mem r key id ⦃ _ => True ⦄ := by
  simpa only [resolver.Resolver.id_taken, tables.lookups, bind_ok] using
    id_taken_loop_returns tables shape key id _

private theorem port_taken_loop_returns (port : U16) (i : Usize) :
    resolver.Resolver.port_taken_loop mem r.opened r.now r.draw r.oldest r.settings r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports port t.lookups i
      ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.port_taken_loop
  step*
  have at_ := at_row ‹_› lr_post
  cases lr.state <;> step*
  step with attempts_of_returns tables shape at_
  step*
termination_by t.lookups.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem port_taken_returns (port : U16) :
    resolver.Resolver.port_taken mem r port ⦃ _ => True ⦄ := by
  simpa only [resolver.Resolver.port_taken, tables.lookups, bind_ok] using
    port_taken_loop_returns tables shape port _

variable (key : U64) (remote : fictionet_core.addresses.Endpoint)

private theorem serves_loop_returns (i : Usize) :
    resolver.Resolver.serves_loop mem r.opened r.now r.draw r.oldest r.settings r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports key remote t.lookups i
      ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.serves_loop
  step*
  have at_ := at_row ‹_› lr_post
  cases lr.state <;> step*
  step with servers_of_returns tables shape at_
  step
  step with attempts_of_returns tables shape at_
  step*
termination_by t.lookups.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem serves_returns : resolver.Resolver.serves mem r key remote ⦃ _ => True ⦄ := by
  simpa only [resolver.Resolver.serves, tables.lookups, bind_ok] using
    serves_loop_returns tables shape key remote _

private theorem in_use_loop_returns (i : Usize) :
    resolver.Resolver.in_use_loop mem r.opened r.now r.draw r.oldest r.settings.servers
      r.settings.work r.settings.udp_reply_bytes r.settings.retry_least_ms
      r.settings.first_round_trip_ms r.settings.sends_per_server r.settings.tcp_wait_ms r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports key remote t.lookups
      r.settings.sends_per_server r.settings.tcp_wait_ms i ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.in_use_loop
  step*
  have at_ := at_row ‹_› row_post
  cases row.state <;> step*
  step with servers_of_returns tables shape at_
  step
  step
  step with attempts_of_returns tables shape at_ as ⟨attempts, attempts_⟩
  have past : ∀ a ∈ attempts.val, a.sent.val ≤ r.now.val := fun a flies =>
    ((shape.rows i row at_).attempts a (attempts_ ▸ flies)).2
  step*
termination_by t.lookups.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem in_use_returns : resolver.Resolver.in_use mem r key remote ⦃ _ => True ⦄ := by
  simpa only [resolver.Resolver.in_use, tables.lookups, bind_ok] using
    in_use_loop_returns tables shape key remote _

omit key remote

private theorem out_of_use_loop_returns (i : Usize) :
    resolver.Resolver.out_of_use_loop mem r.opened r.now r.draw r.oldest r.settings r.lookups
      r.servers r.attempts r.connections r.round_trips r.addresses r.ports t.connections i
      ⦃ _ => True ⦄ := by
  unfold resolver.Resolver.out_of_use_loop connections.ConnectionRow.open
  step*
  cases cr.link <;> step*
  step with in_use_returns tables shape
  step*
termination_by t.connections.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem out_of_use_returns : resolver.Resolver.out_of_use mem r ⦃ _ => True ⦄ := by
  simpa only [resolver.Resolver.out_of_use, tables.connections, bind_ok] using
    out_of_use_loop_returns tables shape _

end

end DnsResolver
