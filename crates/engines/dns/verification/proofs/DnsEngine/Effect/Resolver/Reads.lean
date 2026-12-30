import CoreProofs.Lemmas.AddressSame
import DnsEngine.Effect.Route.IsTcp
import DnsEngine.Top.Resolver.Choice

/-! # The searches of a resolver return

A place that a search gives is one of the table, and a server that it gives may be asked. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

section Compare

variable (route : fictionet_engine_dns.Route) (key : U64)
  (a b : fictionet_core.addresses.Endpoint) (c d : fictionet_core.addresses.Address)

@[local step]
private theorem is_tcp_returns : fictionet_engine_dns.Route.is_tcp route key ⦃ _ => True ⦄ := by
  simp [route_is_tcp_eq]

@[local step]
private theorem endpoint_returns :
    fictionet_core.addresses.Endpoint.Insts.CoreCmpPartialEqEndpoint.eq a b ⦃ _ => True ⦄ := by
  simp [AddressSame.endpoint_eq]

@[local step]
private theorem address_returns :
    fictionet_core.addresses.Address.Insts.CoreCmpPartialEqAddress.eq c d ⦃ _ => True ⦄ := by
  simp [AddressSame.address_eq]

section Queries

variable (attempts : Slice lookup.Attempt) (key : U64)

@[step]
theorem with_id_returns (id : U16) (i : Usize) :
    lookup.with_id_loop attempts key id i ⦃ _ => True ⦄ := by
  unfold lookup.with_id_loop
  step*
termination_by attempts.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem waits_returns (now wait : U64) (i : Usize)
    (past : ∀ a ∈ attempts.val, a.sent.val ≤ now.val) :
    lookup.waits_loop attempts key now wait i ⦃ _ => True ⦄ := by
  unfold lookup.waits_loop
  step*
  exact past _ (a_post ▸ List.getElem_mem _)
termination_by attempts.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem on_connection_returns (i : Usize) :
    lookup.on_connection_loop attempts key i ⦃ _ => True ⦄ := by
  unfold lookup.on_connection_loop
  step*
termination_by attempts.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem from_port_returns (port : U16) (i : Usize) :
    lookup.from_port_loop attempts port i ⦃ _ => True ⦄ := by
  unfold lookup.from_port_loop
  step*
termination_by attempts.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem holds_returns (ports : Slice U16) (port : U16) (i : Usize) :
    resolver.holds_loop ports port i ⦃ _ => True ⦄ := by
  unfold resolver.holds_loop
  step*
termination_by ports.length - i.val
decreasing_by scalar_decr_tac

end Queries

section Links

variable (rows : Slice connections.ConnectionRow) (remote : fictionet_core.addresses.Endpoint)

@[step]
theorem way_to_returns (way : connections.Way) (i : Usize) :
    connections.way_to_loop rows remote way i ⦃ _ => True ⦄ := by
  unfold connections.way_to_loop
  step*
termination_by rows.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem free_returns (i : Usize) :
    connections.free_loop rows i
      ⦃ found => ∀ place, found = some place → place.val < rows.length ⦄ := by
  unfold connections.free_loop
  step*
  cases cr.link <;> step*
termination_by rows.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem with_key_returns (key : U64) (i : Usize) :
    connections.with_key_loop rows key i
      ⦃ found => ∀ place, found = some place → place.val < rows.length ⦄ := by
  unfold connections.with_key_loop connections.ConnectionRow.key
  step*
  cases cr.link <;> step*
termination_by rows.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem being_opened_returns (own : fictionet_core.addresses.Address) (i : Usize) :
    connections.being_opened_loop rows own remote i
      ⦃ found => ∀ place, found = some place → place.val < rows.length ⦄ := by
  unfold connections.being_opened_loop
  step*
termination_by rows.length - i.val
decreasing_by all_goals scalar_decr_tac

end Links

section Rows

variable (rows : Slice lookup.LookupRow)

@[step]
theorem with_handle_returns (handle : U64) (i : Usize) :
    resolver.Resolver.with_handle_loop handle rows i
      ⦃ found => ∀ slot, found = some slot → slot.val < rows.length ⦄ := by
  unfold resolver.Resolver.with_handle_loop
  step*
  cases lr.state <;> step*
termination_by rows.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem free_row_returns (i : Usize) :
    resolver.Resolver.free_row_loop rows i
      ⦃ found => ∀ slot, found = some slot → slot.val < rows.length ⦄ := by
  unfold resolver.Resolver.free_row_loop
  step*
  cases lr.state <;> step*
termination_by rows.length - i.val
decreasing_by all_goals scalar_decr_tac

end Rows

section Servers

variable (row : lookup.LookupRow) (servers : Slice lookup.ServerRow)
  (remote : fictionet_core.addresses.Endpoint) (sends : U32) (over : Bool)

/-- The server at place `k` may be asked. -/
def MayAsk (row : lookup.LookupRow) (servers : Slice lookup.ServerRow) (sends : U32)
    (k : Usize) : Prop :=
  ∃ s, servers.val[k.val]? = some s ∧ askable row.tcp sends s = true

@[step]
theorem has_server_returns (i : Usize) :
    lookup.has_server_loop servers remote i ⦃ _ => True ⦄ := by
  unfold lookup.has_server_loop
  step*
termination_by servers.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem round_over_returns (tcp : Bool) : lookup.round_over servers tcp sends ⦃ _ => True ⦄ := by
  obtain ⟨_, answer, -⟩ := round_ok servers tcp sends
  simp [answer]

@[step]
theorem is_next_returns (k : Usize) (inside : k.val < servers.length) :
    lookup.is_next row servers k sends over
      ⦃ next => next = true → MayAsk row servers sends k ⦄ := by
  have at_ : servers.val[k.val]? = some servers.val[k.val] := List.getElem?_eq_getElem inside
  simp only [lookup.is_next, index_eq servers k inside, bind_ok, eligible_eq]
  cases may : askable row.tcp sends servers.val[k.val]
  · simp
  · cases row.preferred <;> simp only [↓reduceIte, WP.spec_ok] <;> exact fun _ => ⟨_, at_, may⟩

@[step]
theorem can_ask_returns (i : Usize) :
    lookup.can_ask_loop row servers remote sends over i ⦃ _ => True ⦄ := by
  unfold lookup.can_ask_loop
  step*
termination_by servers.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem first_next_returns (i : Usize) :
    lookup.first_next_loop row servers sends over i
      ⦃ found => ∀ k, found = some k → MayAsk row servers sends k ⦄ := by
  unfold lookup.first_next_loop
  step*
termination_by servers.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem first_ready_returns (now earliest : U64) (i : Usize) :
    lookup.first_ready_loop row servers sends over now earliest i
      ⦃ ready => ∀ k, ready = .Ok k → MayAsk row servers sends k ⦄ := by
  unfold lookup.first_ready_loop
  step*
  split <;> step*
termination_by servers.length - i.val
decreasing_by all_goals scalar_decr_tac

end Servers

end Compare

end DnsResolver
