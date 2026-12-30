import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Responder.Store.Octets
import DnsEngine.Effect.Responder.Store.Record
import DnsEngine.Effect.Responder.Store.Zone
import DnsEngine.Lemmas.Responder.Store.Returns.Tables

/-! # Every search through the tables returns

A search reads each row in use once and compares names. It returns whatever the rows hold, as long as the tables
can be read (`Loadable`). The proofs of the loading calls use the same lemmas between two writes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
  {capacity : Capacity}

@[step]
theorem octets_returns (loadable : Loadable MI capacity s) :
    responder.store.Server.octets MI s ⦃ fun octets => Roomy octets ∧ octets.length = capacity.octets ⦄ := by
  obtain ⟨octets, view, length⟩ := loadable.octets
  have := loadable.octetsCounted
  simp [DnsEffect.Responder.Store.octets_eq, view, length, Roomy, this]

@[step]
theorem record_returns (i : Usize) (loadable : Loadable MI capacity s) :
    responder.store.Server.record MI s i ⦃ fun row => i.val < s.records_len.val →
      row.data.val + row.data_len.val ≤ capacity.octets ⦄ := by
  obtain ⟨rows, view, length⟩ := loadable.records
  have := loadable.recordsInUse
  simp only [DnsEffect.Responder.Store.record_eq MI s view, WP.spec_ok]
  intro inside
  have inRows : i.val < rows.val.length := by simp only [Slice.length] at length; omega
  rw [DnsEffect.Responder.Store.rowAt_of_lt rows i inRows]
  exact loadable.dataInside rows view i.val _ inside (List.getElem?_eq_getElem inRows)

@[step]
theorem zone_returns (i : Usize) (loadable : Loadable MI capacity s) :
    responder.store.Server.zone MI s i ⦃ fun _ => True ⦄ := by
  obtain ⟨_, view, -⟩ := loadable.zones
  simp [DnsEffect.Responder.Store.zone_eq MI s view]

@[step]
theorem owned_by_returns (i : Usize) (x : Slice U8) (a : Usize) (loadable : Loadable MI capacity s) :
    responder.store.Server.owned_by MI s i x a ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.owned_by
  step*

@[step]
theorem best_zone_loop_returns (x : Slice U8) (a : Usize) (class_ : U16) (best : Option Usize) (most i : Usize)
    (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.best_zone_loop MI s x a class_ best most i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.best_zone_loop]
  step*
  repeat' (split <;> step*)
termination_by s.zones_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem cut_of_loop_returns (z : Usize) (x : Slice U8) (a origin : Usize) (best : Option Usize) (most i : Usize)
    (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.cut_of_loop MI s z x a origin best most i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.cut_of_loop]
  step*
  repeat' (split <;> step*)
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem cut_of_returns (z : Usize) (x : Slice U8) (a : Usize) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.cut_of MI s z x a ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.cut_of
  step*

@[step]
theorem first_at_loop_returns (z : Usize) (x : Slice U8) (a : Usize) (kind : Option U16) (i : Usize)
    (loadable : Loadable MI capacity s) :
    responder.store.Server.first_at_loop MI s z x a kind i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.first_at_loop]
  cases kind <;> dsimp only [bind_ok] <;> step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem dname_above_loop_returns (z : Usize) (x : Slice U8) (a i : Usize) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.dname_above_loop MI s z x a i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.dname_above_loop]
  step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem data_below_loop_returns (x : Slice U8) (class_ : U16) (i : Usize) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.data_below_loop MI s x class_ i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.data_below_loop]
  step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem directly_inside_loop_returns (x : Slice U8) (class_ : U16) (octets : Slice U8) (inner i : Usize)
    (loadable : Loadable MI capacity s) (room : Roomy x) (roomy : Roomy octets) :
    responder.store.Server.directly_inside_loop MI s x class_ octets inner i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.directly_inside_loop]
  step*
termination_by s.zones_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem directly_inside_returns (k : Usize) (x : Slice U8) (class_ : U16) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.directly_inside MI s k x class_ ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.directly_inside
  step*

@[step]
theorem ds_below_loop_returns (z : Usize) (x : Slice U8) (i : Usize) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.ds_below_loop MI s z x i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.ds_below_loop]
  step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem below_owner_loop_returns (z : Usize) (x : Slice U8) (i : Usize) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.below_owner_loop MI s z x i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.below_owner_loop]
  step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem beside_cname_returns (kind : U16) : responder.store.beside_cname kind ⦃ fun _ => True ⦄ := by
  unfold responder.store.beside_cname
  step*

@[step]
theorem other_than_cname_loop_returns (z : Usize) (x : Slice U8) (i : Usize) (loadable : Loadable MI capacity s) :
    responder.store.Server.other_than_cname_loop MI s z x i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.other_than_cname_loop]
  step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem delegating_loop_returns (zone : Usize) (row : responder.ZoneRow) (i : Usize) (loadable : Loadable MI capacity s) :
    responder.store.Server.delegating_loop MI s zone row i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.delegating_loop]
  step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem delegating_returns (zone : Usize) (loadable : Loadable MI capacity s) :
    responder.store.Server.delegating MI s zone ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.delegating
  step*

@[step]
theorem shares_cut_returns (i : Usize) (x : Slice U8) (class_ : U16) (outer : Option Usize) (loadable : Loadable MI capacity s)
    (room : Roomy x) : responder.store.Server.shares_cut MI s i x class_ outer ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.shares_cut
  step*

@[step]
theorem is_blocked_loop_returns (x : Slice U8) (a : Usize) (rows : Slice responder.BlockedRow) (i : Usize)
    (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.is_blocked_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config s.truncate
      s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections s.scratch x a
      rows i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.is_blocked_loop]
  step*
termination_by s.blocked_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem is_blocked_returns (x : Slice U8) (a : Usize) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.is_blocked MI s x a ⦃ fun _ => True ⦄ := by
  obtain ⟨_, view, -⟩ := loadable.blocked
  rw [responder.store.Server.is_blocked, view, bind_ok]
  step*

@[step]
theorem any_data_below_loop_returns (x : Slice U8) (i : Usize) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.any_data_below_loop MI s x i ⦃ fun _ => True ⦄ := by
  rw [responder.store.Server.any_data_below_loop]
  step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

/-- No more rows are counted than there are. -/
@[step]
theorem cut_rows_loop_returns (x : Slice U8) (class_ : U16) (outer : Option Usize) (n i : Usize) (loadable : Loadable MI capacity s)
    (room : Roomy x) (few : n.val ≤ i.val) (inside : i.val ≤ s.records_len.val) :
    responder.store.Server.cut_rows_loop MI s x class_ outer n i ⦃ fun count => count.val ≤ s.records_len.val ⦄ := by
  rw [responder.store.Server.cut_rows_loop]
  step*
  split <;> step*
termination_by s.records_len.val - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem zone_place_ok_returns (x : Slice U8) (class_ : U16) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.zone_place_ok MI s x class_ ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.zone_place_ok
  step*
  split <;> step*

@[step]
theorem delegation_data_returns (kind : U16) (inner : Usize) :
    responder.store.delegation_data kind inner ⦃ fun _ => True ⦄ := by
  unfold responder.store.delegation_data
  step*

@[step]
theorem cut_partner_returns (zone : Usize) (x : Slice U8) (kind : U16) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.cut_partner MI s zone x kind ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.cut_partner
  step*

@[step]
theorem is_cut_returns (zone : Usize) (x : Slice U8) (a : Usize) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.is_cut MI s zone x a ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.is_cut
  step*

@[step]
theorem dname_at_cut_returns (zone : Usize) (x : Slice U8) (kind : U16) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.dname_at_cut MI s zone x kind ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.dname_at_cut
  step*

@[step]
theorem delegation_ok_returns (zone : Usize) (x : Slice U8) (kind : U16) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.delegation_ok MI s zone x kind ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.delegation_ok
  step*

@[step]
theorem rules_ok_returns (zone : Usize) (x : Slice U8) (kind : U16) (loadable : Loadable MI capacity s) (room : Roomy x) :
    responder.store.Server.rules_ok MI s zone x kind ⦃ fun _ => True ⦄ := by
  unfold responder.store.Server.rules_ok
  step*

end DnsStoreReturns
