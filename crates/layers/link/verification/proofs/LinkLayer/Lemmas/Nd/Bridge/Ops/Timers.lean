import LinkLayer.Lemmas.Nd.Bridge.Base.CachePass
import LinkLayer.Lemmas.Nd.Core.Lengths

/-! # What the pass over the Neighbor Cache leaves -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `timers_loop1` clears any due failed `addr` row, never introduces `addr`, and when
`owed_up_len = 0` leaves no due failed row anywhere. -/
theorem timers_loop1_abs_nf_pure (addr : U128) (h0 : addr ≠ 0#u128) :
    ∀ (m : Nat) (x : lm.State), CachePure x → ∀ (pl : Usize),
      x.nd.cache.val.length - pl.val = m →
      (∀ j < pl.val, ∀ nb, x.nd.cache.val[j]? = some nb →
        nb.address ≠ addr ∧ (x.owed_up_len.val = 0 → nb.address ≠ 0#u128 → nb.failed = true → x.now.val < nb.deadline.val)) →
      (∀ j, pl.val ≤ j → j < x.nd.cache.val.length → ∀ nb, x.nd.cache.val[j]? = some nb →
        nb.address = addr → nb.failed = true ∧ nb.deadline.val ≤ x.now.val) →
      ∀ (y : lm.State), discovery.Link.timers_loop1 lm.mem x x.now pl =
        ok (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
            y.unreachable_ms, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
            y.upward_notices,
            y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      (∀ nb ∈ y.nd.cache.val, nb.address ≠ addr) ∧
      (y.owed_up_len.val = 0 → ∀ nb ∈ y.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true → y.now.val < nb.deadline.val) := by
  intro m x hcp pl hm hpre hpost y hy
  obtain ⟨y', hy', pass⟩ := timers_loop1_pass m hcp pl hm
  have hyEq : y' = y := by
    have eq := Library.ok_inj (hy'.symm.trans hy)
    cases y'; cases y
    simp only [LinkMarkFree.rowOf, Prod.mk.injEq] at eq
    rcases eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  subst hyEq
  have size : y'.nd.cache.val.length = x.nd.cache.val.length := (tablePlaces_eq.mp pass.places).2.1
  refine ⟨fun nb hnb => ?_, fun hup0 nb hnb hnz hfl => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < x.nd.cache.val.length := size ▸ hj
    have hget : y'.nd.cache.val[j]? = some (y'.nd.cache.val[j]'hj) := List.getElem?_eq_getElem hj
    by_cases hlt : j < pl.val
    · rw [pass.others j (by omega)] at hget
      exact (hpre j hlt _ hget).1
    · intro hEq
      obtain ⟨row, hrow, haddr, hnotDue⟩ := pass.row_after j _ (by omega) hj8 hget (hEq ▸ h0)
      exact hnotDue (hpost j (by omega) hj8 row hrow (haddr.symm.trans hEq))
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < x.nd.cache.val.length := size ▸ hj
    have hget : y'.nd.cache.val[j]? = some (y'.nd.cache.val[j]'hj) := List.getElem?_eq_getElem hj
    by_cases hlt : j < pl.val
    · rw [pass.others j (by omega)] at hget
      have hle := pass.owed_up_len_le
      rw [pass.now_eq]
      exact (hpre j hlt _ hget).2 (by omega) hnz hfl
    · exact pass.failed_no_notice hup0 j _ (by omega) hj8 hget hnz hfl

end LinkLayerNdBridge
