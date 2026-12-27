import LinkLayer.Inv.State.Invariant

/-! What the specification's Neighbor Cache holds for the address of one row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

namespace LinkLayerNdWire

/-- The specification's entry for the address of row `i`: none once its lookup has failed. -/
theorem nd_model_read_at {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) (hnz : addr ≠ 0#u128)
    {i : Nat} {n : nd.Neighbour6} (hi : i < 8) (hn : s.nd.cache.val[i]? = some n) (hna : n.address = addr) :
    q.nd.cache (ip6Of addr) = (if n.failed then none else some (readEntry n.entry)) := by
  rw [inv.cache_eq (ip6Of addr)]
  have hcache8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  have hget : s.nd.cache.val[i]'(by omega) = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := i) (by omega)
    rw [hn] at h1; exact (Option.some.inj h1).symm
  let l1 := s.nd.cache.val.take i
  let l2 := s.nd.cache.val.drop (i + 1)
  have hsplit : s.nd.cache.val = l1 ++ n :: l2 := by
    dsimp only [l1, l2]; rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hnone1 : l1.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj_lt : j < i := by dsimp only [l1] at hj; rw [List.length_take, hcache8] at hj; omega
    have hgx : s.nd.cache.val[j]? = some (l1[j]'hj) := by
      dsimp only [l1]; rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
    intro hxz hip
    exact inv.cache_nodup j i (by omega) hi (by omega) _ n hgx hn hxz (by rw [hna]; exact hnz)
      (by rw [hna]; exact ip6Of_inj hip)
  rw [hsplit, List.find?_append, hnone1]
  simp [hna, hnz]

end LinkLayerNdWire
