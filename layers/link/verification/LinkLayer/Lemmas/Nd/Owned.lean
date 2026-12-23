import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend

/-! # The host's own IPv6 addresses

`Nd::owned` is the part of the own table in use, and `Nd::assigned_source` an
assigned address of it. Both read the own table and its length alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem owned_same {n n' : nd.Nd M A N O N6 R6 D6 Ow OU} (own : n'.own = n.own) (len : n'.own_len = n.own_len) :
    nd.Nd.owned mem n' = nd.Nd.owned mem n := by
  unfold nd.Nd.owned
  rw [own, len]

theorem assigned_source_same {n n' : nd.Nd M A N O N6 R6 D6 Ow OU} (own : n'.own = n.own)
    (len : n'.own_len = n.own_len) : nd.Nd.assigned_source mem n' = nd.Nd.assigned_source mem n := by
  unfold nd.Nd.assigned_source
  rw [owned_same mem own len]

theorem owned_spec (n : ArrayNd) (hlen : n.own_len.val ≤ 4) :
    ∃ sl, nd.Nd.owned Mem n = ok sl ∧
      sl.val = n.own.val.take n.own_len.val ∧ sl.length = n.own_len.val := by
  unfold nd.Nd.owned
  simp only [array_as_ref_eq, Std.bind_ok]
  have hsp := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := n.own_len } n.own.to_slice
    (by simp [Slice.length, Array.val_to_slice]; exact hlen)
  obtain ⟨sl, hsl, hslv, hsll⟩ := LinkStationSend.ok_of_spec hsp
  refine ⟨sl, hsl, ?_, ?_⟩
  · simpa [Array.val_to_slice] using hslv
  · exact hsll

private theorem assigned_source_loop_spec (owned : Slice nd.Own) (k : Usize) (hk : k.val ≤ owned.val.length) :
    ∃ src, nd.Nd.assigned_source_loop owned k = ok src ∧
      ((∃ i, k.val ≤ i ∧ i < owned.val.length ∧
          ∃ o, owned.val[i]? = some o ∧ o.state = .Assigned ∧ o.address = src ∧
          ∀ j, k.val ≤ j → j < i → ∀ o', owned.val[j]? = some o' → o'.state ≠ .Assigned) ∨
       (src = 0#u128 ∧ ∀ i, k.val ≤ i → i < owned.val.length →
          ∀ o, owned.val[i]? = some o → o.state ≠ .Assigned)) := by
  generalize hn : owned.val.length - k.val = n
  induction n generalizing k with
  | zero =>
    unfold nd.Nd.assigned_source_loop
    have hge : ¬ (k < Slice.len owned) := by
      intro hlt
      have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    exact ⟨0#u128, rfl, Or.inr ⟨rfl, fun i h1 h2 => by omega⟩⟩
  | succ m ih =>
    unfold nd.Nd.assigned_source_loop
    have hlt_nat : k.val < owned.val.length := by omega
    have hlt : k < Slice.len owned := by
      have : k.val < (Slice.len owned).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨o, hidx, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned k (by simpa [Slice.length] using hlt_nat))
    have ho_get : owned.val[k.val]? = some o := by
      rw [List.getElem?_eq_getElem hlt_nat, ho_eq]
    rw [hidx, Std.bind_ok]
    cases hst : o.state with
    | Assigned =>
      simp only [Std.bind_ok, ↓reduceIte]
      exact ⟨o.address, rfl, Or.inl ⟨k.val, le_refl _, hlt_nat, o, ho_get, hst, rfl, fun j h1 h2 => by omega⟩⟩
    | Tentative =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      rw [hk1, Std.bind_ok]
      obtain ⟨src, hrec, hspec⟩ := ih k1 (by omega) (by omega)
      refine ⟨src, hrec, ?_⟩
      rcases hspec with ⟨i, hki, hilt, o', ho', host, hoaddr, hprev⟩ | ⟨h0, hnone⟩
      · refine Or.inl ⟨i, by omega, hilt, o', ho', host, hoaddr, fun j hkj hji o'' ho'' => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [ho_get] at ho''; cases ho''; rw [hst]; intro hc; cases hc
        · exact hprev j (by omega) hji o'' ho''
      · refine Or.inr ⟨h0, fun i hki hilt o'' ho'' => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [ho_get] at ho''; cases ho''; rw [hst]; intro hc; cases hc
        · exact hnone i (by omega) hilt o'' ho''
    | Duplicate =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      rw [hk1, Std.bind_ok]
      obtain ⟨src, hrec, hspec⟩ := ih k1 (by omega) (by omega)
      refine ⟨src, hrec, ?_⟩
      rcases hspec with ⟨i, hki, hilt, o', ho', host, hoaddr, hprev⟩ | ⟨h0, hnone⟩
      · refine Or.inl ⟨i, by omega, hilt, o', ho', host, hoaddr, fun j hkj hji o'' ho'' => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [ho_get] at ho''; cases ho''; rw [hst]; intro hc; cases hc
        · exact hprev j (by omega) hji o'' ho''
      · refine Or.inr ⟨h0, fun i hki hilt o'' ho'' => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [ho_get] at ho''; cases ho''; rw [hst]; intro hc; cases hc
        · exact hnone i (by omega) hilt o'' ho''

/-- `Nd::assigned_source` answers an assigned address of the own table, or 0 when it has none. -/
theorem assigned_source_first (ndState : ArrayNd) (hlen : ndState.own_len.val ≤ 4) :
    ∃ src, nd.Nd.assigned_source Mem ndState = ok src ∧
      ((∃ i < ndState.own_len.val, ∃ o, ndState.own.val[i]? = some o ∧
          o.state = .Assigned ∧ o.address = src) ∨
       (src = 0#u128 ∧ ∀ i < ndState.own_len.val, ∀ o, ndState.own.val[i]? = some o →
          o.state ≠ .Assigned)) := by
  unfold nd.Nd.assigned_source
  obtain ⟨owned, hown, hownv, hownl⟩ := owned_spec ndState hlen
  have hownl : owned.val.length = ndState.own_len.val := hownl
  rw [hown, Std.bind_ok]
  obtain ⟨src, hloop, hspec⟩ := assigned_source_loop_spec owned 0#usize (by simp)
  refine ⟨src, hloop, ?_⟩
  have hget : ∀ i < ndState.own_len.val, owned.val[i]? = ndState.own.val[i]? := by
    intro i hi; rw [hownv, List.getElem?_take_of_lt hi]
  rcases hspec with ⟨i, -, hilt, o, ho, hst, haddr, -⟩ | ⟨h0, hnone⟩
  · rw [hownl] at hilt
    exact Or.inl ⟨i, hilt, o, by rw [← hget i hilt]; exact ho, hst, haddr⟩
  · refine Or.inr ⟨h0, fun i hi o ho => ?_⟩
    exact hnone i (Nat.zero_le _) (by omega) o (by rw [hget i hi]; exact ho)

theorem assigned_source_spec (n : ArrayNd) (hlen : n.own_len.val ≤ 4)
    (hnz : ∀ i < n.own_len.val, ∀ o, n.own.val[i]? = some o → o.address ≠ 0#u128) :
    ∃ a, nd.Nd.assigned_source Mem n = ok a ∧
      (a ≠ 0#u128 → ∃ o ∈ n.own.val.take n.own_len.val, o.state = .Assigned ∧ o.address = a) ∧
      (a = 0#u128 → ∀ o ∈ n.own.val.take n.own_len.val, o.state ≠ .Assigned) := by
  obtain ⟨a, run, answer⟩ := assigned_source_first n hlen
  have used : ∀ i < n.own_len.val, (n.own.val.take n.own_len.val)[i]? = n.own.val[i]? := fun i inside =>
    List.getElem?_take_of_lt inside
  refine ⟨a, run, fun some => ?_, fun none o member assigned => ?_⟩
  · rcases answer with ⟨i, inside, o, found, assigned, same⟩ | ⟨zero, -⟩
    · exact ⟨o, List.mem_of_getElem? ((used i inside).trans found), assigned, same⟩
    · exact absurd zero some
  · rcases answer with ⟨i, inside, o', found, -, same⟩ | ⟨-, others⟩
    · exact hnz i inside o' found (same.trans none)
    · obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem member
      have inside : i < n.own_len.val := (List.length_take ▸ bound).trans_le (Nat.min_le_left _ _)
      exact others i inside _ ((used i inside).symm.trans (List.getElem?_eq_getElem bound)) assigned

theorem assigned_source_pure (n : ArrayNd) (hle : n.own_len.val ≤ 4) :
    ∃ asrc : U128, nd.Nd.assigned_source Mem n = ok asrc :=
  (assigned_source_first n hle).imp fun _ spec => spec.1

end LinkLayerNdCore
