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

variable {lm : _root_.Link.Calls.LinkMemory}

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem owned_same {n n' : nd.Nd M A N O N6 R6 D6 Ow OU} (own : n'.own = n.own) (len : n'.own_len = n.own_len) :
    nd.Nd.owned mem n' = nd.Nd.owned mem n := by
  unfold nd.Nd.owned
  rw [own, len]

theorem assigned_source_same {n n' : nd.Nd M A N O N6 R6 D6 Ow OU} (own : n'.own = n.own)
    (len : n'.own_len = n.own_len) : nd.Nd.assigned_source mem n' = nd.Nd.assigned_source mem n := by
  unfold nd.Nd.assigned_source
  rw [owned_same mem own len]

theorem owned_spec (n : lm.NdState) (hlen : n.own_len.val ≤ 4) :
    ∃ sl, nd.Nd.owned lm.mem n = ok sl ∧
      sl.val = n.own.val.take n.own_len.val ∧ sl.length = n.own_len.val := by
  unfold nd.Nd.owned
  simp only [link_places, Std.bind_ok]
  have hsp := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := n.own_len } n.own.to_slice
    (by simp [Slice.length, Array.val_to_slice]; exact hlen)
  obtain ⟨sl, hsl, hslv, hsll⟩ := LinkStationSend.ok_of_spec hsp
  refine ⟨sl, hsl, ?_, ?_⟩
  · simpa [Array.val_to_slice] using hslv
  · exact hsll

private theorem assigned_source_loop_eq (owned : Slice nd.Own) (k : Usize) (hk : k.val ≤ owned.val.length) :
    nd.Nd.assigned_source_loop owned k = ok (sourceIn (owned.val.drop k.val)) := by
  generalize hn : owned.val.length - k.val = n
  induction n generalizing k with
  | zero =>
    have past : ¬ k < Slice.len owned := by scalar_tac
    rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right past, List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ m ih =>
    have inside : k.val < owned.val.length := by omega
    obtain ⟨o, read, value⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned k inside)
    obtain ⟨k1, next, value1⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have value1 : k1.val = k.val + 1 := value1
    rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left (show k < Slice.len owned by scalar_tac), read, Std.bind_ok,
      List.drop_eq_getElem_cons inside, ← value]
    cases state : o.state <;> cases anyc : o.anycast <;>
      simp [sourceIn, isAssigned, state, anyc, next, ih k1 (by omega) (by omega), value1]

/-- `Nd::assigned_source` answers the first assigned unicast address of the own table. -/
theorem assigned_source_eq (n : lm.NdState) (hlen : n.own_len.val ≤ 4) :
    nd.Nd.assigned_source lm.mem n = ok (sourceIn (n.own.val.take n.own_len.val)) := by
  obtain ⟨owned, run, value, -⟩ := owned_spec n hlen
  unfold nd.Nd.assigned_source
  rw [run, Std.bind_ok, assigned_source_loop_eq owned 0#usize (Nat.zero_le _), ← value]
  rfl

/-- `Nd::assigned_source` answers an assigned unicast address of the own table, or 0 when it has none. -/
theorem assigned_source_first (ndState : lm.NdState) (hlen : ndState.own_len.val ≤ 4) :
    ∃ src, nd.Nd.assigned_source lm.mem ndState = ok src ∧
      ((∃ i < ndState.own_len.val, ∃ o, ndState.own.val[i]? = some o ∧
          o.state = .Assigned ∧ o.anycast = false ∧ o.address = src) ∨
       (src = 0#u128 ∧ ∀ i < ndState.own_len.val, ∀ o, ndState.own.val[i]? = some o →
          ¬ (o.state = .Assigned ∧ o.anycast = false))) := by
  refine ⟨_, assigned_source_eq ndState hlen, ?_⟩
  have used : ∀ i < ndState.own_len.val, (ndState.own.val.take ndState.own_len.val)[i]? = ndState.own.val[i]? :=
    fun i inside => List.getElem?_take_of_lt inside
  unfold sourceIn
  cases first : (ndState.own.val.take ndState.own_len.val).find? isAssigned with
  | some o =>
    obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some first)
    have inside : i < ndState.own_len.val := (List.length_take ▸ bound).trans_le (Nat.min_le_left _ _)
    have hlt : i < ndState.own.val.length := (List.length_take ▸ bound).trans_le (Nat.min_le_right _ _)
    have hfa := List.find?_some first
    rw [List.getElem_take] at hfa
    unfold isAssigned at hfa
    cases hs : ndState.own.val[i].state with
    | Tentative | Duplicate => simp [hs] at hfa
    | Assigned =>
      simp only [hs, Bool.not_eq_true'] at hfa
      exact .inl ⟨i, inside, _, (used i inside).symm.trans (List.getElem?_eq_getElem bound),
        by simpa [List.getElem_take] using hs, by simpa [List.getElem_take] using hfa, rfl⟩
  | none =>
    refine .inr ⟨rfl, fun i inside o found ⟨assigned, unicast⟩ => ?_⟩
    have := List.find?_eq_none.mp first o (List.mem_of_getElem? ((used i inside).trans found))
    simp [isAssigned, assigned, unicast] at this

theorem assigned_source_spec (n : lm.NdState) (hlen : n.own_len.val ≤ 4)
    (hnz : ∀ i < n.own_len.val, ∀ o, n.own.val[i]? = some o → o.address ≠ 0#u128) :
    ∃ a, nd.Nd.assigned_source lm.mem n = ok a ∧
      (a ≠ 0#u128 → ∃ o ∈ n.own.val.take n.own_len.val, o.state = .Assigned ∧ o.anycast = false ∧ o.address = a) ∧
      (a = 0#u128 → ∀ o ∈ n.own.val.take n.own_len.val, ¬ (o.state = .Assigned ∧ o.anycast = false)) := by
  obtain ⟨a, run, answer⟩ := assigned_source_first n hlen
  have used : ∀ i < n.own_len.val, (n.own.val.take n.own_len.val)[i]? = n.own.val[i]? := fun i inside =>
    List.getElem?_take_of_lt inside
  refine ⟨a, run, fun some => ?_, fun none o member assigned => ?_⟩
  · rcases answer with ⟨i, inside, o, found, assigned, unicast, same⟩ | ⟨zero, -⟩
    · exact ⟨o, List.mem_of_getElem? ((used i inside).trans found), assigned, unicast, same⟩
    · exact absurd zero some
  · rcases answer with ⟨i, inside, o', found, -, -, same⟩ | ⟨-, others⟩
    · exact hnz i inside o' found (same.trans none)
    · obtain ⟨i, bound, rfl⟩ := List.getElem_of_mem member
      have inside : i < n.own_len.val := (List.length_take ▸ bound).trans_le (Nat.min_le_left _ _)
      exact others i inside _ ((used i inside).symm.trans (List.getElem?_eq_getElem bound)) assigned

end LinkLayerNdCore
