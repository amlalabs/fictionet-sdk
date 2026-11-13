module
public import TableFifo.Funs
public import Mathlib.Data.Nat.ModEq

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_containers_verification

namespace ContainerProofs

def ringValues {T : Type} (items : List (Option T)) (head len : Nat) : List (Option T) :=
  (List.range len).map fun i => items[(head + i) % items.length]!

theorem ringValues_append {T : Type} (items : List (Option T)) (head len : Nat)
    (room : len < items.length) (value : T) :
    ringValues (items.set ((head + len) % items.length) (some value)) head (len + 1) =
      ringValues items head len ++ [some value] := by
  have pos : 0 < items.length := by omega
  have bound := Nat.mod_lt (head + len) pos
  simp only [ringValues, List.length_set, List.range_succ, List.map_append,
    List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have ilt : i < len := List.mem_range.mp hi
    have ne : (head + len) % items.length ≠ (head + i) % items.length := by
      intro eq
      have cancel := Nat.ModEq.add_left_cancel' head eq
      simp only [Nat.ModEq, Nat.mod_eq_of_lt room,
        Nat.mod_eq_of_lt (Nat.lt_trans ilt room)] at cancel
      omega
    simp [List.getElem!_eq_getElem?_getD, ne]
  · simp [bound]

def fifoValues {T : Type} {N : Usize} (q : fixed.Fifo T N) : List (Option T) :=
  ringValues q.items.val q.head.val q.len.val

theorem ringValues_pop {T : Type} (items : List (Option T)) (head len : Nat)
    (headInRange : head < items.length) (lengthFits : len + 1 ≤ items.length) :
    ringValues items head (len + 1) = items[head]! ::
      ringValues (items.set head none) ((head + 1) % items.length) len := by
  simp only [ringValues, List.range_succ_eq_map, List.map_cons, List.map_map,
    Function.comp_def, Nat.add_zero, Nat.mod_eq_of_lt headInRange, List.length_set]
  congr 1
  apply List.map_congr_left
  intro i hi
  have ilt : i < len := List.mem_range.mp hi
  have bound : i + 1 < items.length := by omega
  have indexEq : ((head + 1) % items.length + i) % items.length =
      (head + (i + 1)) % items.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega
  have ne : head ≠ (head + (i + 1)) % items.length := by
    intro eq
    have eq' : (head + 0) % items.length = (head + (i + 1)) % items.length := by
      simpa [Nat.mod_eq_of_lt headInRange] using eq
    have cancel := Nat.ModEq.add_left_cancel' head eq'
    simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt bound] at cancel
    omega
  simp [indexEq, List.getElem!_eq_getElem?_getD, ne]

theorem fifo_full_rejects_push {T : Type} {N : Usize} (q : fixed.Fifo T N)
    (full : ¬ q.len < N) (value : T) :
    fixed.Fifo.push_back q value = fail .assertionFailure := by
  simp [fixed.Fifo.push_back, massert, full]

theorem fifo_push {T : Type} {N : Usize} (q : fixed.Fifo T N) (value : T)
    (room : q.len.val < N.val)
    (sumFits : q.head.val + q.len.val ≤ Usize.max) :
    fixed.Fifo.push_back q value ⦃ q' =>
      q'.head = q.head ∧ q'.len.val = q.len.val + 1 ∧
      q'.items.val = q.items.val.set ((q.head.val + q.len.val) % N.val) (some value) ⦄ := by
  unfold fixed.Fifo.push_back
  step*
  simp_all [Array.set_val_eq]

theorem fifo_push_appends {T : Type} {N : Usize} (q : fixed.Fifo T N) (value : T)
    (room : q.len.val < N.val)
    (sumFits : q.head.val + q.len.val ≤ Usize.max) :
    fixed.Fifo.push_back q value ⦃ q' => fifoValues q' = fifoValues q ++ [some value] ⦄ := by
  apply WP.spec_mono (fifo_push q value room sumFits)
  intro q' ⟨head, len, items⟩
  simp only [fifoValues, head, len, items]
  have h := ringValues_append q.items.val q.head.val q.len.val (by simpa using room) value
  simpa using h

theorem fifo_pop {T : Type} {N : Usize} (q : fixed.Fifo T N)
    (nonempty : 0 < q.len.val) (headInRange : q.head.val < N.val) :
    fixed.Fifo.pop_front q ⦃ value q' =>
      value = q.items.val[q.head.val]'(by simpa using headInRange) ∧
      q'.head.val = (q.head.val + 1) % N.val ∧
      q'.len.val + 1 = q.len.val ∧
      q'.items.val = q.items.val.set q.head.val none ⦄ := by
  unfold fixed.Fifo.pop_front
  step*
  simp_all [Array.set_val_eq]

theorem fifo_pop_removes_first {T : Type} {N : Usize} (q : fixed.Fifo T N)
    (nonempty : 0 < q.len.val) (headInRange : q.head.val < N.val)
    (lengthFits : q.len.val ≤ N.val) :
    fixed.Fifo.pop_front q ⦃ value q' => fifoValues q = value :: fifoValues q' ⦄ := by
  apply WP.spec_mono (fifo_pop q nonempty headInRange)
  intro (value, q') ⟨returned, head, len, items⟩
  have h := ringValues_pop q.items.val q.head.val q'.len.val
    (by simpa using headInRange) (by simpa [len] using lengthFits)
  simpa [fifoValues, head, items, returned, ← len, headInRange] using h

def representsQueue {T : Type} {N : Usize} (q : fixed.Fifo T N) (values : List T) : Prop :=
  fifoValues q = values.map some

theorem fifo_push_refines_list {T : Type} {N : Usize} (q : fixed.Fifo T N)
    (values : List T) (value : T) (represents : representsQueue q values)
    (room : q.len.val < N.val)
    (sumFits : q.head.val + q.len.val ≤ Usize.max) :
    fixed.Fifo.push_back q value ⦃ q' => representsQueue q' (values ++ [value]) ⦄ := by
  apply WP.spec_mono (fifo_push_appends q value room sumFits)
  intro q' appended
  change fifoValues q = values.map some at represents
  simpa [representsQueue, represents] using appended

theorem fifo_pop_refines_list {T : Type} {N : Usize} (q : fixed.Fifo T N)
    (value : T) (rest : List T) (represents : representsQueue q (value :: rest))
    (headInRange : q.head.val < N.val) (lengthFits : q.len.val ≤ N.val) :
    fixed.Fifo.pop_front q ⦃ returned q' =>
      returned = some value ∧ representsQueue q' rest ⦄ := by
  have lengthEq := congrArg List.length represents
  simp only [fifoValues, ringValues, List.length_map,
    List.length_range, List.length_cons] at lengthEq
  have nonempty : 0 < q.len.val := by omega
  apply WP.spec_mono (fifo_pop_removes_first q nonempty headInRange lengthFits)
  intro (returned, q') first
  rw [represents] at first
  simp only [List.map_cons, List.cons.injEq] at first
  exact ⟨first.1.symm, first.2.symm⟩

theorem fifo_pop_empty {T : Type} {N : Usize} (q : fixed.Fifo T N)
    (empty : q.len = 0#usize) :
    fixed.Fifo.pop_front q = ok (none, q) := by
  simp [fixed.Fifo.pop_front, empty]

theorem fifo_front_refines_list {T : Type} {N : Usize} (q : fixed.Fifo T N)
    (value : T) (rest : List T) (represents : representsQueue q (value :: rest))
    (headInRange : q.head.val < N.val) :
    fixed.Fifo.front q ⦃ returned => returned = some value ⦄ := by
  have lengthEq := congrArg List.length represents
  simp only [fifoValues, ringValues, List.length_map,
    List.length_range, List.length_cons] at lengthEq
  have nonempty : 0 < q.len.val := by omega
  have first := congrArg List.head? represents
  have firstValue : q.items.val[q.head.val]! = some value := by
    simpa [fifoValues, ringValues, lengthEq, List.range_succ_eq_map,
      Nat.mod_eq_of_lt headInRange] using first
  unfold fixed.Fifo.front
  step*
  simp_all [fictionet_containers_verification.core.option.Option.as_ref]

theorem fifo_front_empty {T : Type} {N : Usize} (q : fixed.Fifo T N)
    (empty : q.len = 0#usize) :
    fixed.Fifo.front q = ok none := by
  simp [fixed.Fifo.front, empty]

theorem table_empty_iff {K V : Type} {N : Usize} (ord : core.cmp.Ord K)
    (table : fixed.Table K V N) :
    fixed.Table.is_empty ord table = ok true ↔ table.len = 0#usize := by
  simp [fixed.Table.is_empty]

end ContainerProofs

#print axioms ContainerProofs.fifo_push_refines_list
#print axioms ContainerProofs.fifo_pop_refines_list
#print axioms ContainerProofs.fifo_front_refines_list
#print axioms ContainerProofs.fifo_full_rejects_push
#print axioms ContainerProofs.fifo_pop_empty
#print axioms ContainerProofs.fifo_front_empty
