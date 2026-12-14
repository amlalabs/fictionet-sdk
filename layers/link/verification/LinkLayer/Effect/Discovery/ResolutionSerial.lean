import FictionetLayerLink.Groups.discovery_Link_next_resolution_loop0_loop0
import CoreProofs.Lemmas.Counted
import Library

/-! # Resolution allocation excludes incomplete cache entries -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- A token is free in the cache when no live incomplete entry uses it. -/
def ResolutionTokenFree (cache : Slice nd.Neighbour6) (token : U64) : Prop :=
  ∀ (i : Nat) (row : nd.Neighbour6), cache.val[i]? = some row → row.failed = false →
    row.entry.reach = .Incomplete →
    row.resolution ≠ token

private theorem scan_to_end (cache : Slice nd.Neighbour6) (token : U64) (start : Usize)
    (run : discovery.Link.next_resolution_loop0_loop0 cache token start = ok cache.len) :
    ∀ i row, start.val ≤ i → cache.val[i]? = some row → row.failed = false →
      row.entry.reach = .Incomplete → row.resolution ≠ token := by
  generalize count : cache.val.length - start.val = remaining
  induction remaining using Nat.strong_induction_on generalizing start with
  | h remaining ih =>
    intro i row after read live incomplete
    have inside := (List.getElem?_eq_some_iff.mp read).1
    have length : cache.len.val = cache.val.length := by simp [Slice.len]
    have inCache : start < cache.len := by scalar_tac
    obtain ⟨entry, indexed, entryValue⟩ := Library.ok_of_spec
      (Slice.index_usize_spec cache start (by simpa [Slice.length] using inCache))
    have atRead : cache.val[start.val]? = some entry := by
      rw [List.getElem?_eq_getElem (by scalar_tac), entryValue]
    rw [discovery.Link.next_resolution_loop0_loop0.eq_1, ite_eq_left inCache, indexed, bind_ok] at run
    by_cases found : entry.resolution = token ∧ entry.failed = false ∧ entry.entry.reach = .Incomplete
    · have stopped : start =  cache.len := Library.ok_inj (by
        simpa [found.1, found.2.1, found.2.2] using run)
      exact (inCache.ne stopped).elim
    · obtain ⟨next, increment, value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac))
      have tail : discovery.Link.next_resolution_loop0_loop0 cache token next = ok cache.len := by
        by_cases equal : entry.resolution = token
        · cases failed : entry.failed
          · cases reach : entry.entry.reach <;> simp [equal, failed, reach, increment, bind_ok] at run ⊢
            · exact (found ⟨equal, failed, reach⟩).elim
            all_goals exact run
          · simpa [equal, failed, increment, bind_ok] using run
        · simpa [equal, increment, bind_ok] using run
      by_cases here : start.val = i
      · rw [here] at atRead
        have entryEq : entry = row := Option.some.inj (atRead.symm.trans read)
        subst row
        exact fun equal => found ⟨equal, live, incomplete⟩
      · exact ih (cache.val.length - next.val) (by scalar_tac) next tail rfl i row
          (by scalar_tac) read live incomplete

/-- Every returned allocation is nonzero and absent from the live
incomplete entries in the scanned cache. -/
theorem next_resolution_cache_fresh (cache : Slice nd.Neighbour6) (serial token : U64)
    (run : discovery.Link.next_resolution_loop0 cache serial = ok token) :
    token ≠ 0#u64 ∧ ResolutionTokenFree cache token := by
  revert serial token run
  have checked : ∀ serial, Counted.OkThen (discovery.Link.next_resolution_loop0 cache serial)
      (fun token => token ≠ 0#u64 ∧ ResolutionTokenFree cache token) := by
    apply discovery.Link.next_resolution_loop0.fixpoint_induct
      (motive := fun search => ∀ serial, Counted.OkThen (search serial)
        (fun token => token ≠ 0#u64 ∧ ResolutionTokenFree cache token))
    · apply Lean.Order.admissible_pi
      intro serial
      exact Counted.okThen_func_admissible serial _
    · intro search ih serial
      apply (Counted.okThen_iff _ _).mpr
      intro token run
      let next := core.cmp.impls.OrdU64.max (core.num.U64.wrapping_add serial 1#u64) 1#u64
      simp only [lift, bind_ok] at run
      obtain ⟨stop, scan, result⟩ := Library.bind_ok_inv run
      by_cases fullScan : stop = cache.len
      · rw [ite_eq_left fullScan] at result
        obtain rfl := Library.ok_inj result
        refine ⟨?_, fun i row read live incomplete => ?_⟩
        · change next ≠ 0#u64
          unfold next core.cmp.impls.OrdU64.max
          split <;> scalar_tac
        · exact scan_to_end cache _ 0#usize (fullScan ▸ scan) i row (Nat.zero_le i) read live incomplete
      · rw [ite_eq_right fullScan] at result
        exact (Counted.okThen_iff _ _).mp (ih _) _ result
  intro serial
  exact (Counted.okThen_iff _ _).mp (checked serial)

/-- Allocation records the selected token without modifying the cache, so
the caller can install the new incomplete entry with a fresh cache token. -/
theorem resolution_for_new_cache_fresh
    {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {cache : Slice nd.Neighbour6}
    (read : mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s.nd.cache = ok cache)
    {old token : U64}
    (run : discovery.Link.resolution_for mem s .Incomplete true old = ok (token, s')) :
    s' = { s with resolution_serial := token } ∧ token ≠ 0#u64 ∧ ResolutionTokenFree cache token := by
  simp only [discovery.Link.resolution_for, bind_ok, ↓reduceIte] at run
  obtain ⟨selected, choose, result⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, state⟩ := Library.ok_pair_inj result
  rw [discovery.Link.next_resolution, read, bind_ok] at choose
  exact ⟨state.symm, next_resolution_cache_fresh cache s.resolution_serial selected choose⟩

/-- Distinct incomplete cache entries name distinct resolution episodes. -/
def ResolutionTokensDistinct (rows : List nd.Neighbour6) : Prop :=
  ∀ (i j : Nat) (left right : nd.Neighbour6),
    i ≠ j → rows[i]? = some left → rows[j]? = some right →
    left.failed = false → left.entry.reach = .Incomplete →
    right.failed = false → right.entry.reach = .Incomplete → left.resolution ≠ right.resolution

/-- Replacing one entry with a newly allocated incomplete entry preserves
distinctness of the live tokens in the cache. -/
theorem install_resolution_preserves_distinct {cache : Slice nd.Neighbour6} {serial token : U64}
    (allocated : discovery.Link.next_resolution_loop0 cache serial = ok token)
    (distinct : ResolutionTokensDistinct cache.val) {slot : Nat} (inside : slot < cache.val.length)
    (entry : nd.Neighbour6) (assigned : entry.resolution = token) :
    ResolutionTokensDistinct (cache.val.set slot entry) := by
  have unused := (next_resolution_cache_fresh cache serial token allocated).2
  intro i j left right apart readLeft readRight liveLeft incompleteLeft liveRight incompleteRight
  by_cases installedLeft : i = slot
  · subst i
    rw [List.getElem?_set_self inside] at readLeft
    obtain rfl := Option.some.inj readLeft
    rw [List.getElem?_set_ne apart] at readRight
    rw [assigned]
    exact Ne.symm (unused j right readRight liveRight incompleteRight)
  · rw [List.getElem?_set_ne (Ne.symm installedLeft)] at readLeft
    by_cases installedRight : j = slot
    · subst j
      rw [List.getElem?_set_self inside] at readRight
      obtain rfl := Option.some.inj readRight
      rw [assigned]
      exact unused i left readLeft liveLeft incompleteLeft
    · rw [List.getElem?_set_ne (Ne.symm installedRight)] at readRight
      exact distinct i j left right apart readLeft readRight liveLeft incompleteLeft liveRight incompleteRight

#print axioms next_resolution_cache_fresh
#print axioms resolution_for_new_cache_fresh
#print axioms install_resolution_preserves_distinct

end LinkEffect
