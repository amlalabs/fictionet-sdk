import Closed

open Aeneas Aeneas.Std Result
open fictionet_engine_modbus

namespace ModbusFreshTid

/-- Every spec pending identifier names an occupied runtime row. The engine
uses table positions as globally unique transaction identifiers. -/
def Represents {Q : Type} (runtime : ClientPending Q) (s : Spec.State) : Prop :=
  ∀ p ∈ s.pending, ∃ row,
    runtime.rows.rows.val[p.tid.val]? = some (some row)

/-- Reservation uses the first vacant table position as its transaction
identifier, keyed by its connection and not yet sent; a full table refuses
without changing state. -/
theorem reserve_spec {Q : Type} (runtime : ClientPending Q) (connection : U64) (request : Q) :
    ∃ tid next, ClientPending.reserve runtime connection request = ok (tid, next) ∧
      (tid = none → next = runtime) ∧
      (∀ value, tid = some value → ∃ j,
        runtime.rows.rows.val.findIdx? Option.isNone = some j ∧
        value.val = j ∧
        next.rows.rows.val = runtime.rows.rows.val.set j
          (some (connection, { request, sent := false }))) := by
  obtain ⟨r, rows, hr, hcase⟩ := TableProofs.insert_spec runtime.rows connection
    ({ request, sent := false } : Pending Q)
  unfold ClientPending.reserve
  simp only [hr, bind_ok]
  cases hv : runtime.rows.rows.val.findIdx? Option.isNone with
  | none =>
    obtain ⟨herr, heq⟩ := by simpa only [hv] using hcase
    refine ⟨none, runtime, ?_, by simp, by simp⟩
    simp [herr, heq]
  | some j =>
    obtain ⟨i, hi, hok, hrows⟩ := by simpa only [hv] using hcase
    have hj : j < 16 := by
      have h := (List.findIdx?_eq_some_iff_getElem.mp hv).1
      simpa [TableProofs.rows_length] using h
    have hcast : (UScalar.cast .U16 i).val = j := by
      rw [← hi]
      scalar_tac
    refine ⟨some (UScalar.cast .U16 i), ⟨rows⟩, ?_, by simp, ?_⟩
    · simp [hok, lift]
    · intro value heq
      cases heq
      exact ⟨j, rfl, hcast, hrows⟩

/-- Release clears exactly the table row named by the identifier. -/
theorem release_spec {Q : Type} (runtime : ClientPending Q) (tid : U16) :
    ∃ removed next, ClientPending.release runtime tid = ok (removed, next) ∧
      next.rows.rows.val = runtime.rows.rows.val.set tid.val none := by
  obtain ⟨rows, hr, hrows⟩ := TableProofs.remove_spec runtime.rows (UScalar.cast .Usize tid)
  have hcast : (UScalar.cast .Usize tid).val = tid.val := by scalar_tac
  unfold ClientPending.release
  simp only [lift, bind_ok, hr]
  cases h : (runtime.rows.rows.val[(UScalar.cast .Usize tid).val]?).bind _root_.id with
  | none => exact ⟨false, ⟨rows⟩, rfl, by simpa [hcast] using hrows⟩
  | some item => exact ⟨true, ⟨rows⟩, rfl, by simpa [hcast] using hrows⟩

/-- Releasing one identifier leaves every other pending row untouched. -/
theorem release_other_rows {Q : Type} (runtime next : ClientPending Q)
    (tid : U16) (removed : Bool)
    (h : ClientPending.release runtime tid = ok (removed, next))
    (i : Nat) (different : i ≠ tid.val) :
    next.rows.rows.val[i]? = runtime.rows.rows.val[i]? := by
  obtain ⟨actual, result, hc, hrows⟩ := release_spec runtime tid
  rw [hc] at h
  simp only [Result.ok.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  simp [hrows, different]

/-- The shared table search gives the first vacant identifier exactly. -/
theorem fresh_tid_spec {Q : Type} (runtime : ClientPending Q) (connection : U64) :
    ∃ tid, ClientPending.fresh_tid runtime connection = ok tid ∧
      (runtime.rows.rows.val.findIdx? Option.isNone = none → tid = 16#u16) ∧
      (∀ j, runtime.rows.rows.val.findIdx? Option.isNone = some j → tid.val = j) := by
  obtain ⟨vacant, hv, hidx⟩ := TableProofs.vacant_spec runtime.rows
  unfold ClientPending.fresh_tid
  simp only [hv, bind_ok]
  cases vacant with
  | none =>
    refine ⟨16#u16, rfl, fun _ => rfl, ?_⟩
    intro j hj
    rw [← hidx] at hj
    cases hj
  | some i =>
    refine ⟨UScalar.cast .U16 i, rfl, ?_, ?_⟩
    · intro hn
      rw [← hidx] at hn
      cases hn
    · intro j hj
      have heq : j = i.val := by
        rw [← hidx] at hj
        simpa using hj.symm
      have hi : i.val < 16 := by
        have h := (List.findIdx?_eq_some_iff_getElem.mp (by simpa using hidx.symm)).1
        simpa [TableProofs.rows_length] using h
      rw [heq]
      scalar_tac

/-- Under the representation invariant, the returned identifier is free
on every connection in the spec state, including when all rows are full. -/
theorem fresh_tid_free {Q : Type} (runtime : ClientPending Q) (s : Spec.State)
    (connection : U64) (hr : Represents runtime s) :
    ∃ tid, ClientPending.fresh_tid runtime connection = ok tid ∧
      Spec.FreeTid s connection.val ⟨tid.val, by have := tid.hmax; scalar_tac⟩ := by
  obtain ⟨tid, ht, hfull, hval⟩ := fresh_tid_spec runtime connection
  refine ⟨tid, ht, ?_⟩
  intro p hp _ _
  obtain ⟨row, hrow⟩ := hr p hp
  intro heq
  have hpval : p.tid.val = tid.val := by
    have h := congrArg Fin.val heq
    simpa using h
  cases hsearch : runtime.rows.rows.val.findIdx? Option.isNone with
  | none =>
    have htid : tid.val = 16 := by rw [hfull hsearch]; rfl
    have hnone : runtime.rows.rows.val[16]? = none := by
      apply List.getElem?_eq_none_iff.mpr
      rw [TableProofs.rows_length]
      decide
    rw [hpval, htid, hnone] at hrow
    cases hrow
  | some j =>
    have htid : tid.val = j := hval j hsearch
    obtain ⟨hlen, hnone, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hsearch
    have hslot : runtime.rows.rows.val[j]? = some none := by
      rw [List.getElem?_eq_getElem hlen]
      cases h : runtime.rows.rows.val[j] <;> simp_all
    rw [hpval, htid, hslot] at hrow
    cases hrow

#print axioms fresh_tid_spec
#print axioms fresh_tid_free
#print axioms reserve_spec
#print axioms release_spec
#print axioms release_other_rows

end ModbusFreshTid
