import FictionetEngineDns
import DnsEngine.Effect.Slots.FindFrom
import DnsEngine.Effect.Table.QueryOf
import DnsEngine.Effect.Table.OwnedBy

/-! # What a `Slots` of lookups holds

`live s` is the rows of the live slots of `s`, in list order: the lookups the
table holds. `rowAt s i` is the row in the slot at list position `i`; below
the table's size it is the entry `Slots::find_from` tests there
(`rowAt_entryAt`). `keeps`, `ownedBy` and `queryOf` are the tests a cancel of
a handle reads: a lookup it keeps, an output of the lookup, a query of it;
`queryOf_test` and `ownedBy_test` read the `QueryOf` and `OwnedBy` row tests
through their effect lemmas. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEngineCancel

variable {L S A : Std.Usize}

/-- The rows of the live slots, in list order: the lookups a `Slots` of
lookups holds. -/
def live {T : Type} {N : Std.Usize} (s : slots.Slots T N) : List T :=
  (s.order.val.take s.count.val).filterMap fun o => s.rows.val[o.val]?

/-- The row in the slot at list position `i`, when that slot exists. -/
def rowAt {T : Type} {N : Std.Usize} (s : slots.Slots T N) (i : Nat) : Option T :=
  match s.order.val[i]? with
  | some o => s.rows.val[o.val]?
  | none => none

/-- A lookup the cancel of `handle` keeps. -/
def keeps (handle : Std.U64) (p : Pending S A) : Bool :=
  !decide (p.request.handle = handle)

/-- Whether a queued output belongs to lookup `handle`: its queries and its
result. -/
def ownedBy (q : Queued) (handle : Std.U64) : Bool :=
  match q with
  | .Query h _ _ _ _ => decide (h = handle)
  | .Failed h _ => decide (h = handle)
  | .Connect _ _ => false
  | .Close _ => false

/-- Whether a queued output is a query of lookup `handle`. -/
def queryOf (q : Queued) (handle : Std.U64) : Bool :=
  match q with
  | .Query h _ _ _ _ => decide (h = handle)
  | .Failed _ _ => false
  | .Connect _ _ => false
  | .Close _ => false

/-- A row below the table's size is the entry `find_from` tests there. -/
theorem rowAt_entryAt {T : Type} {N : Std.Usize} (s : slots.Slots T N) (i : Nat) (h : i < N.val) :
    rowAt s i = DnsEffect.Slots.entryAt s i := by
  have hl : i < s.order.val.length := by rw [s.order.property]; exact h
  unfold rowAt DnsEffect.Slots.entryAt
  simp only [List.getElem?_eq_getElem hl, h, ↓reduceIte, List.getD_eq_getElem _ _ hl]

/-- The `QueryOf` row test answers `queryOf`. -/
theorem queryOf_test (handle : Std.U64) (x : Queued) :
    table.Test.test table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued handle x =
      ok (queryOf x handle) := by
  exact (DnsEffect.Table.queryOf_test handle x).trans (by cases x <;> rfl)

/-- The `OwnedBy` row test answers `ownedBy`. -/
theorem ownedBy_test (handle : Std.U64) (x : Queued) :
    table.Test.test table.OwnedBy.Insts.Fictionet_engine_dnsTableTestQueued handle x =
      ok (ownedBy x handle) := by
  exact (DnsEffect.Table.ownedBy_test handle x).trans (by cases x <;> rfl)

/-- Every live lookup is kept when every live position holds a kept row. -/
theorem live_all_keep (s : slots.Slots (Pending S A) L)
    (handle : Std.U64)
    (hall : ∀ i, i < s.count.val → ∀ p, rowAt s i = some p → p.request.handle ≠ handle) :
    ∀ p ∈ live s, keeps handle p = true := by
  intro p hp
  unfold live at hp
  rw [List.mem_filterMap] at hp
  obtain ⟨o, ho, hrow⟩ := hp
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ho
  have hi' := hi
  rw [List.length_take] at hi'
  have hic : i < s.count.val := by omega
  have hio : i < s.order.val.length := by omega
  have hrowAt : rowAt s i = some p := by
    unfold rowAt
    rw [List.getElem?_eq_getElem hio]
    simp only [List.getElem_take] at hget
    rw [hget]; exact hrow
  simp [keeps, hall i hic p hrowAt]

/-- A position's row, read through `order[i]?`. -/
theorem rowAt_of_order {T : Type} {N : Std.Usize} (s s' : slots.Slots T N)
    (hrows : s'.rows = s.rows) (i : Nat) (hord : s'.order.val[i]? = s.order.val[i]?) :
    rowAt s' i = rowAt s i := by
  unfold rowAt
  rw [hord, hrows]

/-- A position of the list below the count holds a live row. -/
theorem rowAt_live {T : Type} {N : Std.Usize} (s : slots.Slots T N) (i : Nat)
    (hi : i < s.count.val) (p : T) (h : rowAt s i = some p) : p ∈ live s := by
  unfold live
  rw [List.mem_filterMap]
  unfold rowAt at h
  cases ho : s.order.val[i]? with
  | none => rw [ho] at h; cases h
  | some o =>
    rw [ho] at h
    refine ⟨o, ?_, h⟩
    rw [List.mem_iff_getElem?]
    exact ⟨i, by rw [List.getElem?_take]; simp [hi, ho]⟩

end DnsEngineCancel
