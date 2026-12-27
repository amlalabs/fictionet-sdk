import IpLayer.Top.Form.Defaults

/-! # The order in which routes are tried

A table lookup keeps the longest route that fits, the earliest among equals (`longerStep`), so the lookup in that order gives the longer route
if one fits, else the default route in use (`foldl_triedOrder`). Both families read these facts. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace IpLayerTop

variable {α G : Type} (fits : α → Bool) (width : α → U8) (router : α → G)

/-- One step of a table lookup: a route that fits replaces the best one so far if it is longer. -/
def longerStep (best : Option (U8 × G)) (row : α) : Option (U8 × G) :=
  if fits row then
    match best with
    | none => some (width row, router row)
    | some (length, gateway) =>
      if length.val < (width row).val then some (width row, router row) else some (length, gateway)
  else best

variable {fits width router}

theorem triedOrder_nil {first : Nat} : triedOrder width first [] = [] := by simp [triedOrder, roundFrom]

theorem triedOrder_eq_nil {first : Nat} {rows : List α} : triedOrder width first rows = [] ↔ rows = [] := by
  simp only [List.eq_nil_iff_forall_not_mem, mem_triedOrder]

/-- Without a default route the order tried is the order set. -/
theorem triedOrder_no_default {first : Nat} {rows : List α} (longer : ∀ row ∈ rows, width row ≠ 0#u8) :
    triedOrder width first rows = rows := by
  have none_ : (roundFrom first rows).filter (width · = 0#u8) = [] := List.filter_eq_nil_iff.mpr fun row inside => by
    have round : row ∈ rows := (List.mem_append.mp inside).elim List.mem_of_mem_drop List.mem_of_mem_take
    simpa using longer row round
  rw [triedOrder, none_, List.append_nil, List.filter_eq_self.mpr (by simpa using longer)]

/-- In the order tried the default routes already begin at the one in use. -/
theorem triedOrder_again (first : Nat) (rows : List α) :
    triedOrder width 0 (triedOrder width first rows) = triedOrder width first rows := by
  simp [triedOrder, roundFrom, List.filter_append, List.filter_filter, UScalar.eq_equiv]

private theorem foldl_some (rows : List α) (defaults : ∀ row ∈ rows, width row = 0#u8) (best : U8 × G) :
    rows.foldl (longerStep fits width router) (some best) = some best := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp_all [longerStep]

private theorem foldl_defaults (rows : List α) (defaults : ∀ row ∈ rows, width row = 0#u8) :
    rows.foldl (longerStep fits width router) none = (rows.find? fits).map fun row => (0#u8, router row) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have later := fun row inside => defaults row (List.mem_cons_of_mem _ inside)
    cases fit : fits row <;> simp_all [longerStep, foldl_some rows later]

private theorem foldl_none (rows : List α) {best : Option (U8 × G)} :
    rows.foldl (longerStep fits width router) best = none ↔ best = none ∧ ∀ row ∈ rows, fits row = false := by
  induction rows generalizing best with
  | nil => simp
  | cons row rows ih => cases fit : fits row <;> cases best <;> simp [ih, longerStep, fit]; split <;> simp

/-- Without its default routes the table gives the same longer route, or none where it gave a default route. -/
private theorem foldl_longer (rows : List α) {best longer : Option (U8 × G)}
    (beside : (best = longer ∧ ∀ row, longer = some row → row.1 ≠ 0#u8) ∨
      longer = none ∧ ∃ gateway, best = some (0#u8, gateway)) :
    let found := rows.foldl (longerStep fits width router) best
    let kept := (rows.filter fun row => width row ≠ 0#u8).foldl (longerStep fits width router) longer
    (found = kept ∧ ∀ row, kept = some row → row.1 ≠ 0#u8) ∨ kept = none ∧ ∃ gateway, found = some (0#u8, gateway) := by
  induction rows generalizing best longer with
  | nil => exact beside
  | cons row rows ih =>
    by_cases default : width row = 0#u8
    · simp only [List.foldl_cons, default, List.filter_cons]
      refine ih ?_
      cases fit : fits row <;> rcases beside with ⟨rfl, long⟩ | ⟨rfl, _, rfl⟩ <;> simp_all [longerStep]
      cases best <;> simp_all
    · have wide : (width row).val ≠ 0 := fun zero => default (UScalar.eq_of_val_eq zero)
      simp only [List.foldl_cons, List.filter_cons, default, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      refine ih ?_
      cases fit : fits row <;> rcases beside with ⟨rfl, long⟩ | ⟨rfl, _, rfl⟩ <;> simp_all [longerStep, Nat.pos_of_ne_zero wide]
      cases best <;> simp_all
      split <;> simp_all

/-- The lookup in the order the routes are tried: what the table gives, and where that is a default route, the first
default route that fits from the place `first` on. -/
theorem foldl_triedOrder (first : Nat) (rows : List α) :
    (triedOrder width first rows).foldl (longerStep fits width router) none =
      (rows.foldl (longerStep fits width router) none).bind fun best =>
        if best.1 = 0#u8 then
          ((roundFrom first rows).find? fun row => width row = 0#u8 && fits row).map fun row => (0#u8, router row)
        else some best := by
  have defaults : ∀ row ∈ (roundFrom first rows).filter (fun row => width row = 0#u8), width row = 0#u8 := by simp
  rw [triedOrder, List.foldl_append]
  rcases foldl_longer (fits := fits) (router := router) rows (best := none) (.inl ⟨rfl, by simp⟩) with ⟨same, long⟩ | ⟨none, _, found⟩
  · rw [← same] at long ⊢
    cases found : rows.foldl (longerStep fits width router) none with
    | none =>
      have nothing := (foldl_none rows).mp found
      rw [foldl_defaults _ defaults]
      have round : ∀ row ∈ roundFrom first rows, fits row = false := fun row inside => nothing.2 row <|
        (List.mem_append.mp inside).elim List.mem_of_mem_drop List.mem_of_mem_take
      simpa [List.find?_filter] using fun row inside _ => round row inside
    | some best => rw [foldl_some _ defaults]; simp [long best found]
  · rw [none, found, foldl_defaults _ defaults]
    simp [List.find?_filter]

/-- The lookup gives a longest route that fits, and none only if no route fits. -/
theorem foldl_longest (rows : List α) :
    match rows.foldl (longerStep fits width router) none with
    | none => ∀ row ∈ rows, fits row = false
    | some (length, gateway) => ∃ row ∈ rows, fits row = true ∧ width row = length ∧ router row = gateway ∧
        ∀ other ∈ rows, fits other = true → (width other).val ≤ length.val := by
  induction rows using List.reverseRecOn with
  | nil => simp
  | append_singleton rows row ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize rows.foldl (longerStep fits width router) none = best at ih
    cases fit : fits row <;> rcases best with _ | ⟨length, gateway⟩ <;> simp only [longerStep, fit, ↓reduceIte,
      Bool.false_eq_true] at ih ⊢
    · grind
    · grind
    · exact ⟨row, by simp, fit, rfl, rfl, by grind⟩
    · obtain ⟨found, inside, fits_, rfl, rfl, longest⟩ := ih
      by_cases longer : (width found).val < (width row).val <;> simp only [longer, ↓reduceIte]
      · exact ⟨row, by simp, fit, rfl, rfl, by grind⟩
      · exact ⟨found, by simp [inside], fits_, rfl, rfl, by grind⟩

/-- `place` is the default route in use: of the rows that are `live` the first from the place `first` on, else the
first of all. -/
structure InUse (live : α → Bool) (first : Nat) (rows : List α) (place : Nat) : Prop where
  is_live : ∃ row, rows[place]? = some row ∧ live row = true
  before : ∀ other row, rows[other]? = some row → live row = true →
    if first ≤ place then other < first ∨ place ≤ other else other < first ∧ place ≤ other

/-- The default route in use is the first the round finds. -/
theorem InUse.find {live : α → Bool} {first place : Nat} {rows : List α} (used : InUse live first rows place) :
    (roundFrom first rows).find? live = rows[place]? := by
  obtain ⟨⟨row, at_, fits⟩, before⟩ := used
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have earlier (other : Nat) (within : other < rows.length) (fit : live rows[other] = true) :=
    before other _ (List.getElem?_eq_getElem within) fit
  rw [at_, roundFrom, List.find?_append]
  by_cases late : first ≤ place
  · rw [List.find?_eq_some_iff_getElem.mpr ⟨fits, place - first, by simp; omega, by simp [late], ?_⟩]
    · rfl
    · intro other sooner
      have := earlier (first + other) (by omega)
      simp only [List.getElem_drop, Bool.not_eq_true']
      grind
  · rw [List.find?_eq_none.mpr ?_, Option.none_or,
      List.find?_eq_some_iff_getElem.mpr ⟨fits, place, by simp; omega, by simp, ?_⟩]
    · intro other sooner
      have := earlier other (by omega)
      simp only [List.getElem_take, Bool.not_eq_true']
      grind
    · intro other later
      obtain ⟨at_, within, rfl⟩ := List.mem_drop_iff_getElem.mp later
      have := earlier (first + at_) (by omega)
      grind

/-- It is the place the rules name. -/
theorem InUse.is_default {live : α → Bool} {first place : Nat} {rows : List α} (used : InUse live first rows place) :
    defaultInUse live first rows = some place := by
  obtain ⟨⟨row, at_, fit⟩, before⟩ := used
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have places : InUse (fun place => rows[place]?.any live) first (List.range rows.length) place := by
    refine ⟨⟨place, by simp [inside], by simp [at_, fit]⟩, fun other row' is fit => ?_⟩
    obtain ⟨_, is⟩ := List.getElem?_eq_some_iff.mp is
    rw [List.getElem_range] at is
    subst is
    obtain ⟨row, at_, fit⟩ := (Option.any_eq_true ..).mp fit
    exact before _ row at_ fit
  exact places.find.trans (by simp [inside])

/-- No default route is in use where none is live. -/
theorem defaultInUse_none {live : α → Bool} {first : Nat} {rows : List α} (nothing : ∀ row ∈ rows, live row = false) :
    defaultInUse live first rows = none := by
  refine List.find?_eq_none.mpr fun place _ fit => ?_
  obtain ⟨row, at_, fit⟩ := (Option.any_eq_true ..).mp fit
  simp [nothing row (List.mem_of_getElem? at_)] at fit

/-- What a scan has found once it has read the first `read` rows: nothing, which it says as `rows.length`, or the
default route in use among them. -/
def Scanned (live : α → Bool) (first : Nat) (rows : List α) (read used : Nat) : Prop :=
  used = rows.length ∧ (∀ row ∈ rows.take read, live row = false) ∨ InUse live first (rows.take read) used

/-- One row more: it is in use if it is live and nothing was, or if the round comes to it before it comes to the one
found. -/
theorem Scanned.next {live : α → Bool} {first read used : Nat} {rows : List α} (so_far : Scanned live first rows read used)
    {row : α} (here : rows[read]? = some row) :
    Scanned live first rows (read + 1)
      (if live row = true ∧ (used = rows.length ∨ used < first ∧ first ≤ read) then read else used) := by
  have within := (List.getElem?_eq_some_iff.mp here).1
  have old (other : Nat) (below : other < read) : (rows.take (read + 1))[other]? = (rows.take read)[other]? := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt below]
  have new : (rows.take (read + 1))[read]? = some row := by rw [List.getElem?_take_of_lt (by omega), here]
  have rest (other : Nat) (row' : α) (is : (rows.take (read + 1))[other]? = some row') : other ≤ read := by
    have := (List.getElem?_eq_some_iff.mp is).1; simp at this; omega
  rcases so_far with ⟨rfl, nothing⟩ | used_
  · cases live_ : live row with
    | false =>
      refine .inl ⟨by simp, fun row' inside => ?_⟩
      rw [List.take_add_one, here] at inside
      simp at inside
      rcases inside with old | rfl
      exacts [nothing _ old, live_]
    | true =>
      refine .inr ⟨⟨row, by simp [new, live_]⟩, fun other row' is fit => ?_⟩
      have := rest other row' is
      have : other = read := by
        by_contra ne
        rw [old other (by omega)] at is
        simp [nothing _ (List.mem_of_getElem? is)] at fit
      simp; split <;> omega
  · obtain ⟨⟨found, at_, fit⟩, before⟩ := used_
    have below : used < read := by have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
    have earlier (other : Nat) (row' : α) (is : (rows.take (read + 1))[other]? = some row') (fit : live row' = true)
        (ne : other ≠ read) := before other row' (by rw [← old other (by have := rest other row' is; omega)]; exact is) fit
    refine .inr ?_
    split
    · refine ⟨⟨row, new, by simp_all⟩, fun other row' is fit => ?_⟩
      have := rest other row' is
      have := earlier other row' is fit
      grind
    · refine ⟨⟨found, by rw [old used below]; exact at_, fit⟩, fun other row' is fit => ?_⟩
      have := rest other row' is
      have := earlier other row' is fit
      grind

end IpLayerTop
