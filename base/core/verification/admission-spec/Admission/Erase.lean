module

public import Admission.Charge

@[expose] public section

/-!
# Erasing records

Retiring a record removes it and what it alone owns, and keeps everything
else. These are the storage operations and their facts: a keyed map erased
at one key (`clearAt`) or at every key a test selects (`clearWhere`), a list
of rows erased by key (`eraseKey`) or by a test (`eraseWhere`), and a map
kept consistent with the list that enumerates its live keys (`Enumerates`).
An erased record stays gone, other keys keep their records, the live count
goes down, the charged storage does not go up, and erasing twice is erasing
once.

When a record may be erased, and which summary must outlive it, is each
protocol's own rule: HTTP/2's `retirable`, HTTP/3's `Retirable` and
`PushRetirable`, SSH's close-and-drain guard, MPTCP's `Path.ended`, link's
collection eligibility. Nothing here says what a retirement emits: SSH's
appends a notice, HTTP/2's emits nothing, and each protocol proves that of
its own step. Not every protocol "retirement" is erasure: a QUIC stream
marked retired keeps its record and accounting, and an expired DHCP binding
stays, inactive, with its preference (RFC 2131 section 4.3.4).
-/

namespace Admission

/-! ## Keyed maps -/

section

variable {K V : Type}

/-- The map with the record at `k` erased: `k` now reads `empty`, every other
key reads as before. -/
def clearAt [DecidableEq K] (empty : V) (f : K → V) (k : K) : K → V :=
  fun x => if x = k then empty else f x

/-- The map with the record at every key `gone` selects erased. -/
def clearWhere (empty : V) (f : K → V) (gone : K → Bool) : K → V :=
  fun x => if gone x then empty else f x

@[simp] theorem clearAt_apply [DecidableEq K] (empty : V) (f : K → V) (k x : K) :
    clearAt empty f k x = if x = k then empty else f x := rfl

@[simp] theorem clearWhere_apply (empty : V) (f : K → V) (gone : K → Bool) (x : K) :
    clearWhere empty f gone x = if gone x then empty else f x := rfl

/-- An erased record is gone. -/
theorem clearAt_self [DecidableEq K] (empty : V) (f : K → V) (k : K) :
    clearAt empty f k k = empty := by simp

/-- Every other key keeps its record. -/
theorem clearAt_of_ne [DecidableEq K] (empty : V) (f : K → V) {k x : K} (other : x ≠ k) :
    clearAt empty f k x = f x := by simp [other]

/-- Erasing twice is erasing once. -/
theorem clearAt_clearAt [DecidableEq K] (empty : V) (f : K → V) (k : K) :
    clearAt empty (clearAt empty f k) k = clearAt empty f k := by
  funext x
  by_cases same : x = k <;> simp [same]

/-- Erasures at two keys commute. -/
theorem clearAt_comm [DecidableEq K] (empty : V) (f : K → V) (k j : K) :
    clearAt empty (clearAt empty f k) j = clearAt empty (clearAt empty f j) k := by
  funext x
  by_cases xk : x = k <;> by_cases xj : x = j <;> simp [xk, xj]

/-- Erasing a key that holds no record changes nothing. -/
theorem clearAt_of_eq [DecidableEq K] {empty : V} {f : K → V} {k : K} (absent : f k = empty) :
    clearAt empty f k = f := by
  funext x
  by_cases same : x = k
  · subst same; simp [absent]
  · simp [same]

/-- A record the erased map still holds was there before, under another
key. -/
theorem of_clearAt_eq_some [DecidableEq K] {f : K → Option V} {k x : K} {v : V}
    (found : clearAt none f k x = some v) : x ≠ k ∧ f x = some v := by
  by_cases same : x = k
  · simp [same] at found
  · exact ⟨same, by simpa [same] using found⟩

/-- Erasing one key is erasing every key equal to it. -/
theorem clearAt_eq_clearWhere [DecidableEq K] (empty : V) (f : K → V) (k : K) :
    clearAt empty f k = clearWhere empty f (fun x => decide (x = k)) := by
  funext x
  simp

/-- Every key `gone` selects is erased. -/
theorem clearWhere_of_gone {empty : V} (f : K → V) {gone : K → Bool} {x : K}
    (selected : gone x = true) : clearWhere empty f gone x = empty := by simp [selected]

/-- Every other key keeps its record. -/
theorem clearWhere_of_kept {empty : V} (f : K → V) {gone : K → Bool} {x : K}
    (kept : gone x = false) : clearWhere empty f gone x = f x := by simp [kept]

/-- Erasing twice is erasing once. -/
theorem clearWhere_clearWhere (empty : V) (f : K → V) (gone : K → Bool) :
    clearWhere empty (clearWhere empty f gone) gone = clearWhere empty f gone := by
  funext x
  cases h : gone x <;> simp [h]

/-- Erasing where every selected key already holds no record changes
nothing. -/
theorem clearWhere_of_eq {empty : V} {f : K → V} {gone : K → Bool}
    (absent : ∀ x, gone x = true → f x = empty) : clearWhere empty f gone = f := by
  funext x
  cases h : gone x
  · simp [h]
  · simp [h, absent x h]

end

/-! ## Lists of rows -/

section

variable {α K : Type}

/-- The rows whose key is not `k`. -/
def eraseKey [BEq K] (key : α → K) (k : K) (xs : List α) : List α :=
  xs.filter fun x => key x != k

/-- The rows `gone` does not select. -/
def eraseWhere (gone : α → Bool) (xs : List α) : List α :=
  xs.filter fun x => !gone x

/-- Erasing by key is erasing the rows whose key equals it. -/
theorem eraseKey_eq_eraseWhere [BEq K] (key : α → K) (k : K) (xs : List α) :
    eraseKey key k xs = eraseWhere (fun x => key x == k) xs := rfl

theorem eraseWhere_sublist (gone : α → Bool) (xs : List α) : (eraseWhere gone xs).Sublist xs :=
  List.filter_sublist

@[simp] theorem mem_eraseWhere {gone : α → Bool} {xs : List α} {x : α} :
    x ∈ eraseWhere gone xs ↔ x ∈ xs ∧ gone x = false := by
  simp [eraseWhere]

/-- No row `gone` selects survives. -/
theorem gone_eraseWhere {gone : α → Bool} {xs : List α} {x : α}
    (member : x ∈ eraseWhere gone xs) : gone x = false := (mem_eraseWhere.mp member).2

/-- Every row `gone` does not select stays. -/
theorem mem_eraseWhere_of_kept {gone : α → Bool} {xs : List α} {x : α} (member : x ∈ xs)
    (kept : gone x = false) : x ∈ eraseWhere gone xs := mem_eraseWhere.mpr ⟨member, kept⟩

theorem eraseWhere_subset (gone : α → Bool) (xs : List α) : eraseWhere gone xs ⊆ xs :=
  (eraseWhere_sublist gone xs).subset

/-- The row count does not go up. -/
theorem length_eraseWhere_le (gone : α → Bool) (xs : List α) :
    (eraseWhere gone xs).length ≤ xs.length :=
  (eraseWhere_sublist gone xs).length_le

/-- No count of rows goes up. -/
theorem countP_eraseWhere_le (gone p : α → Bool) (xs : List α) :
    (eraseWhere gone xs).countP p ≤ xs.countP p :=
  (eraseWhere_sublist gone xs).countP_le

/-- The charged storage does not go up. -/
theorem charge_eraseWhere_le (w : α → Nat) (gone : α → Bool) (xs : List α) :
    charge w (eraseWhere gone xs) ≤ charge w xs :=
  charge_sublist_le w (eraseWhere_sublist gone xs)

/-- What is kept and what is erased split the charge: erasure frees exactly
the erased rows' charge. -/
theorem charge_eraseWhere_add (w : α → Nat) (gone : α → Bool) (xs : List α) :
    charge w (eraseWhere gone xs) + charge w (xs.filter gone) = charge w xs := by
  have := charge_filter_add_filter_not w gone xs
  simp only [eraseWhere]
  omega

/-- Erasing where no row is selected changes nothing. -/
theorem eraseWhere_of_none {gone : α → Bool} {xs : List α} (none : ∀ x ∈ xs, gone x = false) :
    eraseWhere gone xs = xs :=
  List.filter_eq_self.mpr fun x member => by simp [none x member]

/-- Erasing twice is erasing once. -/
theorem eraseWhere_eraseWhere (gone : α → Bool) (xs : List α) :
    eraseWhere gone (eraseWhere gone xs) = eraseWhere gone xs :=
  eraseWhere_of_none fun _ member => gone_eraseWhere member

/-- A selected row present before makes the list strictly shorter: the live
count goes down. -/
theorem length_eraseWhere_lt {gone : α → Bool} {xs : List α} {x : α} (member : x ∈ xs)
    (selected : gone x = true) : (eraseWhere gone xs).length < xs.length := by
  induction xs with
  | nil => cases member
  | cons y rest ih =>
    have le := length_eraseWhere_le gone rest
    show (List.filter (fun z => !gone z) (y :: rest)).length < (y :: rest).length
    rcases List.mem_cons.mp member with same | later
    · subst same
      rw [List.filter_cons_of_neg (by simp [selected])]
      exact Nat.lt_succ_of_le le
    · have lt := ih later
      by_cases h : gone y = true
      · rw [List.filter_cons_of_neg (by simp [h])]
        exact Nat.lt_succ_of_lt lt
      · rw [List.filter_cons_of_pos (by simpa using h)]
        exact Nat.succ_lt_succ lt

theorem nodup_eraseWhere {gone : α → Bool} {xs : List α} (distinct : xs.Nodup) :
    (eraseWhere gone xs).Nodup :=
  distinct.filter _

/-- Distinct keys stay distinct. -/
theorem nodup_map_eraseWhere {β : Type} (key : α → β) {gone : α → Bool} {xs : List α}
    (distinct : (xs.map key).Nodup) : ((eraseWhere gone xs).map key).Nodup :=
  distinct.sublist ((eraseWhere_sublist gone xs).map key)

section key

variable [BEq K]

@[simp] theorem mem_eraseKey [LawfulBEq K] {key : α → K} {k : K} {xs : List α} {x : α} :
    x ∈ eraseKey key k xs ↔ x ∈ xs ∧ key x ≠ k := by
  simp [eraseKey]

/-- An erased key is gone: no row with it survives. -/
theorem key_ne_of_mem_eraseKey [LawfulBEq K] {key : α → K} {k : K} {xs : List α} {x : α}
    (member : x ∈ eraseKey key k xs) : key x ≠ k := (mem_eraseKey.mp member).2

/-- Every row with another key stays. -/
theorem mem_eraseKey_of_ne [LawfulBEq K] {key : α → K} {k : K} {xs : List α} {x : α}
    (member : x ∈ xs)
    (other : key x ≠ k) : x ∈ eraseKey key k xs := mem_eraseKey.mpr ⟨member, other⟩

/-- A list of keys erased at `k` no longer holds `k`. -/
theorem not_mem_eraseKey_self [LawfulBEq K] (k : K) (ks : List K) : k ∉ eraseKey id k ks := by
  simp

theorem eraseKey_sublist (key : α → K) (k : K) (xs : List α) : (eraseKey key k xs).Sublist xs :=
  List.filter_sublist

theorem eraseKey_subset (key : α → K) (k : K) (xs : List α) : eraseKey key k xs ⊆ xs :=
  (eraseKey_sublist key k xs).subset

/-- The row count does not go up. -/
theorem length_eraseKey_le (key : α → K) (k : K) (xs : List α) :
    (eraseKey key k xs).length ≤ xs.length :=
  (eraseKey_sublist key k xs).length_le

/-- No count of rows goes up. -/
theorem countP_eraseKey_le (key : α → K) (k : K) (p : α → Bool) (xs : List α) :
    (eraseKey key k xs).countP p ≤ xs.countP p :=
  (eraseKey_sublist key k xs).countP_le

/-- The charged storage does not go up. -/
theorem charge_eraseKey_le (w : α → Nat) (key : α → K) (k : K) (xs : List α) :
    charge w (eraseKey key k xs) ≤ charge w xs :=
  charge_sublist_le w (eraseKey_sublist key k xs)

/-- Erasure frees exactly the charge of the rows with the erased key. -/
theorem charge_eraseKey_add (w : α → Nat) (key : α → K) (k : K) (xs : List α) :
    charge w (eraseKey key k xs) + charge w (xs.filter fun x => key x == k) = charge w xs :=
  charge_eraseWhere_add w (fun x => key x == k) xs

/-- Erasing a key no row has changes nothing. -/
theorem eraseKey_of_forall_ne [LawfulBEq K] {key : α → K} {k : K} {xs : List α}
    (absent : ∀ x ∈ xs, key x ≠ k) : eraseKey key k xs = xs :=
  eraseWhere_of_none fun x member => by simp [absent x member]

/-- Erasing twice is erasing once. -/
theorem eraseKey_eraseKey (key : α → K) (k : K) (xs : List α) :
    eraseKey key k (eraseKey key k xs) = eraseKey key k xs :=
  eraseWhere_eraseWhere _ xs

/-- Erasures at two keys commute. -/
theorem eraseKey_comm (key : α → K) (k j : K) (xs : List α) :
    eraseKey key j (eraseKey key k xs) = eraseKey key k (eraseKey key j xs) := by
  simp only [eraseKey, List.filter_filter]
  congr 1
  funext x
  exact Bool.and_comm ..

/-- A present key makes the list strictly shorter: the live count goes
down. -/
theorem length_eraseKey_lt [LawfulBEq K] {key : α → K} {k : K} {xs : List α} {x : α} (member : x ∈ xs)
    (keyed : key x = k) : (eraseKey key k xs).length < xs.length :=
  length_eraseWhere_lt member (by simp [keyed])

/-- With distinct keys, erasing a present key removes exactly one row. -/
theorem length_eraseKey_add_one [LawfulBEq K] {key : α → K} {k : K} {xs : List α} {x : α}
    (distinct : (xs.map key).Nodup) (member : x ∈ xs) (keyed : key x = k) :
    (eraseKey key k xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases member
  | cons y rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at distinct
    show (List.filter (fun z => key z != k) (y :: rest)).length + 1 = (y :: rest).length
    rcases List.mem_cons.mp member with same | later
    · subst same
      have none : ∀ z ∈ rest, key z ≠ k := fun z inRest equal =>
        distinct.1 ⟨z, inRest, equal.trans keyed.symm⟩
      have kept : eraseKey key k rest = rest := eraseKey_of_forall_ne none
      rw [List.filter_cons_of_neg (by simp [keyed])]
      show (eraseKey key k rest).length + 1 = rest.length + 1
      rw [kept]
    · have := ih distinct.2 later
      by_cases hy : key y = k
      · exact absurd ⟨x, later, keyed.trans hy.symm⟩ distinct.1
      · rw [List.filter_cons_of_pos (by simp [hy])]
        show (eraseKey key k rest).length + 1 + 1 = rest.length + 1
        omega

theorem nodup_eraseKey (key : α → K) (k : K) {xs : List α} (distinct : xs.Nodup) :
    (eraseKey key k xs).Nodup :=
  distinct.filter _

/-- Distinct keys stay distinct. -/
theorem nodup_map_eraseKey {β : Type} (f : α → β) (key : α → K) (k : K) {xs : List α}
    (distinct : (xs.map f).Nodup) : ((eraseKey key k xs).map f).Nodup :=
  distinct.sublist ((eraseKey_sublist key k xs).map f)

end key

end

/-! ## A map and the list of its live keys -/

section

variable {K V : Type}

/-- `keys` lists exactly the keys at which `f` holds a record. -/
def Enumerates (f : K → Option V) (keys : List K) : Prop :=
  ∀ k, k ∈ keys ↔ ∃ v, f k = some v

/-- Erasing a record from the map and its key from the list keeps them
consistent. -/
theorem Enumerates.clearAt [DecidableEq K] {f : K → Option V} {keys : List K}
    (listed : Enumerates f keys) (k : K) :
    Enumerates (Admission.clearAt none f k) (eraseKey id k keys) := by
  intro x
  by_cases same : x = k
  · subst same; simp
  · simpa [same] using listed x

/-- Erasing every selected record from the map and every selected key from
the list keeps them consistent. -/
theorem Enumerates.clearWhere {f : K → Option V} {keys : List K}
    (listed : Enumerates f keys) (gone : K → Bool) :
    Enumerates (Admission.clearWhere none f gone) (eraseWhere gone keys) := by
  intro x
  cases h : gone x
  · simpa [h] using listed x
  · simp [h]

/-- With distinct keys, erasing a live record lowers the live count by
exactly one. -/
theorem Enumerates.length_clearAt [DecidableEq K] {f : K → Option V} {keys : List K}
    (listed : Enumerates f keys) (distinct : keys.Nodup) {k : K} {v : V} (live : f k = some v) :
    (eraseKey id k keys).length + 1 = keys.length :=
  length_eraseKey_add_one (by simpa using distinct) ((listed k).mpr ⟨v, live⟩) rfl

end

end Admission
