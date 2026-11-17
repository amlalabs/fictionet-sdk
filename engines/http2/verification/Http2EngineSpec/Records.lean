import Std.Tactic
import Std.Data.ExtTreeMap.Lemmas

namespace Http2Spec

/-- Stored records use the standard finite tree map. The arbitrary-function
    case supports statements about arbitrary mathematical protocol states;
    constructors and operational updates of an engine use finite records. -/
inductive Records (V : Type) where
  | finite (rows : Std.ExtTreeMap Nat V)
  | arbitrary (read : Nat → V)

namespace Records

def get [Inhabited V] : Records V → Nat → V
  | .finite rows, id => rows.getD id default
  | .arbitrary read, id => read id

instance [Inhabited V] : CoeFun (Records V) (fun _ => Nat → V) := ⟨get⟩
instance : Coe (Nat → V) (Records V) := ⟨Records.arbitrary⟩

@[simp] theorem arbitrary_apply [Inhabited V] (read : Nat → V) (id : Nat) :
    Records.get (.arbitrary read) id = read id := rfl

def put [Inhabited V] [DecidableEq V] : Records V → Nat → V → Records V
  | .finite rows, id, value =>
    .finite (if value = default then rows.erase id else rows.insert id value)
  | .arbitrary read, id, value =>
    .arbitrary (fun other => if other = id then value else read other)

def change [Inhabited V] [DecidableEq V] (f : Nat → V → V) : Records V → Records V
  | .finite rows => .finite (rows.filterMap fun id value =>
      let next := f id value
      if next = default then none else some next)
  | .arbitrary read => .arbitrary (fun id => f id (read id))

/-- An arbitrary protocol state is still enumerated by its identifier range.
    Actual finite engine records enumerate only stored keys. -/
def keys : Records V → Nat → List Nat
  | .finite rows, high => rows.keys.filter (· ≤ high)
  | .arbitrary _, high => List.range (high + 1)

@[simp] theorem get_put [Inhabited V] [DecidableEq V]
    (records : Records V) (id other : Nat) (value : V) :
    (records.put id value) other = if other = id then value else records other := by
  cases records with
  | arbitrary read => rfl
  | finite rows =>
    by_cases empty : value = default
    · simp only [put, empty, ↓reduceIte, get, Std.ExtTreeMap.getD_erase,
        Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases same : id = other <;> simp_all [eq_comm]
    · simp only [put, empty, ↓reduceIte, get, Std.ExtTreeMap.getD_insert,
        Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases same : id = other <;> simp_all [eq_comm]

@[simp] theorem get_change [Inhabited V] [DecidableEq V]
    (records : Records V) (f : Nat → V → V) (id : Nat)
    (zero : records id = default → f id default = default) :
    records.change f id = f id (records id) := by
  cases records with
  | arbitrary read => rfl
  | finite rows =>
    change (rows.filterMap (fun id value =>
      if f id value = default then none else some (f id value))).getD id default =
        f id (rows.getD id default)
    rw [Std.ExtTreeMap.getD_filterMap', Std.ExtTreeMap.getD_eq_getD_getElem?]
    cases found : rows[id]? with
    | none => simp [zero (by simp [get, Std.ExtTreeMap.getD_eq_getD_getElem?, found])]
    | some value => simp only [Option.bind_some, Option.getD_some]; split <;> simp_all

theorem keys_nodup (records : Records V) (high : Nat) : (records.keys high).Nodup := by
  cases records with
  | finite rows => exact rows.nodup_keys.filter _
  | arbitrary read => exact List.nodup_range

theorem change_keys_subset [Inhabited V] [DecidableEq V] (records : Records V)
    (f : Nat → V → V) (high : Nat) : (records.change f).keys high ⊆ records.keys high := by
  cases records with
  | arbitrary read => exact List.Subset.refl _
  | finite rows =>
    intro id member
    simp only [change, keys, List.mem_filter, Std.ExtTreeMap.mem_keys] at member ⊢
    exact ⟨Std.ExtTreeMap.mem_of_mem_filterMap member.1, member.2⟩

theorem mem_keys_le (records : Records V) (high id : Nat)
    (member : id ∈ records.keys high) : id ≤ high := by
  cases records with
  | finite rows => exact of_decide_eq_true (List.mem_filter.mp member).2
  | arbitrary read => have := List.mem_range.mp member; omega

theorem nondefault_mem_keys [Inhabited V] (records : Records V) (high id : Nat)
    (nonzero : records id ≠ default) (bound : id ≤ high) : id ∈ records.keys high := by
  cases records with
  | arbitrary read => exact List.mem_range.mpr (by omega)
  | finite rows =>
    apply List.mem_filter.mpr
    refine ⟨Std.ExtTreeMap.mem_keys.mpr ?_, by simpa⟩
    by_cases present : id ∈ rows
    · exact present
    · exact False.elim (nonzero (Std.ExtTreeMap.getD_eq_fallback present))

/-- Finite engine states check only their stored rows. The arbitrary function
    case belongs to mathematical fixtures and is never constructed by a
    reachable engine; it retains the original quantified protocol meaning. -/
noncomputable def every [Inhabited V] (records : Records V)
    (test : Nat → V → Bool) : Bool := by
  classical
  exact match records with
    | .finite rows => rows.keys.all (fun id => test id (rows.getD id default))
    | .arbitrary read => decide (∀ id, test id (read id) = true)

/-- A property true of default records needs only one finite key traversal;
    it agrees with the original quantification over every identifier. -/
theorem every_iff [Inhabited V] (records : Records V) (test : Nat → V → Bool)
    (zero : ∀ id, test id default = true) :
    records.every test = true ↔ ∀ id, test id (records id) = true := by
  cases records with
  | arbitrary read => simp [every, get]
  | finite rows =>
    simp only [every, List.all_eq_true, get]
    constructor
    · intro checked id
      by_cases present : id ∈ rows
      · exact checked id (Std.ExtTreeMap.mem_keys.mpr present)
      · rw [Std.ExtTreeMap.getD_eq_fallback present]
        exact zero id
    · intro checked id _
      exact checked id

end Records

end Http2Spec
