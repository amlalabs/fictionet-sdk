import Http2EngineSpec

namespace Http2Spec.Records

/-- Every allocated tree row is a nondefault record on an established
    identifier. The function-only case is excluded from engine states. -/
def Within [Inhabited V] (high : Nat) : Records V → Prop
  | .arbitrary _ => False
  | .finite rows => ∀ id ∈ rows.keys, id ≤ high ∧ rows.getD id default ≠ default

def slots : Records V → Nat
  | .arbitrary _ => 0
  | .finite rows => rows.size

theorem within_empty [Inhabited V] (high : Nat) :
    Within high (.finite (∅ : Std.ExtTreeMap Nat V)) := by
  simp [Within]

theorem Within.raise [Inhabited V] {high next : Nat} {records : Records V}
    (within : Within high records) (raised : high ≤ next) : Within next records := by
  cases records with
  | arbitrary read => exact within
  | finite rows =>
    intro id member
    exact ⟨(within id member).1.trans raised, (within id member).2⟩

theorem Within.nondefault_bound [Inhabited V] {high : Nat} {records : Records V}
    (within : Within high records) (id : Nat) (nondefault : records id ≠ default) : id ≤ high := by
  cases records with
  | arbitrary read => cases within
  | finite rows =>
    have present : id ∈ rows := by
      by_contra absent
      exact nondefault (Std.ExtTreeMap.getD_eq_fallback absent)
    exact (within id (Std.ExtTreeMap.mem_keys.mpr present)).1

theorem Within.change [Inhabited V] [DecidableEq V] {high : Nat} {records : Records V}
    (within : Within high records) (f : Nat → V → V) : Within high (records.change f) := by
  cases records with
  | arbitrary read => exact within
  | finite rows =>
    intro id member
    have inMap := Std.ExtTreeMap.mem_keys.mp member
    have before := Std.ExtTreeMap.mem_of_mem_filterMap inMap
    refine ⟨(within id (Std.ExtTreeMap.mem_keys.mpr before)).1, ?_⟩
    have value := Std.ExtTreeMap.getElem?_eq_some_getD inMap (fallback := default)
    rw [Std.ExtTreeMap.getElem?_filterMap'] at value
    cases found : rows[id]? with
    | none => simp [found] at value
    | some old =>
      simp only [found, Option.bind_some] at value
      split at value
      · simp at value
      · rename_i nonzero
        simp only [Option.some.injEq] at value
        exact value ▸ nonzero

theorem Within.put [Inhabited V] [DecidableEq V] {high next : Nat} {records : Records V}
    (within : Within high records) (raised : high ≤ next) (id : Nat) (value : V)
    (valid : value ≠ default → id ≤ next) : Within next (records.put id value) := by
  cases records with
  | arbitrary read => exact within
  | finite rows =>
    by_cases empty : value = default
    · dsimp only [Records.put]
      simp only [empty, ↓reduceIte, Within]
      intro other member
      have present := Std.ExtTreeMap.mem_keys.mp member
      have before := Std.ExtTreeMap.mem_of_mem_erase present
      have different : id ≠ other := by
        intro equal
        subst other
        exact (Std.ExtTreeMap.mem_erase.mp present).1 (by simp)
      refine ⟨(within other (Std.ExtTreeMap.mem_keys.mpr before)).1.trans raised, ?_⟩
      simpa only [Std.ExtTreeMap.getD_erase, compare_eq_iff_eq,
        different, ↓reduceIte] using (within other (Std.ExtTreeMap.mem_keys.mpr before)).2
    · dsimp only [Records.put]
      simp only [empty, ↓reduceIte, Within]
      intro other member
      have present := Std.ExtTreeMap.mem_insert.mp (Std.ExtTreeMap.mem_keys.mp member)
      simp only [compare_eq_iff_eq] at present
      rcases present with same | old
      · subst other
        exact ⟨valid empty, by simpa⟩
      · by_cases same : id = other
        · subst other
          exact ⟨valid empty, by simpa⟩
        · refine ⟨(within other (Std.ExtTreeMap.mem_keys.mpr old)).1.trans raised, ?_⟩
          simpa only [Std.ExtTreeMap.getD_insert, compare_eq_iff_eq,
            same, ↓reduceIte] using (within other (Std.ExtTreeMap.mem_keys.mpr old)).2

/-- Scanning the actual finite map visits exactly the stored rows. Historical
    skipped or retired identifiers contribute no row and no traversal. -/
theorem keys_length [Inhabited V] {high : Nat} {records : Records V}
    (within : Within high records) : (records.keys high).length = records.slots := by
  cases records with
  | arbitrary read => cases within
  | finite rows =>
    have all : rows.keys.filter (· ≤ high) = rows.keys :=
      List.filter_eq_self.mpr (fun id member => by simpa using (within id member).1)
    simpa only [keys, slots, all] using rows.length_keys

theorem stored_length {c : Connection}
    (within : Within (max c.localHigh c.remoteHigh) c.streams) :
    Interface.stored c = c.streams.slots := by
  unfold Interface.stored
  have all : (c.streams.keys (max c.localHigh c.remoteHigh)).filter
      (fun id => c.streams id != ({} : Stream)) =
      c.streams.keys (max c.localHigh c.remoteHigh) := by
    cases h : c.streams with
    | arbitrary read => simp [h, Within] at within
    | finite rows =>
      rw [h] at within
      apply List.filter_eq_self.mpr
      intro id member
      have inRows := (List.mem_filter.mp member).1
      simpa only [get, stream_default, bne_iff_ne] using (within id inRows).2
  rw [all]
  exact keys_length within

#print axioms Within.put
#print axioms Within.change
#print axioms stored_length

end Http2Spec.Records
