import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupDrop

/-! # Entries and their indexes after entries left the front of some rows -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

@[simp] theorem PublicSourceEntry.at_self (e : PublicSourceEntry) : e.at_ e.pos = e := by cases e <;> rfl

@[simp] theorem PublicSourceEntry.at_at (e : PublicSourceEntry) (a b : Nat) : (e.at_ a).at_ b = e.at_ b := by
  cases e <;> rfl

theorem publicSourceDropsAt_cons (d : PublicSourceDrop) (drops : List PublicSourceDrop) (i : Usize) :
    publicSourceDropsAt (d :: drops) i =
      if d.slot = i then d :: publicSourceDropsAt drops i else publicSourceDropsAt drops i := by
  unfold publicSourceDropsAt; rw [List.filter_cons]; simp

theorem publicSourceDropsAt_append (a b : List PublicSourceDrop) (i : Usize) :
    publicSourceDropsAt (a ++ b) i = publicSourceDropsAt a i ++ publicSourceDropsAt b i := List.filter_append ..

theorem publicSourceGone_append (a b : List PublicSourceDrop) (i : Usize) :
    publicSourceGone (a ++ b) i = publicSourceGone a i + publicSourceGone b i := by
  unfold publicSourceGone; rw [publicSourceDropsAt_append, List.length_append]

@[simp] theorem publicSourceGone_nil : publicSourceGone [] = fun _ => 0 := rfl

theorem publicSourceGone_one (d : PublicSourceDrop) : publicSourceGone [d] = coldWildcardOneGone d.slot := by
  funext i
  unfold publicSourceGone coldWildcardOneGone
  rw [publicSourceDropsAt_cons]
  by_cases h : d.slot = i
  · subst h; simp [publicSourceDropsAt]
  · simp [h, Ne.symm h, publicSourceDropsAt]

theorem publicSourceAfterDrops_zero (entries : List PublicSourceEntry) :
    publicSourceAfterDrops (fun _ => 0) entries = entries := by simp [publicSourceAfterDrops]

theorem publicSourceAfterDrops_add (gone later : Usize → Nat) (entries : List PublicSourceEntry) :
    publicSourceAfterDrops later (publicSourceAfterDrops gone entries) =
      publicSourceAfterDrops (fun i => gone i + later i) entries := by
  unfold publicSourceAfterDrops
  rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun e _ => ?_
  by_cases h : e.pos < gone e.slot
  · simp [h, Nat.lt_add_right (later e.slot) h]
  · simp only [h, ↓reduceIte, Option.bind_some, PublicSourceEntry.at_pos, PublicSourceEntry.at_slot,
      PublicSourceEntry.at_at, Nat.sub_sub]
    congr 1
    exact propext (by omega)

theorem publicSourceLeft_eq (entries : List PublicSourceEntry) (i : Usize) :
    publicSourceLeft entries i = publicSourceAfterDrops (coldWildcardOneGone i) entries := by
  unfold publicSourceLeft publicSourceAfterDrops coldWildcardOneGone
  rw [← List.filterMap_eq_filter, List.map_filterMap]
  refine List.filterMap_congr fun e _ => ?_
  by_cases here : e.slot = i
  · by_cases pos : e.pos = 0
    · simp [here, pos, Option.guard]
    · simp [here, pos, Option.guard, PublicSourceEntry.onRow_here here]
  · simp [here, Option.guard, PublicSourceEntry.onRow_other here]

/-- An entry left is an old one, moved by the entries gone from its row. -/
theorem mem_publicSourceAfterDrops {gone : Usize → Nat} {entries : List PublicSourceEntry}
    {e : PublicSourceEntry} :
    e ∈ publicSourceAfterDrops gone entries ↔ e.at_ (e.pos + gone e.slot) ∈ entries := by
  unfold publicSourceAfterDrops
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨old, member, eq⟩
    split at eq
    · cases eq
    · rename_i le
      obtain rfl := Option.some.inj eq
      simpa [Nat.sub_add_cancel (Nat.le_of_not_lt le)] using member
  · intro member
    exact ⟨_, member, by simp⟩

theorem publicSourceOccAt_afterDrops (gone : Usize → Nat) (entries : List PublicSourceEntry) (i : Usize)
    (k : Nat) : publicSourceOccAt (publicSourceAfterDrops gone entries) i k =
      publicSourceOccAt entries i (gone i + k) := by
  unfold publicSourceOccAt publicSourceAfterDrops
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    rw [List.filterMap_cons, List.find?_cons]
    by_cases slot : e.slot = i
    · by_cases pos : e.pos = gone i + k
      · simp [slot, pos]
      · by_cases gone_ : e.pos < gone i
        · simpa [slot, pos, gone_] using ih
        · have : e.pos - gone i ≠ k := by omega
          simpa [slot, pos, gone_, List.find?_cons, this] using ih
    · by_cases gone_ : e.pos < gone e.slot
      · simpa [slot, gone_] using ih
      · simpa [slot, gone_, List.find?_cons] using ih

theorem publicSourceOccAt_isSome (entries : List PublicSourceEntry) (i : Usize) (k : Nat) :
    (publicSourceOccAt entries i k).isSome = publicSourceAt entries i k := by
  rw [Bool.eq_iff_iff, publicSourceAt_iff]
  simp [publicSourceOccAt]

/-- The occurrence named at a place is the one of an entry there. -/
theorem publicSourceOccAt_some {entries : List PublicSourceEntry} {i : Usize} {k : Nat}
    {occ : PublicSourceOccurrence} (h : publicSourceOccAt entries i k = some occ) :
    ∃ e ∈ entries, e.slot = i ∧ e.pos = k ∧ e.occ = occ := by
  obtain ⟨e, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have at_ := List.find?_some found
  simp only [decide_eq_true_eq] at at_
  exact ⟨e, List.mem_of_find?_eq_some found, at_.1, at_.2, rfl⟩

/-- On rows in FIFO order a place has one entry. -/
theorem publicSourceEntry_unique {entries : List PublicSourceEntry}
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) {a b : PublicSourceEntry}
    (ha : a ∈ entries) (hb : b ∈ entries) (slot : a.slot = b.slot) (pos : a.pos = b.pos) : a = b := by
  induction entries with
  | nil => cases ha
  | cons e rest ih =>
    obtain ⟨first, later⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp ha with eqA | ha' <;> rcases List.mem_cons.mp hb with eqB | hb'
    · exact eqA.trans eqB.symm
    · subst eqA; have := first b hb' slot; omega
    · subst eqB; have := first a ha' slot.symm; omega
    · exact ih later ha' hb'

theorem publicSourceOccAt_of_mem {entries : List PublicSourceEntry}
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) {e : PublicSourceEntry}
    (he : e ∈ entries) : publicSourceOccAt entries e.slot e.pos = some e.occ := by
  have some_ : (publicSourceOccAt entries e.slot e.pos).isSome := by
    rw [publicSourceOccAt_isSome, publicSourceAt_iff]; exact ⟨e, he, rfl, rfl⟩
  obtain ⟨occ, eq⟩ := Option.isSome_iff_exists.mp some_
  obtain ⟨o, ho, slot, pos, rfl⟩ := publicSourceOccAt_some eq
  rw [eq, publicSourceEntry_unique ordered ho he slot pos]

theorem publicSourceAfterDrops_ordered {entries : List PublicSourceEntry}
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) (gone : Usize → Nat) :
    (publicSourceAfterDrops gone entries).Pairwise fun a b => a.slot = b.slot → a.pos < b.pos := by
  unfold publicSourceAfterDrops
  refine List.Pairwise.filterMap _ (fun a b lt a' ha b' hb => ?_) ordered
  split at ha
  · cases ha
  split at hb
  · cases hb
  obtain rfl := Option.some.inj ha
  obtain rfl := Option.some.inj hb
  simp only [PublicSourceEntry.at_slot, PublicSourceEntry.at_pos]
  intro slot
  have := lt slot
  have := congrArg gone slot
  omega

/-! ## Lookups -/

theorem publicSourceLookups_left_one (lookups : ColdWildcardLookups) (i : Usize) :
    lookups.left (coldWildcardOneGone i) = lookups.set i .none := by
  funext j
  unfold ColdWildcardLookups.left coldWildcardOneGone
  by_cases h : j = i
  · subst h; simp [ColdWildcardLookups.set]
  · simp [h, ColdWildcardLookups.set]

theorem publicSourceLookups_left_add (lookups : ColdWildcardLookups) (gone later : Usize → Nat) :
    (lookups.left gone).left later = lookups.left fun i => gone i + later i := by
  funext i
  unfold ColdWildcardLookups.left
  by_cases a : gone i = 0 <;> by_cases b : later i = 0 <;> simp [a, b]

theorem publicSourceLookups_left_zero (lookups : ColdWildcardLookups) : lookups.left (fun _ => 0) = lookups := rfl

/-! ## What one drain leaves -/

section Drain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
theorem PublicSourceScan.left {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u u' : UdpState}
    {gone : Usize → Nat} {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
    {drops : List PublicSourceDrop} {sized : Prop}
    (scan : PublicSourceScan mem n sized u u' gone entries lookups drops entries' lookups') :
    entries' = publicSourceAfterDrops (publicSourceGone drops) entries ∧
      lookups' = lookups.left (publicSourceGone drops) := by
  cases scan with
  | occupied | nothing => exact ⟨(publicSourceAfterDrops_zero _).symm, rfl⟩
  | took d => rw [publicSourceGone_one, publicSourceLeft_eq, publicSourceLookups_left_one]; exact ⟨rfl, rfl⟩

/-- The entries and lookups left, from the number of drops on each row alone. -/
theorem PublicSourceDrain.left {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u u' : UdpState}
    {gone : Usize → Nat} {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
    {drops : List PublicSourceDrop} {now : U64}
    (drain : PublicSourceDrain mem now n u gone entries lookups drops u' entries' lookups') :
    entries' = publicSourceAfterDrops (publicSourceGone drops) entries ∧
      lookups' = lookups.left (publicSourceGone drops) := by
  induction drain with
  | done _ => exact ⟨(publicSourceAfterDrops_zero _).symm, rfl⟩
  | pull _ _ scan _ ih =>
    rw [ih.1, ih.2, scan.left.1, scan.left.2, publicSourceAfterDrops_add, publicSourceLookups_left_add]
    exact ⟨congrArg (publicSourceAfterDrops · _) (funext fun i => (publicSourceGone_append _ _ i).symm),
      congrArg (ColdWildcardLookups.left _) (funext fun i => (publicSourceGone_append _ _ i).symm)⟩

end Drain

end StackGlue.Poll
