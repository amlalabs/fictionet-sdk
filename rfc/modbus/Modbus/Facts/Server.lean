import Modbus.Facts.Raises
import Modbus.Facts.ReplyRoundTrip
import Modbus.Spec.Server

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip
/-! ## Read Device Identification ([APP] 6.21) -/

/-- How many objects of `objs`, taken in order, fit a response whose fixed
fields and objects so far take `used` bytes. -/
def fitCount : Nat → List (Nat × Bytes) → Nat
  | _, [] => 0
  | used, o :: os => if used + 2 + o.2.length ≤ maxPduLength then fitCount (used + 2 + o.2.length) os + 1 else 0

/-- The objects a stream response carries: all of them when they fit,
otherwise the longest prefix that fits. -/
def streamCount (objs : List (Nat × Bytes)) : Nat := fitCount 7 objs

/-- The Read Device Identification response the server sends. -/
def devIdReply (m : DataModel) (code : ReadDevIdCode) (obj : Nat) : DevIdResponse :=
  match code with
  | .specific =>
      { code := .specific, conformity := m.conformity.toNat, moreFollows := false,
        nextObjectId := 0, objects := [(obj, (m.deviceObjects obj).getD [])] }
  | _ =>
      let eff := min code.level m.conformity.level
      let known := decide (objCategory obj ≤ eff) && (m.deviceObjects obj).isSome
      let start := if known then obj else 0
      let all := streamObjects m eff start
      let k := streamCount all
      { code := code, conformity := m.conformity.toNat,
        moreFollows := decide (k < all.length),
        nextObjectId := if k < all.length then ((all[k]?).map Prod.fst).getD 0 else 0,
        objects := all.take k }

/-! ## Read Device Identification facts ([APP] 6.21) -/

/-- The bytes the objects take after the fixed fields. -/
def objBytes (l : List (Nat × Bytes)) : Nat := (l.map fun o => 2 + o.2.length).sum

theorem devIdResponseSize_eq (l : List (Nat × Bytes)) : devIdResponseSize l = 7 + objBytes l := rfl

theorem fitCount_le : ∀ (u : Nat) (l : List (Nat × Bytes)), fitCount u l ≤ l.length
  | _, [] => by simp [fitCount]
  | u, o :: os => by
    simp only [fitCount, List.length_cons]
    split
    · have := fitCount_le (u + 2 + o.2.length) os; omega
    · omega

theorem fitCount_fits : ∀ (u : Nat) (l : List (Nat × Bytes)), u ≤ maxPduLength →
    u + objBytes (l.take (fitCount u l)) ≤ maxPduLength
  | _, [], h => by simpa [fitCount, objBytes] using h
  | u, o :: os, h => by
    simp only [fitCount]
    split
    · rename_i ho
      have := fitCount_fits (u + 2 + o.2.length) os ho
      simp only [List.take_succ_cons, objBytes, List.map_cons, List.sum_cons] at this ⊢
      omega
    · simpa [objBytes] using h

theorem fitCount_all : ∀ (u : Nat) (l : List (Nat × Bytes)), u + objBytes l ≤ maxPduLength →
    fitCount u l = l.length
  | _, [], _ => by simp [fitCount]
  | u, o :: os, h => by
    simp only [objBytes, List.map_cons, List.sum_cons] at h
    have hu : u + 2 + o.2.length ≤ maxPduLength := by omega
    simp only [fitCount, List.length_cons, hu, ↓reduceIte]
    have := fitCount_all (u + 2 + o.2.length) os (by simp only [objBytes]; omega)
    omega

theorem fitCount_pos (u : Nat) (o : Nat × Bytes) (os : List (Nat × Bytes))
    (h : u + 2 + o.2.length ≤ maxPduLength) : 1 ≤ fitCount u (o :: os) := by
  simp only [fitCount, h, ↓reduceIte]; omega

/-- The device's objects of a category up to `eff`, in its order. -/
def levelObjects (m : DataModel) (eff : Nat) : List (Nat × Bytes) :=
  m.objectOrder.filterMap fun id =>
    if objCategory id ≤ eff then (m.deviceObjects id).map (id, ·) else none

theorem streamObjects_eq (m : DataModel) (eff start : Nat) :
    streamObjects m eff start = (levelObjects m eff).dropWhile (fun o => o.1 != start) := rfl

theorem mem_levelObjects {m : DataModel} {eff : Nat} {o : Nat × Bytes} :
    o ∈ levelObjects m eff ↔ o.1 ∈ m.objectOrder ∧ objCategory o.1 ≤ eff ∧ m.deviceObjects o.1 = some o.2 := by
  obtain ⟨i, v⟩ := o
  simp only [levelObjects, List.mem_filterMap]
  constructor
  · rintro ⟨id, hid, h⟩
    split at h
    · rename_i hc
      cases hd : m.deviceObjects id with
      | none => simp [hd] at h
      | some w =>
        simp [hd] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hid, hc, hd⟩
    · cases h
  · rintro ⟨hid, hc, hd⟩
    exact ⟨i, hid, by simp [hc, hd]⟩

theorem mem_streamObjects {m : DataModel} {eff start : Nat} {o : Nat × Bytes}
    (h : o ∈ streamObjects m eff start) : o ∈ levelObjects m eff :=
  (List.dropWhile_sublist _).subset h

theorem filterMap_fst_sublist {g : Nat → Option (Nat × Bytes)} (hg : ∀ a p, g a = some p → p.1 = a) :
    ∀ l : List Nat, ((l.filterMap g).map Prod.fst).Sublist l
  | [] => by simp
  | a :: l => by
    have ih := filterMap_fst_sublist hg l
    rw [List.filterMap_cons]
    cases h : g a with
    | none => exact ih.cons a
    | some p =>
      simp only [List.map_cons]
      rw [hg a p h]
      exact ih.cons_cons a

theorem levelObjects_nodup (m : DataModel) (eff : Nat) (h : m.objectOrder.Nodup) :
    ((levelObjects m eff).map Prod.fst).Nodup := by
  refine List.Nodup.sublist (filterMap_fst_sublist ?_ m.objectOrder) h
  intro a p hp
  split at hp
  · cases hd : m.deviceObjects a with
    | none => simp [hd] at hp
    | some w => simp [hd] at hp; rw [← hp]
  · cases hp

/-- The device answers a Read Device Identification request whose checks
passed, as [APP] 6.21 describes. -/
theorem devIdReply_executes (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (hw : m.WellFormed)
    (ha : AddressOk m (.readDeviceIdentification code obj)) :
    DevIdExecutes m code obj (devIdReply m code obj) := by
  cases code
  case specific =>
    simp only [AddressOk] at ha
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha
    exact ⟨v, hv, by simp [devIdReply, hv]⟩
  all_goals
    simp only [DevIdExecutes, devIdReply]
    refine ⟨_, fitCount_le _ _, ?_, fun h => fitCount_all _ _ (by rw [← devIdResponseSize_eq]; exact h),
      ?_, ?_⟩
    · rw [devIdResponseSize_eq]; exact fitCount_fits _ _ (by simp [maxPduLength])
    · intro hne
      generalize hall : streamObjects m _ _ = all at hne ⊢
      match all, hne with
      | o :: os, _ =>
        apply fitCount_pos
        have h1 : o ∈ o :: os := List.mem_cons_self ..
        rw [← hall] at h1
        have := hw.objectSize o.1 o.2 (mem_levelObjects.1 (mem_streamObjects h1)).2.2
        omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      rfl

/-- The demo's object order is the default, every identifier in turn. -/
theorem demoData_objectOrder : demoData.objectOrder = List.range 256 := by
  simp only [demoData]

theorem demoData_wf : demoData.WellFormed where
  inputRegs := by intro a v h; simp only [demoData] at h; split at h <;> simp_all
  holdingRegs := by intro a v h; simp only [demoData] at h; split at h <;> simp_all
  fileRegs := by intro f r v h; simp only [demoData] at h; split at h <;> simp_all
  fileRange := by intro f r h; simp only [demoData] at h; split at h <;> simp_all; omega
  fifoRegs := by
    intro p q h v hv; simp only [demoData] at h
    split at h
    · cases h; simp at hv; omega
    · cases h
  serverId := ⟨[0x01], 0xFF, [], by simp, Or.inr rfl, rfl⟩
  serverIdSize := by decide
  objectIds := by
    intro i h; simp only [demoData] at h
    split at h
    · subst_vars; decide
    · split at h
      · subst_vars; decide
      · split at h
        · subst_vars; decide
        · simp at h
  ascii := by
    intro i v _ h; simp only [demoData] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h
  objectSize := by
    intro i v h; simp only [demoData] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h
  conformityLevel := by decide
  objectLevel := by
    intro i h; simp only [demoData] at h
    split at h
    · subst_vars; decide
    · split at h
      · subst_vars; decide
      · split at h
        · subst_vars; decide
        · simp at h
  objectOrderDistinct := demoData_objectOrder ▸ List.nodup_range
  objectOrderStart := rfl
  objectOrderComplete := by
    intro i h; simp only [demoData] at h
    simp only [demoData, List.mem_range]
    split at h
    · omega
    · split at h
      · omega
      · split at h
        · omega
        · simp at h

end Modbus.Witness

end
