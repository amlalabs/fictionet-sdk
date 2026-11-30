import Dns.Facts.ProtoSpec
import DomainNames.Facts.Part

/-!
# DNS names agree with the shared domain-name rules

`rfc/dns` states its own name rules (RFC 1035 2.3.3, 2.3.4, 3.1; RFC 4343),
and `specs/domain-names` states them for every protocol that carries names.
On the same octets they say the same thing: a label or name is valid in
one exactly when it is in the other, a name is written the same way, ASCII
case folds the same way, and two names are the same name in one exactly
when they are in the other.
-/

namespace Dns.Names

/-- The DNS octets as the shared wire octets. -/
def toWire (b : Bytes) : Wire.Bytes := b.map fun x => ⟨x.toBitVec⟩

theorem val_wire (x : UInt8) : (⟨x.toBitVec⟩ : Wire.Byte).val = x.toNat := rfl

theorem length_toWire (b : Bytes) : (toWire b).length = b.length := by simp [toWire]

theorem toWire_injective {a b : Bytes} (h : toWire a = toWire b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [toWire]
  | cons x a ih =>
    cases b with
    | nil => simp [toWire] at h
    | cons y b =>
      simp only [toWire, List.map_cons, List.cons.injEq] at h
      obtain ⟨hxy, hab⟩ := h
      have : x = y := by
        have := congrArg (fun z : Wire.Byte => z.val) hxy
        simp only [val_wire] at this
        exact UInt8.toNat_inj.mp this
      rw [this, ih hab]

/-- A label is valid in one exactly when it is in the other (RFC 1035 2.3.4). -/
theorem labelValid_iff (l : Label) : DomainNames.labelValid (toWire l) = true ↔ Label.Valid l := by
  simp [DomainNames.labelValid, Label.Valid, length_toWire]

theorem wireLength_eq (n : Name) : DomainNames.wireLength (n.map toWire) = n.wireLength := by
  induction n with
  | nil => rfl
  | cons l n ih =>
    simp only [DomainNames.wireLength, List.map_cons, List.sum_cons] at ih ⊢
    simp only [Name.wireLength, List.foldr_cons] at ih ⊢
    rw [length_toWire]
    omega

/-- A name is valid in one exactly when it is in the other (RFC 1035 2.3.4,
3.1). -/
theorem nameValid_iff (n : Name) : DomainNames.nameValid (n.map toWire) = true ↔ Name.Valid n := by
  simp only [DomainNames.nameValid, Bool.and_eq_true, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, labelValid_iff, decide_eq_true_eq,
    wireLength_eq, Name.Valid]

theorem byte_length (l : Label) : Wire.byte l.length = ⟨(l.length.toUInt8).toBitVec⟩ := by
  apply Aeneas.Std.UScalar.eq_of_val_eq
  rw [Wire.byte_val, val_wire]
  simp [Nat.toUInt8, UInt8.toNat_ofNat']

/-- A valid name is written the same way by both (RFC 1035 3.1). -/
theorem uncompressed_eq {n : Name} (h : Name.Valid n) :
    DomainNames.uncompressed (n.map toWire) = some (toWire n.flat) := by
  have hv : DomainNames.nameValid (n.map toWire) = true := (nameValid_iff n).mpr h
  simp only [DomainNames.uncompressed, hv, ↓reduceIte, Name.flat, toWire, List.map_append,
    List.map_flatten, List.map_map, Option.some.injEq]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro l _
    show Wire.byte (toWire l).length :: toWire l = _
    rw [length_toWire, byte_length]
    rfl

/-- ASCII case folds the same way (RFC 4343 3). -/
theorem foldCase_eq (b : UInt8) :
    DomainNames.foldCase ⟨b.toBitVec⟩ = ⟨(foldCase b).toBitVec⟩ := by
  apply Aeneas.Std.UScalar.eq_of_val_eq
  simp only [DomainNames.foldCase, foldCase, val_wire]
  split
  · rename_i h
    rw [Wire.byte_val, UInt8.toNat_add]
    simp
  · rfl

theorem canonical_eq (l : Label) : DomainNames.canonical (toWire l) = toWire (Label.canon l) := by
  simp [DomainNames.canonical, toWire, Label.canon, foldCase_eq]

theorem map_toWire_injective {a b : Name} (h : a.map toWire = b.map toWire) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [toWire_injective h.1, ih h.2]

/-- Two labels are equal without ASCII case in one exactly when they are in
the other (RFC 1035 2.3.3, RFC 4343 3). -/
theorem caseEqual_iff (a b : Label) :
    DomainNames.caseEqual (toWire a) (toWire b) = true ↔ Label.canon a = Label.canon b := by
  simp only [DomainNames.caseEqual, canonical_eq, beq_iff_eq]
  exact ⟨toWire_injective, fun h => by rw [h]⟩

/-- Two names are the same name in one exactly when they are in the other
(RFC 1035 2.3.3, 3.1; RFC 4343 3). -/
theorem sameName_iff (a b : Name) :
    DomainNames.sameName (a.map toWire) (b.map toWire) = true ↔ Name.Equiv a b := by
  simp only [DomainNames.sameName, List.map_map, beq_iff_eq, Name.Equiv, Name.canon]
  have hc : DomainNames.canonical ∘ toWire = toWire ∘ Label.canon := by
    funext l
    exact canonical_eq l
  rw [hc, ← List.map_map, ← List.map_map]
  exact ⟨map_toWire_injective, fun h => by rw [h]⟩

#print axioms nameValid_iff
#print axioms uncompressed_eq
#print axioms sameName_iff

end Dns.Names
