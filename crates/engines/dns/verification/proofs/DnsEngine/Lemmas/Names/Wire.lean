import FictionetEngineDns
import Dns.Facts.Wire
import Dns.Facts.Work
import DnsEngine.Effect.DomainNames.FoldCase

/-! # Names in wire form, octet by octet

What the name proofs share about octets read as `rfc/dns` reads them:

* `u8ToByte` is an octet as the spec's `UInt8`; `foldCase_byte` says the
  engine's case fold (`DnsEffect.DomainNames.foldCase`) is the spec's
  `Dns.foldCase`, and `canon_iff` that two octet strings fold to the same
  spec label exactly when they fold to the same octets.
* `LabelAt` is what a valid label at a position of the octets gives: its
  length octet, its octets and the rest of the name after it (`at_label`);
  `at_root` reads the root octet the same way.
* `usize_at`: a position within a slice is a `Usize`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsNameWire

/-- An octet as the spec reads it. -/
def u8ToByte (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

theorem u8ToByte_toNat (b : Std.U8) : (u8ToByte b).toNat = b.val := rfl

theorem u8ToByte_injective : Function.Injective u8ToByte := fun a b h =>
  UScalar.eq_of_val_eq (by simpa [u8ToByte_toNat] using congrArg UInt8.toNat h)

/-- The engine's case fold is the spec's `Dns.foldCase`. -/
theorem foldCase_byte (b : Std.U8) :
    u8ToByte (DnsEffect.DomainNames.foldCase b) = Dns.foldCase (u8ToByte b) := by
  by_cases h : 65 ≤ b.val ∧ b.val ≤ 90
  · have hv : (DnsEffect.DomainNames.foldCase b).val = b.val + 32 := by
      rw [DnsEffect.DomainNames.foldCase_val]
      split
      · rfl
      · contradiction
    unfold Dns.foldCase
    have hcond : 65 ≤ (u8ToByte b).toNat ∧ (u8ToByte b).toNat ≤ 90 := h
    simp only [hcond, and_self, ↓reduceIte]
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (DnsEffect.DomainNames.foldCase b).val = (b.val + 32) % 256
    have hle : b.val ≤ 90 := h.2
    omega
  · have hv : DnsEffect.DomainNames.foldCase b = b :=
      UScalar.eq_of_val_eq (by
        rw [DnsEffect.DomainNames.foldCase_val]
        split
        · contradiction
        · rfl)
    rw [hv]
    unfold Dns.foldCase
    have hnot : ¬ (65 ≤ (u8ToByte b).toNat ∧ (u8ToByte b).toNat ≤ 90) := h
    simp [hnot]

theorem map_foldCase (a : List Std.U8) :
    (a.map u8ToByte).map Dns.foldCase = (a.map DnsEffect.DomainNames.foldCase).map u8ToByte := by
  simp only [List.map_map]
  congr 1
  funext b
  exact (foldCase_byte b).symm

/-- Two octet strings fold to the same spec label exactly when they fold to
the same octets. -/
theorem canon_iff (a b : List Std.U8) :
    (a.map u8ToByte).map Dns.foldCase = (b.map u8ToByte).map Dns.foldCase ↔
      a.map DnsEffect.DomainNames.foldCase = b.map DnsEffect.DomainNames.foldCase := by
  rw [map_foldCase, map_foldCase]
  exact (List.map_injective_iff.mpr u8ToByte_injective).eq_iff

theorem name_flat_cons (l : Dns.Label) (ls : Dns.Name) :
    Dns.Name.flat (l :: ls) = l.length.toUInt8 :: (l ++ Dns.Name.flat ls) := by
  rw [Dns.Wire.flat_cons, List.cons_append]

theorem wireLength_pos (n : Dns.Name) : 1 ≤ Dns.Name.wireLength n := by
  rw [← Dns.Wire.length_flat]
  cases n with
  | nil => simp [Dns.Name.flat]
  | cons l ls => rw [name_flat_cons]; simp

/-- Folding the case of a name keeps its length. -/
theorem wireLength_canon (n : Dns.Name) : Dns.Name.wireLength (Dns.Name.canon n) = Dns.Name.wireLength n := by
  induction n with
  | nil => rfl
  | cons l ls ih =>
    show (Dns.Label.canon l).length + 1 + Dns.Name.wireLength (Dns.Name.canon ls) =
      l.length + 1 + Dns.Name.wireLength ls
    rw [ih]; simp [Dns.Label.canon]

/-- A valid name has at most 255 labels. -/
theorem name_length_le {n : Dns.Name} (hv : Dns.Name.Valid n) : n.length ≤ 255 :=
  le_trans (Dns.Work.name_length_le_wireLength n) hv.2

/-- The length octet of a valid label is its length. -/
theorem label_byte {t : Std.U8} {l : Dns.Label} (hl : Dns.Label.Valid l)
    (h : u8ToByte t = l.length.toUInt8) : t.val = l.length := by
  have hlt : l.length < 256 := by have := hl.2; omega
  have hmod : l.length.toUInt8.toNat = l.length := by
    simp [Nat.toUInt8, Nat.mod_eq_of_lt hlt]
  have := congrArg UInt8.toNat h
  rwa [u8ToByte_toNat, hmod] at this

/-- A position no further than the end of a slice is a `Usize`. -/
theorem usize_at (n : Nat) (h : n ≤ Usize.max) : ∃ u : Std.Usize, u.val = n :=
  ⟨UScalar.ofNatCore n (by scalar_tac), UScalar.ofNatCore_val_eq _⟩

/-- The root octet of a name in wire form at `here`. -/
theorem at_root {xs : List Std.U8} {here : Nat} {rest : Dns.Bytes}
    (hx : (xs.drop here).map u8ToByte = Dns.Name.flat [] ++ rest) :
    xs[here]? = some 0#u8 := by
  have hlt : here < xs.length := by
    have := congrArg List.length hx
    simp [Dns.Name.flat] at this
    omega
  rw [List.drop_eq_getElem_cons hlt, List.map_cons, Dns.Name.flat] at hx
  have h0 := congrArg List.head? hx
  simp at h0
  rw [List.getElem?_eq_getElem hlt]
  exact congrArg some (UScalar.eq_of_val_eq (congrArg UInt8.toNat h0))

/-- What a valid label `l` at `here` of the octets `xs`, followed by the
name `ls` and the octets `rest`, gives: its length octet `tag`, its octets,
and the rest after it. -/
structure LabelAt (xs : List Std.U8) (here : Nat) (l : Dns.Label) (ls : Dns.Name)
    (rest : Dns.Bytes) (tag : Std.U8) : Prop where
  /-- The length octet. -/
  read : xs[here]? = some tag
  /-- It is the label's length. -/
  tag_val : tag.val = l.length
  /-- It is not the root octet. -/
  nonzero : tag ≠ 0#u8
  /-- The label lies within the octets. -/
  fits : here + 1 + l.length ≤ xs.length
  /-- The label's octets. -/
  label : ((xs.drop (here + 1)).take l.length).map u8ToByte = l
  /-- The rest of the name after the label. -/
  after : (xs.drop (here + 1 + l.length)).map u8ToByte = Dns.Name.flat ls ++ rest

/-- A valid label at `here` of a name in wire form (`LabelAt`). -/
theorem at_label {xs : List Std.U8} {here : Nat} {l : Dns.Label} {ls : Dns.Name}
    {rest : Dns.Bytes} (hl : Dns.Label.Valid l)
    (hx : (xs.drop here).map u8ToByte = Dns.Name.flat (l :: ls) ++ rest) :
    ∃ tag, LabelAt xs here l ls rest tag := by
  have hx' : (xs.drop here).map u8ToByte =
      l.length.toUInt8 :: (l ++ (Dns.Name.flat ls ++ rest)) := by
    rw [hx, name_flat_cons, List.cons_append, List.append_assoc]
  have hlen := congrArg List.length hx'
  simp only [List.length_map, List.length_drop, List.length_cons, List.length_append] at hlen
  have hlt : here < xs.length := by omega
  rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.cons.injEq] at hx'
  obtain ⟨hb, htail⟩ := hx'
  have htag := label_byte hl hb
  refine ⟨xs[here], {
    read := List.getElem?_eq_getElem hlt
    tag_val := htag
    nonzero := fun h => by
      have h0 : (xs[here]).val = 0 := by rw [h]; rfl
      have := hl.1
      omega
    fits := by omega
    label := ?_
    after := ?_ }⟩
  · rw [List.map_take, htail, List.take_left]
  · rw [← List.drop_drop, List.map_drop, htail, List.drop_left]

end DnsNameWire
