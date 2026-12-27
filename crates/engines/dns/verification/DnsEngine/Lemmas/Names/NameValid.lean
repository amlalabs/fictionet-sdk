import FictionetEngineDns
import Dns.Facts.Wire
import DnsEngine.Effect.Names.NameValid
import DnsEngine.Lemmas.Names.Wire

/-! # `names::Name::valid` against `rfc/dns`

`nameLabelsValid_iff`: the octets `Name::valid` accepts (`nameLabelsValid`)
are exactly the wire form (`Dns.Name.flat`) of a name of valid labels.

`name_valid_rfc`: `names::Name::valid` holds iff the name's octets are the
uncompressed wire form of a valid domain name (`Dns.Name.Valid`; RFC 1035
2.3.4, 3.1, RFC 2181 11). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsNameWire

namespace DnsEngineNames

/-- The octets `Name::valid` accepts are the wire form of a name of valid
labels. -/
theorem nameLabelsValid_iff :
    ∀ (k : Nat) (l : List Std.U8), l.length = k →
      (DnsEffect.Names.nameLabelsValid l = true ↔
        ∃ n : Dns.Name, (∀ x ∈ n, Dns.Label.Valid x) ∧ l.map u8ToByte = Dns.Name.flat n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro l hk
  cases l with
  | nil =>
    rw [DnsEffect.Names.nameLabelsValid_nil]
    constructor
    · intro h; cases h
    · rintro ⟨n, -, hflat⟩
      have hlen := congrArg List.length hflat
      rw [List.map_nil, List.length_nil, Dns.Wire.length_flat] at hlen
      have := wireLength_pos n
      omega
  | cons t rest =>
    rw [DnsEffect.Names.nameLabelsValid_cons]
    by_cases h0 : t.val = 0
    · simp only [eq_true h0, ↓reduceIte]
      constructor
      · intro he
        have hr : rest = [] := List.isEmpty_iff.mp he
        subst hr
        refine ⟨[], by simp, ?_⟩
        have ht : u8ToByte t = 0 := by
          apply UInt8.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          exact h0
        simp [ht, Dns.Name.flat]
      · rintro ⟨n, hv, hflat⟩
        cases n with
        | nil =>
          simp [Dns.Name.flat] at hflat
          simp [hflat.2]
        | cons x xs =>
          rw [List.map_cons, name_flat_cons, List.cons.injEq] at hflat
          have := label_byte (hv x (List.mem_cons_self ..)) hflat.1
          have := (hv x (List.mem_cons_self ..)).1
          omega
    · simp only [h0, ↓reduceIte]
      by_cases h63 : 63 < t.val
      · simp only [eq_true h63, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨n, hv, hflat⟩
          cases n with
          | nil =>
            simp [Dns.Name.flat] at hflat
            have ht : t.val = 0 := by simpa [u8ToByte_toNat] using congrArg UInt8.toNat hflat.1
            exact absurd ht h0
          | cons x xs =>
            rw [List.map_cons, name_flat_cons, List.cons.injEq] at hflat
            have := label_byte (hv x (List.mem_cons_self ..)) hflat.1
            have := (hv x (List.mem_cons_self ..)).2
            omega
      · simp only [h63, ↓reduceIte]
        rw [ih _ (by simp only [List.length_drop, List.length_cons] at hk ⊢; omega) (rest.drop t.val) rfl]
        constructor
        · rintro ⟨ls, hls, hd⟩
          have hle : t.val ≤ rest.length := by
            by_contra hgt
            have hnil : rest.drop t.val = [] := List.drop_eq_nil_iff.mpr (by omega)
            rw [hnil, List.map_nil] at hd
            have hlen := congrArg List.length hd
            rw [List.length_nil, Dns.Wire.length_flat] at hlen
            have := wireLength_pos ls
            omega
          have hlbl : ((rest.take t.val).map u8ToByte).length = t.val := by
            simp only [List.length_map, List.length_take]
            omega
          refine ⟨(rest.take t.val).map u8ToByte :: ls, ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hmem
            · exact ⟨by omega, by omega⟩
            · exact hls y hmem
          · have htag : u8ToByte t = ((rest.take t.val).map u8ToByte).length.toUInt8 := by
              rw [hlbl]
              apply UInt8.eq_of_toBitVec_eq
              apply BitVec.eq_of_toNat_eq
              simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : t.val < 256)]
              rfl
            rw [List.map_cons, name_flat_cons, htag, ← hd, ← List.map_append,
              List.take_append_drop]
        · rintro ⟨n, hv, hflat⟩
          cases n with
          | nil =>
            simp [Dns.Name.flat] at hflat
            have ht : t.val = 0 := by simpa [u8ToByte_toNat] using congrArg UInt8.toNat hflat.1
            exact absurd ht h0
          | cons x xs =>
            rw [List.map_cons, name_flat_cons, List.cons.injEq] at hflat
            obtain ⟨hb, htail⟩ := hflat
            have hx := hv x (List.mem_cons_self ..)
            have htv := label_byte hx hb
            refine ⟨xs, fun y hy => hv y (List.mem_cons_of_mem _ hy), ?_⟩
            rw [htv, List.map_drop, htail, List.drop_left]

/-- RFC 1035 2.3.4, 3.1 and RFC 2181 11: `names::Name::valid` holds iff the
name's octets are the uncompressed wire encoding (`Dns.Name.flat`) of a valid
domain name (`Dns.Name.Valid`). -/
theorem name_valid_rfc (nm : names.Name) :
    ∃ r, names.Name.valid nm = ok r ∧
      (r = true ↔ ∃ n : Dns.Name, Dns.Name.Valid n ∧
        (nm.wire.val.take nm.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
          Dns.Name.flat n) := by
  refine ⟨_, DnsEffect.Names.name_valid_eq nm, ?_⟩
  rw [DnsEffect.Names.nameValid, nameLabelsValid_iff _ _ rfl]
  constructor
  · rintro ⟨n, hls, hflat⟩
    refine ⟨n, ⟨hls, ?_⟩, hflat⟩
    have hlen_eq := congrArg List.length hflat
    rw [List.length_map, List.length_take, nm.wire.property, Dns.Wire.length_flat] at hlen_eq
    have h255 : (255#usize).val = 255 := rfl
    omega
  · rintro ⟨n, ⟨hls, _⟩, hflat⟩
    exact ⟨n, hls, hflat⟩

end DnsEngineNames
