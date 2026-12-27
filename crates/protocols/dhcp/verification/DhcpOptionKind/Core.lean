import DhcpDecode

/-! # RFC 2132 option kind validation and NVT ASCII NUL-free check

Proves the option kind helpers of `crates/protocols/dhcp/src/dhcp.rs` against the
DHCP protocol spec (`DhcpProtoSpec`):

* `is_nvt_text_option_spec`: matches `Dhcp.kindOf c = some (.text true)`.
* `option_length_ok_spec`: matches `(Dhcp.kindOf c).all (·.lengthOk len)`.
* `option_valid_spec`: matches `(Dhcp.kindOf c).all (fun k => (k.decode v).isSome)`.
* `legal_broadcast_spec`: matches `Dhcp.legalBroadcast`.
* `text_nul_free_spec`: matches `Dhcp.TextNulFree`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpRead DhcpDecode

namespace DhcpOptionKind


namespace DhcpOptionKindInternal
theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by
  have := x.hmax
  simpa [UScalarTy.numBits] using this


end DhcpOptionKindInternal
open DhcpOptionKindInternal

namespace DhcpOptionKindInternal
theorem u32_ofNat_toNat (a : U32) : (UInt32.ofNat a.val).toNat = a.val := by
  simp [UInt32.toNat_ofNat']


end DhcpOptionKindInternal

namespace DhcpOptionKindInternal
theorem u16_ofNat_toNat (a : U16) : (UInt16.ofNat a.val).toNat = a.val := by
  simp [UInt16.toNat_ofNat']


end DhcpOptionKindInternal

namespace DhcpOptionKindInternal
theorem u32_eq_iff (a b : U32) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩


end DhcpOptionKindInternal

namespace DhcpOptionKindInternal
theorem usize_eq_iff (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩


end DhcpOptionKindInternal
private theorem uint8_beq_decide (x : U8) (k : UInt8) :
    (ofW x == k) = decide (x.val = k.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt8.ext_iff]
  rfl

private theorem uint8_bne_decide (x : U8) (k : UInt8) :
    (ofW x != k) = decide (x.val ≠ k.toNat) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, UInt8.ext_iff]
  rfl

/-! ## Option kind classification -/


namespace DhcpOptionKindInternal
/-- Pure mirror of `dhcp.option_kind` by code number. -/
def kindExpected (c : Nat) : dhcp.OptionKind :=
  match c with
  | 1 => .SubnetMask
  | 2 | 24 | 35 | 38 | 51 | 58 | 59 => .Word
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 41 | 42 | 44 | 45 | 48 | 49 | 65
  | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 => .Addrs 4#usize
  | 12 => .HostName
  | 13 => .U16Min 0#u16
  | 14 | 17 | 40 | 56 | 64 => .Text true
  | 15 | 18 | 66 | 67 => .Text false
  | 16 | 28 | 32 | 50 | 54 => .Addr
  | 19 | 20 | 27 | 29 | 30 | 31 | 34 | 36 | 39 => .Flag
  | 21 => .Pairs
  | 22 | 57 => .U16Min 576#u16
  | 23 | 37 => .U8Min 1#u8
  | 25 => .Plateau
  | 26 => .U16Min 68#u16
  | 33 => .StaticRoutes
  | 43 | 60 => .Opaque 1#usize
  | 46 => .NodeType
  | 47 => .NetbiosScope
  | 52 => .Overload
  | 53 => .MessageType
  | 55 => .Codes
  | 61 => .ClientId
  | 68 => .Addrs 0#usize
  | n => if 128 ≤ n ∧ n ≤ 254 then .Opaque 0#usize else .Undefined


end DhcpOptionKindInternal

namespace DhcpOptionKindInternal
theorem option_kind_eq (code : U8) :
    dhcp.option_kind code = ok (kindExpected code.val) := by
  by_cases h77 : 77 ≤ code.val
  · have h3 : 3#u8 <= code := by change 3 ≤ code.val; omega
    have h11 : ¬ (code <= 11#u8) := by change ¬ (code.val ≤ 11); omega
    have h29 : 29#u8 <= code := by change 29 ≤ code.val; omega
    have h31 : ¬ (code <= 31#u8) := by change ¬ (code.val ≤ 31); omega
    have h69 : 69#u8 <= code := by change 69 ≤ code.val; omega
    have h76 : ¬ (code <= 76#u8) := by change ¬ (code.val ≤ 76); omega
    have h128 : (128#u8 <= code) ↔ 128 ≤ code.val := by change 128 ≤ code.val ↔ _; rfl
    have h254 : (code <= 254#u8) ↔ code.val ≤ 254 := by change code.val ≤ 254 ↔ _; rfl
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h77
    unfold dhcp.option_kind
    split
    all_goals first
      | (exfalso; exact absurd h77 (by decide))
      | (
        simp only [h3, h11, h29, h31, h69, h76, h128, h254, ↓reduceIte]
        rw [hk]
        by_cases c128 : 128 ≤ k + 77
        · by_cases c254 : k + 77 ≤ 254
          · simp [kindExpected, c128, c254]
          · simp [kindExpected, c128, c254]
        · simp [kindExpected, c128]
      )
  · have hlt77 : code.val < 77 := by omega
    have hcode : code = ⟨BitVec.ofNat 8 code.val⟩ := by
      apply UScalar.eq_of_val_eq
      show code.val = (BitVec.ofNat 8 code.val).toNat
      simp
    rw [hcode]
    have hval : (⟨BitVec.ofNat 8 code.val⟩ : U8).val = code.val := by
      show (BitVec.ofNat 8 code.val).toNat = code.val
      simp
    rw [hval]
    generalize code.val = n at hlt77
    have hcases :
        (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
         n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19) ∨
        (n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨
         n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39) ∨
        (n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨
         n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59) ∨
        (n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨
         n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76) := by omega
    rcases hcases with h | h | h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


end DhcpOptionKindInternal

namespace DhcpOptionKindInternal
/-- Exact correspondence between `dhcp.OptionKind` and `Option Dhcp.Kind`. -/
def kindRel (k : dhcp.OptionKind) (ok' : Option Dhcp.Kind) : Prop :=
  match k with
  | .Undefined => ok' = none
  | .SubnetMask => ok' = some .subnetMask
  | .Addr => ok' = some .addr
  | .Addrs m => ok' = some (.addrs m.val)
  | .Pairs => ok' = some .addrMaskPairs
  | .StaticRoutes => ok' = some .staticRoutes
  | .Word => ok' = some .i32 ∨ ok' = some .u32 ∨ ok' = some .duration
  | .U16Min lo => ok' = some (.u16Min lo.val)
  | .U8Min lo => ok' = some (.u8Min lo.val)
  | .Flag => ok' = some .flag
  | .Text nvt => ok' = some (.text nvt)
  | .Opaque m => ok' = some (.opaque m.val)
  | .Plateau => ok' = some .plateau
  | .MessageType => ok' = some .messageType
  | .Overload => ok' = some .overload
  | .NodeType => ok' = some .nodeType
  | .ClientId => ok' = some .clientId
  | .Codes => ok' = some .codes
  | .HostName => ok' = some .hostName
  | .NetbiosScope => ok' = some .netbiosScope


end DhcpOptionKindInternal
private theorem kindExpected_rel_0_20 (n : Nat) (h : n < 20) :
    kindRel (kindExpected n) (Dhcp.kindOf (UInt8.ofNat n)) := by
  have hcases :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [kindExpected, kindRel]; try decide)

private theorem kindExpected_rel_20_40 (n : Nat) (h1 : 20 ≤ n) (h2 : n < 40) :
    kindRel (kindExpected n) (Dhcp.kindOf (UInt8.ofNat n)) := by
  have hcases :
      n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨
      n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [kindExpected, kindRel]; try decide)

private theorem kindExpected_rel_40_60 (n : Nat) (h1 : 40 ≤ n) (h2 : n < 60) :
    kindRel (kindExpected n) (Dhcp.kindOf (UInt8.ofNat n)) := by
  have hcases :
      n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨
      n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [kindExpected, kindRel]; try decide)

private theorem kindExpected_rel_60_77 (n : Nat) (h1 : 60 ≤ n) (h2 : n < 77) :
    kindRel (kindExpected n) (Dhcp.kindOf (UInt8.ofNat n)) := by
  have hcases :
      n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨
      n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [kindExpected, kindRel]; try decide)

private theorem kindExpected_rel_lt40 (n : Nat) (h : n < 40) :
    kindRel (kindExpected n) (Dhcp.kindOf (UInt8.ofNat n)) := by
  by_cases h20 : n < 20
  · exact kindExpected_rel_0_20 n h20
  · exact kindExpected_rel_20_40 n (by omega) h

private theorem kindExpected_rel_40_77 (n : Nat) (h1 : 40 ≤ n) (h2 : n < 77) :
    kindRel (kindExpected n) (Dhcp.kindOf (UInt8.ofNat n)) := by
  by_cases h60 : n < 60
  · exact kindExpected_rel_40_60 n h1 h60
  · exact kindExpected_rel_60_77 n (by omega) h2


namespace DhcpOptionKindInternal
theorem kindExpected_rel (code : U8) :
    kindRel (kindExpected code.val) (Dhcp.kindOf (ofW code)) := by
  have htoNat : (ofW code).toNat = code.val := rfl
  by_cases h77 : 77 ≤ code.val
  · unfold Dhcp.kindOf
    rw [htoNat]
    generalize code.val = n at h77
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h77
    by_cases h128 : 128 ≤ k + 77 ∧ k + 77 ≤ 254
    · have h128' : 51 ≤ k ∧ k ≤ 177 := by omega
      simp [kindExpected, kindRel, h128']
    · have h128' : ¬ (51 ≤ k ∧ k ≤ 177) := by omega
      simp [kindExpected, kindRel, h128']
  · have hlt77 : code.val < 77 := by omega
    have hof : ofW code = UInt8.ofNat code.val := by
      apply UInt8.toNat.inj
      rw [htoNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hof]
    by_cases h40 : code.val < 40
    · exact kindExpected_rel_lt40 code.val h40
    · exact kindExpected_rel_40_77 code.val (by omega) hlt77


end DhcpOptionKindInternal
/-! ## `is_nvt_text_option` and `option_length_ok` -/

theorem is_nvt_text_option_spec (code : U8) :
    dhcp.is_nvt_text_option code = ok (decide (Dhcp.kindOf (ofW code) = some (.text true))) := by
  have hrel := kindExpected_rel code
  by_cases h77 : 77 ≤ code.val
  · unfold dhcp.is_nvt_text_option
    split
    all_goals first
      | (exfalso; exact absurd h77 (by decide))
      | (
        have hnot : Dhcp.kindOf (ofW code) ≠ some (.text true) := by
          have : kindExpected code.val = .Opaque 0#usize ∨ kindExpected code.val = .Undefined := by
            unfold kindExpected
            split
            all_goals first
              | (exfalso; omega)
              | (by_cases h : 128 ≤ code.val ∧ code.val ≤ 254 <;> simp [h])
          rcases this with h | h <;> (rw [h] at hrel; simp [kindRel] at hrel; rw [hrel]; decide)
        simp [hnot]
      )
  · have hlt77 : code.val < 77 := by omega
    have hcode : code = ⟨BitVec.ofNat 8 code.val⟩ := by
      apply UScalar.eq_of_val_eq
      show code.val = (BitVec.ofNat 8 code.val).toNat; simp
    rw [hcode]
    generalize code.val = n at hlt77
    have hcases :
        (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
         n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19) ∨
        (n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨
         n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39) ∨
        (n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨
         n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59) ∨
        (n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨
         n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76) := by omega
    rcases hcases with h | h | h | h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem option_length_ok_spec (code : U8) (len : Usize) :
    dhcp.option_length_ok code len =
      ok (match Dhcp.kindOf (ofW code) with
        | some k => k.lengthOk len.val
        | none => true) := by
  unfold dhcp.option_length_ok
  rw [option_kind_eq code, bind_ok]
  have hrel := kindExpected_rel code
  generalize hko : Dhcp.kindOf (ofW code) = ko at hrel ⊢
  cases hk : kindExpected code.val with
  | Undefined =>
    rw [hk] at hrel; rw [hrel]
  | SubnetMask | Addr =>
    rw [hk] at hrel; rw [hrel]
    simp only [Dhcp.Kind.lengthOk, Result.ok.injEq]
    rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
  | Word =>
    rw [hk] at hrel
    rcases hrel with rfl | rfl | rfl <;>
      (simp only [Dhcp.Kind.lengthOk, Result.ok.injEq]; rw [Bool.eq_iff_iff]; simp [usize_eq_iff])
  | Addrs m =>
    rw [hk] at hrel; rw [hrel]
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok,
      Dhcp.Kind.lengthOk, Result.ok.injEq]
    rfl
  | Pairs | StaticRoutes =>
    rw [hk] at hrel; rw [hrel]
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok,
      Dhcp.Kind.lengthOk, Result.ok.injEq]
    rfl
  | U16Min lo =>
    rw [hk] at hrel; rw [hrel]
    simp only [Dhcp.Kind.lengthOk, Result.ok.injEq]
    rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
  | U8Min lo =>
    rw [hk] at hrel; rw [hrel]
    simp only [Dhcp.Kind.lengthOk, Result.ok.injEq]
    rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
  | Flag | MessageType | Overload | NodeType =>
    rw [hk] at hrel; rw [hrel]
    simp only [Dhcp.Kind.lengthOk, Result.ok.injEq]
    rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
  | Text nvt =>
    rw [hk] at hrel; rw [hrel]
    simp only [Dhcp.Kind.lengthOk, Result.ok.injEq]; rfl
  | Opaque m =>
    rw [hk] at hrel; rw [hrel]
    simp only [Dhcp.Kind.lengthOk, Result.ok.injEq]; rfl
  | Plateau =>
    rw [hk] at hrel; rw [hrel]
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok,
      Dhcp.Kind.lengthOk, Result.ok.injEq]
    rfl
  | ClientId | Codes | HostName | NetbiosScope =>
    rw [hk] at hrel; rw [hrel]
    simp only [Dhcp.Kind.lengthOk, Result.ok.injEq]; rfl

/-! ## Helper loop proofs for `option_valid` -/

private theorem drop_take_cons {α : Type _} (l : List α) (i n : Nat)
    (hi : i < n) (hn : n ≤ l.length) :
    (l.take n).drop i = l[i]'(by omega) :: (l.take n).drop (i + 1) := by
  have hlen : i < (l.take n).length := by rw [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlen]
  congr 1
  exact List.getElem_take

private theorem host_char_spec (x : U8) :
    dhcp.host_char x =
      ok (Dhcp.isLetter (ofW x) || Dhcp.isDigit (ofW x) ||
        (ofW x == 45) || (ofW x == 46)) := by
  unfold dhcp.host_char Dhcp.isLetter Dhcp.isDigit
  have htoNat : (ofW x).toNat = x.val := rfl
  rw [htoNat, uint8_beq_decide x 45, uint8_beq_decide x 46]
  have h45 : (x = 45#u8) ↔ x.val = 45 := by rw [DhcpArea.u8_eq_iff]; rfl
  have h46 : (x = 46#u8) ↔ x.val = 46 := by rw [DhcpArea.u8_eq_iff]; rfl
  have hlt48 : (x < 48#u8) ↔ x.val < 48 := by change x.val < (48#u8).val ↔ _; rfl
  have hle57 : (x <= 57#u8) ↔ x.val ≤ 57 := by change x.val ≤ (57#u8).val ↔ _; rfl
  have hlt65 : (x < 65#u8) ↔ x.val < 65 := by change x.val < (65#u8).val ↔ _; rfl
  have hle90 : (x <= 90#u8) ↔ x.val ≤ 90 := by change x.val ≤ (90#u8).val ↔ _; rfl
  have hlt97 : (x < 97#u8) ↔ x.val < 97 := by change x.val < (97#u8).val ↔ _; rfl
  have hle122 : (x <= 122#u8) ↔ x.val ≤ 122 := by change x.val ≤ (122#u8).val ↔ _; rfl
  by_cases c45 : x = 45#u8
  · simp [c45]
  by_cases c46 : x = 46#u8
  · simp [c46]
  by_cases c48 : x < 48#u8
  · have := hlt48.mp c48
    have n45 : x.val ≠ 45 := fun h => c45 (h45.mpr h)
    have n46 : x.val ≠ 46 := fun h => c46 (h46.mpr h)
    simp only [c45, c46, c48, ↓reduceIte, Result.ok.injEq]
    have h1 : ¬ (65 ≤ x.val) := by omega
    have h2 : ¬ (97 ≤ x.val) := by omega
    have h3 : ¬ (48 ≤ x.val) := by omega
    simp [h1, h2, h3, n45, n46]
  have ge48 : 48 ≤ x.val := by have := mt hlt48.mpr c48; omega
  by_cases c57 : x <= 57#u8
  · have := hle57.mp c57; simp [c45, c46, c48, c57, ge48, this]
  have gt57 : 57 < x.val := by have := mt hle57.mpr c57; omega
  by_cases c65 : x < 65#u8
  · have := hlt65.mp c65
    simp only [c45, c46, c48, c57, c65, ↓reduceIte, Result.ok.injEq]
    have h1 : ¬ (65 ≤ x.val) := by omega
    have h2 : ¬ (97 ≤ x.val) := by omega
    have h3 : ¬ (x.val ≤ 57) := by omega
    have h4 : x.val ≠ 45 := by omega
    have h5 : x.val ≠ 46 := by omega
    simp [h1, h2, h3, h4, h5]
  have ge65 : 65 ≤ x.val := by have := mt hlt65.mpr c65; omega
  by_cases c90 : x <= 90#u8
  · have := hle90.mp c90; simp [c45, c46, c48, c57, c65, c90, ge65, this]
  have gt90 : 90 < x.val := by have := mt hle90.mpr c90; omega
  by_cases c97 : x < 97#u8
  · have := hlt97.mp c97
    simp only [c45, c46, c48, c57, c65, c90, c97, ↓reduceIte, Result.ok.injEq]
    have h1 : ¬ (x.val ≤ 90) := by omega
    have h2 : ¬ (97 ≤ x.val) := by omega
    have h3 : ¬ (x.val ≤ 57) := by omega
    have h4 : x.val ≠ 45 := by omega
    have h5 : x.val ≠ 46 := by omega
    simp [h1, h2, h3, h4, h5]
  have ge97 : 97 ≤ x.val := by have := mt hlt97.mpr c97; omega
  simp only [c45, c46, c48, c57, c65, c90, c97, ↓reduceIte, Result.ok.injEq]
  have h1 : ¬ (x.val ≤ 90) := by omega
  have h3 : ¬ (x.val ≤ 57) := by omega
  have h4 : x.val ≠ 45 := by omega
  have h5 : x.val ≠ 46 := by omega
  by_cases c122 : x <= 122#u8
  · have := hle122.mp c122; simp [c122, ge97, this]
  · have gt122 : ¬ x.val ≤ 122 := fun h => c122 (hle122.mpr h)
    simp [c122, h1, gt122, h3, h4, h5]

private theorem host_chars_ok_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      dhcp.host_chars_ok_loop value n ok1 i =
        ok (ok1 && Dhcp.hostNameCharsOk (((value.val.take n.val).drop i.val).map ofW)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hk hi
    rw [dhcp.host_chars_ok_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le; rw [List.length_take]; omega
    simp [hdrop, Dhcp.hostNameCharsOk]
  | succ k ih =>
    intro ok1 i hk hi
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [dhcp.host_chars_ok_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok, host_char_spec, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok, ih _ i2 (by omega) (by omega), drop_take_cons value.val i.val n.val hlt hn]
    simp [Dhcp.hostNameCharsOk, hi2v', Bool.and_assoc]


namespace DhcpOptionKindInternal
theorem host_chars_ok_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    dhcp.host_chars_ok value n =
      ok (Dhcp.hostNameCharsOk ((value.val.take n.val).map ofW)) := by
  unfold dhcp.host_chars_ok
  have h := host_chars_ok_loop_spec value n hn n.val true 0#usize (by simp) (by simp)
  simpa using h


end DhcpOptionKindInternal
private theorem ascii_ok_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      dhcp.ascii_ok_loop value n ok1 i =
        ok (ok1 && (((value.val.take n.val).drop i.val).map ofW).all
          (fun x => 0 < x.toNat && x.toNat < 128)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hk hi
    rw [dhcp.ascii_ok_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le; rw [List.length_take]; omega
    simp [hdrop]
  | succ k ih =>
    intro ok1 i hk hi
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [dhcp.ascii_ok_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok, ih _ i2 (by omega) (by omega), drop_take_cons value.val i.val n.val hlt hn]
    simp only [hi2v', List.map_cons, List.all_cons, Bool.and_assoc]
    rfl


namespace DhcpOptionKindInternal
theorem ascii_ok_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    dhcp.ascii_ok value n =
      ok (((value.val.take n.val).map ofW).all (fun x => 0 < x.toNat && x.toNat < 128)) := by
  unfold dhcp.ascii_ok
  have h := ascii_ok_loop_spec value n hn n.val true 0#usize (by simp) (by simp)
  simpa using h


end DhcpOptionKindInternal
private theorem stripTrailingNul_append_zero (s : Dhcp.Bytes) :
    Dhcp.stripTrailingNul (s ++ [0]) = Dhcp.stripTrailingNul s := by
  simp [Dhcp.stripTrailingNul]

private theorem stripTrailingNul_append_nonzero (s : Dhcp.Bytes) (x : UInt8) (hx : x ≠ 0) :
    Dhcp.stripTrailingNul (s ++ [x]) = s ++ [x] := by
  have hne : (x == 0) = false := beq_false_of_ne hx
  simp [Dhcp.stripTrailingNul, hne]

private theorem stripped_len_loop_spec (value : Slice U8) :
    ∀ k (n i : Usize), value.val.length - i.val = k → i.val ≤ value.val.length →
      n.val ≤ i.val →
      (value.val.take n.val).map ofW = Dhcp.stripTrailingNul ((value.val.take i.val).map ofW) →
      ∃ res, dhcp.stripped_len_loop value n i = ok res ∧
        res.val ≤ value.val.length ∧
        (value.val.take res.val).map ofW = Dhcp.stripTrailingNul (wire value) := by
  intro k
  induction k with
  | zero =>
    intro n i hk hi hni hinv
    have heq : i.val = value.val.length := by omega
    rw [dhcp.stripped_len_loop]
    have hnot : ¬ (i < Slice.len value) := by change ¬ (i.val < value.val.length); omega
    simp only [hnot, ↓reduceIte]
    refine ⟨n, rfl, by omega, ?_⟩
    rw [hinv, heq, List.take_length]; rfl
  | succ k ih =>
    intro n i hk hi hni hinv
    have hlt : i.val < value.val.length := by omega
    have hlt_u : i < Slice.len value := hlt
    rw [dhcp.stripped_len_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i hlt, bind_ok]
    obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    have htake : (value.val.take i3.val).map ofW =
        (value.val.take i.val).map ofW ++ [ofW (value.val[i.val]'hlt)] := by
      rw [hi3v', List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton]
    cases hnz : ((value.val[i.val]'hlt) != 0#u8) with
    | true =>
      simp only [↓reduceIte, hi3, bind_ok]
      have hne0 : ofW (value.val[i.val]'hlt) ≠ 0 := by
        intro h
        have hval : (value.val[i.val]'hlt).val = 0 := congrArg UInt8.toNat h
        have heq0 : (value.val[i.val]'hlt) = 0#u8 := (DhcpArea.u8_eq_iff _ _).mpr hval
        simp [heq0] at hnz
      apply ih i3 i3 (by omega) (by omega) (by omega)
      rw [htake, stripTrailingNul_append_nonzero _ _ hne0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi3]
      have h0 : ofW (value.val[i.val]'hlt) = 0 := by
        have heq0 : (value.val[i.val]'hlt) = 0#u8 := by simpa using hnz
        exact UInt8.ext (by rw [heq0]; rfl)
      apply ih n i3 (by omega) (by omega) (by omega)
      rw [htake, h0, stripTrailingNul_append_zero, hinv]


namespace DhcpOptionKindInternal
theorem stripped_len_spec (value : Slice U8) :
    ∃ n, dhcp.stripped_len value = ok n ∧
      n.val ≤ value.val.length ∧
      (value.val.take n.val).map ofW = Dhcp.stripTrailingNul (wire value) := by
  unfold dhcp.stripped_len
  exact stripped_len_loop_spec value value.val.length 0#usize 0#usize
    (by simp) (by simp) (by simp) (by simp [Dhcp.stripTrailingNul])


end DhcpOptionKindInternal
private theorem netbios_ok_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (label : Usize) (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      label.val ≤ i.val →
      ∃ lbl ok2, dhcp.netbios_ok_loop value n label ok1 i = ok (lbl, ok2) ∧
        (lbl.val, ok2) = (((value.val.take n.val).drop i.val).map ofW).foldl
          (fun (st : Nat × Bool) c =>
            if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63) else (st.1 + 1, st.2))
          (label.val, ok1) := by
  intro k
  induction k with
  | zero =>
    intro label ok1 i hk hi hlbl
    rw [dhcp.netbios_ok_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le; rw [List.length_take]; omega
    exact ⟨label, ok1, rfl, by simp [hdrop]⟩
  | succ k ih =>
    intro label ok1 i hk hi hlbl
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [dhcp.netbios_ok_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [drop_take_cons value.val i.val n.val hlt hn, List.map_cons, List.foldl_cons]
    have h46 : (value.val[i.val] = 46#u8) ↔ (ofW value.val[i.val] == 46) = true := by
      simp only [beq_iff_eq, UInt8.ext_iff, DhcpArea.u8_eq_iff]; rfl
    by_cases hdot : value.val[i.val] = 46#u8
    · simp only [hdot, ↓reduceIte, bind_ok, hi2]
      have hgt0 : decide (label > 0#usize) = decide (0 < label.val) := by
        change decide ((0#usize).val < label.val) = _; rfl
      have hle63 : decide (label <= 63#usize) = decide (label.val ≤ 63) := by
        change decide (label.val ≤ (63#usize).val) = _; rfl
      obtain ⟨lbl, ok2, hres, hfold⟩ :=
        ih 0#usize (ok1 && (decide (label > 0#usize) && decide (label <= 63#usize))) i2
          (by omega) (by omega) (by simp)
      refine ⟨lbl, ok2, hres, ?_⟩
      have h46e : ofW 46#u8 = 46 := rfl
      simpa [hi2v', hgt0, hle63, h46e, Bool.and_assoc] using hfold
    · have hdot' : (ofW value.val[i.val] == 46) = false := by
        cases h : (ofW value.val[i.val] == 46)
        · rfl
        · exact absurd (h46.mpr h) hdot
      simp only [hdot, hdot', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨label2, hlbl2, hlbl2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := label) (y := 1#usize) (by scalar_tac))
      have hlbl2v' : label2.val = label.val + 1 := by simpa using hlbl2v
      simp only [hlbl2, bind_ok, hi2]
      obtain ⟨lbl, ok2, hres, hfold⟩ :=
        ih label2 ok1 i2 (by omega) (by omega) (by omega)
      refine ⟨lbl, ok2, hres, ?_⟩
      simpa [hi2v', hlbl2v'] using hfold


namespace DhcpOptionKindInternal
theorem netbios_ok_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) (hroom : n.val + 35 ≤ Usize.max) :
    dhcp.netbios_ok value n =
      ok (Dhcp.netbiosScopeOk ((value.val.take n.val).map ofW)) := by
  unfold dhcp.netbios_ok Dhcp.netbiosScopeOk
  rw [host_chars_ok_spec value n hn, bind_ok]
  cases hhc : Dhcp.hostNameCharsOk ((value.val.take n.val).map ofW) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    obtain ⟨lbl, ok1, hloop, hfold⟩ :=
      netbios_ok_loop_spec value n hn n.val 0#usize true 0#usize (by simp) (by simp) (by simp)
    rw [hloop, bind_ok]
    have h0val : (0#usize).val = 0 := rfl
    rw [h0val, List.drop_zero] at hfold
    have hfold1 := congrArg Prod.fst hfold
    have hfold2 := congrArg Prod.snd hfold
    rw [← hfold1, ← hfold2]
    change (if ok1 = true then
        if lbl > 63#usize then ok false
        else if n = 0#usize then ok true
        else do
          let i ← n - 1#usize
          let i1 ← Slice.index_usize value i
          let dot ← if i1 = 46#u8 then ok 1#usize else ok 0#usize
          let i2 ← n + 35#usize
          let i3 ← i2 - dot
          ok (decide (i3 ≤ 255#usize))
      else ok false) = _
    cases ok1 with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      have hgt63 : (lbl > 63#usize) ↔ 63 < lbl.val := by
        change (63#usize).val < lbl.val ↔ _; rfl
      by_cases h63 : lbl > 63#usize
      · have hv := hgt63.mp h63
        have hnot : ¬ (lbl.val ≤ 63) := by omega
        simp [h63, hnot]
      · have hle63 : lbl.val ≤ 63 := by have := mt hgt63.mpr h63; omega
        simp only [h63, hle63, ↓reduceIte, decide_true, Bool.true_and]
        have hlen : ((value.val.take n.val).map ofW).length = n.val := by
          simp [List.length_take, Nat.min_eq_left hn]
        by_cases hn0 : n = 0#usize
        · simp [hn0]
        · have hnpos : 0 < n.val := by
            have : n.val ≠ 0 := fun h => hn0 ((usize_eq_iff _ _).mpr h)
            omega
          simp only [hn0, ↓reduceIte]
          have hne_empty : ((value.val.take n.val).map ofW).isEmpty = false := by
            cases h : (value.val.take n.val).map ofW with
            | nil => rw [h] at hlen; simp at hlen; omega
            | cons _ _ => rfl
          rw [hne_empty, Bool.false_or]
          obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
            (Usize.sub_spec (x := n) (y := 1#usize) (by change 1 ≤ n.val; omega))
          have hiv' : i.val = n.val - 1 := by
            have h1 := hiv.1; change i.val = n.val - 1 at h1; exact h1
          rw [hi, bind_ok, DhcpArea.idx value i (by omega), bind_ok]
          have hlast : ((value.val.take n.val).map ofW).getLast? =
              some (ofW value.val[i.val]) := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [hlen]; omega)]
            simp [List.getElem_map, List.getElem_take, hiv', Nat.min_eq_left hn]
          rw [hlast]
          obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
            (Usize.add_spec (x := n) (y := 35#usize) (by change n.val + 35 ≤ Usize.max; omega))
          have hi2v' : i2.val = n.val + 35 := by change i2.val = n.val + 35 at hi2v; exact hi2v
          have h46 : (value.val[i.val] = 46#u8) ↔ (ofW value.val[i.val] == 46) = true := by
            simp only [beq_iff_eq, UInt8.ext_iff, DhcpArea.u8_eq_iff]; rfl
          have hopt_beq : (some (ofW value.val[i.val]) == some 46) =
              (ofW value.val[i.val] == 46) := rfl
          rw [hopt_beq]
          by_cases hdot : value.val[i.val] = 46#u8
          · rw [h46.mp hdot]
            simp only [hdot, ↓reduceIte, bind_ok, hi2]
            obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := i2) (y := 1#usize) (by change 1 ≤ i2.val; omega))
            have hi3v' : i3.val = n.val + 35 - 1 := by
              have h1 := hi3v.1; change i3.val = i2.val - 1 at h1; omega
            rw [hi3, bind_ok, Result.ok.injEq, hlen]
            change decide (i3.val ≤ (255#usize).val) = decide (n.val + 35 - 1 ≤ 255)
            rw [hi3v']; rfl
          · have hdot' : (ofW value.val[i.val] == 46) = false := by
              cases h : (ofW value.val[i.val] == 46)
              · rfl
              · exact absurd (h46.mpr h) hdot
            rw [hdot']
            simp only [hdot, Bool.false_eq_true, ↓reduceIte, bind_ok, hi2]
            obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := i2) (y := 0#usize) (by change 0 ≤ i2.val; omega))
            have hi3v' : i3.val = n.val + 35 := by
              have h1 := hi3v.1; change i3.val = i2.val - 0 at h1; omega
            rw [hi3, bind_ok, Result.ok.injEq, hlen]
            change decide (i3.val ≤ (255#usize).val) = decide (n.val + 35 - 0 ≤ 255)
            rw [hi3v']; rfl


end DhcpOptionKindInternal
private theorem be16_eq_w16 (value : Slice U8) (pos : Nat) (h : pos + 1 < value.val.length) :
    Dhcp.be16 (ofW value.val[pos]) (ofW value.val[pos + 1]) =
      UInt16.ofNat (w16 value.val pos) := by
  have hb := be16_wire value pos h
  rw [byteAt_wire value pos (by omega), byteAt_wire value (pos + 1) h] at hb
  exact hb

private theorem be32_eq_w32 (value : Slice U8) (pos : Nat) (h : pos + 3 < value.val.length) :
    Dhcp.be32 (ofW value.val[pos]) (ofW value.val[pos + 1])
      (ofW value.val[pos + 2]) (ofW value.val[pos + 3]) =
      UInt32.ofNat (w32 value.val pos) := by
  have hw := word32_wire value pos h
  unfold Dhcp.word32 at hw
  rw [byteAt_wire value pos (by omega), byteAt_wire value (pos + 1) (by omega),
    byteAt_wire value (pos + 2) (by omega), byteAt_wire value (pos + 3) h] at hw
  exact hw


namespace DhcpOptionKindInternal
theorem u16sOf_drop_step (value : Slice U8) (pos : Nat)
    (h : pos + 1 < value.val.length) :
    Dhcp.u16sOf ((value.val.drop pos).map ofW) =
      UInt16.ofNat (w16 value.val pos) ::
        Dhcp.u16sOf ((value.val.drop (pos + 2)).map ofW) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  simp only [List.map_cons, Dhcp.u16sOf]
  rw [be16_eq_w16 value pos h]


end DhcpOptionKindInternal
private theorem addrsOf_drop_cons (value : Slice U8) (pos : Nat)
    (h : pos + 3 < value.val.length) :
    Dhcp.addrsOf ((value.val.drop pos).map ofW) =
      UInt32.ofNat (w32 value.val pos) ::
        Dhcp.addrsOf ((value.val.drop (pos + 4)).map ofW) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  simp only [List.map_cons, Dhcp.addrsOf]
  rw [be32_eq_w32 value pos h]


namespace DhcpOptionKindInternal
theorem pairsOf_addrsOf_drop_cons (value : Slice U8) (pos : Nat)
    (h : pos + 7 < value.val.length) :
    Dhcp.pairsOf (Dhcp.addrsOf ((value.val.drop pos).map ofW)) =
      (UInt32.ofNat (w32 value.val pos), UInt32.ofNat (w32 value.val (pos + 4))) ::
        Dhcp.pairsOf (Dhcp.addrsOf ((value.val.drop (pos + 8)).map ofW)) := by
  rw [addrsOf_drop_cons value pos (by omega), addrsOf_drop_cons value (pos + 4) (by omega)]
  rfl


end DhcpOptionKindInternal

end DhcpOptionKind
