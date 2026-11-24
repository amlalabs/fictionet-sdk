import DhcpDecode

/-! # RFC 2132 option kind validation and NVT ASCII NUL-free check

Proves the option kind helpers of `protocols/dhcp/src/dhcp.rs` against the
DHCP protocol spec (`DhcpProtoSpec`):

* `is_nvt_text_option_spec`: matches `Dhcp.kindOf c = some (.text true)`.
* `option_length_ok_spec`: matches `(Dhcp.kindOf c).all (·.lengthOk len)`.
* `option_valid_spec`: matches `(Dhcp.kindOf c).all (fun k => (k.decode v).isSome)`.
* `legal_broadcast_spec`: matches `Dhcp.legalBroadcast`.
* `text_nul_free_spec`: matches `Dhcp.TextNulFree`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpRead DhcpDecode

namespace DhcpOptionKind

private theorem u32_lt (x : U32) : x.val < 2 ^ 32 := by
  have := x.hmax
  simpa [UScalarTy.numBits] using this

private theorem u32_ofNat_toNat (a : U32) : (UInt32.ofNat a.val).toNat = a.val := by
  simp [UInt32.toNat_ofNat']

private theorem u16_ofNat_toNat (a : U16) : (UInt16.ofNat a.val).toNat = a.val := by
  simp [UInt16.toNat_ofNat']

private theorem u32_eq_iff (a b : U32) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

private theorem usize_eq_iff (a b : Usize) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

private theorem uint8_beq_decide (x : U8) (k : UInt8) :
    (ofW x == k) = decide (x.val = k.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt8.ext_iff]
  rfl

private theorem uint8_bne_decide (x : U8) (k : UInt8) :
    (ofW x != k) = decide (x.val ≠ k.toNat) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, UInt8.ext_iff]
  rfl

/-! ## Option kind classification -/

/-- Pure mirror of `dhcp.option_kind` by code number. -/
private def kindExpected (c : Nat) : dhcp.OptionKind :=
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

private theorem option_kind_eq (code : U8) :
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

/-- Exact correspondence between `dhcp.OptionKind` and `Option Dhcp.Kind`. -/
private def kindRel (k : dhcp.OptionKind) (ok' : Option Dhcp.Kind) : Prop :=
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

private theorem kindExpected_rel (code : U8) :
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

private theorem host_chars_ok_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    dhcp.host_chars_ok value n =
      ok (Dhcp.hostNameCharsOk ((value.val.take n.val).map ofW)) := by
  unfold dhcp.host_chars_ok
  have h := host_chars_ok_loop_spec value n hn n.val true 0#usize (by simp) (by simp)
  simpa using h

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

private theorem ascii_ok_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    dhcp.ascii_ok value n =
      ok (((value.val.take n.val).map ofW).all (fun x => 0 < x.toNat && x.toNat < 128)) := by
  unfold dhcp.ascii_ok
  have h := ascii_ok_loop_spec value n hn n.val true 0#usize (by simp) (by simp)
  simpa using h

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

private theorem stripped_len_spec (value : Slice U8) :
    ∃ n, dhcp.stripped_len value = ok n ∧
      n.val ≤ value.val.length ∧
      (value.val.take n.val).map ofW = Dhcp.stripTrailingNul (wire value) := by
  unfold dhcp.stripped_len
  exact stripped_len_loop_spec value value.val.length 0#usize 0#usize
    (by simp) (by simp) (by simp) (by simp [Dhcp.stripTrailingNul])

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

private theorem netbios_ok_spec (value : Slice U8) (n : Usize)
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

private theorem u16sOf_drop_step (value : Slice U8) (pos : Nat)
    (h : pos + 1 < value.val.length) :
    Dhcp.u16sOf ((value.val.drop pos).map ofW) =
      UInt16.ofNat (w16 value.val pos) ::
        Dhcp.u16sOf ((value.val.drop (pos + 2)).map ofW) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  simp only [List.map_cons, Dhcp.u16sOf]
  rw [be16_eq_w16 value pos h]

private theorem addrsOf_drop_step4 (value : Slice U8) (pos : Nat)
    (h : pos + 3 < value.val.length) :
    Dhcp.addrsOf ((value.val.drop pos).map ofW) =
      UInt32.ofNat (w32 value.val pos) ::
        Dhcp.addrsOf ((value.val.drop (pos + 4)).map ofW) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  simp only [List.map_cons, Dhcp.addrsOf]
  rw [be32_eq_w32 value pos h]

private theorem pairsOf_addrsOf_drop_step8 (value : Slice U8) (pos : Nat)
    (h : pos + 7 < value.val.length) :
    Dhcp.pairsOf (Dhcp.addrsOf ((value.val.drop pos).map ofW)) =
      (UInt32.ofNat (w32 value.val pos), UInt32.ofNat (w32 value.val (pos + 4))) ::
        Dhcp.pairsOf (Dhcp.addrsOf ((value.val.drop (pos + 8)).map ofW)) := by
  rw [addrsOf_drop_step4 value pos (by omega), addrsOf_drop_step4 value (pos + 4) (by omega)]
  rfl

private theorem routes_ok_loop_spec (value : Slice U8)
    (hroom : value.val.length + 8 ≤ Usize.max) :
    ∀ k (ok1 : Bool) (pos : Usize), (value.val.length - pos.val) / 8 = k →
      pos.val ≤ value.val.length →
      dhcp.routes_ok_loop value ok1 pos =
        ok (ok1 && (Dhcp.pairsOf (Dhcp.addrsOf ((value.val.drop pos.val).map ofW))).all
          (fun p => p.1 != 0)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 pos hk hpos
    have hlt8 : value.val.length - pos.val < 8 := by omega
    rw [dhcp.routes_ok_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 8#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 8 := by simpa using hiv
    rw [hi, bind_ok]
    have hnot : ¬ (i <= Slice.len value) := by change ¬ (i.val ≤ value.val.length); omega
    simp only [hnot, ↓reduceIte]
    have hrem : ((value.val.drop pos.val).map ofW).length < 8 := by
      simp [List.length_drop]; omega
    have hnil : Dhcp.pairsOf (Dhcp.addrsOf ((value.val.drop pos.val).map ofW)) = [] := by
      generalize (value.val.drop pos.val).map ofW = l at hrem ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, t⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals (simp [Dhcp.addrsOf, Dhcp.pairsOf] at hrem ⊢; try omega)
    rw [hnil]; simp
  | succ k ih =>
    intro ok1 pos hk hpos
    have hge8 : pos.val + 8 ≤ value.val.length := by omega
    rw [dhcp.routes_ok_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 8#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 8 := by simpa using hiv
    rw [hi, bind_ok]
    have hle : i <= Slice.len value := by change i.val ≤ value.val.length; omega
    simp only [hle, ↓reduceIte]
    obtain ⟨w, hw, hwv⟩ := be32_spec value pos (by omega)
    rw [hw, bind_ok, ih _ i (by omega) (by omega), pairsOf_addrsOf_drop_step8 value pos.val (by omega)]
    have hne : (w != 0#u32) = (UInt32.ofNat (w32 value.val pos.val) != 0) := by
      rw [← hwv, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
      rfl
    simp [hiv', hne, Bool.and_assoc]

private theorem routes_ok_spec (value : Slice U8) (hroom : value.val.length + 8 ≤ Usize.max) :
    dhcp.routes_ok value =
      ok ((Dhcp.pairsOf (Dhcp.addrsOf (wire value))).all (fun p => p.1 != 0)) := by
  unfold dhcp.routes_ok
  have h := routes_ok_loop_spec value hroom (value.val.length / 8) true 0#usize (by simp) (by simp)
  simpa [wire] using h

private def plateauTail (prev : Nat) : List UInt16 → Bool
  | [] => true
  | x :: rest => decide (68 ≤ x.toNat) && decide (prev ≤ x.toNat) && plateauTail x.toNat rest

private theorem plateauTail_zero (l : List UInt16) :
    plateauTail 0 l = (l.all (fun x => 68 ≤ x.toNat) && Dhcp.sortedNondecreasing l) := by
  cases l with
  | nil => rfl
  | cons x rest =>
    suffices h : ∀ (a : UInt16) (xs : List UInt16),
        plateauTail a.toNat xs =
          (xs.all (fun y => 68 ≤ y.toNat) && Dhcp.sortedNondecreasing (a :: xs)) by
      simp [plateauTail, h, Bool.and_assoc]
    intro a xs
    induction xs generalizing a with
    | nil => simp [plateauTail, Dhcp.sortedNondecreasing]
    | cons y ys ih =>
      simp only [plateauTail, List.all_cons, Dhcp.sortedNondecreasing, ih y]
      cases decide (68 ≤ y.toNat) <;> cases decide (a.toNat ≤ y.toNat) <;> simp

private theorem plateau_ok_loop_spec (value : Slice U8)
    (hroom : value.val.length + 2 ≤ Usize.max) :
    ∀ k (ok1 : Bool) (prev : U16) (pos : Usize), (value.val.length - pos.val) / 2 = k →
      pos.val ≤ value.val.length →
      dhcp.plateau_ok_loop value ok1 prev pos =
        ok (ok1 && plateauTail prev.val (Dhcp.u16sOf ((value.val.drop pos.val).map ofW))) := by
  intro k
  induction k with
  | zero =>
    intro ok1 prev pos hk hpos
    have hlt2 : value.val.length - pos.val < 2 := by omega
    rw [dhcp.plateau_ok_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 2 := by simpa using hiv
    rw [hi, bind_ok]
    have hnot : ¬ (i <= Slice.len value) := by change ¬ (i.val ≤ value.val.length); omega
    simp only [hnot, ↓reduceIte]
    have hrem : ((value.val.drop pos.val).map ofW).length < 2 := by
      simp [List.length_drop]; omega
    have hnil : Dhcp.u16sOf ((value.val.drop pos.val).map ofW) = [] := by
      generalize (value.val.drop pos.val).map ofW = l at hrem ⊢
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [Dhcp.u16sOf] at hrem ⊢
    rw [hnil]; simp [plateauTail]
  | succ k ih =>
    intro ok1 prev pos hk hpos
    have hge2 : pos.val + 2 ≤ value.val.length := by omega
    rw [dhcp.plateau_ok_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 2 := by simpa using hiv
    rw [hi, bind_ok]
    have hle : i <= Slice.len value := by change i.val ≤ value.val.length; omega
    simp only [hle, ↓reduceIte]
    obtain ⟨sz, hsz, hszv⟩ := be16_spec value pos (by omega)
    rw [hsz, bind_ok, ih _ sz i (by omega) (by omega), u16sOf_drop_step value pos.val (by omega)]
    have hszNat : (UInt16.ofNat (w16 value.val pos.val)).toNat = sz.val := by
      rw [← hszv]; exact u16_ofNat_toNat sz
    simp [plateauTail, hiv', hszNat, Bool.and_assoc]

private theorem plateau_ok_spec (value : Slice U8) (hroom : value.val.length + 2 ≤ Usize.max) :
    dhcp.plateau_ok value =
      ok ((Dhcp.u16sOf (wire value)).all (fun x => 68 ≤ x.toNat) &&
        Dhcp.sortedNondecreasing (Dhcp.u16sOf (wire value))) := by
  unfold dhcp.plateau_ok
  have h := plateau_ok_loop_spec value hroom (value.val.length / 2) true 0#u16 0#usize
    (by simp) (by simp)
  simpa [plateauTail_zero, wire] using h

private theorem codes_ok_loop_spec (value : Slice U8) :
    ∀ k (ok1 : Bool) (i : Usize), value.val.length - i.val = k → i.val ≤ value.val.length →
      dhcp.codes_ok_loop value ok1 i =
        ok (ok1 && ((value.val.drop i.val).map ofW).all (fun x => x != 0 && x != 255)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hk hi
    rw [dhcp.codes_ok_loop]
    have hnot : ¬ (i < Slice.len value) := by change ¬ (i.val < value.val.length); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : value.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [hdrop]
  | succ k ih =>
    intro ok1 i hk hi
    have hlt : i.val < value.val.length := by omega
    have hlt_u : i < Slice.len value := hlt
    rw [dhcp.codes_ok_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i hlt, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok, ih _ i2 (by omega) (by omega), List.drop_eq_getElem_cons hlt]
    have h0 : ∀ b : U8, (b != 0#u8) = (ofW b != 0) := by
      intro b; rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, DhcpArea.u8_eq_iff, UInt8.ext_iff]; rfl
    have h255 : ∀ b : U8, (b != 255#u8) = (ofW b != 255) := by
      intro b; rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, DhcpArea.u8_eq_iff, UInt8.ext_iff]; rfl
    rw [List.map_cons, List.all_cons, hi2v', h0, h255, Bool.and_assoc]

private theorem codes_ok_spec (value : Slice U8) :
    dhcp.codes_ok value =
      ok ((wire value).all (fun x => x != 0 && x != 255)) := by
  unfold dhcp.codes_ok
  have h := codes_ok_loop_spec value value.val.length true 0#usize (by simp) (by simp)
  simpa [wire] using h

private theorem subnet_mask_ok_spec (value : Slice U8) (h4 : value.val.length = 4) :
    dhcp.subnet_mask_ok value =
      ok (let w := Dhcp.word32 (wire value) 0
          let inv := ~~~w
          w != 0 && (inv &&& (inv + 1)) == 0) := by
  unfold dhcp.subnet_mask_ok
  obtain ⟨w, hw, hwv⟩ := be32_spec value 0#usize (by simp; omega)
  rw [hw, bind_ok]
  have hw_eq : (⟨w.bv⟩ : UInt32) = Dhcp.word32 (wire value) 0 := by
    rw [word32_wire value 0 (by omega)]
    apply UInt32.toNat.inj
    have hlt := u32_lt w
    simp only [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat']
    have hwv0 : w.val = w32 value.val 0 := hwv
    change w.val = w32 value.val 0 % 2 ^ 32
    rw [← hwv0, Nat.mod_eq_of_lt hlt]
  rw [← hw_eq]
  by_cases h0 : w = 0#u32
  · subst h0
    simp
  · simp only [h0, ↓reduceIte, lift, bind_ok]
    have hne : w.val ≠ 0 := fun h => h0 ((u32_eq_iff _ _).mpr h)
    have hne_u : ((⟨w.bv⟩ : UInt32) != 0) = true := by
      rw [bne_iff_ne]; intro heq
      exact hne (congrArg UInt32.toNat heq)
    have hinv_lt : (~~~w).val < U32.max := by
      have hlt := u32_lt (~~~w)
      have hnotmax : (~~~w).val ≠ 2 ^ 32 - 1 := by
        intro hmax
        have heq_all : (~~~w).bv = BitVec.allOnes 32 := by
          apply BitVec.eq_of_toNat_eq
          show (~~~w).val = (BitVec.allOnes 32).toNat
          rw [hmax]; decide
        have hw0 : w.bv = 0#32 := by
          have := congrArg (~~~ ·) heq_all
          simpa using this
        exact hne (by show w.bv.toNat = 0; rw [hw0]; rfl)
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      omega
    obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
      (U32.add_spec (x := ~~~w) (y := 1#u32) (by scalar_tac))
    rw [hs, bind_ok, Result.ok.injEq, hne_u, Bool.true_and]
    have hs_bv : s.bv = (~~~(⟨w.bv⟩ : UInt32) + 1).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show s.val = ((~~~(⟨w.bv⟩ : UInt32) + 1).toBitVec).toNat
      have : (~~~(⟨w.bv⟩ : UInt32)).toNat = (~~~w).val := rfl
      have hadd : (~~~(⟨w.bv⟩ : UInt32) + 1).toNat = ((~~~w).val + 1) % 2 ^ 32 := by
        change ((~~~(⟨w.bv⟩ : UInt32)).toNat + 1) % 2 ^ 32 = _
        rw [this]
      have hlt2 : (~~~w).val + 1 < 2 ^ 32 := by
        have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
        omega
      change s.val = (~~~(⟨w.bv⟩ : UInt32) + 1).toNat
      rw [hadd, Nat.mod_eq_of_lt hlt2]
      simpa using hsv
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro h
      apply UInt32.eq_of_toBitVec_eq
      have h1 : (~~~w &&& s).bv = 0#32 := congrArg UScalar.bv h
      simpa [hs_bv] using h1
    · intro h
      apply UScalar.eq_of_val_eq
      have h1 : (~~~(⟨w.bv⟩ : UInt32) &&& (~~~(⟨w.bv⟩ : UInt32) + 1)).toNat = 0 :=
        congrArg UInt32.toNat h
      have h2 : (~~~w &&& s).val = (~~~(⟨w.bv⟩ : UInt32) &&& (~~~(⟨w.bv⟩ : UInt32) + 1)).toNat := by
        have hand : (~~~w &&& s).val = (~~~w).val &&& s.val := BitVec.toNat_and (~~~w).bv s.bv
        rw [hand, UInt32.toNat_and]
        congr 1
        exact congrArg BitVec.toNat hs_bv
      exact h2.trans h1

/-! ## `option_defined` -/

/-- `option_defined`: RFC 2132 gives option `code` a rule (`Dhcp.kindOf`). -/
theorem option_defined_spec (code : U8) :
    dhcp.option_defined code = ok (Dhcp.kindOf (ofW code)).isSome := by
  have hrel := kindExpected_rel code
  unfold dhcp.option_defined
  rw [option_kind_eq code, bind_ok]
  generalize kindExpected code.val = k at hrel
  generalize Dhcp.kindOf (ofW code) = o at hrel
  cases k <;> simp only [kindRel] at hrel <;>
    first
      | (subst hrel; simp)
      | (rcases hrel with rfl | rfl | rfl <;> simp)

/-! ## `option_valid` against `Dhcp.Kind.decode` -/

theorem option_valid_spec (code : U8) (value : Slice U8)
    (hroom : value.val.length + 35 ≤ Usize.max) :
    dhcp.option_valid code value =
      ok (match Dhcp.kindOf (ofW code) with
        | some k => (k.decode (wire value)).isSome
        | none => true) := by
  unfold dhcp.option_valid
  dsimp only
  rw [option_length_ok_spec code (Slice.len value), bind_ok]
  have hlen : (wire value).length = value.val.length := wire_length value
  have hslen : (Slice.len value).val = value.val.length := rfl
  rw [hslen]
  cases hko : Dhcp.kindOf (ofW code) with
  | none =>
    simp only [↓reduceIte]
    rw [option_kind_eq code, bind_ok]
    have hrel := kindExpected_rel code
    rw [hko] at hrel
    generalize kindExpected code.val = kv at hrel ⊢
    cases kv <;> simp [kindRel] at hrel
    rfl
  | some k =>
    cases hok : k.lengthOk value.val.length with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Dhcp.Kind.decode, hlen, hok, Bool.not_false,
        Option.isSome_none]
    | true =>
      simp only [↓reduceIte, Dhcp.Kind.decode, hlen, hok, Bool.not_true, Bool.false_eq_true]
      rw [option_kind_eq code, bind_ok]
      have hrel := kindExpected_rel code
      rw [hko] at hrel
      cases hk : kindExpected code.val with
      | Undefined => rw [hk] at hrel; simp [kindRel] at hrel
      | SubnetMask =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h4 : value.val.length = 4 := by simpa [Dhcp.Kind.lengthOk] using hok
        rw [subnet_mask_ok_spec value h4]
        simp only [Result.ok.injEq]
        split <;> simp_all
      | Addr =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel; rfl
      | Addrs m =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel; rfl
      | Pairs =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel; rfl
      | StaticRoutes =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h8 : 8 ≤ value.val.length ∧ value.val.length % 8 = 0 := by
          simpa [Dhcp.Kind.lengthOk] using hok
        rw [routes_ok_spec value (by omega)]
        simp only [Result.ok.injEq]
        cases (Dhcp.pairsOf (Dhcp.addrsOf (wire value))).all (fun p => p.1 != 0) <;> simp
      | Word =>
        rw [hk] at hrel
        rcases hrel with h | h | h <;> (simp only [Option.some.injEq] at h; subst h; rfl)
      | U16Min lo =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h2 : value.val.length = 2 := by simpa [Dhcp.Kind.lengthOk] using hok
        obtain ⟨x, hx, hxv⟩ := be16_spec value 0#usize (by simp; omega)
        rw [hx, bind_ok, Result.ok.injEq]
        have hxv0 : x.val = w16 value.val 0 := hxv
        have hbe : Dhcp.be16 (Dhcp.byteAt (wire value) 0) (Dhcp.byteAt (wire value) 1) =
            UInt16.ofNat x.val := by
          rw [be16_wire value 0 (by omega), hxv0]
        rw [hbe, u16_ofNat_toNat]
        by_cases hge : lo.val ≤ x.val
        · have : x >= lo := hge; simp [this, hge]
        · have : ¬ (x >= lo) := hge; simp [this, hge]
      | U8Min lo =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h1 : value.val.length = 1 := by simpa [Dhcp.Kind.lengthOk] using hok
        rw [DhcpArea.idx value 0#usize (by simp; omega), bind_ok, Result.ok.injEq]
        have h0v : (0#usize).val = 0 := rfl
        have hb0 : (Dhcp.byteAt (wire value) 0).toNat = (value.val[0]'(by omega)).val := by
          rw [byteAt_wire value 0 (by omega)]; rfl
        rw [hb0]
        simp only [h0v]
        by_cases hge : lo.val ≤ (value.val[0]'(by omega)).val
        · have : value.val[0] >= lo := hge; simp [this, hge]
        · have : ¬ (value.val[0] >= lo) := hge; simp [this, hge]
      | Flag =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h1 : value.val.length = 1 := by simpa [Dhcp.Kind.lengthOk] using hok
        rw [DhcpArea.idx value 0#usize (by simp; omega), bind_ok, Result.ok.injEq]
        have h0v : (0#usize).val = 0 := rfl
        have hb0 : (Dhcp.byteAt (wire value) 0).toNat = (value.val[0]'(by omega)).val := by
          rw [byteAt_wire value 0 (by omega)]; rfl
        rw [hb0]
        simp only [h0v]
        have hle : decide (value.val[0] <= 1#u8) = decide ((value.val[0]'(by omega)).val ≤ 1) := rfl
        rw [hle]
        generalize (value.val[0]'(by omega)).val = v
        rcases v with _ | _ | v <;> simp
      | Text nvt =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        obtain ⟨s, hs, hle, hst⟩ := stripped_len_spec value
        rw [hs, bind_ok, ← hst]
        have hsl : ((value.val.take s.val).map ofW).length = s.val := by
          simp [List.length_take, Nat.min_eq_left hle]
        by_cases hs0 : s = 0#usize
        · simp [hs0]
        · have hspos : 0 < s.val := by
            have : s.val ≠ 0 := fun h => hs0 ((usize_eq_iff _ _).mpr h); omega
          have hne : ((value.val.take s.val).map ofW).isEmpty = false := by
            cases h : (value.val.take s.val).map ofW with
            | nil => rw [h] at hsl; simp at hsl; omega
            | cons _ _ => rfl
          simp only [hs0, hne, ↓reduceIte]
          cases nvt with
          | false => simp
          | true =>
            simp only [↓reduceIte, Bool.true_and]
            rw [ascii_ok_spec value s hle, Result.ok.injEq]
            cases (((value.val.take s.val).map ofW).all (fun x => 0 < x.toNat && x.toNat < 128)) <;>
              simp
      | Opaque m =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel; rfl
      | Plateau =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h2 : 2 ≤ value.val.length ∧ value.val.length % 2 = 0 := by
          simpa [Dhcp.Kind.lengthOk] using hok
        rw [plateau_ok_spec value (by omega), Result.ok.injEq]
        split <;> simp_all
      | MessageType =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h1 : value.val.length = 1 := by simpa [Dhcp.Kind.lengthOk] using hok
        rw [DhcpArea.idx value 0#usize (by simp; omega), bind_ok]
        have h0v : (0#usize).val = 0 := rfl
        have hb0 : (Dhcp.byteAt (wire value) 0).toNat = (value.val[0]'(by omega)).val := by
          rw [byteAt_wire value 0 (by omega)]; rfl
        rw [hb0]
        simp only [h0v]
        have hge1 : (1#u8 <= value.val[0]) ↔ 1 ≤ (value.val[0]'(by omega)).val := by
          change 1 ≤ _ ↔ _; rfl
        have hle8 : (value.val[0] <= 8#u8) ↔ (value.val[0]'(by omega)).val ≤ 8 := by
          change _ ≤ 8 ↔ _; rfl
        by_cases c1 : 1#u8 <= value.val[0]
        · by_cases c8 : value.val[0] <= 8#u8
          · simp only [c1, c8, ↓reduceIte, Result.ok.injEq]
            have h1' := hge1.mp c1; have h8' := hle8.mp c8
            generalize (value.val[0]'(by omega)).val = v at h1' h8' ⊢
            have : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · simp only [c1, c8, ↓reduceIte, Result.ok.injEq]
            have hgt8 : 8 < (value.val[0]'(by omega)).val := by have := mt hle8.mpr c8; omega
            generalize (value.val[0]'(by omega)).val = v at hgt8 ⊢
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hgt8
            simp [Dhcp.MessageType.ofCode]
        · simp only [c1, ↓reduceIte, Result.ok.injEq]
          have h0 : (value.val[0]'(by omega)).val = 0 := by have := mt hge1.mpr c1; omega
          rw [h0]; rfl
      | Overload =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h1 : value.val.length = 1 := by simpa [Dhcp.Kind.lengthOk] using hok
        rw [DhcpArea.idx value 0#usize (by simp; omega), bind_ok]
        have h0v : (0#usize).val = 0 := rfl
        have hb0 : (Dhcp.byteAt (wire value) 0).toNat = (value.val[0]'(by omega)).val := by
          rw [byteAt_wire value 0 (by omega)]; rfl
        rw [hb0]
        simp only [h0v]
        have hge1 : (1#u8 <= value.val[0]) ↔ 1 ≤ (value.val[0]'(by omega)).val := by
          change 1 ≤ _ ↔ _; rfl
        have hle3 : (value.val[0] <= 3#u8) ↔ (value.val[0]'(by omega)).val ≤ 3 := by
          change _ ≤ 3 ↔ _; rfl
        by_cases c1 : 1#u8 <= value.val[0]
        · by_cases c3 : value.val[0] <= 3#u8
          · simp only [c1, c3, ↓reduceIte, Result.ok.injEq]
            have h1' := hge1.mp c1; have h3' := hle3.mp c3
            generalize (value.val[0]'(by omega)).val = v at h1' h3' ⊢
            have : v = 1 ∨ v = 2 ∨ v = 3 := by omega
            rcases this with rfl | rfl | rfl <;> rfl
          · simp only [c1, c3, ↓reduceIte, Result.ok.injEq]
            have hgt3 : 3 < (value.val[0]'(by omega)).val := by have := mt hle3.mpr c3; omega
            generalize (value.val[0]'(by omega)).val = v at hgt3 ⊢
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hgt3
            simp
        · simp only [c1, ↓reduceIte, Result.ok.injEq]
          have h0 : (value.val[0]'(by omega)).val = 0 := by have := mt hge1.mpr c1; omega
          rw [h0]; rfl
      | NodeType =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        have h1 : value.val.length = 1 := by simpa [Dhcp.Kind.lengthOk] using hok
        rw [DhcpArea.idx value 0#usize (by simp; omega), bind_ok]
        have h0v : (0#usize).val = 0 := rfl
        have hb0 : (Dhcp.byteAt (wire value) 0).toNat = (value.val[0]'(by omega)).val := by
          rw [byteAt_wire value 0 (by omega)]; rfl
        rw [hb0]
        simp only [h0v]
        generalize value.val[0]'(by omega) = b
        by_cases h1b : b = 1#u8
        · subst h1b; rfl
        by_cases h2b : b = 2#u8
        · subst h2b; rfl
        by_cases h4b : b = 4#u8
        · subst h4b; rfl
        by_cases h8b : b = 8#u8
        · subst h8b; rfl
        have hn1 : b.val ≠ 1 := fun h => h1b ((DhcpArea.u8_eq_iff _ _).mpr h)
        have hn2 : b.val ≠ 2 := fun h => h2b ((DhcpArea.u8_eq_iff _ _).mpr h)
        have hn4 : b.val ≠ 4 := fun h => h4b ((DhcpArea.u8_eq_iff _ _).mpr h)
        have hn8 : b.val ≠ 8 := fun h => h8b ((DhcpArea.u8_eq_iff _ _).mpr h)
        split
        · exact absurd rfl h1b
        · exact absurd rfl h2b
        · exact absurd rfl h4b
        · exact absurd rfl h8b
        · rw [Result.ok.injEq]
          split
          · omega
          · omega
          · omega
          · omega
          · rfl
      | ClientId =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel; rfl
      | Codes =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        rw [codes_ok_spec value, Result.ok.injEq]
        split <;> simp_all
      | HostName =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        obtain ⟨s, hs, hle, hst⟩ := stripped_len_spec value
        rw [hs, bind_ok, ← hst]
        have hsl : ((value.val.take s.val).map ofW).length = s.val := by
          simp [List.length_take, Nat.min_eq_left hle]
        by_cases hs0 : s = 0#usize
        · simp [hs0]
        · have hspos : 0 < s.val := by
            have : s.val ≠ 0 := fun h => hs0 ((usize_eq_iff _ _).mpr h); omega
          have hne : ((value.val.take s.val).map ofW).isEmpty = false := by
            cases h : (value.val.take s.val).map ofW with
            | nil => rw [h] at hsl; simp at hsl; omega
            | cons _ _ => rfl
          simp only [hs0, hne, ↓reduceIte, Bool.not_false, Bool.true_and]
          rw [host_chars_ok_spec value s hle, Result.ok.injEq]
          cases Dhcp.hostNameCharsOk ((value.val.take s.val).map ofW) <;> simp
      | NetbiosScope =>
        rw [hk] at hrel; simp only [kindRel, Option.some.injEq] at hrel; subst hrel
        dsimp only
        obtain ⟨s, hs, hle, hst⟩ := stripped_len_spec value
        rw [hs, bind_ok, ← hst, netbios_ok_spec value s hle (by omega), Result.ok.injEq]
        cases Dhcp.netbiosScopeOk ((value.val.take s.val).map ofW) <;> simp

/-! ## `host_address` and `legal_broadcast` -/

theorem host_address_spec (a : U32) :
    dhcp.host_address a = ok (Dhcp.hostAddress (UInt32.ofNat a.val)) := by
  unfold dhcp.host_address Dhcp.hostAddress
  obtain ⟨r24, hr24, hr24v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := a) (y := 24#i32) (by decide) (by decide))
  obtain ⟨r28, hr28, hr28v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := a) (y := 28#i32) (by decide) (by decide))
  rw [hr24, bind_ok, hr28, bind_ok, Result.ok.injEq]
  have h24v : r24.val = a.val / 2 ^ 24 := by
    have h1 : r24.val = a.val >>> 24 := hr24v.1
    rw [h1]; exact Nat.shiftRight_eq_div_pow _ _
  have h28v : r28.val = a.val / 2 ^ 28 := by
    have h1 : r28.val = a.val >>> 28 := hr28v.1
    rw [h1]; exact Nat.shiftRight_eq_div_pow _ _
  have hs24 : (UInt32.ofNat a.val >>> 24).toNat = a.val / 2 ^ 24 := by
    rw [UInt32.toNat_shiftRight, u32_ofNat_toNat]; exact Nat.shiftRight_eq_div_pow _ _
  have hs28 : (UInt32.ofNat a.val >>> 28).toNat = a.val / 2 ^ 28 := by
    rw [UInt32.toNat_shiftRight, u32_ofNat_toNat]; exact Nat.shiftRight_eq_div_pow _ _
  have hb0 : (r24 != 0#u32) = (UInt32.ofNat a.val >>> 24 != 0) := by
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, hs24, h24v]
    rfl
  have hb127 : (r24 != 127#u32) = (UInt32.ofNat a.val >>> 24 != 127) := by
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, hs24, h24v]
    rfl
  have hb14 : decide (r28 < 14#u32) = decide (UInt32.ofNat a.val >>> 28 < 14) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, UInt32.lt_iff_toNat_lt, hs28]
    change r28.val < 14 ↔ a.val / 2 ^ 28 < 14
    rw [h28v]
  rw [hb0, hb127, hb14]

private theorem u32_bv_eq (x : U32) : (UInt32.ofNat x.val).toBitVec = x.bv := by
  apply BitVec.eq_of_toNat_eq; exact u32_ofNat_toNat x

theorem legal_broadcast_spec (mask : Option U32) (addr : U32) :
    dhcp.legal_broadcast mask addr =
      ok (Dhcp.legalBroadcast (mask.map fun m => UInt32.ofNat m.val) (UInt32.ofNat addr.val)) := by
  unfold dhcp.legal_broadcast Dhcp.legalBroadcast
  have heq_ff : (addr = 4294967295#u32) ↔ (UInt32.ofNat addr.val == 0xFFFFFFFF) = true := by
    simp only [beq_iff_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]; rfl
  by_cases hff : addr = 4294967295#u32
  · rw [heq_ff.mp hff]; simp [hff]
  · have hff' : (UInt32.ofNat addr.val == 0xFFFFFFFF) = false := by
      cases h : (UInt32.ofNat addr.val == 0xFFFFFFFF)
      · rfl
      · exact absurd (heq_ff.mpr h) hff
    rw [hff', Bool.false_or]
    simp only [hff, ↓reduceIte, host_address_spec, bind_ok]
    cases Dhcp.hostAddress (UInt32.ofNat addr.val) with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_and]
      cases mask with
      | none =>
        simp only [Option.map_none, lift, bind_ok, Result.ok.injEq]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro h
          apply UInt32.eq_of_toBitVec_eq
          have h1 : (addr &&& 3#u32).bv = (3#u32).bv := congrArg UScalar.bv h
          simpa [u32_bv_eq] using h1
        · intro h
          apply UScalar.eq_of_val_eq
          have h1 : (UInt32.ofNat addr.val &&& 3).toBitVec = (3 : UInt32).toBitVec :=
            congrArg UInt32.toBitVec h
          simpa [u32_bv_eq] using congrArg BitVec.toNat h1
      | some sm =>
        simp only [Option.map_some, lift, bind_ok]
        have hhost_eq : (~~~(UInt32.ofNat sm.val)).toBitVec = (~~~sm).bv := by
          simp [u32_bv_eq]
        have hhost0 : (~~~sm = 0#u32) ↔ (~~~(UInt32.ofNat sm.val) != 0) = false := by
          simp only [bne_eq_false_iff_eq, u32_eq_iff, UInt32.ext_iff]
          constructor
          · intro h; show (~~~(UInt32.ofNat sm.val)).toBitVec.toNat = 0
            rw [hhost_eq]; exact h
          · intro h; show (~~~sm).bv.toNat = 0
            rw [← hhost_eq]; exact h
        by_cases hh0 : ~~~sm = 0#u32
        · rw [hhost0.mp hh0]; simp [hh0]
        · have hh0' : (~~~(UInt32.ofNat sm.val) != 0) = true := by
            cases h : (~~~(UInt32.ofNat sm.val) != 0)
            · exact absurd (hhost0.mpr h) hh0
            · rfl
          rw [hh0', Bool.true_and]
          simp only [hh0, ↓reduceIte]
          have hpos : 1 ≤ (~~~sm).val := by
            have : (~~~sm).val ≠ 0 := fun h => hh0 ((u32_eq_iff _ _).mpr h)
            omega
          obtain ⟨hm1, hhm1, hhm1v⟩ := Library.ok_of_spec
            (U32.sub_spec (x := ~~~sm) (y := 1#u32) (by scalar_tac))
          rw [hhm1, bind_ok, Result.ok.injEq]
          have hhm1_bv : hm1.bv = (~~~(UInt32.ofNat sm.val) - 1).toBitVec := by
            apply BitVec.eq_of_toNat_eq
            have h1 := hhm1v.1
            have hle1 : (1 : UInt32) ≤ ~~~(UInt32.ofNat sm.val) := by
              rw [UInt32.le_iff_toNat_le]
              show 1 ≤ (~~~(UInt32.ofNat sm.val)).toBitVec.toNat
              rw [hhost_eq]; exact hpos
            have hsub : (~~~(UInt32.ofNat sm.val) - 1).toNat = (~~~sm).val - 1 := by
              rw [UInt32.toNat_sub_of_le _ _ hle1]
              show (~~~(UInt32.ofNat sm.val)).toBitVec.toNat - 1 = (~~~sm).val - 1
              rw [hhost_eq]; rfl
            show hm1.val = (~~~(UInt32.ofNat sm.val) - 1).toNat
            rw [hsub]; simpa using h1
          have h1 : ((~~~sm &&& hm1) != 0#u32) =
              ((~~~(UInt32.ofNat sm.val) &&& (~~~(UInt32.ofNat sm.val) - 1)) != 0) := by
            rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, not_iff_not]
            constructor
            · intro h; apply UInt32.eq_of_toBitVec_eq
              have hb : (~~~sm &&& hm1).bv = 0#32 := congrArg UScalar.bv h
              simpa [hhost_eq, hhm1_bv] using hb
            · intro h; apply UScalar.eq_of_val_eq
              have hb : (~~~(UInt32.ofNat sm.val) &&& (~~~(UInt32.ofNat sm.val) - 1)).toNat = 0 :=
                congrArg UInt32.toNat h
              have h2 : (~~~sm &&& hm1).val =
                  (~~~(UInt32.ofNat sm.val) &&& (~~~(UInt32.ofNat sm.val) - 1)).toNat := by
                have hand : (~~~sm &&& hm1).val = (~~~sm).val &&& hm1.val := BitVec.toNat_and (~~~sm).bv hm1.bv
                rw [hand, UInt32.toNat_and]
                congr 1
                · exact (congrArg BitVec.toNat hhost_eq).symm
                · exact congrArg BitVec.toNat hhm1_bv
              exact h2.trans hb
          have h2 : decide ((addr ||| sm) = 4294967295#u32) =
              ((UInt32.ofNat addr.val ||| UInt32.ofNat sm.val) == 0xFFFFFFFF) := by
            rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
            constructor
            · intro h; apply UInt32.eq_of_toBitVec_eq
              have hb : (addr ||| sm).bv = (4294967295#u32).bv := congrArg UScalar.bv h
              simpa [u32_bv_eq] using hb
            · intro h; apply UScalar.eq_of_val_eq
              have hb : (UInt32.ofNat addr.val ||| UInt32.ofNat sm.val).toBitVec =
                  (0xFFFFFFFF : UInt32).toBitVec := congrArg UInt32.toBitVec h
              show (addr.bv ||| sm.bv).toNat = (4294967295#u32).val
              rw [← u32_bv_eq addr, ← u32_bv_eq sm]; exact congrArg BitVec.toNat hb
          have h3 : decide ((addr &&& sm) = 0#u32) =
              ((UInt32.ofNat addr.val &&& UInt32.ofNat sm.val) == 0) := by
            rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
            constructor
            · intro h; apply UInt32.eq_of_toBitVec_eq
              have hb : (addr &&& sm).bv = 0#32 := congrArg UScalar.bv h
              simpa [u32_bv_eq] using hb
            · intro h; apply UScalar.eq_of_val_eq
              have hb : (UInt32.ofNat addr.val &&& UInt32.ofNat sm.val).toBitVec = 0#32 :=
                congrArg UInt32.toBitVec h
              show (addr.bv &&& sm.bv).toNat = 0
              rw [← u32_bv_eq addr, ← u32_bv_eq sm]; exact congrArg BitVec.toNat hb
          have h4 : decide ((addr &&& sm) = sm) =
              ((UInt32.ofNat addr.val &&& UInt32.ofNat sm.val) == UInt32.ofNat sm.val) := by
            rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
            constructor
            · intro h; apply UInt32.eq_of_toBitVec_eq
              have hb : (addr &&& sm).bv = sm.bv := congrArg UScalar.bv h
              simpa [u32_bv_eq] using hb
            · intro h; apply UScalar.eq_of_val_eq
              have hb : (UInt32.ofNat addr.val &&& UInt32.ofNat sm.val).toBitVec =
                  (UInt32.ofNat sm.val).toBitVec := congrArg UInt32.toBitVec h
              show (addr.bv &&& sm.bv).toNat = sm.val
              rw [← u32_bv_eq addr, ← u32_bv_eq sm]
              simpa [u32_ofNat_toNat] using congrArg BitVec.toNat hb
          simp only [Dhcp.reservedNetwork, h1, h2, h3, h4]
          cases (UInt32.ofNat addr.val &&& UInt32.ofNat sm.val == 0) <;>
            cases (UInt32.ofNat addr.val &&& UInt32.ofNat sm.val == UInt32.ofNat sm.val) <;> rfl

/-! ## `text_nul_free` against `Dhcp.TextNulFree` -/

/-- Spec value extracted from `values` for one `OptionEntry`. -/
def entryBytes (e : dhcp.OptionEntry) (values : Slice U8) : Dhcp.Bytes :=
  (values.val.slice e.start.val (e.start.val + e.len.val)).map ofW

theorem entry_has_trailing_nul_spec (e : dhcp.OptionEntry) (values : Slice U8)
    (hbounds : e.start.val + e.len.val ≤ values.val.length) :
    dhcp.entry_has_trailing_nul e values =
      ok (decide (Dhcp.kindOf (ofW e.code) = some (.text true) ∧
        (entryBytes e values).getLast? = some 0)) := by
  unfold dhcp.entry_has_trailing_nul
  rw [is_nvt_text_option_spec e.code, bind_ok]
  by_cases hnvt : Dhcp.kindOf (ofW e.code) = some (.text true)
  · simp only [hnvt, decide_true, ↓reduceIte, true_and]
    by_cases hlen0 : e.len = 0#usize
    · have h0 : e.len.val = 0 := by rw [hlen0]; rfl
      have hnil : entryBytes e values = [] := by
        simp [entryBytes, h0, List.slice]
      simp [hlen0, hnil]
    · have hpos : 0 < e.len.val := by
        have : e.len.val ≠ 0 := fun h => hlen0 ((usize_eq_iff _ _).mpr h); omega
      have hle_start : ¬ (e.start > Slice.len values) := by
        change ¬ (values.val.length < e.start.val); omega
      simp only [hlen0, hle_start, ↓reduceIte]
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := Slice.len values) (y := e.start) (by change e.start.val ≤ values.val.length; omega))
      have hremv' : rem.val = values.val.length - e.start.val := by
        have h1 := hremv.1; change rem.val = values.val.length - e.start.val at h1; exact h1
      rw [hrem, bind_ok]
      have hle_len : ¬ (e.len > rem) := by change ¬ (rem.val < e.len.val); omega
      simp only [hle_len, ↓reduceIte]
      obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec
        (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
      have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
      rw [hendp, bind_ok]
      obtain ⟨last, hlast, hlastv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := endp) (y := 1#usize) (by change 1 ≤ endp.val; omega))
      have hlastv' : last.val = e.start.val + e.len.val - 1 := by
        have h1 := hlastv.1; change last.val = endp.val - 1 at h1; omega
      rw [hlast, bind_ok, DhcpArea.idx values last (by omega), bind_ok, Result.ok.injEq]
      have hsl_len : (entryBytes e values).length = e.len.val := by
        simp [entryBytes, DhcpValues.slice_length _ _ _ hbounds]
      have hgetLast : (entryBytes e values).getLast? = some (ofW values.val[last.val]) := by
        have hidx_eq : e.start.val + (e.len.val - 1) = last.val := by omega
        rw [List.getLast?_eq_getElem?, hsl_len, List.getElem?_eq_getElem (by omega)]
        simp only [entryBytes, List.getElem_map, List.slice, List.getElem_take, List.getElem_drop, hidx_eq]
      rw [hgetLast]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, Option.some.injEq]
      simp only [DhcpArea.u8_eq_iff, UInt8.ext_iff]; rfl
  · simp [hnvt]

private theorem text_nul_free_loop_spec (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length) :
    ∀ k (i : Usize), options.val.length - i.val = k → i.val ≤ options.val.length →
      ∃ b, dhcp.text_nul_free_loop options values i = ok b ∧
        (b = true ↔ ∀ j (hj : j < options.val.length), i.val ≤ j →
          Dhcp.kindOf (ofW options.val[j].code) = some (.text true) →
          (entryBytes options.val[j] values).getLast? ≠ some 0) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [dhcp.text_nul_free_loop]
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte]
    exact ⟨true, rfl, ⟨fun _ j hj hge => by omega, fun _ => rfl⟩⟩
  | succ k ih =>
    intro i hk hi
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.text_nul_free_loop]
    simp only [hlt_u, ↓reduceIte]
    have hidx : Slice.index_usize options i = ok (options.val[i.val]'hlt) := by
      simp [Slice.index_usize, List.getElem?_eq_getElem hlt]
    rw [hidx, bind_ok]
    rw [entry_has_trailing_nul_spec options.val[i.val] values (hbounds i.val hlt), bind_ok]
    by_cases hbad : Dhcp.kindOf (ofW options.val[i.val].code) = some (.text true) ∧
        (entryBytes options.val[i.val] values).getLast? = some 0
    · simp only [hbad, and_self, decide_true, ↓reduceIte]
      refine ⟨false, rfl, ⟨fun h => Bool.noConfusion h, fun hall => ?_⟩⟩
      exact absurd hbad.2 (hall i.val hlt (Nat.le_refl _) hbad.1)
    · simp only [hbad, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2, bind_ok]
      obtain ⟨b, hb, hiff⟩ := ih i2 (by omega) (by omega)
      refine ⟨b, hb, ?_⟩
      rw [hiff]
      constructor
      · intro hall j hj hge hk'
        by_cases hji : j = i.val
        · subst hji; intro hlast; exact hbad ⟨hk', hlast⟩
        · exact hall j hj (by omega) hk'
      · intro hall j hj hge hk'
        exact hall j hj (by omega) hk'

theorem text_nul_free_spec (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length) :
    ∃ b, dhcp.text_nul_free options values = ok b ∧
      (b = true ↔ ∀ j (hj : j < options.val.length),
        Dhcp.kindOf (ofW options.val[j].code) = some (.text true) →
        (entryBytes options.val[j] values).getLast? ≠ some 0) := by
  unfold dhcp.text_nul_free
  obtain ⟨b, hb, hiff⟩ := text_nul_free_loop_spec options values hbounds
    options.val.length 0#usize (by simp) (by simp)
  exact ⟨b, hb, by simpa using hiff⟩

end DhcpOptionKind
