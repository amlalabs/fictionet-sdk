import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.ValidLoops

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineValues

/-- Pure mirror of `values.kind` used to prove agreement with `Dhcp.kindOf` in one step. -/
private def kindExpected (c : Nat) : values.Kind :=
  match c with
  | 1 => .SubnetMask
  | 2 => .Word
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => .Addrs 4#usize
  | 12 => .HostName
  | 13 => .U16Min 0#u16
  | 14 => .Text true
  | 15 => .Text false
  | 16 => .Addr
  | 17 => .Text true
  | 18 => .Text false
  | 19 | 20 => .Flag
  | 21 => .Pairs
  | 22 => .U16Min 576#u16
  | 23 => .U8Min 1#u8
  | 24 => .Word
  | 25 => .Plateau
  | 26 => .U16Min 68#u16
  | 27 => .Flag
  | 28 => .Addr
  | 29 | 30 | 31 => .Flag
  | 32 => .Addr
  | 33 => .Routes
  | 34 => .Flag
  | 35 => .Word
  | 36 => .Flag
  | 37 => .U8Min 1#u8
  | 38 => .Word
  | 39 => .Flag
  | 40 => .Text true
  | 41 | 42 => .Addrs 4#usize
  | 43 => .Opaque 1#usize
  | 44 | 45 => .Addrs 4#usize
  | 46 => .NodeType
  | 47 => .Netbios
  | 48 | 49 => .Addrs 4#usize
  | 64 => .Text true
  | 65 => .Addrs 4#usize
  | 66 | 67 => .Text false
  | 68 => .Addrs 0#usize
  | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 => .Addrs 4#usize
  | n => if 128 ≤ n ∧ n ≤ 254 then .Opaque 0#usize else .Undefined

private theorem values_kind_eq (code : U8) :
    values.kind code = ok (kindExpected code.val) := by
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
    unfold values.kind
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

/-- Agreement between `kindExpected` and `(isConfigParam && ≠ 58 && ≠ 59, Dhcp.kindOf)`. -/
private def kindRel (k : values.Kind) (cfg : Bool) (ok' : Option Dhcp.Kind) : Prop :=
  match k with
  | .Undefined => cfg = false ∨ ok' = none
  | .SubnetMask => cfg = true ∧ ok' = some .subnetMask
  | .Addr => cfg = true ∧ ok' = some .addr
  | .Addrs m => cfg = true ∧ ok' = some (.addrs m.val)
  | .Pairs => cfg = true ∧ ok' = some .addrMaskPairs
  | .Routes => cfg = true ∧ ok' = some .staticRoutes
  | .Word => cfg = true ∧ (ok' = some .i32 ∨ ok' = some .u32)
  | .U16Min lo => cfg = true ∧ ok' = some (.u16Min lo.val)
  | .U8Min lo => cfg = true ∧ ok' = some (.u8Min lo.val)
  | .Flag => cfg = true ∧ ok' = some .flag
  | .Text nvt => cfg = true ∧ ok' = some (.text nvt)
  | .Opaque m => cfg = true ∧ ok' = some (.opaque m.val)
  | .Plateau => cfg = true ∧ ok' = some .plateau
  | .NodeType => cfg = true ∧ ok' = some .nodeType
  | .HostName => cfg = true ∧ ok' = some .hostName
  | .Netbios => cfg = true ∧ ok' = some .netbiosScope

private def kindRelAt (n : Nat) : Prop :=
  kindRel (kindExpected n)
    ((!(decide (50 ≤ n) && decide (n ≤ 61)) || decide (n = 58) || decide (n = 59)) &&
      decide (n ≠ 0) && decide (n ≠ 255) && decide (n ≠ 58) && decide (n ≠ 59))
    (match n with
      | 1 => some .subnetMask | 2 => some .i32
      | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => some (.addrs 4)
      | 12 => some .hostName | 13 => some (.u16Min 0)
      | 14 => some (.text true) | 15 => some (.text false)
      | 16 => some .addr | 17 => some (.text true) | 18 => some (.text false)
      | 19 | 20 => some .flag | 21 => some .addrMaskPairs
      | 22 => some (.u16Min 576) | 23 => some (.u8Min 1) | 24 => some .u32
      | 25 => some .plateau | 26 => some (.u16Min 68) | 27 => some .flag
      | 28 => some .addr | 29 | 30 | 31 => some .flag | 32 => some .addr
      | 33 => some .staticRoutes | 34 => some .flag | 35 => some .u32
      | 36 => some .flag | 37 => some (.u8Min 1) | 38 => some .u32
      | 39 => some .flag | 40 => some (.text true) | 41 | 42 => some (.addrs 4)
      | 43 => some (.opaque 1) | 44 | 45 => some (.addrs 4)
      | 46 => some .nodeType | 47 => some .netbiosScope | 48 | 49 => some (.addrs 4)
      | 50 => some .addr | 51 => some .duration | 52 => some .overload
      | 53 => some .messageType | 54 => some .addr | 55 => some .codes
      | 56 => some (.text true) | 57 => some (.u16Min 576)
      | 58 | 59 => some .duration | 60 => some (.opaque 1) | 61 => some .clientId
      | 64 => some (.text true) | 65 => some (.addrs 4)
      | 66 => some (.text false) | 67 => some (.text false) | 68 => some (.addrs 0)
      | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 => some (.addrs 4)
      | n => if 128 ≤ n ∧ n ≤ 254 then some (.opaque 0) else none)

private theorem kindRelAt_lo (n : Nat) (h : n < 40) : kindRelAt n := by
  have hcases :
      (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
       n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19) ∨
      (n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨
       n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39) := by
    omega
  rcases hcases with h | h
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kindRelAt, kindExpected, kindRel]
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kindRelAt, kindExpected, kindRel]

private theorem kindRelAt_40_59 (n : Nat) (hlo : 40 ≤ n) (hhi : n < 60) : kindRelAt n := by
  have hcases :
      n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨
      n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindRelAt, kindExpected, kindRel]

private theorem kindRelAt_60_67 (n : Nat) (hlo : 60 ≤ n) (hhi : n < 68) : kindRelAt n := by
  have hcases :
      n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindRelAt, kindExpected, kindRel]

private theorem kindRelAt_68_76 (n : Nat) (hlo : 68 ≤ n) (hhi : n < 77) : kindRelAt n := by
  have hcases :
      n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [kindRelAt, kindExpected, kindRel]

private theorem kindExpected_rel (code : U8) :
    kindRel (kindExpected code.val)
      (Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
        ((⟨code.bv⟩ : UInt8) != 59))
      (Dhcp.kindOf ⟨code.bv⟩) := by
  have htoNat : (⟨code.bv⟩ : UInt8).toNat = code.val := rfl
  unfold Dhcp.isConfigParam Dhcp.kindOf
  rw [htoNat, uint8_bne_decide code 58, uint8_bne_decide code 59,
    uint8_bne_decide code 0, uint8_bne_decide code 255,
    uint8_beq_decide code 58, uint8_beq_decide code 59]
  change kindRelAt code.val
  generalize code.val = n
  by_cases h77 : 77 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h77
    unfold kindRelAt
    by_cases h128 : 128 ≤ k + 77 ∧ k + 77 ≤ 254
    · have hne255' : k + 77 ≠ 255 := by omega
      have hne58' : k + 77 ≠ 58 := by omega
      have hne59' : k + 77 ≠ 59 := by omega
      simp [kindExpected, kindRel, h128, hne255', hne58', hne59']
    · simp only [kindExpected, h128, ↓reduceIte, kindRel]
      right
      trivial
  · by_cases h40 : n < 40
    · exact kindRelAt_lo n h40
    · by_cases h60 : n < 60
      · exact kindRelAt_40_59 n (by omega) h60
      · by_cases h68 : n < 68
        · exact kindRelAt_60_67 n (by omega) h68
        · exact kindRelAt_68_76 n (by omega) (by omega)

/-- `values.valid` checks that `code` is a non-timer configuration option code (not 0, 255, or
50..61) and that `value` satisfies the RFC 2132 length and value rules (`Dhcp.Kind.decode`). -/
theorem values_valid_spec (code : U8) (value : Slice U8)
    (hroom : value.val.length + 35 ≤ Usize.max) :
    values.valid code value =
      ok ((Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
          ((⟨code.bv⟩ : UInt8) != 59)) &&
        ((Dhcp.kindOf ⟨code.bv⟩).bind
          (fun k => k.decode (specBytes value.val))).isSome) := by
  unfold values.valid
  rw [values_kind_eq code, bind_ok]
  have hrel := kindExpected_rel code
  have hlen : (specBytes value.val).length = value.val.length := List.length_map _
  have hslen : (Slice.len value).val = value.val.length := rfl
  generalize hcfg : (Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
    ((⟨code.bv⟩ : UInt8) != 59)) = cfg at hrel ⊢
  generalize hko : Dhcp.kindOf ⟨code.bv⟩ = ko at hrel ⊢
  cases hk : kindExpected code.val with
  | Undefined =>
    rw [hk] at hrel
    rcases hrel with hfalse | hnone
    · simp [hfalse]
    · simp [hnone]
  | SubnetMask =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq4 : (Slice.len value = 4#usize) ↔ value.val.length = 4 := by
      rw [usize_eq_iff]; rfl
    by_cases h4 : value.val.length = 4
    · simp only [heq4.mpr h4, h4, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      obtain ⟨w, hw, hwv⟩ := values_be32_spec value 0#usize (by simp; omega)
      rw [hw, bind_ok]
      simp only [lift, bind_ok, Result.ok.injEq]
      have hw_eq : (⟨w.bv⟩ : UInt32) = Dhcp.word32 (specBytes value.val) 0 := by
        show UInt32.ofBitVec w.bv = Dhcp.word32 (DhcpDecode.wire value) 0
        rw [DhcpDecode.word32_wire value 0 (by omega)]
        apply UInt32.toNat.inj
        have hlt : w.val < 2 ^ 32 := u32_lt w
        have : w.val = DhcpDecode.w32 value.val 0 := hwv
        simp only [UInt32.toNat_ofBitVec, UInt32.toNat_ofNat']
        change w.val = DhcpDecode.w32 value.val 0 % 2 ^ 32
        rw [← this, Nat.mod_eq_of_lt hlt]
      rw [← hw_eq]
      have hne0 : (w != 0#u32) = ((⟨w.bv⟩ : UInt32) != 0) := by
        rw [Bool.eq_iff_iff]
        simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff]
        rfl
      have hand0 :
          decide (((~~~ w) &&& (core.num.U32.wrapping_add (~~~ w) 1#u32)) = 0#u32) =
          (((~~~ (⟨w.bv⟩ : UInt32)) &&& ((~~~ (⟨w.bv⟩ : UInt32)) + 1)) == 0) := by
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, beq_iff_eq]
        constructor
        · intro h
          apply UInt32.eq_of_toBitVec_eq
          exact congrArg UScalar.bv h
        · intro h
          apply UScalar.eq_of_val_eq
          exact congrArg (fun u : UInt32 => u.toBitVec.toNat) h
      rw [hne0, hand0]
      cases (((⟨w.bv⟩ : UInt32) != 0) &&
        (((~~~ (⟨w.bv⟩ : UInt32)) &&& ((~~~ (⟨w.bv⟩ : UInt32)) + 1)) == 0)) <;> rfl
    · simp [mt heq4.mp h4, h4]
  | Addr =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
      Result.ok.injEq]
    have heq : (Slice.len value = 4#usize) ↔ value.val.length = 4 := by
      rw [usize_eq_iff]; rfl
    by_cases h4 : value.val.length = 4
    · simp [heq.mpr h4, h4]
    · simp [mt heq.mp h4, h4]
  | Addrs m =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    dsimp only
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.rem_spec (x := Slice.len value) (y := 4#usize) (by scalar_tac))
    rw [hrem, bind_ok]
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
      Result.ok.injEq]
    have hremv' : rem.val = value.val.length % 4 := by simpa [hslen] using hremv
    have hge : decide (Slice.len value >= m) = decide (m.val ≤ value.val.length) := by
      change decide (m.val ≤ (Slice.len value).val) = _; rw [hslen]
    have hmod : decide (rem = 0#usize) = (value.val.length % 4 == 0) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff, hremv']
    rw [hge, hmod]
    cases (decide (m.val ≤ value.val.length) && (value.val.length % 4 == 0)) <;> rfl
  | Pairs =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    dsimp only
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.rem_spec (x := Slice.len value) (y := 8#usize) (by scalar_tac))
    rw [hrem, bind_ok]
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
      Result.ok.injEq]
    have hremv' : rem.val = value.val.length % 8 := by simpa [hslen] using hremv
    have hge : decide (Slice.len value >= 8#usize) = decide (8 ≤ value.val.length) := by
      change decide ((8#usize).val ≤ (Slice.len value).val) = _; rw [hslen]; rfl
    have hmod : decide (rem = 0#usize) = (value.val.length % 8 == 0) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff, hremv']
    rw [hge, hmod]
    cases (decide (8 ≤ value.val.length) && (value.val.length % 8 == 0)) <;> rfl
  | Routes =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    dsimp only
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.rem_spec (x := Slice.len value) (y := 8#usize) (by scalar_tac))
    rw [hrem, bind_ok]
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have hremv' : rem.val = value.val.length % 8 := by simpa [hslen] using hremv
    have hge : decide (Slice.len value >= 8#usize) = decide (8 ≤ value.val.length) := by
      change decide ((8#usize).val ≤ (Slice.len value).val) = _; rw [hslen]; rfl
    have hmod : decide (rem = 0#usize) = (value.val.length % 8 == 0) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff, hremv']
    rw [hge, hmod]
    cases hok : (decide (8 ≤ value.val.length) && (value.val.length % 8 == 0)) with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [values_routes_spec value (by omega), Result.ok.injEq]
      cases (Dhcp.pairsOf (Dhcp.addrsOf (specBytes value.val))).all (fun p => p.1 != 0) <;> rfl
  | Word =>
    rw [hk] at hrel
    obtain ⟨rfl, hword⟩ := hrel
    have heq : (Slice.len value = 4#usize) ↔ value.val.length = 4 := by
      rw [usize_eq_iff]; rfl
    rcases hword with rfl | rfl
    · simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
        Result.ok.injEq]
      by_cases h4 : value.val.length = 4
      · simp [heq.mpr h4, h4]
      · simp [mt heq.mp h4, h4]
    · simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
        Result.ok.injEq]
      by_cases h4 : value.val.length = 4
      · simp [heq.mpr h4, h4]
      · simp [mt heq.mp h4, h4]
  | U16Min lo =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq2 : (Slice.len value = 2#usize) ↔ value.val.length = 2 := by
      rw [usize_eq_iff]; rfl
    by_cases h2 : value.val.length = 2
    · simp only [heq2.mpr h2, h2, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      obtain ⟨w, hw, hwv⟩ := values_be16_spec value 0#usize (by simp; omega)
      rw [hw, bind_ok, Result.ok.injEq]
      have hbw := DhcpDecode.be16_wire value 0 (by omega)
      change decide (w >= lo) = _
      have hwnat : (Dhcp.be16 (Dhcp.byteAt (specBytes value.val) 0)
          (Dhcp.byteAt (specBytes value.val) 1)).toNat = w.val := by
        show (Dhcp.be16 (Dhcp.byteAt (DhcpDecode.wire value) 0)
          (Dhcp.byteAt (DhcpDecode.wire value) 1)).toNat = w.val
        have hwv' : w.val = DhcpDecode.w16 value.val 0 := hwv
        rw [hbw, ← hwv']; exact u16_ofNat_toNat w
      rw [hwnat]
      have hge : decide (w >= lo) = decide (lo.val ≤ w.val) := by
        change decide (lo.val ≤ w.val) = _; rfl
      rw [hge]
      by_cases hlo : lo.val ≤ w.val <;> simp [hlo]
    · simp [mt heq2.mp h2, h2]
  | U8Min lo =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq1 : (Slice.len value = 1#usize) ↔ value.val.length = 1 := by
      rw [usize_eq_iff]; rfl
    by_cases h1 : value.val.length = 1
    · simp only [heq1.mpr h1, h1, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      have h0lt : (0#usize).val < value.val.length := by change 0 < _; omega
      rw [DhcpArea.idx value 0#usize h0lt, bind_ok, Result.ok.injEq]
      have hb0 : (Dhcp.byteAt (specBytes value.val) 0).toNat = value.val[0].val := by
        show (Dhcp.byteAt (DhcpDecode.wire value) 0).toNat = _
        rw [DhcpDecode.byteAt_wire value 0 (by omega)]; rfl
      rw [hb0]
      have hge : decide ((value.val[(0#usize).val]'h0lt) >= lo) = decide (lo.val ≤ value.val[0].val) := by
        change decide (lo.val ≤ value.val[0].val) = _; rfl
      rw [hge]
      by_cases hlo : lo.val ≤ value.val[0].val <;> simp [hlo]
    · simp [mt heq1.mp h1, h1]
  | Flag =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq1 : (Slice.len value = 1#usize) ↔ value.val.length = 1 := by
      rw [usize_eq_iff]; rfl
    by_cases h1 : value.val.length = 1
    · simp only [heq1.mpr h1, h1, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      have h0lt : (0#usize).val < value.val.length := by change 0 < _; omega
      rw [DhcpArea.idx value 0#usize h0lt, bind_ok, Result.ok.injEq]
      have hb0 : (Dhcp.byteAt (specBytes value.val) 0).toNat = value.val[0].val := by
        show (Dhcp.byteAt (DhcpDecode.wire value) 0).toNat = _
        rw [DhcpDecode.byteAt_wire value 0 (by omega)]; rfl
      rw [hb0]
      have hle1 : decide ((value.val[(0#usize).val]'h0lt) <= 1#u8) = decide (value.val[0].val ≤ 1) := by
        change decide (value.val[0].val ≤ (1#u8).val) = _; rfl
      rw [hle1]
      rcases hv : value.val[0].val with _ | _ | k <;> simp
    · simp [mt heq1.mp h1, h1]
  | Text nvt =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    obtain ⟨s, hs, hsle, hstrip⟩ := values_stripped_spec value
    rw [hs, bind_ok]
    have hslen' : (Dhcp.stripTrailingNul (specBytes value.val)).length = s.val := by
      rw [← hstrip, List.length_map, List.length_take]; omega
    have h0iff : (s = 0#usize) ↔ s.val = 0 := by rw [usize_eq_iff]; rfl
    by_cases hs0 : s.val = 0
    · simp only [h0iff.mpr hs0, ↓reduceIte, Result.ok.injEq]
      have hempty : (Dhcp.stripTrailingNul (specBytes value.val)).isEmpty = true := by
        rw [List.isEmpty_iff_length_eq_zero, hslen', hs0]
      by_cases hlen0 : 1 ≤ value.val.length
      · simp [hlen0, hempty]
      · simp [hlen0]
    · have hge1 : 1 ≤ value.val.length := by omega
      have hne : (Dhcp.stripTrailingNul (specBytes value.val)).isEmpty = false := by
        cases h : Dhcp.stripTrailingNul (specBytes value.val) with
        | nil => rw [h] at hslen'; simp at hslen'; omega
        | cons _ _ => rfl
      simp only [mt h0iff.mp hs0, hge1, hne, ↓reduceIte, decide_true, Bool.not_true,
        Bool.false_eq_true]
      cases nvt with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        rw [values_ascii_spec value s hsle, hstrip, Result.ok.injEq]
        have hpred : (fun x : UInt8 => x != 0 && x.toNat < 128) =
            (fun x : UInt8 => decide (0 < x.toNat) && decide (x.toNat < 128)) := by
          funext x
          have h0 : (x != 0) = decide (0 < x.toNat) := by
            rw [Bool.eq_iff_iff]
            simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, UInt8.ext_iff]
            change x.toNat ≠ 0 ↔ 0 < x.toNat
            omega
          rw [h0]
        rw [hpred]
        cases (Dhcp.stripTrailingNul (specBytes value.val)).all
          (fun x => decide (0 < x.toNat) && decide (x.toNat < 128)) <;> rfl
  | Opaque m =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen,
      Result.ok.injEq]
    have hge : decide (Slice.len value >= m) = decide (m.val ≤ value.val.length) := by
      change decide (m.val ≤ (Slice.len value).val) = _; rw [hslen]
    rw [hge]
    cases decide (m.val ≤ value.val.length) <;> rfl
  | Plateau =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    dsimp only
    obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
      (Usize.rem_spec (x := Slice.len value) (y := 2#usize) (by scalar_tac))
    rw [hrem, bind_ok]
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have hremv' : rem.val = value.val.length % 2 := by simpa [hslen] using hremv
    have hge : decide (Slice.len value >= 2#usize) = decide (2 ≤ value.val.length) := by
      change decide ((2#usize).val ≤ (Slice.len value).val) = _; rw [hslen]; rfl
    have hmod : decide (rem = 0#usize) = (value.val.length % 2 == 0) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff, hremv']
    rw [hge, hmod]
    cases hok : (decide (2 ≤ value.val.length) && (value.val.length % 2 == 0)) with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [values_plateau_spec value (by omega), Result.ok.injEq]
      cases ((Dhcp.u16sOf (specBytes value.val)).all (fun x => 68 ≤ x.toNat) &&
        Dhcp.sortedNondecreasing (Dhcp.u16sOf (specBytes value.val))) <;> rfl
  | NodeType =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq1 : (Slice.len value = 1#usize) ↔ value.val.length = 1 := by
      rw [usize_eq_iff]; rfl
    by_cases h1 : value.val.length = 1
    · simp only [heq1.mpr h1, h1, ↓reduceIte, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
      have h0lt : (0#usize).val < value.val.length := by change 0 < _; omega
      rw [DhcpArea.idx value 0#usize h0lt, bind_ok, Result.ok.injEq]
      have hb0 : (Dhcp.byteAt (specBytes value.val) 0).toNat = value.val[0].val := by
        show (Dhcp.byteAt (DhcpDecode.wire value) 0).toNat = _
        rw [DhcpDecode.byteAt_wire value 0 (by omega)]; rfl
      rw [hb0]
      have he1 : ((value.val[(0#usize).val]'h0lt) = 1#u8) ↔ value.val[0].val = 1 := by
        rw [DhcpArea.u8_eq_iff]; rfl
      have he2 : ((value.val[(0#usize).val]'h0lt) = 2#u8) ↔ value.val[0].val = 2 := by
        rw [DhcpArea.u8_eq_iff]; rfl
      have he4 : ((value.val[(0#usize).val]'h0lt) = 4#u8) ↔ value.val[0].val = 4 := by
        rw [DhcpArea.u8_eq_iff]; rfl
      have he8 : ((value.val[(0#usize).val]'h0lt) = 8#u8) ↔ value.val[0].val = 8 := by
        rw [DhcpArea.u8_eq_iff]; rfl
      simp only [he1, he2, he4, he8]
      rcases hv : value.val[0].val with
        _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp
    · simp [mt heq1.mp h1, h1]
  | HostName =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    obtain ⟨s, hs, hsle, hstrip⟩ := values_stripped_spec value
    rw [hs, bind_ok]
    have hslen' : (Dhcp.stripTrailingNul (specBytes value.val)).length = s.val := by
      rw [← hstrip, List.length_map, List.length_take]; omega
    have h0iff : (s = 0#usize) ↔ s.val = 0 := by rw [usize_eq_iff]; rfl
    by_cases hs0 : s.val = 0
    · simp only [h0iff.mpr hs0, ↓reduceIte, Result.ok.injEq]
      have hempty : (Dhcp.stripTrailingNul (specBytes value.val)).isEmpty = true := by
        rw [List.isEmpty_iff_length_eq_zero, hslen', hs0]
      by_cases hlen0 : 1 ≤ value.val.length
      · simp [hlen0, hempty]
      · simp [hlen0]
    · have hge1 : 1 ≤ value.val.length := by omega
      have hne : (Dhcp.stripTrailingNul (specBytes value.val)).isEmpty = false := by
        cases h : Dhcp.stripTrailingNul (specBytes value.val) with
        | nil => rw [h] at hslen'; simp at hslen'; omega
        | cons _ _ => rfl
      simp only [mt h0iff.mp hs0, hge1, hne, ↓reduceIte, decide_true, Bool.not_true,
        Bool.false_eq_true]
      rw [values_host_chars_spec value s hsle, hstrip, Result.ok.injEq]
      cases Dhcp.hostNameCharsOk (Dhcp.stripTrailingNul (specBytes value.val)) <;> rfl
  | Netbios =>
    rw [hk] at hrel
    obtain ⟨rfl, rfl⟩ := hrel
    simp only [Bool.true_and, Option.bind_some, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
    have heq0 : (Slice.len value = 0#usize) ↔ value.val.length = 0 := by
      rw [usize_eq_iff]; rfl
    by_cases h0 : value.val.length = 0
    · simp [heq0.mpr h0, h0]
    · have hge1 : 1 ≤ value.val.length := by omega
      simp only [mt heq0.mp h0, hge1, ↓reduceIte, decide_true, Bool.not_true, Bool.false_eq_true]
      obtain ⟨n, hn, hnle, hstrip⟩ := values_stripped_spec value
      rw [hn, bind_ok, values_netbios_spec value n hnle (by omega), hstrip, Result.ok.injEq]
      cases Dhcp.netbiosScopeOk (Dhcp.stripTrailingNul (specBytes value.val)) <;> rfl

/-- Specialization of `values_valid_spec` for any DHCP-sized slice (`length ≤ 65507`). -/
theorem values_valid_spec_dhcp (code : U8) (value : Slice U8) (h : value.val.length ≤ 65507) :
    values.valid code value =
      ok ((Dhcp.isConfigParam ⟨code.bv⟩ && ((⟨code.bv⟩ : UInt8) != 58) &&
          ((⟨code.bv⟩ : UInt8) != 59)) &&
        ((Dhcp.kindOf ⟨code.bv⟩).bind
          (fun k => k.decode (specBytes value.val))).isSome) := by
  apply values_valid_spec
  scalar_tac

/-- If `values.valid` accepts `(code, value)`, then `code` is a configuration parameter
code and `value` decodes cleanly under `Dhcp.kindOf` / `Dhcp.Kind.decode`. -/
theorem values_valid_imp_decode (code : U8) (value : Slice U8)
    (hroom : value.val.length + 35 ≤ Usize.max)
    (hv : values.valid code value = ok true) :
    Dhcp.isConfigParam ⟨code.bv⟩ = true ∧
      ((Dhcp.kindOf ⟨code.bv⟩).bind (fun k => k.decode (specBytes value.val))).isSome = true := by
  rw [values_valid_spec code value hroom, Result.ok.injEq] at hv
  simp only [Bool.and_eq_true] at hv
  exact ⟨hv.1.1.1, hv.2⟩


end DhcpEngineValues
