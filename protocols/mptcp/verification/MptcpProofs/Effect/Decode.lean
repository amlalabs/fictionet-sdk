import MptcpProofs.Effect.Bytes

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp

namespace MptcpProofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## `sequence` -/

def sequenceVal (buf : Std.Array U8 40#usize) (start : Usize) (long : Bool) : mptcp.Sequence :=
  if long then mptcp.Sequence.Long (beOf buf start 8#usize)
  else mptcp.Sequence.Short (UScalar.cast .U32 (beOf buf start 4#usize))

theorem sequence_effect (buf : Std.Array U8 40#usize) (start : Usize) (long : Bool)
    (hs : start.val + (if long then 8 else 4) ≤ 40) :
    mptcp.sequence buf start long = ok (sequenceVal buf start long) := by
  unfold mptcp.sequence sequenceVal
  cases long
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    rw [be_effect buf start 4#usize (by decide) hs]
    simp only [bind_ok, lift]
  · simp only [↓reduceIte] at hs ⊢
    rw [be_effect buf start 8#usize (by decide) hs]
    simp only [bind_ok]

/-! ## `join` -/

def joinEval (buf : Std.Array U8 40#usize) (length : U8) (backup : Bool) (aid : U8) :
    core.result.Result mptcp.Join mptcp.Error :=
  if length.val = 12 then
    .Ok (mptcp.Join.Syn backup aid (UScalar.cast .U32 (beOf buf 4#usize 4#usize))
      (UScalar.cast .U32 (beOf buf 8#usize 4#usize)))
  else if length.val = 16 then
    .Ok (mptcp.Join.SynAck backup aid (octetsOf 8#usize buf 4#usize (by decide))
      (UScalar.cast .U32 (beOf buf 12#usize 4#usize)))
  else if length.val = 24 then
    .Ok (mptcp.Join.Ack (octetsOf 20#usize buf 4#usize (by decide)))
  else .Err .Length

theorem join_effect (buf : Std.Array U8 40#usize) (length : U8) (backup : Bool) (aid : U8) :
    mptcp.join buf length backup aid = ok (joinEval buf length backup aid) := by
  unfold mptcp.join joinEval
  have hlit : ∀ n : Nat, (UScalar.mk (BitVec.ofNat 8 n) : U8).val = n % 256 := fun _ => rfl
  split
  · simp [be_effect buf 4#usize 4#usize (by decide) (by decide),
      be_effect buf 8#usize 4#usize (by decide) (by decide), lift, bind_ok, hlit]
  · simp [octets_effect 8#usize buf 4#usize (by decide),
      be_effect buf 12#usize 4#usize (by decide) (by decide), lift, bind_ok, hlit]
  · simp [octets_effect 20#usize buf 4#usize (by decide), lift, bind_ok, hlit]
  · rename_i h12 h16 h24
    have n12 := lit_ne h12 (by decide)
    have n16 := lit_ne h16 (by decide)
    have n24 := lit_ne h24 (by decide)
    simp only [n12, n16, n24, ↓reduceIte]

/-! ## `add_addr` -/

def addAddrEval (buf : Std.Array U8 40#usize) (length : U8) (echo : Bool) (aid : U8) :
    core.result.Result mptcp.AddAddr mptcp.Error :=
  let base := if echo then 4 else 12
  if hlt : length.val < base then .Err .Length
  else
    let ap := length.val - base
    if h16 : 16 ≤ ap then
      if hok : ap = 16 ∨ ap = 18 then
        let addr := mptcp.Address.V6 (octetsOf 16#usize buf 4#usize (by decide))
        let port := if ap = 16 then none else some (UScalar.cast .U16 (beOf buf 20#usize 2#usize))
        let hmac := if echo then none
          else some (octetsOf 8#usize buf (UScalar.ofNatCore (4 + ap) (by scalar_tac)) (by simp; omega))
        .Ok (mptcp.AddAddr.mk aid addr port hmac)
      else .Err .Length
    else
      if hok : ap = 4 ∨ ap = 6 then
        let addr := mptcp.Address.V4 (octetsOf 4#usize buf 4#usize (by decide))
        let port := if ap = 4 then none else some (UScalar.cast .U16 (beOf buf 8#usize 2#usize))
        let hmac := if echo then none
          else some (octetsOf 8#usize buf (UScalar.ofNatCore (4 + ap) (by scalar_tac)) (by simp; omega))
        .Ok (mptcp.AddAddr.mk aid addr port hmac)
      else .Err .Length

theorem add_addr_effect (buf : Std.Array U8 40#usize) (length : U8) (echo : Bool) (aid : U8) :
    mptcp.add_addr buf length echo aid = ok (addAddrEval buf length echo aid) := by
  unfold mptcp.add_addr addAddrEval
  cases echo
  · simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    rw [u8_add_eq 4#u8 8#u8 (by decide)]
    simp only [bind_ok]
    rw [show (UScalar.ofNatCore (4#u8.val + 8#u8.val) (by decide) : U8) = 12#u8 from
      UScalar.eq_of_val_eq rfl]
    by_cases hlt : length.val < 12
    · rw [u8_checked_sub_none length 12#u8 (by simpa using hlt)]
      simp only [hlt, ↓reduceDIte]
    · rw [u8_checked_sub_some length 12#u8 (by simp; omega)]
      simp only [hlt, ↓reduceDIte]
      generalize hapU : (UScalar.ofNatCore (length.val - (12#u8 : U8).val) _ : U8) = apU
      have hapv : apU.val = length.val - 12 := by rw [← hapU]; simp
      by_cases h16 : 16 ≤ length.val - 12
      · have hge : apU ≥ (16#u8 : U8) := by scalar_tac
        simp only [h16, ↓reduceDIte, hge, ↓reduceIte, bind_ok]
        rw [u8_add_eq 16#u8 2#u8 (by decide)]
        simp only [bind_ok]
        rw [show (UScalar.ofNatCore (16#u8.val + 2#u8.val) (by decide) : U8) = 18#u8 from
          UScalar.eq_of_val_eq rfl]
        by_cases hok : length.val - 12 = 16 ∨ length.val - 12 = 18
        · have hne : ¬ ((apU != (16#u8 : U8)) && (apU != (18#u8 : U8))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u8_eq_lit, hapv]
            rcases hok with h | h <;> simp [h]
          simp only [hok, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte,
            octets_effect 16#usize buf 4#usize (by decide), bind_ok, lift]
          rw [usize_add_eq 4#usize (core.convert.num.FromUsizeU8.from 16#u8) (by simp)]
          simp only [bind_ok, core.convert.num.FromUsizeU8.from_val_eq]
          have h20 : (UScalar.ofNatCore (4#usize.val + 16#u8.val) (by scalar_tac) : Usize) = 20#usize := by
            apply UScalar.eq_of_val_eq; rfl
          have hap4 : (4#usize + core.convert.num.FromUsizeU8.from apU) =
              ok (UScalar.ofNatCore (4 + (length.val - 12)) (by scalar_tac)) := by
            rw [usize_add_eq _ _ (by simp [core.convert.num.FromUsizeU8.from_val_eq, hapv]; omega)]
            congr 1
            apply UScalar.eq_of_val_eq
            simp [core.convert.num.FromUsizeU8.from_val_eq, hapv]
          rcases hok with h | h
          · have heq16 : apU = 16#u8 := by
              apply UScalar.eq_of_val_eq; simp [hapv, h]
            rw [hap4]
            simp only [h, ↓reduceIte, heq16, bind_ok,
              octets_effect 8#usize buf (UScalar.ofNatCore (4 + 16) (by scalar_tac)) (by simp)]
          · have hne16 : ¬ apU = 16#u8 := by
              intro e; have := congrArg UScalar.val e; simp [hapv] at this; omega
            rw [hap4]
            simp only [h, show (18 : Nat) ≠ 16 by decide, ↓reduceIte, hne16, h20,
              be_effect buf 20#usize 2#usize (by decide) (by decide), bind_ok, lift,
              octets_effect 8#usize buf (UScalar.ofNatCore (4 + 18) (by scalar_tac)) (by simp)]
        · have hne : ((apU != (16#u8 : U8)) && (apU != (18#u8 : U8))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u8_eq_lit, hapv]
            omega
          simp only [hok, ↓reduceDIte, hne, ↓reduceIte]
      · have hge : ¬ apU ≥ (16#u8 : U8) := by scalar_tac
        simp only [h16, ↓reduceDIte, hge, ↓reduceIte, bind_ok]
        rw [u8_add_eq 4#u8 2#u8 (by decide)]
        simp only [bind_ok]
        rw [show (UScalar.ofNatCore (4#u8.val + 2#u8.val) (by decide) : U8) = 6#u8 from
          UScalar.eq_of_val_eq rfl]
        by_cases hok : length.val - 12 = 4 ∨ length.val - 12 = 6
        · have hne : ¬ ((apU != (4#u8 : U8)) && (apU != (6#u8 : U8))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u8_eq_lit, hapv]
            rcases hok with h | h <;> simp [h]
          simp only [hok, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte,
            octets_effect 4#usize buf 4#usize (by decide), bind_ok, lift]
          rw [usize_add_eq 4#usize (core.convert.num.FromUsizeU8.from 4#u8) (by simp)]
          simp only [bind_ok, core.convert.num.FromUsizeU8.from_val_eq]
          have h8 : (UScalar.ofNatCore (4#usize.val + 4#u8.val) (by scalar_tac) : Usize) = 8#usize := by
            apply UScalar.eq_of_val_eq; rfl
          have hap4 : (4#usize + core.convert.num.FromUsizeU8.from apU) =
              ok (UScalar.ofNatCore (4 + (length.val - 12)) (by scalar_tac)) := by
            rw [usize_add_eq _ _ (by simp [core.convert.num.FromUsizeU8.from_val_eq, hapv]; omega)]
            congr 1
            apply UScalar.eq_of_val_eq
            simp [core.convert.num.FromUsizeU8.from_val_eq, hapv]
          rcases hok with h | h
          · have heq4 : apU = 4#u8 := by
              apply UScalar.eq_of_val_eq; simp [hapv, h]
            rw [hap4]
            simp only [h, ↓reduceIte, heq4, bind_ok,
              octets_effect 8#usize buf (UScalar.ofNatCore (4 + 4) (by scalar_tac)) (by simp)]
          · have hne4 : ¬ apU = 4#u8 := by
              intro e; have := congrArg UScalar.val e; simp [hapv] at this; omega
            rw [hap4]
            simp only [h, show (6 : Nat) ≠ 4 by decide, ↓reduceIte, hne4, h8,
              be_effect buf 8#usize 2#usize (by decide) (by decide), bind_ok, lift,
              octets_effect 8#usize buf (UScalar.ofNatCore (4 + 6) (by scalar_tac)) (by simp)]
        · have hne : ((apU != (4#u8 : U8)) && (apU != (6#u8 : U8))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u8_eq_lit, hapv]
            omega
          simp only [hok, ↓reduceDIte, hne, ↓reduceIte]
  · simp only [↓reduceIte, lift, bind_ok]
    rw [u8_add_eq 4#u8 0#u8 (by decide)]
    simp only [bind_ok]
    rw [show (UScalar.ofNatCore (4#u8.val + 0#u8.val) (by decide) : U8) = 4#u8 from
      UScalar.eq_of_val_eq rfl]
    by_cases hlt : length.val < 4
    · rw [u8_checked_sub_none length 4#u8 (by simpa using hlt)]
      simp only [hlt, ↓reduceDIte]
    · rw [u8_checked_sub_some length 4#u8 (by simp; omega)]
      simp only [hlt, ↓reduceDIte]
      generalize hapU : (UScalar.ofNatCore (length.val - (4#u8 : U8).val) _ : U8) = apU
      have hapv : apU.val = length.val - 4 := by rw [← hapU]; simp
      set ap := length.val - 4
      by_cases h16 : 16 ≤ ap
      · have hge : apU ≥ (16#u8 : U8) := by scalar_tac
        simp only [h16, ↓reduceDIte, hge, ↓reduceIte, bind_ok]
        rw [u8_add_eq 16#u8 2#u8 (by decide)]
        simp only [bind_ok]
        rw [show (UScalar.ofNatCore (16#u8.val + 2#u8.val) (by decide) : U8) = 18#u8 from
          UScalar.eq_of_val_eq rfl]
        by_cases hok : ap = 16 ∨ ap = 18
        · have hne : ¬ ((apU != (16#u8 : U8)) && (apU != (18#u8 : U8))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u8_eq_lit, hapv]
            rcases hok with h | h <;> simp [h]
          simp only [hok, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte,
            octets_effect 16#usize buf 4#usize (by decide), bind_ok, lift]
          rw [usize_add_eq 4#usize (core.convert.num.FromUsizeU8.from 16#u8) (by simp)]
          simp only [bind_ok, core.convert.num.FromUsizeU8.from_val_eq]
          have h20 : (UScalar.ofNatCore (4#usize.val + 16#u8.val) (by scalar_tac) : Usize) = 20#usize := by
            apply UScalar.eq_of_val_eq; rfl
          rcases hok with h | h
          · have heq16 : apU = 16#u8 := by
              apply UScalar.eq_of_val_eq; simp [hapv, h]
            simp only [h, ↓reduceIte, heq16, bind_ok]
          · have hne16 : ¬ apU = 16#u8 := by
              intro e; have := congrArg UScalar.val e; simp [hapv] at this; omega
            simp only [h, show (18 : Nat) ≠ 16 by decide, ↓reduceIte, hne16, h20,
              be_effect buf 20#usize 2#usize (by decide) (by decide), bind_ok, lift]
        · have hne : ((apU != (16#u8 : U8)) && (apU != (18#u8 : U8))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u8_eq_lit, hapv]
            omega
          simp only [hok, ↓reduceDIte, hne, ↓reduceIte]
      · have hge : ¬ apU ≥ (16#u8 : U8) := by scalar_tac
        simp only [h16, ↓reduceDIte, hge, ↓reduceIte, bind_ok]
        rw [u8_add_eq 4#u8 2#u8 (by decide)]
        simp only [bind_ok]
        rw [show (UScalar.ofNatCore (4#u8.val + 2#u8.val) (by decide) : U8) = 6#u8 from
          UScalar.eq_of_val_eq rfl]
        by_cases hok : ap = 4 ∨ ap = 6
        · have hne : ¬ ((apU != (4#u8 : U8)) && (apU != (6#u8 : U8))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u8_eq_lit, hapv]
            rcases hok with h | h <;> simp [h]
          simp only [hok, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte,
            octets_effect 4#usize buf 4#usize (by decide), bind_ok, lift]
          rw [usize_add_eq 4#usize (core.convert.num.FromUsizeU8.from 4#u8) (by simp)]
          simp only [bind_ok, core.convert.num.FromUsizeU8.from_val_eq]
          have h8 : (UScalar.ofNatCore (4#usize.val + 4#u8.val) (by scalar_tac) : Usize) = 8#usize := by
            apply UScalar.eq_of_val_eq; rfl
          rcases hok with h | h
          · have heq4 : apU = 4#u8 := by
              apply UScalar.eq_of_val_eq; simp [hapv, h]
            simp only [h, ↓reduceIte, heq4, bind_ok]
          · have hne4 : ¬ apU = 4#u8 := by
              intro e; have := congrArg UScalar.val e; simp [hapv] at this; omega
            simp only [h, show (6 : Nat) ≠ 4 by decide, ↓reduceIte, hne4, h8,
              be_effect buf 8#usize 2#usize (by decide) (by decide), bind_ok, lift]
        · have hne : ((apU != (4#u8 : U8)) && (apU != (6#u8 : U8))) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, u8_eq_lit, hapv]
            omega
          simp only [hok, ↓reduceDIte, hne, ↓reduceIte]

/-! ## `dss` -/

def dssEval (buf : Std.Array U8 40#usize) (length fl : U8) :
    core.result.Result mptcp.Dss mptcp.Error :=
  let hasAck := fl.val % 2 == 1
  let longAck := fl.val / 2 % 2 == 1
  let hasMap := fl.val / 4 % 2 == 1
  let longDsn := fl.val / 8 % 2 == 1
  let dataFin := fl.val / 16 % 2 == 1
  let ackWidth : Nat := if hasAck then (if longAck then 8 else 4) else 0
  let dataAck : Option mptcp.Sequence :=
    if hasAck then some (sequenceVal buf 4#usize longAck) else none
  let base : Nat := 4 + ackWidth
  if !hasMap then
    if length.val ≠ base then .Err .Length
    else .Ok (mptcp.Dss.mk dataAck none dataFin)
  else
    let dsnWidth : Nat := if longDsn then 8 else 4
    let mapped : Nat := base + dsnWidth + 6
    if length.val ≠ mapped ∧ length.val ≠ mapped + 2 then .Err .Length
    else
      have hbw : ackWidth ≤ 8 := by
        show (if hasAck then (if longAck then 8 else 4) else 0) ≤ 8
        cases hasAck <;> cases longAck <;> simp
      have hdw : dsnWidth ≤ 8 := by
        show (if longDsn then 8 else 4) ≤ 8
        cases longDsn <;> simp
      have hbase : base ≤ 12 := by
        show 4 + ackWidth ≤ 12
        omega
      let atU : Usize := UScalar.ofNatCore base (by scalar_tac)
      let dsnEnd : Usize := UScalar.ofNatCore (base + dsnWidth) (by scalar_tac)
      let s := sequenceVal buf atU longDsn
      let ssn := UScalar.cast .U32 (beOf buf dsnEnd 4#usize)
      let dll := UScalar.cast .U16 (beOf buf (UScalar.ofNatCore (base + dsnWidth + 4) (by
        have h24 : base + dsnWidth + 4 ≤ 24 := (by omega)
        scalar_tac)) 2#usize)
      let cs := if length.val = mapped then none
        else some (UScalar.cast .U16 (beOf buf (UScalar.ofNatCore (base + dsnWidth + 6) (by
          have h26 : base + dsnWidth + 6 ≤ 26 := (by omega)
          scalar_tac)) 2#usize))
      .Ok (mptcp.Dss.mk dataAck (some (mptcp.Mapping.mk s ssn dll cs)) dataFin)

theorem dss_effect (buf : Std.Array U8 40#usize) (length fl : U8) :
    mptcp.dss buf length fl = ok (dssEval buf length fl) := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by rw [dss_ack_eq]; rfl) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by rw [dss_long_ack_eq]; rfl) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by rw [dss_long_dsn_eq]; rfl) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by rw [dss_mapping_eq]; rfl) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by rw [dss_data_fin_eq]; rfl) (by decide)
  have hfrom : ∀ (n : Nat) (h1 : n < 2 ^ UScalarTy.U8.numBits),
      core.convert.num.FromUsizeU8.from (UScalar.ofNatCore (ty := .U8) n h1) =
        UScalar.ofNatCore (ty := .Usize) n (by
          have h1' : n < 256 := h1
          have h32 : 32 ≤ UScalarTy.Usize.numBits := by
            cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
          have hpow : 2 ^ 8 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by omega)
          omega) := fun _ _ =>
    UScalar.eq_of_val_eq (by simp [core.convert.num.FromUsizeU8.from_val_eq])
  unfold mptcp.dss dssEval
  simp only [lift, bind_ok, eA, ea, em, eM, eF]
  rcases (show fl.val % 2 = 0 ∨ fl.val % 2 = 1 by omega) with hA | hA <;>
  rcases (show fl.val / 2 % 2 = 0 ∨ fl.val / 2 % 2 = 1 by omega) with ha | ha <;>
  rcases (show fl.val / 4 % 2 = 0 ∨ fl.val / 4 % 2 = 1 by omega) with hM | hM <;>
  rcases (show fl.val / 8 % 2 = 0 ∨ fl.val / 8 % 2 = 1 by omega) with hm | hm
  all_goals
    simp [hA, ha, hM, hm, Nat.div_one, Nat.reducePow, sequence_effect, hfrom,
      u8_add_eq, usize_add_eq, core.convert.num.FromUsizeU8.from_val_eq,
      UScalar.ofNatCore_val_eq, u8_bne_lit, u8_eq_lit, be_effect]
  all_goals
    first
    | (by_cases hlen : length.val = 4 <;> simp [hlen])
    | (by_cases hlen : length.val = 8 <;> simp [hlen])
    | (by_cases hlen : length.val = 12 <;> simp [hlen])
    | (by_cases h1 : length.val = 14 <;> by_cases h2 : length.val = 16 <;> simp [h1, h2])
    | (by_cases h1 : length.val = 18 <;> by_cases h2 : length.val = 20 <;> simp [h1, h2])
    | (by_cases h1 : length.val = 22 <;> by_cases h2 : length.val = 24 <;> simp [h1, h2])
    | (by_cases h1 : length.val = 26 <;> by_cases h2 : length.val = 28 <;> simp [h1, h2])

/-! ## `capable_keys` and `capable` -/

def capableKeysEval (version flags algorithms : U8) (keys : mptcp.Keys) :
    core.result.Result mptcp.Capable mptcp.Error :=
  let v0Keys := match keys with
    | .Absent => false
    | .Sender _ => true
    | .Both _ _ => true
    | .Data _ _ _ _ => false
  if version.val = 0 ∧ !v0Keys then .Err .Length
  else
    .Ok (mptcp.Capable.mk version (flags.val / 128 % 2 == 1)
      (decide (version.val ≠ 0) && (flags.val / 32 % 2 == 1)) algorithms keys)

theorem capable_keys_effect (version flags algorithms : U8) (keys : mptcp.Keys) :
    mptcp.capable_keys version flags algorithms keys =
      ok (capableKeysEval version flags algorithms keys) := by
  have hA := u8_bit_and flags mptcp.CAPABLE_A 7 (by rw [capable_a_eq]; rfl) (by decide)
  have hC := u8_bit_and flags mptcp.CAPABLE_C 5 (by rw [capable_c_eq]; rfl) (by decide)
  unfold mptcp.capable_keys capableKeysEval
  cases keys <;>
  · simp only [lift, bind_ok, hA, hC, Nat.reducePow]
    simp only [u8_eq_zero, u8_bne_lit, Bool.not_false, Bool.not_true, and_false, and_true, ↓reduceIte]
    by_cases hv : version.val = 0 <;> simp [hv]

def capableEval (buf : Std.Array U8 40#usize) (length version flags : U8) :
    core.result.Result mptcp.Capable mptcp.Error :=
  let algorithms := if version.val = 0 then flags &&& mptcp.algorithm.ALL_V0 else flags &&& mptcp.algorithm.ALL
  if flags.val / 64 % 2 = 1 then .Err .Extensibility
  else if algorithms.val = 0 then .Err .Value
  else if 1 < version.val ∧ length.val ≠ 4 then .Err .Version
  else if length.val = 4 then capableKeysEval version flags algorithms .Absent
  else if length.val = 12 then capableKeysEval version flags algorithms (.Sender (beOf buf 4#usize 8#usize))
  else if length.val = 20 then
    capableKeysEval version flags algorithms (.Both (beOf buf 4#usize 8#usize) (beOf buf 12#usize 8#usize))
  else if length.val = 22 then
    capableKeysEval version flags algorithms
      (.Data (beOf buf 4#usize 8#usize) (beOf buf 12#usize 8#usize)
        (UScalar.cast .U16 (beOf buf 20#usize 2#usize)) none)
  else if length.val = 24 then
    capableKeysEval version flags algorithms
      (.Data (beOf buf 4#usize 8#usize) (beOf buf 12#usize 8#usize)
        (UScalar.cast .U16 (beOf buf 20#usize 2#usize))
        (some (UScalar.cast .U16 (beOf buf 22#usize 2#usize))))
  else .Err .Length

theorem capable_effect (buf : Std.Array U8 40#usize) (length version flags : U8) :
    mptcp.capable buf length version flags = ok (capableEval buf length version flags) := by
  have hB := u8_bit_and flags mptcp.CAPABLE_B 6 (by rw [capable_b_eq]; rfl) (by decide)
  unfold mptcp.capable capableEval
  simp only [lift, bind_ok, hB, Nat.reducePow, version_eq]
  have hgt : (version > 1#u8) = (1 < version.val) := by
    apply propext; constructor <;> intro h <;> scalar_tac
  simp only [hgt, u8_eq_zero, u8_bne_lit]
  have hlit : ∀ n : Nat, (UScalar.mk (BitVec.ofNat 8 n) : U8).val = n % 256 := fun _ => rfl
  by_cases hv0 : version.val = 0
  · simp only [hv0, ↓reduceIte, bind_ok, show ¬ (1 < (0 : Nat)) by decide, false_and, decide_false,
      Bool.false_and, Bool.false_eq_true]
    by_cases hb : flags.val / 64 % 2 = 1
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
    · simp only [hb, beq_iff_eq, ↓reduceIte, u8_eq_zero]
      by_cases halg : (flags &&& mptcp.algorithm.ALL_V0).val = 0
      · simp only [halg, ↓reduceIte]
      · simp only [halg, ↓reduceIte]
        split
        · simp [capable_keys_effect, lift, bind_ok, hlit]
        · simp [be_effect buf 4#usize 8#usize (by decide) (by decide), capable_keys_effect,
            lift, bind_ok, hlit]
        · simp [be_effect buf 4#usize 8#usize (by decide) (by decide),
            be_effect buf 12#usize 8#usize (by decide) (by decide), capable_keys_effect,
            lift, bind_ok, hlit]
        · simp [be_effect buf 4#usize 8#usize (by decide) (by decide),
            be_effect buf 12#usize 8#usize (by decide) (by decide),
            be_effect buf 20#usize 2#usize (by decide) (by decide), capable_keys_effect,
            lift, bind_ok, hlit]
        · simp [be_effect buf 4#usize 8#usize (by decide) (by decide),
            be_effect buf 12#usize 8#usize (by decide) (by decide),
            be_effect buf 20#usize 2#usize (by decide) (by decide),
            be_effect buf 22#usize 2#usize (by decide) (by decide), capable_keys_effect,
            show (24#8#uscalar : U8) = 24#u8 from rfl, lift, bind_ok, hlit]
        · rename_i h4 h12 h20 h22 h24
          have n4 := lit_ne h4 (by decide)
          have n12 := lit_ne h12 (by decide)
          have n20 := lit_ne h20 (by decide)
          have n22 := lit_ne h22 (by decide)
          have n24 := lit_ne h24 (by decide)
          simp [n4, n12, n20, n22, n24]
  · simp only [hv0, ↓reduceIte, bind_ok]
    by_cases hb : flags.val / 64 % 2 = 1
    · simp only [hb, beq_self_eq_true, ↓reduceIte]
    · simp only [hb, beq_iff_eq, ↓reduceIte, u8_eq_zero]
      by_cases halg : (flags &&& mptcp.algorithm.ALL).val = 0
      · simp only [halg, ↓reduceIte]
      · simp only [halg, ↓reduceIte]
        by_cases hvn : 1 < version.val ∧ length.val ≠ 4
        · simp only [hvn, hvn.1, hvn.2, ↓reduceIte, decide_true, Bool.true_and,
            decide_eq_false_iff_not, Bool.not_false]
          simp [hvn.1, hvn.2]
        · have hvn' : ¬ (1 < version.val ∧ (!decide (length.val = 4)) = true) := by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hvn
          have hvn'' : ¬ ((decide (1 < version.val) && !decide (length.val = 4)) = true) := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
              decide_eq_false_iff_not]; exact hvn
          simp only [hvn, hvn', hvn'', Bool.false_eq_true, ↓reduceIte]
          split
          · simp [capable_keys_effect, lift, bind_ok, hlit]
          · simp [be_effect buf 4#usize 8#usize (by decide) (by decide), capable_keys_effect,
              lift, bind_ok, hlit]
          · simp [be_effect buf 4#usize 8#usize (by decide) (by decide),
              be_effect buf 12#usize 8#usize (by decide) (by decide), capable_keys_effect,
              lift, bind_ok, hlit]
          · simp [be_effect buf 4#usize 8#usize (by decide) (by decide),
              be_effect buf 12#usize 8#usize (by decide) (by decide),
              be_effect buf 20#usize 2#usize (by decide) (by decide), capable_keys_effect,
              lift, bind_ok, hlit]
          · simp [be_effect buf 4#usize 8#usize (by decide) (by decide),
              be_effect buf 12#usize 8#usize (by decide) (by decide),
              be_effect buf 20#usize 2#usize (by decide) (by decide),
              be_effect buf 22#usize 2#usize (by decide) (by decide), capable_keys_effect,
              show (24#8#uscalar : U8) = 24#u8 from rfl, lift, bind_ok, hlit]
          · rename_i h4 h12 h20 h22 h24
            have n4 := lit_ne h4 (by decide)
            have n12 := lit_ne h12 (by decide)
            have n20 := lit_ne h20 (by decide)
            have n22 := lit_ne h22 (by decide)
            have n24 := lit_ne h24 (by decide)
            simp [n4, n12, n20, n22, n24]

/-! ## `decode` -/

def decodeEval (buf : Std.Array U8 40#usize) (length : U8) :
    core.result.Result mptcp.MptcpOption mptcp.Error :=
  let b2 := buf.val[2]!
  let fl := buf.val[3]!
  let low := b2.val % 16 % 2 == 1
  let st := b2.val / 16
  if st = 0 then
    match capableEval buf length (b2 &&& 15#u8) fl with
    | .Ok c => .Ok (.Capable c)
    | .Err e => .Err e
  else if st = 1 then
    match joinEval buf length low fl with
    | .Ok j => .Ok (.Join j)
    | .Err e => .Err e
  else if st = 2 then
    match dssEval buf length fl with
    | .Ok d => .Ok (.Dss d)
    | .Err e => .Err e
  else if st = 3 then
    match addAddrEval buf length low fl with
    | .Ok a => .Ok (.AddAddr a)
    | .Err e => .Err e
  else if st = 4 then
    if length.val < 4 then .Err .Length
    else .Ok (.RemoveAddr (fictionet_codec.parse.Span.mk 3#usize (core.convert.num.FromUsizeU8.from length)))
  else if st = 5 then
    if length.val ≠ 3 then .Err .Length else .Ok (.Prio low)
  else if st = 6 then
    if length.val ≠ 12 then .Err .Length else .Ok (.Fail (beOf buf 4#usize 8#usize))
  else if st = 7 then
    if length.val ≠ 12 then .Err .Length else .Ok (.FastClose (beOf buf 4#usize 8#usize))
  else if st = 8 then
    if length.val ≠ 4 then .Err .Length else .Ok (.TcpRst low fl)
  else if st = 15 then
    .Ok (.Experimental (b2 &&& 15#u8)
      (fictionet_codec.parse.Span.mk 3#usize (core.convert.num.FromUsizeU8.from length)))
  else .Err .Subtype

theorem decode_effect (buf : Std.Array U8 40#usize) (length : U8) :
    mptcp.decode buf length = ok (decodeEval buf length) := by
  unfold mptcp.decode decodeEval
  rw [arr_index buf 2#usize (by decide), arr_index buf 3#usize (by decide)]
  have h2 : (2#usize).val = 2 := rfl
  have h3 : (3#usize).val = 3 := rfl
  simp only [h2, h3, bind_ok, lift, shr4, low_eq]
  generalize hi1 : (⟨(buf.val[2]!).bv.ushiftRight 4⟩ : U8) = i1
  have hst : i1.val = (buf.val[2]!).val / 16 := by rw [← hi1, shr4_val]
  split
  · have hs : (buf.val[2]!).val / 16 = 0 := hst.symm
    simp only [hs, ↓reduceIte, capable_effect, bind_ok]
    cases capableEval buf length (buf.val[2]! &&& 15#u8) buf.val[3]! <;> rfl
  · have hs : (buf.val[2]!).val / 16 = 1 := hst.symm
    simp only [hs, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, join_effect, bind_ok]
    cases joinEval buf length ((buf.val[2]!).val % 16 % 2 == 1) buf.val[3]! <;> rfl
  · have hs : (buf.val[2]!).val / 16 = 2 := hst.symm
    simp only [hs, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte,
      dss_effect, bind_ok]
    cases dssEval buf length buf.val[3]! <;> rfl
  · have hs : (buf.val[2]!).val / 16 = 3 := hst.symm
    simp only [hs, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, ↓reduceIte, add_addr_effect, bind_ok]
    cases addAddrEval buf length ((buf.val[2]!).val % 16 % 2 == 1) buf.val[3]! <;> rfl
  · have hs : (buf.val[2]!).val / 16 = 4 := hst.symm
    have hlt : (length < 4#u8) = (length.val < 4) := by
      apply propext; constructor <;> intro h <;> scalar_tac
    simp only [hs, show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide,
      show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide, ↓reduceIte, hlt]
    by_cases h : length.val < 4 <;> simp [h]
  · have hs : (buf.val[2]!).val / 16 = 5 := hst.symm
    simp only [hs, show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide,
      show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide,
      show (5 : Nat) ≠ 4 by decide, ↓reduceIte, u8_bne_lit]
    by_cases h : length.val = 3 <;> simp [h]
  · have hs : (buf.val[2]!).val / 16 = 6 := hst.symm
    simp only [hs, show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide,
      show (6 : Nat) ≠ 2 by decide, show (6 : Nat) ≠ 3 by decide,
      show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide, ↓reduceIte, u8_bne_lit]
    by_cases h : length.val = 12 <;> simp [h, be_effect]
  · have hs : (buf.val[2]!).val / 16 = 7 := hst.symm
    simp only [hs, show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide,
      show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 3 by decide,
      show (7 : Nat) ≠ 4 by decide, show (7 : Nat) ≠ 5 by decide,
      show (7 : Nat) ≠ 6 by decide, ↓reduceIte, u8_bne_lit]
    by_cases h : length.val = 12 <;> simp [h, be_effect]
  · have hs : (buf.val[2]!).val / 16 = 8 := hst.symm
    simp only [hs, show (8 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 1 by decide,
      show (8 : Nat) ≠ 2 by decide, show (8 : Nat) ≠ 3 by decide,
      show (8 : Nat) ≠ 4 by decide, show (8 : Nat) ≠ 5 by decide,
      show (8 : Nat) ≠ 6 by decide, show (8 : Nat) ≠ 7 by decide, ↓reduceIte, u8_bne_lit]
    by_cases h : length.val = 4 <;> simp [h]
  · have hs : (buf.val[2]!).val / 16 = 15 := hst.symm
    simp only [hs, show (15 : Nat) ≠ 0 by decide, show (15 : Nat) ≠ 1 by decide,
      show (15 : Nat) ≠ 2 by decide, show (15 : Nat) ≠ 3 by decide,
      show (15 : Nat) ≠ 4 by decide, show (15 : Nat) ≠ 5 by decide,
      show (15 : Nat) ≠ 6 by decide, show (15 : Nat) ≠ 7 by decide,
      show (15 : Nat) ≠ 8 by decide, ↓reduceIte]
  · rename_i n0 n1 n2 n3 n4 n5 n6 n7 n8 n15
    have m0 := lit_ne n0 (by decide)
    have m1 := lit_ne n1 (by decide)
    have m2 := lit_ne n2 (by decide)
    have m3 := lit_ne n3 (by decide)
    have m4 := lit_ne n4 (by decide)
    have m5 := lit_ne n5 (by decide)
    have m6 := lit_ne n6 (by decide)
    have m7 := lit_ne n7 (by decide)
    have m8 := lit_ne n8 (by decide)
    have m15 := lit_ne n15 (by decide)
    rw [hst] at m0 m1 m2 m3 m4 m5 m6 m7 m8 m15
    simp only [m0, m1, m2, m3, m4, m5, m6, m7, m8, m15, ↓reduceIte]

end MptcpProofs.Effect
