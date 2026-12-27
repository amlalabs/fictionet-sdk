import DhcpOptionKind.Core

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpRead DhcpDecode

namespace DhcpOptionKind

open DhcpOptionKindInternal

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
    rw [hw, bind_ok, ih _ i (by omega) (by omega), pairsOf_addrsOf_drop_cons value pos.val (by omega)]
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
