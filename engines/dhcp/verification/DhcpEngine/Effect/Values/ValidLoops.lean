import DhcpEngine.Effect.Values.Decode

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineValues

/-! ## 3. Option value validation (`values.valid` and helpers) -/

theorem values_be16_spec (value : Slice U8) (pos : Usize)
    (h : pos.val + 1 < value.val.length) :
    ∃ r, values.be16 value pos = ok r ∧ r.val = DhcpDecode.w16 value.val pos.val := by
  unfold values.be16
  rw [DhcpArea.idx value pos (by omega), bind_ok]
  simp only [lift, bind_ok]
  have h0 := DhcpArea.u8_lt value.val[pos.val]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (U16.mul_spec (x := UScalar.cast .U16 value.val[pos.val]) (y := 256#u16)
      (by rw [DhcpDecode.cast16]; scalar_tac))
  have hi2v' : i2.val = value.val[pos.val].val * 256 := by
    rw [hi2v, DhcpDecode.cast16]; rfl
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have hi3v' : i3.val = pos.val + 1 := by simpa using hi3v
  rw [hi3, bind_ok]
  have hi3l : i3.val < value.val.length := by omega
  rw [DhcpArea.idx value i3 hi3l, bind_ok]
  have h1 := DhcpArea.u8_lt value.val[i3.val]
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (U16.add_spec (x := i2) (y := UScalar.cast .U16 value.val[i3.val])
      (by rw [DhcpDecode.cast16, hi2v']; scalar_tac))
  refine ⟨r, hr, ?_⟩
  rw [hrv, DhcpDecode.cast16, hi2v', ← DhcpDecode.getD_eq _ _ hi3l, hi3v',
    DhcpDecode.w16, DhcpDecode.getD_eq value.val pos.val (by omega)]

theorem values_be32_spec (value : Slice U8) (pos : Usize)
    (h : pos.val + 3 < value.val.length) :
    ∃ r, values.be32 value pos = ok r ∧ r.val = DhcpDecode.w32 value.val pos.val := by
  unfold values.be32
  obtain ⟨a, ha, hav⟩ := values_be16_spec value pos (by omega)
  rw [ha, bind_ok]
  simp only [lift, bind_ok]
  have ha16 := DhcpDecode.w16_lt value.val pos.val
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
    (U32.mul_spec (x := UScalar.cast .U32 a) (y := 65536#u32)
      (by rw [DhcpDecode.cast32, hav]; scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
  rw [hi3, bind_ok]
  obtain ⟨c, hc, hcv⟩ := values_be16_spec value i3 (by simp at hi3v; omega)
  rw [hc, bind_ok]
  have hc16 := DhcpDecode.w16_lt value.val i3.val
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (U32.add_spec (x := i2) (y := UScalar.cast .U32 c)
      (by rw [DhcpDecode.cast32, hcv]; rw [DhcpDecode.cast32, hav] at hi2v; scalar_tac))
  refine ⟨r, hr, ?_⟩
  rw [DhcpDecode.cast32] at hi2v hrv
  simp at hi3v
  rw [hrv, hi2v, hav, hcv, DhcpDecode.w32, hi3v]
  simp

theorem values_host_char_spec (x : U8) :
    values.host_char x =
      ok (Dhcp.isLetter ⟨x.bv⟩ || Dhcp.isDigit ⟨x.bv⟩ ||
        ((⟨x.bv⟩ : UInt8) == 45) || ((⟨x.bv⟩ : UInt8) == 46)) := by
  unfold values.host_char Dhcp.isLetter Dhcp.isDigit
  have htoNat : (⟨x.bv⟩ : UInt8).toNat = x.val := rfl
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
  · have := hlt48.mp c48; have n45 : x.val ≠ 45 := fun h => c45 (h45.mpr h)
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

private theorem drop_take_cons {α : Type _} (l : List α) (i n : Nat)
    (hi : i < n) (hn : n ≤ l.length) :
    (l.take n).drop i = l[i]'(by omega) :: (l.take n).drop (i + 1) := by
  have hlen : i < (l.take n).length := by rw [List.length_take]; omega
  rw [List.drop_eq_getElem_cons hlen]
  congr 1
  exact List.getElem_take

private theorem values_host_chars_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      values.host_chars_loop value n ok1 i =
        ok (ok1 && Dhcp.hostNameCharsOk (specBytes ((value.val.take n.val).drop i.val))) := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hk hi
    have heq : i.val = n.val := by omega
    rw [values.host_chars_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_take]; omega
    simp [hdrop, Dhcp.hostNameCharsOk]
  | succ k ih =>
    intro ok1 i hk hi
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [values.host_chars_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok]
    rw [values_host_char_spec, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok]
    rw [ih _ i2 (by omega) (by omega)]
    rw [drop_take_cons value.val i.val n.val hlt hn]
    simp [Dhcp.hostNameCharsOk, hi2v', Bool.and_assoc]

theorem values_host_chars_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    values.host_chars value n =
      ok (Dhcp.hostNameCharsOk (specBytes (value.val.take n.val))) := by
  unfold values.host_chars
  have h := values_host_chars_loop_spec value n hn n.val true 0#usize (by simp) (by simp)
  simpa using h

private theorem values_ascii_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      values.ascii_loop value n ok1 i =
        ok (ok1 && (specBytes ((value.val.take n.val).drop i.val)).all
          (fun x => x != 0 && x.toNat < 128)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 i hk hi
    rw [values.ascii_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_take]; omega
    simp [hdrop]
  | succ k ih =>
    intro ok1 i hk hi
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [values.ascii_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok]
    rw [ih _ i2 (by omega) (by omega)]
    rw [drop_take_cons value.val i.val n.val hlt hn]
    have hgt0 : decide (value.val[i.val] > 0#u8) = ((⟨value.val[i.val].bv⟩ : UInt8) != 0) := by
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, bne_iff_ne]
      change (0 < value.val[i.val].val) ↔ (⟨value.val[i.val].bv⟩ : UInt8) ≠ 0
      constructor
      · intro h0 heq
        have hval : (⟨value.val[i.val].bv⟩ : UInt8).toNat = 0 := by rw [heq]; rfl
        change value.val[i.val].val = 0 at hval
        omega
      · intro hne
        by_contra hle
        have hv0 : value.val[i.val].val = 0 := by omega
        apply hne
        apply UInt8.toNat.inj
        exact hv0
    simp only [hi2v', specBytes, List.map_cons, List.all_cons, Bool.and_assoc, hgt0]
    rfl

theorem values_ascii_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    values.ascii value n =
      ok ((specBytes (value.val.take n.val)).all (fun x => x != 0 && x.toNat < 128)) := by
  unfold values.ascii
  have h := values_ascii_loop_spec value n hn n.val true 0#usize (by simp) (by simp)
  simpa using h

private theorem stripTrailingNul_append_zero (s : Dhcp.Bytes) :
    Dhcp.stripTrailingNul (s ++ [0]) = Dhcp.stripTrailingNul s := by
  simp [Dhcp.stripTrailingNul]

private theorem stripTrailingNul_append_nonzero (s : Dhcp.Bytes) (x : UInt8) (hx : x ≠ 0) :
    Dhcp.stripTrailingNul (s ++ [x]) = s ++ [x] := by
  have hne : (x == 0) = false := beq_false_of_ne hx
  simp [Dhcp.stripTrailingNul, hne]

private theorem take_succ_eq_append {α : Type _} (l : List α) (i : Nat) (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ_eq_append_getElem hi]

private theorem values_stripped_loop_spec (value : Slice U8) :
    ∀ k (n i : Usize), value.val.length - i.val = k → i.val ≤ value.val.length →
      n.val ≤ i.val →
      specBytes (value.val.take n.val) = Dhcp.stripTrailingNul (specBytes (value.val.take i.val)) →
      ∃ res, values.stripped_loop value n i = ok res ∧
        res.val ≤ value.val.length ∧
        specBytes (value.val.take res.val) = Dhcp.stripTrailingNul (specBytes value.val) := by
  intro k
  induction k with
  | zero =>
    intro n i hk hi hni hinv
    have heq : i.val = value.val.length := by omega
    rw [values.stripped_loop]
    have hnot : ¬ (i < Slice.len value) := by
      change ¬ (i.val < value.val.length); omega
    simp only [hnot, ↓reduceIte]
    refine ⟨n, rfl, by omega, ?_⟩
    rw [hinv, heq, List.take_length]
  | succ k ih =>
    intro n i hk hi hni hinv
    have hlt : i.val < value.val.length := by omega
    have hlt_u : i < Slice.len value := hlt
    rw [values.stripped_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i hlt, bind_ok]
    obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    have htake : specBytes (value.val.take i3.val) =
        specBytes (value.val.take i.val) ++ [(⟨(value.val[i.val]'hlt).bv⟩ : UInt8)] := by
      unfold specBytes
      rw [hi3v', take_succ_eq_append value.val i.val hlt, List.map_append, List.map_singleton]
    cases hnz : ((value.val[i.val]'hlt) != 0#u8) with
    | true =>
      simp only [↓reduceIte, hi3, bind_ok]
      have hne0 : (⟨(value.val[i.val]'hlt).bv⟩ : UInt8) ≠ 0 := by
        intro h
        have hval : (value.val[i.val]'hlt).val = 0 := congrArg UInt8.toNat h
        have heq0 : (value.val[i.val]'hlt) = 0#u8 := (DhcpArea.u8_eq_iff _ _).mpr hval
        simp [heq0] at hnz
      apply ih i3 i3 (by omega) (by omega) (by omega)
      rw [htake, stripTrailingNul_append_nonzero _ _ hne0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi3]
      have h0 : (⟨(value.val[i.val]'hlt).bv⟩ : UInt8) = 0 := by
        have heq0 : (value.val[i.val]'hlt) = 0#u8 := by simpa using hnz
        exact UInt8.ext (by rw [heq0]; rfl)
      apply ih n i3 (by omega) (by omega) (by omega)
      rw [htake, h0, stripTrailingNul_append_zero, hinv]

theorem values_stripped_spec (value : Slice U8) :
    ∃ n, values.stripped value = ok n ∧
      n.val ≤ value.val.length ∧
      specBytes (value.val.take n.val) = Dhcp.stripTrailingNul (specBytes value.val) := by
  unfold values.stripped
  exact values_stripped_loop_spec value value.val.length 0#usize 0#usize
    (by simp) (by simp) (by simp) (by simp [Dhcp.stripTrailingNul])

private theorem values_netbios_loop_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) :
    ∀ k (label : Usize) (ok1 : Bool) (i : Usize), n.val - i.val = k → i.val ≤ n.val →
      label.val ≤ i.val →
      ∃ lbl ok2, values.netbios_loop value n label ok1 i = ok (lbl, ok2) ∧
        (lbl.val, ok2) = (specBytes ((value.val.take n.val).drop i.val)).foldl
          (fun (st : Nat × Bool) c =>
            if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63) else (st.1 + 1, st.2))
          (label.val, ok1) := by
  intro k
  induction k with
  | zero =>
    intro label ok1 i hk hi hlbl
    rw [values.netbios_loop]
    have hnot : ¬ (i < n) := by change ¬ (i.val < n.val); omega
    simp only [hnot, ↓reduceIte]
    have hdrop : (value.val.take n.val).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      rw [List.length_take]; omega
    exact ⟨label, ok1, rfl, by simp [hdrop]⟩
  | succ k ih =>
    intro label ok1 i hk hi hlbl
    have hlt : i.val < n.val := by omega
    have hlt_u : i < n := hlt
    rw [values.netbios_loop]
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpArea.idx value i (by omega), bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [drop_take_cons value.val i.val n.val hlt hn]
    dsimp only [specBytes]
    rw [List.map_cons, List.foldl_cons]
    have h46 : (value.val[i.val] = 46#u8) ↔ ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = true := by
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
      simpa [hi2v', hgt0, hle63, Bool.and_assoc] using hfold
    · have hdot' : ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = false := by
        cases h : ((⟨value.val[i.val].bv⟩ : UInt8) == 46)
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

theorem values_netbios_spec (value : Slice U8) (n : Usize)
    (hn : n.val ≤ value.val.length) (hroom : n.val + 35 ≤ Usize.max) :
    values.netbios value n =
      ok (Dhcp.netbiosScopeOk (specBytes (value.val.take n.val))) := by
  unfold values.netbios Dhcp.netbiosScopeOk
  rw [values_host_chars_spec value n hn, bind_ok]
  cases hhc : Dhcp.hostNameCharsOk (specBytes (value.val.take n.val)) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    obtain ⟨lbl, ok1, hloop, hfold⟩ :=
      values_netbios_loop_spec value n hn n.val 0#usize true 0#usize (by simp) (by simp) (by simp)
    rw [hloop, bind_ok]
    change (if ok1 = true then
        if lbl > 63#usize then ok false
        else if n = 0#usize then ok true
        else do
          let i ← n - 1#usize
          let i1 ← Slice.index_usize value i
          let dot ← if i1 = 46#u8 then ok 1#usize else ok 0#usize
          let i2 ← n + 35#usize
          let i3 ← i2 - dot
          ok (decide (i3 <= 255#usize))
      else ok false) = _
    have h0val : (0#usize).val = 0 := rfl
    rw [h0val, List.drop_zero] at hfold
    have hfold1 : lbl.val =
        ((specBytes (value.val.take n.val)).foldl
          (fun (st : Nat × Bool) c =>
            if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63) else (st.1 + 1, st.2))
          (0, true)).1 := congrArg Prod.fst hfold
    have hfold2 : ok1 =
        ((specBytes (value.val.take n.val)).foldl
          (fun (st : Nat × Bool) c =>
            if c == 46 then (0, st.2 && 0 < st.1 && st.1 ≤ 63) else (st.1 + 1, st.2))
          (0, true)).2 := congrArg Prod.snd hfold
    rw [← hfold1, ← hfold2]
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
        have hlen : (specBytes (value.val.take n.val)).length = n.val := by
          simp [List.length_take, Nat.min_eq_left hn]
        by_cases hn0 : n = 0#usize
        · simp [hn0]
        · have hnpos : 0 < n.val := by
            have : n.val ≠ 0 := fun h => hn0 ((usize_eq_iff _ _).mpr h)
            omega
          simp only [hn0, ↓reduceIte]
          have hne_empty : (specBytes (value.val.take n.val)).isEmpty = false := by
            cases h : specBytes (value.val.take n.val) with
            | nil => rw [h] at hlen; simp at hlen; omega
            | cons _ _ => rfl
          rw [hne_empty, Bool.false_or]
          obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
            (Usize.sub_spec (x := n) (y := 1#usize) (by change 1 ≤ n.val; omega))
          have hiv' : i.val = n.val - 1 := by
            have h1 := hiv.1
            change i.val = n.val - 1 at h1
            exact h1
          rw [hi, bind_ok, DhcpArea.idx value i (by omega), bind_ok]
          have hlast : (specBytes (value.val.take n.val)).getLast? =
              some (⟨value.val[i.val].bv⟩ : UInt8) := by
            rw [List.getLast?_eq_getElem?]
            rw [List.getElem?_eq_getElem (by rw [hlen]; omega)]
            simp [List.getElem_map, List.getElem_take, hiv', Nat.min_eq_left hn]
          rw [hlast]
          obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
            (Usize.add_spec (x := n) (y := 35#usize) (by change n.val + 35 ≤ Usize.max; omega))
          have hi2v' : i2.val = n.val + 35 := by
            change i2.val = n.val + 35 at hi2v
            exact hi2v
          have h46 : (value.val[i.val] = 46#u8) ↔
              ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = true := by
            simp only [beq_iff_eq, UInt8.ext_iff, DhcpArea.u8_eq_iff]; rfl
          have hopt_beq : (some (⟨value.val[i.val].bv⟩ : UInt8) == some 46) =
              ((⟨value.val[i.val].bv⟩ : UInt8) == 46) := rfl
          rw [hopt_beq]
          by_cases hdot : value.val[i.val] = 46#u8
          · have hdot' : ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = true := h46.mp hdot
            rw [hdot']
            simp only [hdot, ↓reduceIte, bind_ok, hi2]
            obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := i2) (y := 1#usize) (by change 1 ≤ i2.val; omega))
            have hi3v' : i3.val = n.val + 35 - 1 := by
              have h1 := hi3v.1
              change i3.val = i2.val - 1 at h1
              omega
            rw [hi3, bind_ok, Result.ok.injEq, hlen]
            change decide (i3.val ≤ (255#usize).val) = decide (n.val + 35 - 1 ≤ 255)
            rw [hi3v']; rfl
          · have hdot' : ((⟨value.val[i.val].bv⟩ : UInt8) == 46) = false := by
              cases h : ((⟨value.val[i.val].bv⟩ : UInt8) == 46)
              · rfl
              · exact absurd (h46.mpr h) hdot
            rw [hdot']
            simp only [hdot, Bool.false_eq_true, ↓reduceIte, bind_ok, hi2]
            obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := i2) (y := 0#usize) (by change 0 ≤ i2.val; omega))
            have hi3v' : i3.val = n.val + 35 := by
              have h1 := hi3v.1
              change i3.val = i2.val - 0 at h1
              omega
            rw [hi3, bind_ok, Result.ok.injEq, hlen]
            change decide (i3.val ≤ (255#usize).val) = decide (n.val + 35 - 0 ≤ 255)
            rw [hi3v']; rfl

private theorem be16_eq_w16 (value : Slice U8) (pos : Nat) (h : pos + 1 < value.val.length) :
    Dhcp.be16 (⟨value.val[pos].bv⟩ : UInt8) (⟨value.val[pos + 1].bv⟩ : UInt8) =
      UInt16.ofNat (DhcpDecode.w16 value.val pos) := by
  have hb := DhcpDecode.be16_wire value pos h
  rw [DhcpDecode.byteAt_wire value pos (by omega),
    DhcpDecode.byteAt_wire value (pos + 1) h] at hb
  exact hb

private theorem be32_eq_w32 (value : Slice U8) (pos : Nat) (h : pos + 3 < value.val.length) :
    Dhcp.be32 (⟨value.val[pos].bv⟩ : UInt8) (⟨value.val[pos + 1].bv⟩ : UInt8)
      (⟨value.val[pos + 2].bv⟩ : UInt8) (⟨value.val[pos + 3].bv⟩ : UInt8) =
      UInt32.ofNat (DhcpDecode.w32 value.val pos) := by
  have hw := DhcpDecode.word32_wire value pos h
  unfold Dhcp.word32 at hw
  rw [DhcpDecode.byteAt_wire value pos (by omega),
    DhcpDecode.byteAt_wire value (pos + 1) (by omega),
    DhcpDecode.byteAt_wire value (pos + 2) (by omega),
    DhcpDecode.byteAt_wire value (pos + 3) h] at hw
  exact hw

private theorem u16sOf_drop_step (value : Slice U8) (pos : Nat)
    (h : pos + 1 < value.val.length) :
    Dhcp.u16sOf (specBytes (value.val.drop pos)) =
      UInt16.ofNat (DhcpDecode.w16 value.val pos) ::
        Dhcp.u16sOf (specBytes (value.val.drop (pos + 2))) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]
  simp only [List.map_cons, Dhcp.u16sOf]
  rw [be16_eq_w16 value pos h]

private theorem addrsOf_drop_step4 (value : Slice U8) (pos : Nat)
    (h : pos + 3 < value.val.length) :
    Dhcp.addrsOf (specBytes (value.val.drop pos)) =
      UInt32.ofNat (DhcpDecode.w32 value.val pos) ::
        Dhcp.addrsOf (specBytes (value.val.drop (pos + 4))) := by
  rw [List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons h]
  simp only [List.map_cons, Dhcp.addrsOf]
  rw [be32_eq_w32 value pos h]

private theorem pairsOf_addrsOf_drop_step8 (value : Slice U8) (pos : Nat)
    (h : pos + 7 < value.val.length) :
    Dhcp.pairsOf (Dhcp.addrsOf (specBytes (value.val.drop pos))) =
      (UInt32.ofNat (DhcpDecode.w32 value.val pos),
       UInt32.ofNat (DhcpDecode.w32 value.val (pos + 4))) ::
        Dhcp.pairsOf (Dhcp.addrsOf (specBytes (value.val.drop (pos + 8)))) := by
  rw [addrsOf_drop_step4 value pos (by omega),
    addrsOf_drop_step4 value (pos + 4) (by omega)]
  rfl

private theorem values_routes_loop_spec (value : Slice U8)
    (hroom : value.val.length + 8 ≤ Usize.max) :
    ∀ k (ok1 : Bool) (pos : Usize), (value.val.length - pos.val) / 8 = k →
      pos.val ≤ value.val.length →
      values.routes_loop value ok1 pos =
        ok (ok1 && (Dhcp.pairsOf (Dhcp.addrsOf (specBytes (value.val.drop pos.val)))).all
          (fun p => p.1 != 0)) := by
  intro k
  induction k with
  | zero =>
    intro ok1 pos hk hpos
    have hlt8 : value.val.length - pos.val < 8 := by omega
    rw [values.routes_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 8#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 8 := by simpa using hiv
    rw [hi, bind_ok]
    have hnot : ¬ (i <= Slice.len value) := by
      change ¬ (i.val ≤ value.val.length); omega
    simp only [hnot, ↓reduceIte]
    have hrem : (specBytes (value.val.drop pos.val)).length < 8 := by
      simp [List.length_drop]; omega
    have hnil : Dhcp.pairsOf (Dhcp.addrsOf (specBytes (value.val.drop pos.val))) = [] := by
      generalize specBytes (value.val.drop pos.val) = l at hrem ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, t⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals (simp [Dhcp.addrsOf, Dhcp.pairsOf] at hrem ⊢; try omega)
    rw [hnil]
    simp
  | succ k ih =>
    intro ok1 pos hk hpos
    have hge8 : pos.val + 8 ≤ value.val.length := by omega
    rw [values.routes_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 8#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 8 := by simpa using hiv
    rw [hi, bind_ok]
    have hle : i <= Slice.len value := by
      change i.val ≤ value.val.length; omega
    simp only [hle, ↓reduceIte]
    obtain ⟨w, hw, hwv⟩ := values_be32_spec value pos (by omega)
    rw [hw, bind_ok]
    rw [ih _ i (by omega) (by omega)]
    rw [pairsOf_addrsOf_drop_step8 value pos.val (by omega)]
    have hne : (w != 0#u32) = (UInt32.ofNat (DhcpDecode.w32 value.val pos.val) != 0) := by
      rw [← hwv, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
      rfl
    simp [hiv', hne, Bool.and_assoc]

theorem values_routes_spec (value : Slice U8)
    (hroom : value.val.length + 8 ≤ Usize.max) :
    values.routes value =
      ok ((Dhcp.pairsOf (Dhcp.addrsOf (specBytes value.val))).all (fun p => p.1 != 0)) := by
  unfold values.routes
  have h := values_routes_loop_spec value hroom (value.val.length / 8) true 0#usize
    (by simp) (by simp)
  simpa using h

/-- All elements of `l` are at least `68`, nondecreasing, and the first (if any) is at least `prev`. -/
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

private theorem values_plateau_loop_spec (value : Slice U8)
    (hroom : value.val.length + 2 ≤ Usize.max) :
    ∀ k (ok1 : Bool) (prev : U16) (pos : Usize), (value.val.length - pos.val) / 2 = k →
      pos.val ≤ value.val.length →
      values.plateau_loop value ok1 prev pos =
        ok (ok1 && plateauTail prev.val (Dhcp.u16sOf (specBytes (value.val.drop pos.val)))) := by
  intro k
  induction k with
  | zero =>
    intro ok1 prev pos hk hpos
    have hlt2 : value.val.length - pos.val < 2 := by omega
    rw [values.plateau_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 2 := by simpa using hiv
    rw [hi, bind_ok]
    have hnot : ¬ (i <= Slice.len value) := by
      change ¬ (i.val ≤ value.val.length); omega
    simp only [hnot, ↓reduceIte]
    have hrem : (specBytes (value.val.drop pos.val)).length < 2 := by
      simp [List.length_drop]; omega
    have hnil : Dhcp.u16sOf (specBytes (value.val.drop pos.val)) = [] := by
      generalize specBytes (value.val.drop pos.val) = l at hrem ⊢
      rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [Dhcp.u16sOf] at hrem ⊢
    rw [hnil]
    simp [plateauTail]
  | succ k ih =>
    intro ok1 prev pos hk hpos
    have hge2 : pos.val + 2 ≤ value.val.length := by omega
    rw [values.plateau_loop]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
    have hiv' : i.val = pos.val + 2 := by simpa using hiv
    rw [hi, bind_ok]
    have hle : i <= Slice.len value := by
      change i.val ≤ value.val.length; omega
    simp only [hle, ↓reduceIte]
    obtain ⟨sz, hsz, hszv⟩ := values_be16_spec value pos (by omega)
    rw [hsz, bind_ok]
    rw [ih _ sz i (by omega) (by omega)]
    rw [u16sOf_drop_step value pos.val (by omega)]
    have hszNat : (UInt16.ofNat (DhcpDecode.w16 value.val pos.val)).toNat = sz.val := by
      rw [← hszv]; exact u16_ofNat_toNat sz
    simp [plateauTail, hiv', hszNat, Bool.and_assoc]

theorem values_plateau_spec (value : Slice U8)
    (hroom : value.val.length + 2 ≤ Usize.max) :
    values.plateau value =
      ok ((Dhcp.u16sOf (specBytes value.val)).all (fun x => 68 ≤ x.toNat) &&
        Dhcp.sortedNondecreasing (Dhcp.u16sOf (specBytes value.val))) := by
  unfold values.plateau
  have h := values_plateau_loop_spec value hroom (value.val.length / 2) true 0#u16 0#usize
    (by simp) (by simp)
  simpa [plateauTail_zero] using h

end DhcpEngineValues
