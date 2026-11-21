import SshProtoSpec

/-! # The SSH wire format, by itself

Properties of the RFC 4251 §5 data types and of the message codec of
`SshProtoSpec` (`encodeMsg`, `decodeMsg`), proved from their definitions
alone. No rule is stated here. -/

namespace Ssh
namespace WireProps

theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-! ## Big-endian numbers -/

theorem beNat_length (k n : Nat) : (beNat k n).length = k := by
  simp [beNat]

theorem beVal_beNat (k n : Nat) : beVal (beNat k n) = n % 256 ^ k := by
  have h : ((Wire.beBytes k n).map (fun b => UInt8.ofBitVec b.bv)).map
      (fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = Wire.beBytes k n := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (Wire.beBytes k n)]
    rfl
  simp only [beVal, beNat]
  rw [h, Wire.beNat_beBytes]

theorem beNat_beVal (d : Bytes) : beNat d.length (beVal d) = d := by
  have h : (d.map (fun b => (⟨b.toBitVec⟩ : Wire.Byte))).map (fun b => UInt8.ofBitVec b.bv) = d := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id d]
    rfl
  simp only [beVal, beNat]
  have hl : d.length = (d.map (fun b => (⟨b.toBitVec⟩ : Wire.Byte))).length := by simp
  rw [hl, Wire.beBytes_beNat, h]

/-! ## The RFC 4251 §5 readers on what the writers produce -/

theorem pTake_append (s r : Bytes) : pTake s.length (s ++ r) = .ok (s, r) := by
  simp [pTake]

theorem pU32_enc (x : UInt32) (r : Bytes) : pU32 (encU32 x ++ r) = .ok (x, r) := by
  have hl : (encU32 x).length = 4 := beNat_length 4 _
  simp only [pU32, bind, StateT.bind, pure, StateT.pure]
  rw [← hl, pTake_append]
  simp only [Except.bind, Except.pure, encU32, beVal_beNat]
  congr
  rw [Nat.mod_eq_of_lt (by have := x.toNat_lt; simpa using this)]
  simp

theorem pBool_enc (b : Bool) (r : Bytes) : pBool (encBool b ++ r) = .ok (b, r) := by
  cases b <;> rfl

theorem beNat_mod (k n : Nat) : beNat k (n % 256 ^ k) = beNat k n := by
  simp only [beNat]
  rw [Wire.beBytes_beNat.beBytes_mod]

theorem u32_toNat_ofNat (n : Nat) (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem pStr_enc (s r : Bytes) (h : s.length < 2 ^ 32) : pStr (encStr s ++ r) = .ok (s, r) := by
  simp only [pStr, bind, StateT.bind]
  have : encStr s ++ r = encU32 (UInt32.ofNat s.length) ++ (s ++ r) := by
    simp only [encStr, encU32, u32_toNat_ofNat _ h, List.append_assoc]
  rw [this, pU32_enc]
  simp only [Except.bind]
  rw [u32_toNat_ofNat _ h, pTake_append]

theorem pEnd_nil : pEnd [] = .ok ((), []) := rfl

theorem pRest_any (r : Bytes) : pRest r = .ok (r, []) := rfl

/-! ## mpint (RFC 4251 §5): the writer gives the minimal form of the value -/

theorem bitLenAux_spec : ∀ fuel x, x ≤ fuel →
    x < 2 ^ bitLenAux fuel x ∧ (0 < x → 2 ^ (bitLenAux fuel x - 1) ≤ x) := by
  intro fuel
  induction fuel with
  | zero => intro x hx; simp [bitLenAux]; omega
  | succ f ih =>
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [bitLenAux]
    · have hf : x / 2 ≤ f := by omega
      obtain ⟨h1, h2⟩ := ih (x / 2) hf
      simp only [bitLenAux, h0, ite_false]
      constructor
      · rw [Nat.add_comm, pow_succ]; omega
      · intro _
        rw [Nat.add_sub_cancel_left]
        by_cases hx2 : x / 2 = 0
        · have : bitLenAux f (x / 2) = 0 := by
            rw [hx2]; cases f <;> simp [bitLenAux]
          rw [this]; simp; omega
        · have := h2 (by omega)
          have hb : 1 ≤ bitLenAux f (x / 2) := by
            rcases Nat.eq_zero_or_pos (bitLenAux f (x / 2)) with h | h
            · rw [h] at h1; simp at h1; omega
            · exact h
          have : 2 ^ bitLenAux f (x / 2) = 2 * 2 ^ (bitLenAux f (x / 2) - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega

theorem bitLen_lt (x : Nat) : x < 2 ^ bitLen x := (bitLenAux_spec x x le_rfl).1

theorem bitLen_ge (x : Nat) (h : 0 < x) : 2 ^ (bitLen x - 1) ≤ x := (bitLenAux_spec x x le_rfl).2 h

theorem length_beNat_succ (k n : Nat) : (beNat (k + 1) n).length = 8 * 0 + (k + 1) := by
  simp [beNat_length]

theorem beNat_succ (k n : Nat) : beNat (k + 1) n = UInt8.ofNat (n / 256 ^ k) :: beNat k n := by
  simp only [beNat, Wire.beBytes, List.map_cons]
  rfl

theorem ofNat_toNat (x : Nat) : (UInt8.ofNat x).toNat = x % 256 := by
  simp

theorem pow256 (k : Nat) : (256 : Nat) ^ k = 2 ^ (8 * k) := by
  rw [pow_mul]; norm_num

theorem mpintMinimal_single (x : UInt8) : mpintMinimal [x] = (x != 0) := by
  revert x; decide

theorem mpintMinimal_cons2 (x y : UInt8) (rest : Bytes) :
    mpintMinimal (x :: y :: rest) = if x = 0 then decide (128 ≤ y) else if x = 255 then decide (y < 128) else true := by
  unfold mpintMinimal
  by_cases h0 : x = 0
  · subst h0; simp
  · by_cases h1 : x = 255
    · subst h1; simp
    · split <;> simp_all

theorem u8_eq_zero (x : Nat) : (UInt8.ofNat x = 0) ↔ x % 256 = 0 := by
  constructor
  · intro h; have := congrArg UInt8.toNat h; simpa using this
  · intro h; apply UInt8.toNat_inj.mp; simpa using h

theorem u8_eq_255 (x : Nat) : (UInt8.ofNat x = 255) ↔ x % 256 = 255 := by
  constructor
  · intro h; have := congrArg UInt8.toNat h; simpa using this
  · intro h; apply UInt8.toNat_inj.mp; simpa using h

theorem u8_le (x : Nat) (c : UInt8) : (c ≤ UInt8.ofNat x) ↔ c.toNat ≤ x % 256 := by
  rw [UInt8.le_iff_toNat_le]; simp

theorem u8_lt (x : Nat) (c : UInt8) : (UInt8.ofNat x < c) ↔ x % 256 < c.toNat := by
  rw [UInt8.lt_iff_toNat_lt]; simp

theorem two_pow_8 (j : Nat) : 2 ^ (8 * (j + 1)) = 256 * 2 ^ (8 * j) := by
  rw [show 8 * (j + 1) = 8 + 8 * j by ring, pow_add]; norm_num

theorem two_pow_8m1 (j : Nat) : 2 ^ (8 * (j + 1) - 1) = 128 * 2 ^ (8 * j) := by
  rw [show 8 * (j + 1) - 1 = 7 + 8 * j by omega, pow_add]; norm_num

/-- The leading byte of a `k+1`-byte big-endian value below `256^(k+1)`, and
the next one. -/
theorem div_mod_lead (V j : Nat) (h : V < 256 ^ (j + 1)) : V / 256 ^ j < 256 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  rw [pow_succ] at h; linarith

/-- The bytes `mpintBytes` writes are minimal and have the value written. -/
theorem mpintBytes_rep (v : Int) : MpintRep v (mpintBytes v) := by
  unfold MpintRep mpintBytes
  by_cases hz : v = 0
  · subst hz; simp [mpintMinimal, twosVal]
  rw [ite_neg' hz]
  by_cases hp : 0 < v
  · rw [ite_pos' hp]
    dsimp only
    generalize hn : v.toNat = n
    have hnv : (n : Int) = v := by omega
    have hn0 : 0 < n := by omega
    generalize hb : bitLen n = b
    have hlt : n < 2 ^ b := hb ▸ bitLen_lt n
    have hge : 2 ^ (b - 1) ≤ n := hb ▸ bitLen_ge n hn0
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h] at hlt; simp at hlt; omega
      · exact h
    generalize hk : (b + 8) / 8 = k
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hfit : n < 128 * 2 ^ (8 * j) := by
      rw [← two_pow_8m1]
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hlead : n / 256 ^ j < 128 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), pow256]; linarith
    rw [beNat_succ]
    constructor
    · cases j with
      | zero =>
        simp only [beNat, Wire.beBytes, List.map_nil, mpintMinimal_single]
        simp only [bne_iff_ne, ne_eq, u8_eq_zero]
        simp at hlead ⊢; omega
      | succ i =>
        rw [beNat_succ, mpintMinimal_cons2]
        by_cases h0 : UInt8.ofNat (n / 256 ^ (i + 1)) = 0
        · rw [ite_pos' h0]
          rw [u8_eq_zero, Nat.mod_eq_of_lt (by omega)] at h0
          have hsmall : n < 2 ^ (8 * (i + 1)) := by
            rw [← pow256]
            exact (Nat.div_eq_zero_iff_lt (by positivity)).mp h0
          have hbeq : b = 8 * (i + 1) := by
            rcases Nat.lt_or_ge (8 * (i + 1)) b with h | h
            · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 * (i + 1) ≤ b - 1 by omega)
              omega
            · omega
          simp only [decide_eq_true_eq, u8_le]
          have hlo : 128 * 256 ^ i ≤ n := by
            rw [pow256, ← two_pow_8m1, ← hbeq]; exact hge
          have hhi : n / 256 ^ i < 256 := div_mod_lead n i (by rw [pow256]; exact hsmall)
          rw [Nat.mod_eq_of_lt hhi]
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr hlo
        · rw [ite_neg' h0, ite_neg']
          rw [u8_eq_255, Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [twosVal]
      rw [ite_neg']
      · rw [← beNat_succ, beVal_beNat, Nat.mod_eq_of_lt]
        · exact hnv
        · rw [pow256, two_pow_8]; omega
      · rw [u8_le, Nat.mod_eq_of_lt (by omega)]; simp; omega
  · rw [ite_neg' hp]
    dsimp only
    generalize hm : (-v).toNat = m
    have hmv : (m : Int) = -v := by omega
    have hm0 : 0 < m := by omega
    generalize hb : bitLen (m - 1) = b
    have hlt : m - 1 < 2 ^ b := hb ▸ bitLen_lt (m - 1)
    generalize hk : (b + 8) / 8 = k
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hfit : m ≤ 128 * 2 ^ (8 * j) := by
      rw [← two_pow_8m1]
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show b ≤ 8 * (j + 1) - 1 by omega)
      omega
    have hP := two_pow_8 j
    have hval : 2 ^ (8 * (j + 1)) - m < 256 ^ (j + 1) := by rw [pow256]; omega
    have hlead : 128 ≤ (2 ^ (8 * (j + 1)) - m) / 256 ^ j := by
      rw [Nat.le_div_iff_mul_le (by positivity), pow256]; omega
    have hlead' : (2 ^ (8 * (j + 1)) - m) / 256 ^ j < 256 := div_mod_lead _ j hval
    rw [beNat_succ]
    constructor
    · cases j with
      | zero =>
        simp only [beNat, Wire.beBytes, List.map_nil, mpintMinimal_single]
        simp only [bne_iff_ne, ne_eq, u8_eq_zero]
        omega
      | succ i =>
        rw [beNat_succ, mpintMinimal_cons2]
        rw [ite_neg' (by rw [u8_eq_zero]; omega)]
        by_cases h1 : UInt8.ofNat ((2 ^ (8 * (i + 1 + 1)) - m) / 256 ^ (i + 1)) = 255
        · rw [ite_pos' h1]
          rw [u8_eq_255, Nat.mod_eq_of_lt hlead'] at h1
          simp only [decide_eq_true_eq, u8_lt]
          set V := 2 ^ (8 * (i + 1 + 1)) - m with hV
          have hV255 : 255 * 256 ^ (i + 1) ≤ V := by
            have := Nat.div_mul_le_self V (256 ^ (i + 1)); rw [h1] at this; omega
          have hP1 := two_pow_8 i
          rw [pow256] at hV255
          have hm1 : m ≤ 2 ^ (8 * (i + 1)) := by rw [hP] at hV; omega
          -- b = 8 * (i + 1), so m - 1 ≥ 2^(8(i+1)-1)
          have hpos : 0 < m - 1 := by
            by_contra hc
            have : m = 1 := by omega
            subst this
            simp [bitLen, bitLenAux] at hb
            omega
          have hge : 2 ^ (b - 1) ≤ m - 1 := hb ▸ bitLen_ge (m - 1) hpos
          have hbeq : b = 8 * (i + 1) := by
            rcases Nat.lt_or_ge b (8 * (i + 1)) with h | h
            · omega
            · rcases Nat.eq_or_lt_of_le h with h | h
              · omega
              · have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 * (i + 1) ≤ b - 1 by omega)
                omega
          rw [hbeq, two_pow_8m1] at hge
          have hrest : V - 255 * 2 ^ (8 * (i + 1)) < 128 * 2 ^ (8 * i) := by
            rw [hV, hP, hP1]; omega
          have hsplit : V / 256 ^ i = (V - 255 * 2 ^ (8 * (i + 1))) / 256 ^ i + 255 * 256 := by
            have : V = (V - 255 * 2 ^ (8 * (i + 1))) + (255 * 256) * 256 ^ i := by
              rw [hP1, pow256]; omega
            conv_lhs => rw [this]
            rw [Nat.add_mul_div_right _ _ (by positivity)]
          rw [hsplit, Nat.add_mul_mod_self_right]
          have : (V - 255 * 2 ^ (8 * (i + 1))) / 256 ^ i < 128 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), pow256]; exact hrest
          rw [Nat.mod_eq_of_lt (by omega)]
          simpa using this
        · rw [ite_neg' h1]
    · simp only [twosVal]
      rw [ite_pos']
      · rw [← beNat_succ, beVal_beNat, Nat.mod_eq_of_lt hval, beNat_length]
        rw [Nat.cast_sub (by omega)]
        push_cast
        omega
      · rw [u8_le, Nat.mod_eq_of_lt hlead']; simpa using hlead

theorem pMpint_enc (v : Int) (r : Bytes) (h : (mpintBytes v).length < 2 ^ 32) :
    pMpint (encMpint v ++ r) = .ok (v, r) := by
  obtain ⟨hmin, hval⟩ := mpintBytes_rep v
  simp only [pMpint, bind, StateT.bind, encMpint, pStr_enc _ _ h]
  simp [Except.bind, hmin, hval, pure, StateT.pure, Except.pure]

/-! ## name-list (RFC 4251 §5) -/

theorem splitOnByte_noSep (sep : UInt8) (x : Bytes) (h : sep ∉ x) : splitOnByte sep x = [x] := by
  induction x with
  | nil => rfl
  | cons b r ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [splitOnByte, Ne.symm h.1, ite_false, ih h.2]

theorem splitOnByte_sep (sep : UInt8) (x r : Bytes) (h : sep ∉ x) :
    splitOnByte sep (x ++ sep :: r) = x :: splitOnByte sep r := by
  induction x with
  | nil => simp [splitOnByte]
  | cons b x ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, splitOnByte, Ne.symm h.1, ite_false, ih h.2]

theorem splitOnByte_joinWith (sep : UInt8) (l : List Bytes) (hl : l ≠ []) (h : ∀ n ∈ l, sep ∉ n) :
    splitOnByte sep (joinWith sep l) = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => simp [joinWith, splitOnByte_noSep sep x (h x (by simp))]
    | cons y ys =>
      simp only [joinWith, List.append_assoc, List.singleton_append]
      rw [splitOnByte_sep sep x _ (h x (by simp))]
      rw [ih (by simp) (fun n hn => h n (List.mem_cons_of_mem _ hn))]

/-- A name of a name-list: what `splitNameList` accepts, without a comma. -/
def ListName (n : Bytes) : Prop := validListName n = true ∧ (44 : UInt8) ∉ n

theorem joinWith_ne_nil (sep : UInt8) (l : List Bytes) (hl : l ≠ []) (h : ∀ n ∈ l, n ≠ []) :
    joinWith sep l ≠ [] := by
  match l, hl with
  | [x], _ => simpa [joinWith] using h x (by simp)
  | x :: y :: ys, _ =>
    simp only [joinWith]
    have := h x (by simp)
    intro he
    simp at he

theorem splitNameList_joinWith (l : List Bytes) (h : ∀ n ∈ l, ListName n) :
    splitNameList (joinWith 44 l) = some l := by
  unfold splitNameList
  by_cases hl : l = []
  · subst hl; rfl
  · have hne : joinWith 44 l ≠ [] := joinWith_ne_nil 44 l hl (fun n hn => by
      intro e; have := (h n hn).1; subst e; simp [validListName] at this)
    rw [ite_neg' (by simpa using hne)]
    rw [splitOnByte_joinWith 44 l hl (fun n hn => (h n hn).2)]
    simp only [List.all_eq_true]
    rw [ite_pos' (fun n hn => (h n hn).1)]

theorem pNameList_enc (l : List Bytes) (r : Bytes) (h : ∀ n ∈ l, ListName n)
    (hlen : (joinWith 44 l).length < 2 ^ 32) : pNameList (encNameList l ++ r) = .ok (l, r) := by
  simp only [pNameList, bind, StateT.bind, encNameList, pStr_enc _ _ hlen]
  simp [Except.bind, splitNameList_joinWith l h, pure, StateT.pure, Except.pure]

/-! ## Names that the sender rules allow are list names -/

theorem validAlgName_listName (n : Bytes) (h : validAlgName n = true) : ListName n := by
  unfold validAlgName at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, -⟩, hv⟩, hc⟩, -⟩ := h
  refine ⟨?_, ?_⟩
  · unfold validListName
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      bne_iff_ne, ne_eq]
    refine ⟨⟨?_, fun b hb => ?_⟩, ?_⟩
    · intro e; subst e; simp at h1
    · have := hv b hb; simp only [isVisible, Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [isAscii, decide_eq_true_eq]
      have h2 := this.2
      rw [UInt8.le_iff_toNat_le] at h2
      rw [UInt8.lt_iff_toNat_lt]
      have e1 : (126 : UInt8).toNat = 126 := rfl
      have e2 : (128 : UInt8).toNat = 128 := rfl
      omega
    · intro e
      have hmem := List.mem_of_getLast? e
      have := hv 0 hmem; simp [isVisible] at this
  · intro hm; have : n.contains 44 = true := List.contains_iff_mem.mpr hm
    rw [this] at hc; exact absurd hc (by decide)

theorem mem_splitOnByte (sep : UInt8) (t : Bytes) :
    ∀ b ∈ t, b = sep ∨ ∃ p ∈ splitOnByte sep t, b ∈ p := by
  induction t with
  | nil => intro b hb; simp at hb
  | cons c r ih =>
    intro b hb
    simp only [splitOnByte]
    by_cases hc : c = sep
    · rw [ite_pos' hc]
      rcases List.mem_cons.mp hb with e | hr
      · left; rw [e, hc]
      · rcases ih b hr with e | ⟨p, hp, hbp⟩
        · left; exact e
        · right; exact ⟨p, List.mem_cons_of_mem _ hp, hbp⟩
    · rw [ite_neg' hc]
      rcases List.mem_cons.mp hb with e | hr
      · right
        split
        · exact ⟨[c], by simp, by simp [e]⟩
        · rename_i x xs _; exact ⟨c :: x, by simp, by simp [e]⟩
      · rcases ih b hr with e | ⟨p, hp, hbp⟩
        · left; exact e
        · right
          split
          · rename_i heq; rw [heq] at hp; simp at hp
          · rename_i x xs heq
            rw [heq] at hp
            rcases List.mem_cons.mp hp with e2 | hp2
            · subst e2; exact ⟨c :: p, by simp, List.mem_cons_of_mem _ hbp⟩
            · exact ⟨p, List.mem_cons_of_mem _ hp2, hbp⟩

theorem ascii_name_listName (n : Bytes) (hne : n ≠ [])
    (h : ∀ b ∈ n, b = 45 ∨ isAlpha b = true ∨ isDigit b = true) : ListName n := by
  have hb : ∀ b ∈ n, b.toNat ≠ 44 ∧ b.toNat < 128 ∧ b.toNat ≠ 0 := by
    intro b hbn
    rcases h b hbn with e | e | e
    · subst e; decide
    · simp only [isAlpha, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        UInt8.le_iff_toNat_le] at e
      have : (65 : UInt8).toNat = 65 := rfl
      have : (90 : UInt8).toNat = 90 := rfl
      have : (97 : UInt8).toNat = 97 := rfl
      have : (122 : UInt8).toNat = 122 := rfl
      omega
    · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at e
      have : (48 : UInt8).toNat = 48 := rfl
      have : (57 : UInt8).toNat = 57 := rfl
      omega
  refine ⟨?_, ?_⟩
  · unfold validListName
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      bne_iff_ne, ne_eq]
    refine ⟨⟨hne, fun b hbn => ?_⟩, ?_⟩
    · simp only [isAscii, decide_eq_true_eq, UInt8.lt_iff_toNat_lt]
      exact (hb b hbn).2.1
    · intro e
      have := (hb 0 (List.mem_of_getLast? e)).2.2
      exact this rfl
  · intro hm; exact (hb 44 hm).1 rfl

theorem validLangTag_listName (n : Bytes) (h : validLangTag n = true) (hne : n ≠ []) : ListName n := by
  apply ascii_name_listName n hne
  intro b hb
  rcases mem_splitOnByte 45 n b hb with e | ⟨p, hp, hbp⟩
  · left; exact e
  · right
    unfold validLangTag at h
    simp only [Bool.or_eq_true, List.isEmpty_iff] at h
    rcases h with e | h
    · exact absurd e hne
    · split at h
      · simp at h
      · rename_i q subs heq
        rw [heq] at hp
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        rcases List.mem_cons.mp hp with e | hs
        · subst e; left; exact h.1.2 b hbp
        · have := (h.2 p hs).2 b hbp
          simpa [Bool.or_eq_true] using this

/-! ## Messages: the decoder gives back what the encoder wrote -/

theorem pEnd_ok : pEnd [] = .ok ((), []) := rfl

theorem decodeMsg_cons (ctx : Ctx) (n : UInt8) (body : Bytes) :
    decodeMsg ctx (n :: body) = (pBody ctx n).run' body := rfl

theorem pStr_enc' (s : Bytes) (h : s.length < 2 ^ 32) : pStr (encStr s) = .ok (s, []) := by
  simpa using pStr_enc s [] h

theorem pU32_enc' (x : UInt32) : pU32 (encU32 x) = .ok (x, []) := by
  simpa using pU32_enc x []

theorem pBool_enc' (b : Bool) : pBool (encBool b) = .ok (b, []) := by
  cases b <;> rfl

theorem pMpint_enc' (v : Int) (h : (mpintBytes v).length < 2 ^ 32) : pMpint (encMpint v) = .ok (v, []) := by
  simpa using pMpint_enc v [] h

theorem pNameList_enc' (l : List Bytes) (h : ∀ n ∈ l, ListName n)
    (hlen : (joinWith 44 l).length < 2 ^ 32) : pNameList (encNameList l) = .ok (l, []) := by
  simpa using pNameList_enc l [] h hlen

theorem pTake_append' (n : Nat) (s r : Bytes) (h : s.length = n) : pTake n (s ++ r) = .ok (s, r) := by
  subst h; exact pTake_append s r

theorem pRest_ok (r : Bytes) : pRest r = .ok (r, []) := rfl

theorem encStr_length (s : Bytes) : (encStr s).length = 4 + s.length := by
  simp [encStr, beNat_length]

theorem encU32_length (x : UInt32) : (encU32 x).length = 4 := beNat_length 4 _

theorem encBool_length (b : Bool) : (encBool b).length = 1 := rfl

theorem encMpint_length (v : Int) : (encMpint v).length = 4 + (mpintBytes v).length := encStr_length _

theorem encNameList_length (l : List Bytes) : (encNameList l).length = 4 + (joinWith 44 l).length :=
  encStr_length _

/-- The decoding context in which message `m` is read as `m`: RFC 4253 §7.1 and
RFC 4250 give numbers 30 to 49 a meaning by key exchange method, RFC 4252 §7
and §8 give 60 a meaning by authentication method, and RFC 4254 §6 gives
channel requests their meaning by channel type. -/
def CtxFits (ctx : Ctx) : Msg → Prop
  | .kexdhInit _ | .kexdhReply .. => ctx.kex = some .dh
  | .kexEcdhInit _ | .kexEcdhReply .. => ctx.kex = some .ecdh
  | .kexGexRequestOld _ | .kexGexGroup .. | .kexGexInit _ | .kexGexReply .. | .kexGexRequest .. =>
    ctx.kex = some .gex
  | .userauthPkOk .. => ctx.auth = .publickey
  | .userauthPasswdChangereq .. => ctx.auth = .password
  | .channelRequest _ _ q =>
    match ctx.channelType with
    | some .session | none => ∀ n d, q = .other n d → n ∉ chanReqKnown
    | some _ => ∃ n d, q = .other n d
  | .unrecognized n _ =>
    ((n.toNat = 30 ∨ n.toNat = 31) → ctx.kex ≠ some .dh ∧ ctx.kex ≠ some .ecdh ∧ ctx.kex ≠ some .gex) ∧
    ((n.toNat = 32 ∨ n.toNat = 33 ∨ n.toNat = 34) → ctx.kex ≠ some .gex) ∧
    (n.toNat = 60 → ctx.auth = .other)
  | _ => True


/-- The simp set that runs the readers over what the writers produced. -/
macro "wire_run" : tactic => `(tactic| (
  simp (disch := first | omega | decide) only [decodeMsg_cons, pBody, UInt8.reduceToNat, StateT.run', bind, StateT.bind,
    pU32_enc, pStr_enc, pBool_enc, pMpint_enc, pU32_enc', pStr_enc', pBool_enc', pMpint_enc',
    pEnd_ok, pRest_ok, Except.bind, pure, StateT.pure, Except.pure, Functor.map, StateT.map, Except.map,
    List.nil_append, List.append_nil, ↓reduceIte, Bool.false_eq_true]))

macro "wire_len" : tactic => `(tactic| (
  simp only [encodeMsg, encAuthMethod, encGlobalReq, chanTypeData, chanReqData, encKexInit,
    List.length_append, encStr_length, encU32_length, encBool_length,
    encMpint_length, encNameList_length, List.length_singleton, List.length_cons, List.length_nil]
    at *))

macro "wire_shape" : tactic => `(tactic| (
  simp only [encodeMsg, encAuthMethod, encGlobalReq, encKexInit, List.append_assoc,
    List.singleton_append, List.cons_append]))

theorem decode_encode (ctx : Ctx) (m : Msg) (hv : m.SendValid) (hc : CtxFits ctx m)
    (hlen : (encodeMsg m).length < 2 ^ 32) : decodeMsg ctx (encodeMsg m) = .ok m := by
  cases m with
  | disconnect r d l => wire_len; wire_shape; wire_run
  | ignore d => wire_len; wire_shape; wire_run
  | unimplemented sq => wire_shape; wire_run
  | debug a ms l => wire_len; wire_shape; wire_run
  | serviceRequest n => wire_len; wire_shape; wire_run
  | serviceAccept n => wire_len; wire_shape; wire_run
  | newkeys => rfl
  | userauthSuccess => rfl
  | requestFailure => rfl
  | kexdhInit e => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexdhReply k f sg => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexEcdhInit q => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexEcdhReply k q sg => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexGexRequestOld n => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexGexRequest a n b => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; rw [ite_pos' hc]; wire_run
  | kexGexGroup p g => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | kexGexInit e => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; rw [ite_pos' hc]; wire_run
  | kexGexReply k f sg => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; rw [ite_pos' hc]; wire_run
  | userauthBanner ms l => wire_len; wire_shape; wire_run
  | userauthPkOk a b => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | userauthPasswdChangereq a b => simp only [CtxFits] at hc; wire_len; wire_shape; wire_run; simp only [hc]; wire_run
  | requestSuccess d => wire_shape; wire_run
  | channelOpenConfirmation r sn w mp d => wire_shape; wire_run
  | channelOpenFailure r c d l => wire_len; wire_shape; wire_run
  | channelWindowAdjust r b => wire_shape; wire_run
  | channelData r d => wire_len; wire_shape; wire_run
  | channelExtendedData r c d => wire_len; wire_shape; wire_run
  | channelEof r => wire_shape; wire_run
  | channelClose r => wire_shape; wire_run
  | channelSuccess r => wire_shape; wire_run
  | channelFailure r => wire_shape; wire_run
  | userauthFailure l ps =>
    simp only [Msg.SendValid] at hv
    have hl : ∀ n ∈ l, ListName n := fun n hn => validAlgName_listName n (hv.1 n hn)
    wire_len; wire_shape
    simp (disch := omega) only [decodeMsg_cons, pBody, UInt8.reduceToNat, StateT.run', bind, StateT.bind,
      pNameList_enc _ _ hl, pBool_enc', Except.bind, pEnd_ok, pure, StateT.pure, Except.pure,
      List.nil_append, Functor.map, Except.map]
  | userauthRequest u sv a =>
    cases a
    case other n f =>
      simp only [Msg.SendValid, AuthMethod.SendValid, authMethodKnown, List.mem_cons, not_or,
        List.not_mem_nil, not_false_eq_true, and_true] at hv
      obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hv
      wire_len; wire_shape; wire_run
      simp only [pAuthMethod, ite_neg' h1, ite_neg' h2, ite_neg' h3, ite_neg' h4]
      wire_run
    all_goals
      wire_len; wire_shape; wire_run
      simp (config := {decide := true}) only [pAuthMethod, ↓reduceIte]
      wire_run
  | globalRequest w q =>
    cases q
    case other n d =>
      simp only [Msg.SendValid, GlobalReq.SendValid, globalReqKnown, List.mem_cons, not_or,
        List.not_mem_nil, not_false_eq_true, and_true] at hv
      obtain ⟨-, h1, h2⟩ := hv
      wire_len; wire_shape; wire_run
      simp only [pGlobalReq, ite_neg' h1, ite_neg' h2]
      wire_run
    all_goals wire_len; wire_shape; wire_run; simp (config := {decide := true}) only [pGlobalReq, ↓reduceIte]
    all_goals wire_run
  | channelOpen sn w mp ty =>
    cases ty
    case other n d =>
      simp only [Msg.SendValid, ChanType.SendValid, chanTypeKnown, List.mem_cons, not_or,
        List.not_mem_nil, not_false_eq_true, and_true] at hv
      obtain ⟨-, h1, h2, h3, h4⟩ := hv
      wire_len; simp only [chanTypeName] at *; wire_shape; wire_run
      simp only [pChanType, ite_neg' h1, ite_neg' h2, ite_neg' h3, ite_neg' h4]
      wire_run
    all_goals wire_len; simp only [chanTypeName] at *; wire_shape; wire_run
    all_goals simp (config := {decide := true}) only [pChanType, ↓reduceIte]
    all_goals wire_run
  | channelRequest r w q =>
    simp only [CtxFits] at hc
    have hsess : ∀ n d, (ctx.channelType = some .session ∨ ctx.channelType = none) →
        q = .other n d → n ∉ chanReqKnown := by
      intro n d hct hq
      rcases hct with hct | hct <;> rw [hct] at hc <;> exact hc n d hq
    generalize hct : ctx.channelType = ct at hc
    rcases ct with _ | ty
    · -- no channel type known: the session meaning
      cases q
      case other n d =>
        have hk := hsess n d (Or.inr hct) rfl
        simp only [chanReqKnown, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
          and_true] at hk
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hk
        wire_len; simp only [chanReqName] at *; wire_shape; wire_run
        simp only [hct, pChanReq, ite_neg' h1, ite_neg' h2, ite_neg' h3, ite_neg' h4, ite_neg' h5, ite_neg' h6,
          ite_neg' h7, ite_neg' h8, ite_neg' h9, ite_neg' h10, ite_neg' h11]
        wire_run
      all_goals wire_len; simp only [chanReqName] at *; wire_shape; wire_run
      all_goals simp (config := {decide := true}) only [hct, pChanReq, ↓reduceIte]
      all_goals wire_run
    · cases ty
      case session =>
        cases q
        case other n d =>
          have hk := hsess n d (Or.inl hct) rfl
          simp only [chanReqKnown, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
            and_true] at hk
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hk
          wire_len; simp only [chanReqName] at *; wire_shape; wire_run
          simp only [hct, pChanReq, ite_neg' h1, ite_neg' h2, ite_neg' h3, ite_neg' h4, ite_neg' h5, ite_neg' h6,
            ite_neg' h7, ite_neg' h8, ite_neg' h9, ite_neg' h10, ite_neg' h11]
          wire_run
        all_goals wire_len; simp only [chanReqName] at *; wire_shape; wire_run
        all_goals simp (config := {decide := true}) only [hct, pChanReq, ↓reduceIte]
        all_goals wire_run
      all_goals
        obtain ⟨n, d, rfl⟩ := hc
        wire_len; simp only [chanReqName] at *; wire_shape; wire_run
        simp only [hct]
        wire_run
  | kexinit k =>
    obtain ⟨c, ka, hk, ec, es, mc, ms, cc, cs, lc, ls, f, rsv⟩ := k
    simp only [Msg.SendValid, KexInit.SendValid, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hv
    obtain ⟨hcookie, ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩, ⟨-, h5⟩, ⟨-, h6⟩, ⟨-, h7⟩, ⟨-, h8⟩⟩,
      ⟨h9, h10⟩, -⟩ := hv
    have a1 : ∀ n ∈ ka, ListName n := fun n hn => validAlgName_listName n (h1 n hn)
    have a2 : ∀ n ∈ hk, ListName n := fun n hn => validAlgName_listName n (h2 n hn)
    have a3 : ∀ n ∈ ec, ListName n := fun n hn => validAlgName_listName n (h3 n hn)
    have a4 : ∀ n ∈ es, ListName n := fun n hn => validAlgName_listName n (h4 n hn)
    have a5 : ∀ n ∈ mc, ListName n := fun n hn => validAlgName_listName n (h5 n hn)
    have a6 : ∀ n ∈ ms, ListName n := fun n hn => validAlgName_listName n (h6 n hn)
    have a7 : ∀ n ∈ cc, ListName n := fun n hn => validAlgName_listName n (h7 n hn)
    have a8 : ∀ n ∈ cs, ListName n := fun n hn => validAlgName_listName n (h8 n hn)
    have a9 : ∀ n ∈ lc, ListName n := fun n hn => validLangTag_listName n (h9 n hn).1 (h9 n hn).2
    have a10 : ∀ n ∈ ls, ListName n := fun n hn => validLangTag_listName n (h10 n hn).1 (h10 n hn).2
    wire_len; wire_shape
    simp (disch := omega) only [decodeMsg_cons, pBody, UInt8.reduceToNat, StateT.run', bind, StateT.bind,
      pTake_append' 16 c _ hcookie, pNameList_enc _ _ a1, pNameList_enc _ _ a2, pNameList_enc _ _ a3,
      pNameList_enc _ _ a4, pNameList_enc _ _ a5, pNameList_enc _ _ a6, pNameList_enc _ _ a7,
      pNameList_enc _ _ a8, pNameList_enc _ _ a9, pNameList_enc _ _ a10, pBool_enc, pU32_enc',
      Except.bind, pEnd_ok, pure, StateT.pure, Except.pure, List.nil_append, Functor.map, Except.map]
  | unrecognized n b =>
    simp only [CtxFits] at hc
    simp only [Msg.SendValid, fixedNumbers] at hv
    obtain ⟨h0, hfix⟩ := hv
    obtain ⟨c1, c2, c3⟩ := hc
    simp only [encodeMsg, List.singleton_append, decodeMsg_cons]
    have hn := n.toNat_lt
    simp only [pBody]
    split
    all_goals try (rename_i heq; exfalso; rw [heq] at hfix; exact hfix (by decide))
    case h_9 heq | h_10 heq =>
      obtain ⟨d1, d2, d3⟩ := c1 (by omega)
      generalize ctx.kex = kk at *
      rcases kk with _ | ⟨_ | _ | _ | _⟩
      all_goals first | exact absurd rfl d1 | exact absurd rfl d2 | exact absurd rfl d3 | wire_run
    case h_11 heq | h_12 heq | h_13 heq =>
      rw [ite_neg' (c2 (by omega))]
      wire_run
    case h_18 heq =>
      rw [c3 heq]
      wire_run
    case h_33 =>
      wire_run

/-- One meaning: two messages that decode back from their encodings in the same
context and share a payload are the same message. -/
theorem encode_injective (ctx : Ctx) (m₁ m₂ : Msg)
    (h₁ : decodeMsg ctx (encodeMsg m₁) = .ok m₁) (h₂ : decodeMsg ctx (encodeMsg m₂) = .ok m₂)
    (h : encodeMsg m₁ = encodeMsg m₂) : m₁ = m₂ := by
  rw [h, h₂] at h₁
  exact (Except.ok.inj h₁).symm

/-- The roundtrip in `MaySendIn` is implied by the sender rule and the context:
a message whose sender rule holds, read in a context that gives its number
this meaning, with a payload a packet can carry, is one the side may send there
(as far as roles allow). -/
theorem maySendIn_of_sendValid (ctx : Ctx) (side : Side) (m : Msg)
    (hrole : senderOf m = none ∨ senderOf m = some side) (hv : m.SendValid) (hc : CtxFits ctx m)
    (hlen : (encodeMsg m).length < 2 ^ 32) : MaySendIn ctx side m :=
  ⟨⟨hrole, hv⟩, decode_encode ctx m hv hc hlen⟩

/-! ## The identification line (RFC 4253 §4.2) -/

theorem splitLine_append (l rest : Bytes) (h : (10 : UInt8) ∉ l) :
    splitLine (l ++ 10 :: rest) = some (l, rest) := by
  induction l with
  | nil => simp [splitLine]
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, splitLine, Ne.symm h.1, ite_false, ih h.2]

theorem versionChar_ne (b : UInt8) (h : versionChar b = true) :
    b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 32 ∧ b ≠ 45 ∧ b ≠ 13 := by
  revert b; decide

/-- The bytes of the identification line after the software version. -/
def commentsPart : Option Bytes → Bytes
  | none => []
  | some c => 32 :: c

/-- The protoversions a sender may write: "2.0" (§4.2: "the 'protoversion'
MUST be "2.0""), and "1.99" for a compatibility server (§5.1). -/
theorem proto_facts {pv : Bytes} (hp : pv = nm "2.0" ∨ pv = nm "1.99") :
    pv.all versionChar = true ∧ (45 : UInt8) ∉ pv ∧ (10 : UInt8) ∉ pv ∧ (0 : UInt8) ∉ pv := by
  rcases hp with rfl | rfl <;> decide

/-- An identification body written under the sender rules (protoversion
"2.0" or "1.99", version characters, comments without null or LF) starts
with "SSH-", has no LF and no null, and parses back to the identification
under any accepted versions that include its protoversion. -/
theorem identBody_reads (accepted : List Bytes) (i : Ident)
    (hp : i.proto = nm "2.0" ∨ i.proto = nm "1.99") (hacc : i.proto ∈ accepted)
    (hs : i.software.all versionChar = true)
    (hc : ∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) :
    (∀ r, startsWithSSH (identBody i ++ r) = true) ∧ (10 : UInt8) ∉ identBody i ∧
    (0 : UInt8) ∉ identBody i ∧ parseIdentBody accepted (identBody i) = .ok i := by
  obtain ⟨hall, h45, hp10, hp0⟩ := proto_facts hp
  generalize hcmdef : commentsPart i.comments = cm
  have hbody : identBody i = nm "SSH-" ++ (i.proto ++ 45 :: (i.software ++ cm)) := by
    rw [← hcmdef]
    cases hcm : i.comments <;> simp [identBody, hcm, commentsPart]
  have hsw : ∀ b ∈ i.software, b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 32 := fun b hb => by
    have := versionChar_ne b (List.all_eq_true.mp hs b hb)
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have hcm10 : (10 : UInt8) ∉ cm ∧ (0 : UInt8) ∉ cm := by
    rw [← hcmdef]
    cases hcm : i.comments with
    | none => simp [commentsPart]
    | some c =>
      obtain ⟨h0, h10⟩ := hc c hcm
      simp only [commentsPart, List.mem_cons, not_or]
      exact ⟨⟨by decide, fun h => h10 (List.contains_iff_mem.mpr h)⟩,
        ⟨by decide, fun h => h0 (List.contains_iff_mem.mpr h)⟩⟩
  have hn10 : (10 : UInt8) ∉ identBody i := by
    rw [hbody]
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨by decide, hp10, by decide, fun h => (hsw _ h).2.1 rfl, hcm10.1⟩
  have hn0 : (0 : UInt8) ∉ identBody i := by
    rw [hbody]
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨by decide, hp0, by decide, fun h => (hsw _ h).1 rfl, hcm10.2⟩
  have hstart : ∀ r, startsWithSSH (identBody i ++ r) = true := by
    intro r
    simp only [startsWithSSH, hbody, List.append_assoc]
    rw [List.take_left' (by decide)]
    simp
  have htw : (i.software ++ cm).takeWhile (· != 32) = i.software := by
    rw [List.takeWhile_append_of_pos (by intro b hb; simpa using (hsw b hb).2.2)]
    rw [← hcmdef]; cases i.comments <;> simp [commentsPart]
  have hsplit2 : ∃ x xs, splitOnByte 45 (i.software ++ cm) = x :: xs := by
    cases h : splitOnByte 45 (i.software ++ cm) with
    | nil =>
      exfalso
      cases hx : i.software ++ cm with
      | nil => rw [hx] at h; simp [splitOnByte] at h
      | cons b r =>
        rw [hx] at h
        simp only [splitOnByte] at h
        split at h
        · simp at h
        · split at h <;> simp at h
    | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨x, xs, hx⟩ := hsplit2
  have hparse : parseIdentBody accepted (identBody i) = .ok i := by
    unfold parseIdentBody
    rw [ite_neg' (by intro h; exact hn0 (List.contains_iff_mem.mp h))]
    have hdrop : (identBody i).drop 4 = i.proto ++ 45 :: (i.software ++ cm) := by
      rw [hbody, List.drop_left' (by decide)]
    simp only [hdrop]
    rw [splitOnByte_sep 45 i.proto _ h45, hx]
    simp only
    have hd2 : (i.proto ++ 45 :: (i.software ++ cm)).drop (i.proto.length + 1) = i.software ++ cm := by
      rw [show i.proto.length + 1 = (i.proto ++ [45]).length by simp]
      rw [show i.proto ++ 45 :: (i.software ++ cm) = (i.proto ++ [45]) ++ (i.software ++ cm) by simp]
      rw [List.drop_left]
    rw [hd2, htw, List.drop_left]
    simp only [hall, hs, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ite_neg' (by simpa using hacc)]
    rw [← hcmdef]
    obtain ⟨p, sw, cmt⟩ := i
    cases cmt <;> simp [commentsPart]
  exact ⟨hstart, hn10, hn0, hparse⟩

theorem identBody_noLF (i : Ident) (hv : i.SendValid) : (10 : UInt8) ∉ identBody i ∧ (0 : UInt8) ∉ identBody i := by
  obtain ⟨hp, hs, hc, -⟩ := hv
  obtain ⟨-, h10, h0, -⟩ := identBody_reads [nm "2.0"] i (Or.inl hp) (by simp [hp]) hs hc
  exact ⟨h10, h0⟩

/-- The pieces of reading an identification line written under the sender
rules: it starts with "SSH-", the line ends at its LF, and its body parses
back to the identification under any accepted versions that include "2.0". -/
theorem identLine_reads (mode : IdentMode) (accepted : List Bytes) (hacc : nm "2.0" ∈ accepted)
    (i : Ident) (rest : Bytes) (hv : i.SendValid) :
    startsWithSSH (identLine i ++ rest) = true ∧
    takeIdentLine mode (identLine i ++ rest) = .ok (identBody i, rest) ∧
    startsWithSSH (identBody i) = true ∧
    parseIdentBody accepted (identBody i) = .ok i := by
  obtain ⟨hp, hs, hc, hlen⟩ := hv
  obtain ⟨hstartB, hnl, -, hparse⟩ := identBody_reads accepted i (Or.inl hp) (hp ▸ hacc) hs hc
  have hline : identLine i ++ rest = (identBody i ++ [13]) ++ 10 :: rest := by
    simp [identLine]
  have hsplit : splitLine (identLine i ++ rest) = some (identBody i ++ [13], rest) := by
    rw [hline]; apply splitLine_append
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hnl, by decide⟩
  have hstart : startsWithSSH (identLine i ++ rest) = true := by
    rw [identLine, List.append_assoc]; exact hstartB _
  have hll : (identLine i).length = (identBody i).length + 2 := by simp [identLine]
  have htake : takeIdentLine mode (identLine i ++ rest) = .ok (identBody i, rest) := by
    unfold takeIdentLine
    rw [hsplit]
    simp only
    rw [ite_neg' (by simp; omega)]
    simp [stripCR]
  have hstart2 : startsWithSSH (identBody i) = true := by
    simpa using hstartB []
  exact ⟨hstart, htake, hstart2, hparse⟩

/-- A client reads back the identification line a server wrote under the
sender rules, with no lines before it, and the bytes after it. -/
theorem recvServerIdent_identLine (mode : IdentMode) (i : Ident) (rest : Bytes) (hv : i.SendValid) :
    recvServerIdent mode (identLine i ++ rest) = .ok ([], i, rest) := by
  obtain ⟨hstart, htake, -, hparse⟩ := identLine_reads mode clientAccepts (by decide) i rest hv
  unfold recvServerIdent
  simp only [recvServerIdentAux, hstart, ite_true, htake, hparse]

/-- A server reads back the identification line a client wrote under the
sender rules, and the bytes after it. -/
theorem recvClientIdent_identLine (mode : IdentMode) (i : Ident) (rest : Bytes) (hv : i.SendValid) :
    recvClientIdent mode (identLine i ++ rest) = .ok (i, rest) := by
  obtain ⟨-, htake, hstart, hparse⟩ := identLine_reads mode serverAccepts (by decide) i rest hv
  unfold recvClientIdent
  simp only [htake, hstart, Bool.not_true, Bool.false_eq_true, ite_false, hparse]

/-! ## The readers accept exactly the RFC 4251 §5 encodings, each with one meaning -/

theorem beVal_lt (d : Bytes) : beVal d < 256 ^ d.length := by
  have := Wire.beNat_lt (d.map (fun b => (⟨b.toBitVec⟩ : Wire.Byte)))
  simpa [beVal] using this

theorem pTake_inv (n : Nat) (s a r : Bytes) (h : pTake n s = .ok (a, r)) : s = a ++ r ∧ a.length = n := by
  unfold pTake at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(List.take_append_drop n s).symm, ?_⟩
    simp; omega

/-- uint32: the reader reads four bytes, and they are the writer's bytes of
the value read. -/
theorem pU32_inv (s r : Bytes) (x : UInt32) (h : pU32 s = .ok (x, r)) : s = encU32 x ++ r := by
  simp only [pU32, bind, StateT.bind, pure, StateT.pure] at h
  cases ht : pTake 4 s with
  | error e => rw [ht] at h; cases h
  | ok ar =>
    obtain ⟨a, r'⟩ := ar
    rw [ht] at h
    simp only [Except.bind, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, hl⟩ := pTake_inv 4 s a r' ht
    congr 1
    have hlt := beVal_lt a
    rw [hl] at hlt
    simp only [encU32, UInt32.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (by simpa using hlt), ← hl, beNat_beVal]

theorem pU32_iff (s r : Bytes) (x : UInt32) : pU32 s = .ok (x, r) ↔ s = encU32 x ++ r :=
  ⟨pU32_inv s r x, fun h => h ▸ pU32_enc x r⟩

/-- boolean: any byte is read, nonzero as TRUE (RFC 4251 §5). -/
theorem pBool_iff (s r : Bytes) (b : Bool) : pBool s = .ok (b, r) ↔ ∃ c, s = c :: r ∧ b = (c != 0) := by
  constructor
  · intro h
    cases s with
    | nil => cases h
    | cons c rest =>
      simp only [pBool, bind, StateT.bind, pByte, Except.bind, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨c, by rw [h.2], h.1.symm⟩
  · rintro ⟨c, rfl, rfl⟩
    rfl

/-- string: a uint32 length and exactly that many bytes. -/
theorem pStr_inv (s r x : Bytes) (h : pStr s = .ok (x, r)) : s = encStr x ++ r ∧ x.length < 2 ^ 32 := by
  simp only [pStr, bind, StateT.bind] at h
  cases hu : pU32 s with
  | error e => rw [hu] at h; cases h
  | ok nr =>
    obtain ⟨n, s1⟩ := nr
    rw [hu] at h
    simp only [Except.bind] at h
    obtain ⟨hs1, hl⟩ := pTake_inv _ _ _ _ h
    have hs := pU32_inv _ _ _ hu
    have hn := n.toNat_lt
    refine ⟨?_, by rw [hl]; simpa using hn⟩
    rw [hs, hs1]
    simp only [encStr, encU32, hl, List.append_assoc]

theorem pStr_iff (s r x : Bytes) : pStr s = .ok (x, r) ↔ s = encStr x ++ r ∧ x.length < 2 ^ 32 :=
  ⟨pStr_inv s r x, fun ⟨h1, h2⟩ => h1 ▸ pStr_enc x r h2⟩

theorem splitOnByte_ne_nil (sep : UInt8) (d : Bytes) : splitOnByte sep d ≠ [] := by
  cases d with
  | nil => simp [splitOnByte]
  | cons b r =>
    simp only [splitOnByte]
    split
    · simp
    · split <;> simp

theorem joinWith_splitOnByte (sep : UInt8) (d : Bytes) : joinWith sep (splitOnByte sep d) = d := by
  induction d with
  | nil => rfl
  | cons b r ih =>
    simp only [splitOnByte]
    by_cases hb : b = sep
    · rw [ite_pos' hb, hb]
      obtain ⟨x, xs, hx⟩ : ∃ x xs, splitOnByte sep r = x :: xs := by
        cases h : splitOnByte sep r with
        | nil => exact absurd h (splitOnByte_ne_nil sep r)
        | cons x xs => exact ⟨x, xs, rfl⟩
      rw [hx] at ih ⊢
      simp only [joinWith, List.nil_append, List.singleton_append]
      rw [ih]
    · rw [ite_neg' hb]
      cases h : splitOnByte sep r with
      | nil => exact absurd h (splitOnByte_ne_nil sep r)
      | cons x xs =>
        rw [h] at ih
        cases xs with
        | nil => simp only [joinWith] at ih ⊢; rw [ih]
        | cons y ys =>
          simp only [joinWith, List.cons_append] at ih ⊢
          rw [← ih]

theorem not_mem_splitOnByte (sep : UInt8) (d : Bytes) : ∀ x ∈ splitOnByte sep d, sep ∉ x := by
  induction d with
  | nil => simp [splitOnByte]
  | cons b r ih =>
    intro x hx
    simp only [splitOnByte] at hx
    by_cases hb : b = sep
    · rw [ite_pos' hb] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx
    · rw [ite_neg' hb] at hx
      split at hx
      · simp at hx; subst hx; simp [Ne.symm hb]
      · rename_i y ys heq
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm hb, ih y (by rw [heq]; exact List.mem_cons_self)⟩
        · exact ih x (by rw [heq]; exact List.mem_cons_of_mem _ hx)

/-- name-list: the reader accepts exactly the strings whose comma-separated
parts are list names, and the list it gives back is written as the same
bytes. -/
theorem pNameList_inv (s r : Bytes) (l : List Bytes) (h : pNameList s = .ok (l, r)) :
    s = encNameList l ++ r ∧ (∀ n ∈ l, ListName n) ∧ (joinWith 44 l).length < 2 ^ 32 := by
  simp only [pNameList, bind, StateT.bind] at h
  cases hs : pStr s with
  | error e => rw [hs] at h; cases h
  | ok dr =>
    obtain ⟨d, s1⟩ := dr
    rw [hs] at h
    simp only [Except.bind] at h
    obtain ⟨hsd, hlen⟩ := pStr_inv _ _ _ hs
    cases hsp : splitNameList d with
    | none => rw [hsp] at h; cases h
    | some l' =>
      rw [hsp] at h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold splitNameList at hsp
      by_cases he : d.isEmpty
      · rw [ite_pos' he] at hsp
        cases hsp
        have : d = [] := List.isEmpty_iff.mp he
        subst this
        exact ⟨hsd, by simp, by simp [joinWith]⟩
      · rw [ite_neg' he] at hsp
        dsimp only at hsp
        split at hsp
        · rename_i hall
          cases hsp
          have hj := joinWith_splitOnByte 44 d
          refine ⟨by rw [hsd, encNameList, hj], fun n hn => ⟨?_, not_mem_splitOnByte 44 d n hn⟩,
            by rw [hj]; exact hlen⟩
          exact List.all_eq_true.mp hall n hn
        · cases hsp

theorem pNameList_iff (s r : Bytes) (l : List Bytes) :
    pNameList s = .ok (l, r) ↔ s = encNameList l ++ r ∧ (∀ n ∈ l, ListName n) ∧
      (joinWith 44 l).length < 2 ^ 32 :=
  ⟨pNameList_inv s r l, fun ⟨h1, h2, h3⟩ => h1 ▸ pNameList_enc l r h2 h3⟩

theorem beVal_cons (b : UInt8) (r : Bytes) : beVal (b :: r) = b.toNat * 256 ^ r.length + beVal r := by
  simp only [beVal, List.map_cons]
  rw [Wire.beNat_cons]
  simp
  rfl

theorem pow_lt_of (a c x : Nat) (h1 : 2 ^ a ≤ x) (h2 : x < 2 ^ c) : a < c :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt h1 h2)

/-- RFC 4251 §5 mpint: the minimal two's complement form of a value is unique,
so a minimal string has one meaning and is the writer's form of it. -/
theorem mpint_unique (v : Int) (d : Bytes) (h : MpintRep v d) : d = mpintBytes v := by
  obtain ⟨hmin, hval⟩ := h
  cases d with
  | nil => simp [twosVal] at hval; subst hval; rfl
  | cons b0 rest =>
    generalize hL : rest.length = L
    have hvd : beVal (b0 :: rest) = b0.toNat * 256 ^ L + beVal rest := by rw [beVal_cons, hL]
    have hrest := beVal_lt rest
    rw [hL] at hrest
    have hb0 := b0.toNat_lt
    have hlen : (b0 :: rest).length = L + 1 := by simp [hL]
    -- the second byte, when there is one
    have hsecond : ∀ b1 rest', rest = b1 :: rest' → b1.toNat * 256 ^ (L - 1) ≤ beVal rest ∧
        beVal rest < (b1.toNat + 1) * 256 ^ (L - 1) := by
      intro b1 rest' hr
      subst hr
      have hL' : L = rest'.length + 1 := by simp at hL; omega
      rw [beVal_cons, show L - 1 = rest'.length by omega]
      have := beVal_lt rest'
      constructor
      · omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
    by_cases hneg : 128 ≤ b0.toNat
    · -- negative
      have htv : twosVal (b0 :: rest) = (beVal (b0 :: rest) : Int) - (2 ^ (8 * (L + 1)) : Nat) := by
        simp only [twosVal, hlen]
        rw [ite_pos' (by rw [UInt8.le_iff_toNat_le]; simpa using hneg)]
      rw [htv] at hval
      have hP : (256 : Nat) ^ (L + 1) = 2 ^ (8 * (L + 1)) := pow256 _
      have hbig : beVal (b0 :: rest) < 2 ^ (8 * (L + 1)) := by
        rw [← hP, ← hlen]; exact beVal_lt _
      generalize hm : 2 ^ (8 * (L + 1)) - beVal (b0 :: rest) = m
      have hv : v = -(m : Int) := by omega
      have hm0 : 0 < m := by omega
      have hmle : m ≤ 2 ^ (8 * L + 7) := by
        have : 128 * 256 ^ L ≤ beVal (b0 :: rest) := by rw [hvd]; nlinarith
        rw [pow256] at this
        have e : 2 ^ (8 * (L + 1)) = 2 * 2 ^ (8 * L + 7) := by
          rw [show 8 * (L + 1) = (8 * L + 7) + 1 by ring, pow_succ]; ring
        have e2 : 2 ^ (8 * L + 7) = 128 * 2 ^ (8 * L) := by rw [pow_add]; norm_num; ring
        omega
      have hk : (bitLen (m - 1) + 8) / 8 = L + 1 := by
        have hb := bitLen_lt (m - 1)
        rcases Nat.eq_zero_or_pos L with hL0 | hL0
        · subst hL0
          have : bitLen (m - 1) ≤ 7 := by
            rcases Nat.eq_zero_or_pos (m - 1) with h0 | h0
            · rw [h0]; decide
            · have := pow_lt_of _ _ _ (bitLen_ge (m - 1) h0) (show m - 1 < 2 ^ 7 by simp at hmle; omega)
              omega
          omega
        · -- m - 1 ≥ 2^(8L-1): the leading byte and, after 255, the next one
          have hlow : 2 ^ (8 * L - 1) ≤ m - 1 := by
            obtain ⟨b1, rest', hr⟩ : ∃ b1 rest', rest = b1 :: rest' := by
              cases rest with
              | nil => simp at hL; omega
              | cons b1 rest' => exact ⟨b1, rest', rfl⟩
            have hs := hsecond b1 rest' hr
            have hPL : (256 : Nat) ^ L = 256 * 256 ^ (L - 1) := by
              rw [← pow_succ']; congr 1; omega
            have hpw : 2 ^ (8 * L - 1) = 128 * 256 ^ (L - 1) := by
              rw [pow256, show 8 * L - 1 = 7 + 8 * (L - 1) by omega, pow_add]; norm_num
            have hP2 : 2 ^ (8 * (L + 1)) = 256 * 256 ^ L := by rw [← pow256, pow_succ']
            by_cases h255 : b0.toNat = 255
            · subst hr
              have h1 : b1.toNat < 128 := by
                have := hmin
                simp only [mpintMinimal_cons2] at this
                rw [ite_neg' (by intro h; rw [h] at h255; simp at h255),
                  ite_pos' (by apply UInt8.toNat_inj.mp; simpa using h255)] at this
                simpa [UInt8.lt_iff_toNat_lt] using this
              rw [hvd, h255] at hm
              have : beVal (b1 :: rest') < 128 * 256 ^ (L - 1) := by nlinarith [hs.2]
              omega
            · rw [hvd] at hm
              have : b0.toNat * 256 ^ L + beVal rest < 255 * 256 ^ L := by
                have : b0.toNat ≤ 254 := by omega
                nlinarith
              omega
          have hb1 := bitLen_ge (m - 1) (lt_of_lt_of_le (by positivity) hlow)
          have c1 := pow_lt_of _ _ _ hlow hb
          have c2 := pow_lt_of _ _ _ hb1 (lt_of_lt_of_le (by omega) (show m - 1 < 2 ^ (8 * L + 7) by omega))
          omega
      unfold mpintBytes
      rw [ite_neg' (by omega), ite_neg' (by omega)]
      dsimp only
      rw [show (-v).toNat = m by omega, hk, ← hlen]
      conv_lhs => rw [← beNat_beVal (b0 :: rest)]
      congr 1
      rw [hlen]; omega
    · -- positive (or zero)
      have htv : twosVal (b0 :: rest) = (beVal (b0 :: rest) : Int) := by
        simp only [twosVal]
        rw [ite_neg' (by rw [UInt8.le_iff_toNat_le]; simpa using hneg)]
      rw [htv] at hval
      generalize hn : beVal (b0 :: rest) = n at hval
      have hlt : n < 2 ^ (8 * L + 7) := by
        rw [← hn, hvd]
        have e2 : 2 ^ (8 * L + 7) = 128 * 256 ^ L := by rw [pow256, pow_add]; norm_num; ring
        nlinarith
      -- n is not zero, and n ≥ 2^(8L-1) when L ≥ 1
      have hlow : 0 < n ∧ (1 ≤ L → 2 ^ (8 * L - 1) ≤ n) := by
        have hpw : ∀ L', 1 ≤ L' → 2 ^ (8 * L' - 1) = 128 * 256 ^ (L' - 1) := by
          intro L' hL'
          rw [pow256, show 8 * L' - 1 = 7 + 8 * (L' - 1) by omega, pow_add]; norm_num
        by_cases hz : b0.toNat = 0
        · cases rest with
          | nil =>
            exfalso
            have : b0 = 0 := UInt8.toNat_inj.mp (by simpa using hz)
            subst this; simp [mpintMinimal] at hmin
          | cons b1 rest' =>
            have hs := hsecond b1 rest' rfl
            have h1 : 128 ≤ b1.toNat := by
              have := hmin
              simp only [mpintMinimal_cons2] at this
              rw [ite_pos' (UInt8.toNat_inj.mp (by simpa using hz))] at this
              simpa [UInt8.le_iff_toNat_le] using this
            have hL1 : 1 ≤ L := by simp at hL; omega
            rw [← hn, hvd, hz]
            refine ⟨by nlinarith [hs.1, Nat.one_le_two_pow (n := 8 * (L - 1))], fun _ => ?_⟩
            rw [hpw L hL1]
            have : 128 * 256 ^ (L - 1) ≤ b1.toNat * 256 ^ (L - 1) := Nat.mul_le_mul_right _ h1
            omega
        · rw [← hn, hvd]
          refine ⟨by positivity, fun hL1 => ?_⟩
          rw [hpw L hL1]
          have hPL : (256 : Nat) ^ L = 256 * 256 ^ (L - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [hPL]
          have : 1 ≤ b0.toNat := by omega
          nlinarith
      obtain ⟨hn0, hnl⟩ := hlow
      have hk : (bitLen n + 8) / 8 = L + 1 := by
        have hb := bitLen_lt n
        have hb1 := bitLen_ge n hn0
        have c2 := pow_lt_of _ _ _ hb1 hlt
        rcases Nat.eq_zero_or_pos L with hL0 | hL0
        · subst hL0
          have : 1 ≤ bitLen n := by
            rcases Nat.eq_zero_or_pos (bitLen n) with h0 | h0
            · rw [h0] at hb; simp at hb; omega
            · exact h0
          omega
        · have c1 := pow_lt_of _ _ _ (hnl hL0) hb
          omega
      unfold mpintBytes
      rw [ite_neg' (by omega), ite_pos' (by omega)]
      dsimp only
      rw [show v.toNat = n by omega, hk, ← hlen, ← hn, beNat_beVal]

theorem pMpint_inv (s r : Bytes) (v : Int) (h : pMpint s = .ok (v, r)) :
    s = encMpint v ++ r ∧ (mpintBytes v).length < 2 ^ 32 := by
  simp only [pMpint, bind, StateT.bind] at h
  cases hs : pStr s with
  | error e => rw [hs] at h; cases h
  | ok dr =>
    obtain ⟨d, s1⟩ := dr
    rw [hs] at h
    simp only [Except.bind] at h
    obtain ⟨hsd, hlen⟩ := pStr_inv _ _ _ hs
    by_cases hm : mpintMinimal d = true
    · rw [ite_pos' hm] at h
      simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := mpint_unique (twosVal d) d ⟨hm, rfl⟩
      show s = encStr (mpintBytes (twosVal d)) ++ s1 ∧ (mpintBytes (twosVal d)).length < 2 ^ 32
      rw [← this]
      exact ⟨hsd, hlen⟩
    · rw [ite_neg' hm] at h
      cases h

/-- mpint: the reader accepts exactly the writer's minimal form of a value. -/
theorem pMpint_iff (s r : Bytes) (v : Int) :
    pMpint s = .ok (v, r) ↔ s = encMpint v ++ r ∧ (mpintBytes v).length < 2 ^ 32 :=
  ⟨pMpint_inv s r v, fun ⟨h1, h2⟩ => h1 ▸ pMpint_enc v r h2⟩

end WireProps
end Ssh
