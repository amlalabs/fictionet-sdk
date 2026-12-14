import SshProtoSpec
import SshProtoSpec.Tail6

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

end WireProps
end Ssh
