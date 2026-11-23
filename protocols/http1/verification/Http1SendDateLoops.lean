import Http1SendDateCalendar
import Http1BridgeClass

/-! # The loops of `send::imf_fixdate` against the reference pieces

Each helper `imf_fixdate` calls has its own `*_spec`, against the piece of
`Http1Spec.Ref.parseImfFixdate` it stands for:
* `digits`, `digits_loop`: the DIGIT runs (`digitsSpec`, read as `dig2`, `dig4` in
  `Http1SendDate`);
* `imf_fixdate_loop0`: `dayIndex`, the day-name;
* `imf_fixdate_loop1`: `monthIndex`, the month;
* `imf_fixdate_loop2`: the days before the month (`monthDays`, in
  `Http1SendDateCalendar`).
The bridge to the reference and the top-level theorem are in `Http1SendDate`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes of_spec specByte_eq_iff)
open Http1Bridge (atVal range atVal_lt at_spec part_spec exact_spec is_digit_spec)

set_option autoImplicit false

namespace Http1Rfc.SendDate

open Http1Spec.Ref (dig2 dig4 dayIndex monthIndex httpDateValidB parseImfFixdate dayIndex_iff monthIndex_iff httpDateValidB_iff)
open Http1Spec (dayNames monthNames HttpDate bComma bSP bColon isLeapYear)

/-! ## The names, as `imf_fixdate` writes them -/

/-- The day-names `imf_fixdate_loop0` compares against, three octets each. -/
def wkNames : List U8 := [77#u8, 111#u8, 110#u8, 84#u8, 117#u8, 101#u8, 87#u8, 101#u8, 100#u8,
  84#u8, 104#u8, 117#u8, 70#u8, 114#u8, 105#u8, 83#u8, 97#u8, 116#u8, 83#u8, 117#u8, 110#u8]

/-- The month-names `imf_fixdate_loop1` compares against, three octets each. -/
def moNames : List U8 := [74#u8, 97#u8, 110#u8, 70#u8, 101#u8, 98#u8, 77#u8, 97#u8, 114#u8,
  65#u8, 112#u8, 114#u8, 77#u8, 97#u8, 121#u8, 74#u8, 117#u8, 110#u8, 74#u8, 117#u8, 108#u8,
  65#u8, 117#u8, 103#u8, 83#u8, 101#u8, 112#u8, 79#u8, 99#u8, 116#u8, 78#u8, 111#u8, 118#u8,
  68#u8, 101#u8, 99#u8]

/-- The `j`-th day-name, as the octets `loop0` takes from `wkNames`. -/
def wkName (j : Nat) : List U8 := range wkNames (3 * j) (3 * j + 3)

/-- The `j`-th month-name, as the octets `loop1` takes from `moNames`. -/
def moName (j : Nat) : List U8 := range moNames (3 * j) (3 * j + 3)

theorem wkName_spec : ∀ j < 7, specBytes (wkName j) = dayNames.getD j [] := by
  decide

theorem wkName_inj : ∀ a < 7, ∀ b < 7, wkName a = wkName b → a = b := by
  decide

theorem moName_spec : ∀ j < 12, specBytes (moName j) = monthNames.getD j [] := by
  decide

theorem moName_inj : ∀ a < 12, ∀ b < 12, moName a = moName b → a = b := by
  decide

theorem specBytes_inj {a b : List U8} (h : specBytes a = specBytes b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => simp [specBytes] at h
  | cons x xs ih =>
    cases b with
    | nil => simp [specBytes] at h
    | cons y ys =>
      simp only [specBytes, List.map_cons, List.cons.injEq] at h
      have hxy : x = y := (specByte_eq_iff x y).mpr h.1
      have hrest : xs = ys := ih (by simpa [specBytes] using h.2)
      rw [hxy, hrest]

/-! ## Folds over a list of names

A fold of the form `loop0` and `loop1` run: each step sets the result to the
index when the word matches the name at that index. -/

theorem foldl_false {P : Nat → Bool} {g : Nat → Nat} :
    ∀ (L : List Nat) (w : Nat), (∀ j ∈ L, P j = false) →
      L.foldl (fun acc j => if P j then g j else acc) w = w := by
  intro L
  induction L with
  | nil => intro w _; rfl
  | cons a L ih =>
    intro w h
    have ha : P a = false := h a (List.mem_cons_self ..)
    simp only [List.foldl_cons, ha, Bool.false_eq_true, ↓reduceIte]
    exact ih w (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem foldl_pick {P : Nat → Bool} {g : Nat → Nat} (j0 : Nat) :
    ∀ (L : List Nat) (w : Nat), L.Nodup → j0 ∈ L → P j0 = true →
      (∀ j ∈ L, P j = true → j = j0) →
      L.foldl (fun acc j => if P j then g j else acc) w = g j0 := by
  intro L
  induction L with
  | nil => intro w _ h; simp at h
  | cons a L ih =>
    intro w hnd hj0 hPj0 huniq
    rw [List.nodup_cons] at hnd
    obtain ⟨haL, hnd'⟩ := hnd
    by_cases ha : a = j0
    · subst ha
      simp only [List.foldl_cons, hPj0, ↓reduceIte]
      apply foldl_false
      intro j hj
      cases hP : P j
      · rfl
      · exact absurd (huniq j (List.mem_cons_of_mem _ hj) hP) (fun h => haL (h ▸ hj))
    · have hPa : P a = false := by
        cases hP : P a
        · rfl
        · exact absurd (huniq a (List.mem_cons_self ..) hP) ha
      have hj0L : j0 ∈ L := by
        rcases List.mem_cons.mp hj0 with h | h
        · exact absurd h.symm ha
        · exact h
      simp only [List.foldl_cons, hPa, Bool.false_eq_true, ↓reduceIte]
      exact ih w hnd' hj0L hPj0 (fun j hj hPj => huniq j (List.mem_cons_of_mem _ hj) hPj)

/-- `loop0`'s fold: the index of the day-name that is `T`, from `i` on, else `w`. -/
def wkFold (T : List U8) (i w : Nat) : Nat :=
  (List.range' i (7 - i)).foldl (fun acc j => if decide (T = wkName j) then j else acc) w

/-- `loop1`'s fold: one more than the index of the month-name that is `T`, else `w`. -/
def moFold (T : List U8) (i w : Nat) : Nat :=
  (List.range' i (12 - i)).foldl (fun acc j => if decide (T = moName j) then j + 1 else acc) w

theorem wkFold_eq (b0 b1 b2 : U8) :
    wkFold [b0, b1, b2] 0 7 = (dayIndex (specByte b0) (specByte b1) (specByte b2)).getD 7 := by
  have hT : ∀ j < 7, ([b0, b1, b2] = wkName j) ↔
      dayIndex (specByte b0) (specByte b1) (specByte b2) = some j := by
    intro j hj
    rw [dayIndex_iff]
    constructor
    · intro h
      refine ⟨by omega, ?_⟩
      have h' := congrArg specBytes h
      rw [wkName_spec j hj] at h'
      simpa [specBytes] using h'.symm
    · rintro ⟨_, hn⟩
      apply specBytes_inj
      rw [wkName_spec j hj]
      simpa [specBytes] using hn.symm
  unfold wkFold
  rw [Nat.sub_zero] at *
  cases hD : dayIndex (specByte b0) (specByte b1) (specByte b2) with
  | none =>
    simp only [Option.getD_none]
    apply foldl_false
    intro j hj
    rw [List.mem_range'_1] at hj
    cases h : decide ([b0, b1, b2] = wkName j)
    · rfl
    · exfalso
      have h2 := (hT j hj.2).mp (of_decide_eq_true h)
      rw [hD] at h2
      cases h2
  | some j0 =>
    have hj0 : j0 < 7 := by
      have := ((Http1Spec.Ref.dayIndex_iff _ _ _ _).mp hD).1
      omega
    have hP0 : decide ([b0, b1, b2] = wkName j0) = true :=
      decide_eq_true ((hT j0 hj0).mpr hD)
    have key := foldl_pick (P := fun j => decide ([b0, b1, b2] = wkName j)) (g := fun j => j)
      j0 (List.range' 0 7) 7 (by decide) (by simp; omega) hP0 (by
        intro j hj hPj
        rw [List.mem_range'_1] at hj
        have hjT := (hT j hj.2).mp (of_decide_eq_true hPj)
        rw [hD] at hjT
        exact (Option.some.inj hjT).symm)
    simpa using key

theorem moFold_eq (b0 b1 b2 : U8) :
    moFold [b0, b1, b2] 0 0 = (monthIndex (specByte b0) (specByte b1) (specByte b2)).getD 0 := by
  have hT : ∀ j < 12, ([b0, b1, b2] = moName j) ↔
      monthIndex (specByte b0) (specByte b1) (specByte b2) = some (j + 1) := by
    intro j hj
    rw [monthIndex_iff]
    constructor
    · intro h
      refine ⟨by omega, by omega, ?_⟩
      have h' := congrArg specBytes h
      rw [moName_spec j hj] at h'
      simpa [specBytes] using h'.symm
    · rintro ⟨_, _, hn⟩
      apply specBytes_inj
      rw [moName_spec j hj]
      simpa [specBytes] using hn.symm
  unfold moFold
  rw [Nat.sub_zero]
  cases hM : monthIndex (specByte b0) (specByte b1) (specByte b2) with
  | none =>
    simp only [Option.getD_none]
    apply foldl_false
    intro j hj
    rw [List.mem_range'_1] at hj
    cases h : decide ([b0, b1, b2] = moName j)
    · rfl
    · exfalso
      have h2 := (hT j hj.2).mp (of_decide_eq_true h)
      rw [hM] at h2
      cases h2
  | some m =>
    have hm : 1 ≤ m ∧ m ≤ 12 ∧ monthNames.getD (m - 1) [] = [specByte b0, specByte b1, specByte b2] := by
      have := hM
      rw [monthIndex_iff] at this
      exact this
    have hj0 : m - 1 < 12 := by omega
    have hsome : m = m - 1 + 1 := by omega
    have hP0 : decide ([b0, b1, b2] = moName (m - 1)) = true :=
      decide_eq_true ((hT (m - 1) hj0).mpr (by rw [← hsome]; exact hM))
    have key := foldl_pick (P := fun j => decide ([b0, b1, b2] = moName j))
      (g := fun j => j + 1) (m - 1) (List.range' 0 12) 0 (by decide)
      (by simp; omega) hP0 (by
        intro j hj hPj
        rw [List.mem_range'_1] at hj
        have hjT := (hT j hj.2).mp (of_decide_eq_true hPj)
        rw [hM] at hjT
        have := Option.some.inj hjT
        omega)
    rw [key]
    simp only [Option.getD_some]
    omega

/-! ## Scalar steps (checked arithmetic, as `Result`) -/

theorem usize_add (a b : Usize) (h : a.val + b.val ≤ UScalar.max UScalarTy.Usize) :
    ∃ z : Usize, a + b = ok z ∧ z.val = a.val + b.val :=
  of_spec (UScalar.add_spec h)

theorem usize_mul (a b : Usize) (h : a.val * b.val ≤ UScalar.max UScalarTy.Usize) :
    ∃ z : Usize, a * b = ok z ∧ z.val = a.val * b.val :=
  of_spec (UScalar.mul_spec h)

theorem u32_add (a b : U32) (h : a.val + b.val ≤ UScalar.max UScalarTy.U32) :
    ∃ z : U32, a + b = ok z ∧ z.val = a.val + b.val :=
  of_spec (UScalar.add_spec h)

theorem cast8_val (d : U16) (h : d.val < 256) : (UScalar.cast .U8 d : U8).val = d.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (by norm_num; exact h)

/-! ## `digits`: the DIGIT run, read as `dig2` and `dig4` read it -/

/-- One step of `digits`: the value times ten plus the digit, wrapping at 2^32. -/
def digitStep (v x : Nat) : Nat := (v * 10 + (x - 48)) % 4294967296

/-- An octet `class::at` gives: a DIGIT (256, past the end, is not one). -/
def digitAt (x : Nat) : Bool := decide (x < 256) && Http1Spec.isDigit (UInt8.ofNat x)

/-- What `digits` returns for the `c` octets from `s` of `l`, from the value `v0`. -/
def digitsSpec (l : List U8) (s c v0 : Nat) : Option Nat :=
  if (List.range' s c).all (fun j => digitAt (atVal l j)) then
    some (((List.range' s c).map (atVal l)).foldl digitStep v0)
  else none

theorem digitsSpec_zero (l : List U8) (s v0 : Nat) : digitsSpec l s 0 v0 = some v0 := by
  simp [digitsSpec]

theorem digitsSpec_succ (l : List U8) (s c v0 : Nat) :
    digitsSpec l s (c + 1) v0 =
      if digitAt (atVal l s) then digitsSpec l (s + 1) c (digitStep v0 (atVal l s)) else none := by
  unfold digitsSpec
  rw [List.range'_succ]
  by_cases h : digitAt (atVal l s) = true
  · simp only [h, List.all_cons, List.map_cons, List.foldl_cons, Bool.true_and, ↓reduceIte]
  · simp only [h, List.all_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- A DIGIT octet, as a value below 256, is 48 to 57. -/
theorem isDigit_ofNat : ∀ x < 256, Http1Spec.isDigit (UInt8.ofNat x) = true → 48 ≤ x ∧ x ≤ 57 := by
  decide +kernel

/-- The value of a DIGIT octet, as `digitVal` reads it. -/
theorem digitVal_ofNat : ∀ x < 256, Http1Spec.isDigit (UInt8.ofNat x) = true →
    Http1Spec.digitVal (UInt8.ofNat x) = x - 48 := by
  decide +kernel

/-- The two wrapping steps `digits` takes for a DIGIT: `digitStep`. -/
theorem wrap_digit (v : U32) (d : U16) (hd : 48 ≤ d.val) (hd' : d.val ≤ 57) :
    (core.num.U32.wrapping_add (core.num.U32.wrapping_mul v 10#u32)
        (core.num.U32.wrapping_sub (UScalar.cast .U32 d) 48#u32)).val =
      digitStep v.val d.val := by
  rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_sub_val_eq,
    core.num.U32.wrapping_mul_val_eq, UScalar.cast_val_eq]
  have h10 : (10#u32 : U32).val = 10 := rfl
  have h48 : (48#u32 : U32).val = 48 := rfl
  have hsz : U32.size = 4294967296 := by scalar_tac
  have hsz' : UScalar.size .U32 = 4294967296 := by rw [UScalar.size_UScalarTyU32, hsz]
  have hp : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  have hd2 : d.val % 4294967296 = d.val := Nat.mod_eq_of_lt (by omega)
  simp only [UScalarTy.numBits, h10, h48, hsz', hp, hd2]
  unfold digitStep
  omega

theorem digits_loop_spec (bytes : Slice U8) (e : Usize) :
    ∀ (n : Nat) (i : Usize) (v : U32), e.val - i.val = n → i.val ≤ e.val →
      ∃ r : Option U32, http1.send.digits_loop bytes i e v = ok r ∧
        r.map (fun x : U32 => x.val) = digitsSpec bytes.val i.val n v.val := by
  intro n
  induction n with
  | zero =>
    intro i v hn hi
    have hnot : ¬ (i < e) := by scalar_tac
    refine ⟨some v, ?_, ?_⟩
    · rw [http1.send.digits_loop]
      simp only [hnot, ↓reduceIte]
    · rw [digitsSpec_zero]
      rfl
  | succ n ih =>
    intro i v hn hi
    have hlt : i < e := by scalar_tac
    obtain ⟨d, hd, hdv⟩ := at_spec bytes i
    have hdigitAt : digitAt (atVal bytes.val i.val) = digitAt d.val := by rw [hdv]
    rw [http1.send.digits_loop]
    simp only [hlt, ↓reduceIte]
    rw [hd]
    simp only [lift, bind_ok]
    rw [is_digit_spec]
    simp only [bind_ok]
    by_cases hok : digitAt d.val = true
    · obtain ⟨hd256, hdig⟩ : d.val < 256 ∧ Http1Spec.isDigit (UInt8.ofNat d.val) = true := by
        simpa [digitAt] using hok
      obtain ⟨h48, h57⟩ := isDigit_ofNat d.val hd256 hdig
      have hsp : specByte (UScalar.cast .U8 d : U8) = UInt8.ofNat d.val := by
        unfold specByte
        rw [cast8_val d hd256]
      have hgt : ¬ (d > 255#u16) := by scalar_tac
      rw [hsp, hdig]
      simp only [hgt, decide_false, Bool.false_or]
      have hi5 : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
        Http1Bridge.wadd_val i 1#usize (by scalar_tac)
      have hv1 := wrap_digit v d (by omega) (by omega)
      obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add i 1#usize)
        (core.num.U32.wrapping_add (core.num.U32.wrapping_mul v 10#u32)
          (core.num.U32.wrapping_sub (UScalar.cast .U32 d) 48#u32))
        (by rw [hi5]; omega) (by rw [hi5]; omega)
      refine ⟨r, hr, ?_⟩
      rw [digitsSpec_succ, hdigitAt, hok, hrv, hi5, hv1, ← hdv]
      simp
    · have hnd : digitAt d.val = false := by simpa using hok
      refine ⟨none, ?_, ?_⟩
      · by_cases hd256 : d.val < 256
        · have hf : Http1Spec.isDigit (UInt8.ofNat d.val) = false := by
            unfold digitAt at hnd
            simpa [hd256] using hnd
          have hsp : specByte (UScalar.cast .U8 d : U8) = UInt8.ofNat d.val := by
            unfold specByte
            rw [cast8_val d hd256]
          rw [hsp, hf]
          simp
        · have hgt : d > 255#u16 := by scalar_tac
          simp [hgt]
      · rw [digitsSpec_succ, hdigitAt, hnd]
        simp

theorem digits_spec (bytes : Slice U8) (s c : Usize) (h : s.val + c.val ≤ Usize.max) :
    ∃ r : Option U32, http1.send.digits bytes s c = ok r ∧
      r.map (fun x : U32 => x.val) = digitsSpec bytes.val s.val c.val 0 := by
  unfold http1.send.digits
  have hw : (core.num.Usize.wrapping_add s c).val = s.val + c.val :=
    Http1Bridge.wadd_val s c (by scalar_tac)
  simp only [lift, bind_ok]
  obtain ⟨r, hr, hrv⟩ := digits_loop_spec bytes (core.num.Usize.wrapping_add s c) c.val s 0#u32
    (by omega) (by omega)
  exact ⟨r, hr, by rw [hrv]; rfl⟩

/-! ## `loop0`: the day-name, read as `dayIndex` reads it -/

/-- The day-name octets `loop0` reads, as the slice it builds (`Array.make 21`). -/
def wkSlice : Slice U8 := Array.to_slice (Array.make 21#usize [77#u8, 111#u8, 110#u8, 84#u8,
  117#u8, 101#u8, 87#u8, 101#u8, 100#u8, 84#u8, 104#u8, 117#u8, 70#u8, 114#u8, 105#u8, 83#u8,
  97#u8, 116#u8, 83#u8, 117#u8, 110#u8])

theorem wkSlice_val : wkSlice.val = wkNames := rfl

theorem wk_lift : lift (Array.to_slice (Array.make 21#usize [77#u8, 111#u8, 110#u8, 84#u8,
    117#u8, 101#u8, 87#u8, 101#u8, 100#u8, 84#u8, 104#u8, 117#u8, 70#u8, 114#u8, 105#u8, 83#u8,
    97#u8, 116#u8, 83#u8, 117#u8, 110#u8])) = ok wkSlice := rfl

theorem castU32_usize (i : Usize) (h : i.val < 4294967296) :
    (UScalar.cast .U32 i : U32).val = i.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt h

theorem wkFold_succ (T : List U8) (i w : Nat) (hi : i < 7) :
    wkFold T i w = wkFold T (i + 1) (if decide (T = wkName i) then i else w) := by
  unfold wkFold
  have e : 7 - i = (7 - (i + 1)) + 1 := by omega
  rw [e, List.range'_succ]
  simp only [List.foldl_cons]

theorem loop0_spec (bytes : Slice U8) :
    ∀ (n : Nat) (i : Usize) (w : U32), 7 - i.val = n → i.val ≤ 7 →
      ∃ r : U32, http1.send.imf_fixdate_loop0 bytes w i = ok r ∧
        r.val = wkFold (range bytes.val 0 3) i.val w.val := by
  intro n
  induction n with
  | zero =>
    intro i w hn hi
    have hnot : ¬ (i < 7#usize) := by scalar_tac
    refine ⟨w, ?_, ?_⟩
    · rw [http1.send.imf_fixdate_loop0]
      simp only [hnot, ↓reduceIte]
    · have hi7 : i.val = 7 := by omega
      simp [wkFold, hi7]
  | succ n ih =>
    intro i w hn hi
    have hlt : i < 7#usize := by scalar_tac
    have hi7 : i.val < 7 := by omega
    have h0 : (0#usize : Usize).val = 0 := rfl
    have h1 : (1#usize : Usize).val = 1 := rfl
    have h3 : (3#usize : Usize).val = 3 := rfl
    obtain ⟨s, hs, hsv⟩ := part_spec bytes 0#usize 3#usize
    obtain ⟨i1, hi1, hi1v⟩ := usize_mul i 3#usize (by scalar_tac)
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i1 3#usize (by scalar_tac)
    obtain ⟨s2, hs2, hs2v⟩ := part_spec wkSlice i1 i2
    obtain ⟨i3, hi3, hi3v⟩ := usize_add i 1#usize (by scalar_tac)
    rw [h0, h3] at hsv
    rw [h1] at hi3v
    rw [h3] at hi1v hi2v
    have hi1v' : i1.val = 3 * i.val := by rw [hi1v, Nat.mul_comm]
    have hi2v' : i2.val = 3 * i.val + 3 := by rw [hi2v, hi1v']
    have hseq : s.val = range bytes.val 0 3 := hsv
    have hs2eq : s2.val = wkName i.val := by
      rw [hs2v, wkSlice_val, hi2v', hi1v']
      rfl
    rw [http1.send.imf_fixdate_loop0]
    simp only [hlt, ↓reduceIte]
    rw [hs]
    simp only [bind_ok]
    rw [wk_lift]
    simp only [bind_ok]
    rw [hi1]
    simp only [bind_ok]
    rw [hi2]
    simp only [bind_ok]
    rw [hs2]
    simp only [bind_ok]
    rw [exact_spec]
    simp only [bind_ok]
    by_cases hb : s.val = s2.val
    · have hbd : decide (s.val = s2.val) = true := decide_eq_true hb
      simp only [hbd, ↓reduceIte, bind_ok]
      rw [hi3]
      simp only [bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih i3 (UScalar.cast .U32 i) (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      have hT : range bytes.val 0 3 = wkName i.val := by
        rw [← hseq, hb, hs2eq]
      have hdT : decide (range bytes.val 0 3 = wkName i.val) = true := decide_eq_true hT
      rw [hrv, hi3v, castU32_usize i (by omega), wkFold_succ _ _ _ hi7, hdT]
      simp only [↓reduceIte]
    · have hbd : decide (s.val = s2.val) = false := decide_eq_false hb
      simp only [hbd, Bool.false_eq_true, ↓reduceIte, bind_ok]
      rw [hi3]
      simp only [bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih i3 w (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      have hT : ¬ (range bytes.val 0 3 = wkName i.val) := fun h => hb (by rw [hseq, hs2eq, h])
      have hdT : decide (range bytes.val 0 3 = wkName i.val) = false := decide_eq_false hT
      rw [hrv, hi3v, wkFold_succ _ _ _ hi7, hdT]
      simp only [Bool.false_eq_true, ↓reduceIte]

/-! ## `loop1`: the month, read as `monthIndex` reads it -/

/-- The month-name octets `loop1` reads, as the slice it builds (`Array.make 36`). -/
def moSlice : Slice U8 := Array.to_slice (Array.make 36#usize [74#u8, 97#u8, 110#u8, 70#u8,
  101#u8, 98#u8, 77#u8, 97#u8, 114#u8, 65#u8, 112#u8, 114#u8, 77#u8, 97#u8, 121#u8, 74#u8,
  117#u8, 110#u8, 74#u8, 117#u8, 108#u8, 65#u8, 117#u8, 103#u8, 83#u8, 101#u8, 112#u8, 79#u8,
  99#u8, 116#u8, 78#u8, 111#u8, 118#u8, 68#u8, 101#u8, 99#u8])

theorem moSlice_val : moSlice.val = moNames := rfl

theorem mo_lift : lift (Array.to_slice (Array.make 36#usize [74#u8, 97#u8, 110#u8, 70#u8,
    101#u8, 98#u8, 77#u8, 97#u8, 114#u8, 65#u8, 112#u8, 114#u8, 77#u8, 97#u8, 121#u8, 74#u8,
    117#u8, 110#u8, 74#u8, 117#u8, 108#u8, 65#u8, 117#u8, 103#u8, 83#u8, 101#u8, 112#u8, 79#u8,
    99#u8, 116#u8, 78#u8, 111#u8, 118#u8, 68#u8, 101#u8, 99#u8])) = ok moSlice := rfl

theorem moFold_succ (T : List U8) (i w : Nat) (hi : i < 12) :
    moFold T i w = moFold T (i + 1) (if decide (T = moName i) then i + 1 else w) := by
  unfold moFold
  have e : 12 - i = (12 - (i + 1)) + 1 := by omega
  rw [e, List.range'_succ]
  simp only [List.foldl_cons]

theorem loop1_spec (bytes : Slice U8) :
    ∀ (n : Nat) (i : Usize) (month : U32), 12 - i.val = n → i.val ≤ 12 →
      ∃ r : U32, http1.send.imf_fixdate_loop1 bytes i month = ok r ∧
        r.val = moFold (range bytes.val 8 11) i.val month.val := by
  intro n
  induction n with
  | zero =>
    intro i month hn hi
    have hnot : ¬ (i < 12#usize) := by scalar_tac
    refine ⟨month, ?_, ?_⟩
    · rw [http1.send.imf_fixdate_loop1]
      simp only [hnot, ↓reduceIte]
    · have hi12 : i.val = 12 := by omega
      simp [moFold, hi12]
  | succ n ih =>
    intro i month hn hi
    have hlt : i < 12#usize := by scalar_tac
    have hi12 : i.val < 12 := by omega
    have h8 : (8#usize : Usize).val = 8 := rfl
    have h11 : (11#usize : Usize).val = 11 := rfl
    have h1 : (1#usize : Usize).val = 1 := rfl
    have h3 : (3#usize : Usize).val = 3 := rfl
    have h1u : (1#u32 : U32).val = 1 := rfl
    obtain ⟨s, hs, hsv⟩ := part_spec bytes 8#usize 11#usize
    obtain ⟨i1, hi1, hi1v⟩ := usize_mul i 3#usize (by scalar_tac)
    obtain ⟨i2, hi2, hi2v⟩ := usize_add i1 3#usize (by scalar_tac)
    obtain ⟨s2, hs2, hs2v⟩ := part_spec moSlice i1 i2
    obtain ⟨i3, hi3, hi3v⟩ := usize_add i 1#usize (by scalar_tac)
    rw [h8, h11] at hsv
    rw [h1] at hi3v
    rw [h3] at hi1v hi2v
    have hi1v' : i1.val = 3 * i.val := by rw [hi1v, Nat.mul_comm]
    have hi2v' : i2.val = 3 * i.val + 3 := by rw [hi2v, hi1v']
    have hseq : s.val = range bytes.val 8 11 := hsv
    have hs2eq : s2.val = moName i.val := by
      rw [hs2v, moSlice_val, hi2v', hi1v']
      rfl
    rw [http1.send.imf_fixdate_loop1]
    simp only [hlt, ↓reduceIte]
    rw [hs]
    simp only [bind_ok]
    rw [mo_lift]
    simp only [bind_ok]
    rw [hi1]
    simp only [bind_ok]
    rw [hi2]
    simp only [bind_ok]
    rw [hs2]
    simp only [bind_ok]
    rw [exact_spec]
    simp only [bind_ok]
    by_cases hb : s.val = s2.val
    · have hbd : decide (s.val = s2.val) = true := decide_eq_true hb
      simp only [hbd, ↓reduceIte, bind_ok, lift]
      have hcast : (UScalar.cast .U32 i : U32).val = i.val := castU32_usize i (by omega)
      obtain ⟨m1, hm1, hm1v⟩ := u32_add (UScalar.cast .U32 i) 1#u32
        (by rw [hcast, h1u]; scalar_tac)
      rw [hm1]
      simp only [bind_ok]
      rw [hi3]
      simp only [bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih i3 m1 (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      have hT : moName i.val = range bytes.val 8 11 := by
        rw [← hseq, hb, hs2eq]
      have hdT : decide (range bytes.val 8 11 = moName i.val) = true := decide_eq_true hT.symm
      rw [hrv, hi3v, hm1v, hcast, h1u, moFold_succ _ _ _ hi12, hdT]
      simp only [↓reduceIte]
    · have hbd : decide (s.val = s2.val) = false := decide_eq_false hb
      simp only [hbd, Bool.false_eq_true, ↓reduceIte, bind_ok]
      rw [hi3]
      simp only [bind_ok]
      obtain ⟨r, hr, hrv⟩ := ih i3 month (by omega) (by omega)
      refine ⟨r, hr, ?_⟩
      have hT : ¬ (range bytes.val 8 11 = moName i.val) := fun h => hb (by rw [hseq, hs2eq, h])
      have hdT : decide (range bytes.val 8 11 = moName i.val) = false := decide_eq_false hT
      rw [hrv, hi3v, moFold_succ _ _ _ hi12, hdT]
      simp only [Bool.false_eq_true, ↓reduceIte]

/-! ## `loop2`: the days before the month, as `monthDays` counts them -/

/-- The days `loop2` adds for month `m`: the `match` of `imf_fixdate_loop2`. -/
def monthDaysRes (leap : Bool) (m : U32) : Result U32 :=
  match m with
  | 2#uscalar => if leap then ok 29#u32 else ok 28#u32
  | 4#uscalar => ok 30#u32
  | 6#uscalar => ok 30#u32
  | 9#uscalar => ok 30#u32
  | 11#uscalar => ok 30#u32
  | _ => ok 31#u32

theorem monthDaysRes_spec (leap : Bool) (m : U32) :
    ∃ i : U32, monthDaysRes leap m = ok i ∧ i.val = monthDays leap m.val := by
  unfold monthDaysRes
  split
  · cases leap
    · exact ⟨28#u32, rfl, rfl⟩
    · exact ⟨29#u32, rfl, rfl⟩
  · exact ⟨30#u32, rfl, rfl⟩
  · exact ⟨30#u32, rfl, rfl⟩
  · exact ⟨30#u32, rfl, rfl⟩
  · exact ⟨30#u32, rfl, rfl⟩
  · refine ⟨31#u32, rfl, ?_⟩
    have e2 : m.val ≠ 2 := fun h => ‹¬ m = 2#uscalar› (UScalar.eq_of_val_eq h)
    have e4 : m.val ≠ 4 := fun h => ‹¬ m = 4#uscalar› (UScalar.eq_of_val_eq h)
    have e6 : m.val ≠ 6 := fun h => ‹¬ m = 6#uscalar› (UScalar.eq_of_val_eq h)
    have e9 : m.val ≠ 9 := fun h => ‹¬ m = 9#uscalar› (UScalar.eq_of_val_eq h)
    have e11 : m.val ≠ 11 := fun h => ‹¬ m = 11#uscalar› (UScalar.eq_of_val_eq h)
    unfold monthDays
    split <;> first | rfl | omega

theorem loop2_unfold (month : U32) (leap : Bool) (days m : U32) :
    http1.send.imf_fixdate_loop2 month leap days m =
      (if m < month then
        (do let i ← monthDaysRes leap m
            let days1 ← days + i
            let m1 ← m + 1#u32
            http1.send.imf_fixdate_loop2 month leap days1 m1)
       else ok days) := by
  rw [http1.send.imf_fixdate_loop2.eq_def]
  rfl

theorem loop2_spec (month : U32) (leap : Bool) :
    ∀ (n : Nat) (m days : U32), month.val - m.val = n → m.val ≤ month.val →
      days.val + 31 * (month.val - m.val) ≤ UScalar.max UScalarTy.U32 →
      ∃ r : U32, http1.send.imf_fixdate_loop2 month leap days m = ok r ∧
        r.val = days.val + ((List.range' m.val (month.val - m.val)).map (monthDays leap)).sum := by
  intro n
  induction n with
  | zero =>
    intro m days hn hm hb
    have hnot : ¬ (m < month) := by scalar_tac
    refine ⟨days, ?_, ?_⟩
    · rw [loop2_unfold]
      simp only [hnot, ↓reduceIte]
    · have hz : month.val - m.val = 0 := hn
      rw [hz]
      simp
  | succ n ih =>
    intro m days hn hm hb
    have hlt : m < month := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := monthDaysRes_spec leap m
    have h1u : (1#u32 : U32).val = 1 := rfl
    have hi31 : i.val ≤ 31 := by
      rw [hiv]
      unfold monthDays
      split <;> (try split) <;> omega
    obtain ⟨days1, hd1, hd1v⟩ := u32_add days i (by omega)
    obtain ⟨m1, hm1, hm1v⟩ := u32_add m 1#u32 (by scalar_tac)
    rw [loop2_unfold]
    simp only [hlt, ↓reduceIte]
    rw [hi]
    simp only [bind_ok]
    rw [hd1]
    simp only [bind_ok]
    rw [hm1]
    simp only [bind_ok]
    obtain ⟨r, hr, hrv⟩ := ih m1 days1 (by omega) (by omega) (by omega)
    refine ⟨r, hr, ?_⟩
    rw [hrv, hd1v, hiv, hm1v, h1u]
    have e : month.val - m.val = (month.val - (m.val + 1)) + 1 := by omega
    rw [e, List.range'_succ]
    simp only [List.map_cons, List.sum_cons]
    omega

end Http1Rfc.SendDate
