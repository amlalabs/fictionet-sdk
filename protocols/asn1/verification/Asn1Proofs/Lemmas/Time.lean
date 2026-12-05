import Asn1Proofs.Effect.Prim
import Asn1Proofs.Effect.Time
import Asn1Proofs.Effect.Check
import Asn1Proofs.Lemmas.Prim
import Asn1Proofs.Lemmas.TimeSpec

/-!
# The translated time check meets X.690

`UTCTime` and `GeneralizedTime` contents through the same `Check` as
`Asn1Prim`, for the DER rules, against `Asn1Spec.UtcTimeContent` and
`Asn1Spec.GenTimeContent` (X.680 46, 47; X.690 11.7, 11.8).
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Asn1Time

open Classical Asn1Prim

theorem time_finish_eq (s : asn1.Check) (utc : Bool) (hutc : decide (s.tag.number = 23#u32) = utc)
    (hd : s.time_digits.val ≤ full utc) (hv : s.time_value.val < 10 ^ 14)
    (hp : s.time_phase = 0#u8 ∨ s.time_phase = 1#u8 ∨ s.time_phase = 3#u8) :
    asn1.Check.time_finish s .Der =
      ok (if s.time_digits.val = full utc ∧ CalOkNat utc s.time_value.val ∧ s.time_phase = 3#u8
        then .Ok () else .Err .Time) :=
  time_finish_effect s utc hutc hd hv hp

/-! ## The run of the time check -/

/-- State after `.` while reading fraction digits in `GeneralizedTime`. -/
structure FracTail (utc : Bool) (s : asn1.Check) (rest : List U8) where
  dot : U8
  frac : List U8
  eq : rest = dot :: frac
  dotVal : dot.val = 46
  fracDig : AllDig frac
  notUtc : utc = false
  phaseEq : s.time_phase = 1#u8
  fracLenEq : s.fraction.val = min frac.length Usize.max

/-- State after `.fracZ` in `GeneralizedTime`. -/
structure FracZoneTail (utc : Bool) (s : asn1.Check) (rest : List U8) where
  endData : FracZoneEnd utc rest
  phaseEq : s.time_phase = 3#u8

/-- The trailing part of a DER time check state. -/
inductive TimeTail (utc : Bool) (s : asn1.Check) (rest : List U8) : Prop
  | digits (hrest : rest = []) (hph : s.time_phase = 0#u8) (hfr : s.fraction.val = 0) : TimeTail utc s rest
  | frac (ft : FracTail utc s rest) : TimeTail utc s rest
  | zone (z : U8) (hrest : rest = [z]) (hz : z.val = 90) (hph : s.time_phase = 3#u8) : TimeTail utc s rest
  | fracZone (fzt : FracZoneTail utc s rest) : TimeTail utc s rest

/-- Witness for `TimeShape`. -/
structure TimeShapeData (utc : Bool) (p : List U8) (s : asn1.Check) where
  D : List U8
  rest : List U8
  eq : p = D ++ rest
  allDig : AllDig D
  lenLe : D.length ≤ full utc
  tdEq : s.time_digits.val = D.length
  tvEq : s.time_value.val = dec D
  tail : TimeTail utc s rest

/-- What the DER time check holds after the octets `p`. -/
def TimeShape (utc : Bool) (p : List U8) (s : asn1.Check) : Prop :=
  Nonempty (TimeShapeData utc p s)

/-- Outcome of one `stepF` step for time checking. -/
structure TimeStepOut (t : asn1.Tag) (p : List U8) (s s1 : asn1.Check) (b : U8) where
  s' : asn1.Check
  stepEq : stepF s b = ok s'
  resOk : s'.result = .Ok ()
  base : Base t (p ++ [b]) s'
  tvEq : s'.time_value = s1.time_value
  tdEq : s'.time_digits = s1.time_digits
  tpEq : s'.time_phase = s1.time_phase
  frEq : s'.fraction = s1.fraction

/-- A step whose contents check changes only the time fields. -/
theorem step_time_with (t : asn1.Tag) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hr : s.result = .Ok ()) (hcls : t.class = .Universal)
    (r : core.result.Result Unit asn1.Error) (s1 : asn1.Check)
    (hc : asn1.Check.content_byte s b .Der = ok (r, s1))
    (htag : s1.tag = s.tag) (hcount : s1.count = s.count) (hfirst : s1.first = s.first)
    (hlast : s1.last = s.last) :
    (∀ e, r = .Err e → ∃ s', stepF s b = ok s' ∧ s'.result = .Err e) ∧
      (r = .Ok () → Nonempty (TimeStepOut t p s s1 b)) := by
  have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
  rw [stepF_univ s b hr hcls' r s1 hc]
  constructor
  · intro e he; subst he; exact ⟨_, rfl, rfl⟩
  · intro hr'; subst hr'
    have hb1 : Base t p s1 :=
      ⟨by rw [htag, hb.tag], by rw [hcount, hb.count], fun x hx => by rw [hfirst]; exact hb.first x hx,
        fun x hx => by rw [hlast]; exact hb.last x hx⟩
    obtain ⟨n, hn, hfb⟩ := finish_byte_effect s1 b
    exact ⟨{
      s' := { { s1 with count := n, first := if s1.count.val = 0 then b else s1.first, last := b } with result := .Ok () }
      stepEq := by rw [stepF_univ s b hr hcls' (.Ok ()) s1 hc]; simp only [hfb, bind_tc_ok, bind_ok]
      resOk := rfl
      base := by refine base_snoc t p s1 b n hb1 hn _ ?_ ?_ ?_ ?_ <;> rfl
      tvEq := rfl, tdEq := rfl, tpEq := rfl, frEq := rfl
    }⟩

/-- One octet through the DER time check, with the state it keeps. -/
theorem time_step (utc : Bool) (t : asn1.Tag) (hcls : t.class = .Universal)
    (hn : t.number = if utc then 23#u32 else 24#u32) (p : List U8) (s : asn1.Check) (b : U8)
    (hb : Base t p s) (hsh : TimeShape utc p s) (hr : s.result = .Ok ()) :
    (timeBad utc p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Err .Time) ∧
    (¬ timeBad utc p b → ∃ s', stepF s b = ok s' ∧ s'.result = .Ok () ∧
      Base t (p ++ [b]) s' ∧ TimeShape utc (p ++ [b]) s') := by
  have hnum : s.tag.number = 23#u32 ∨ s.tag.number = 24#u32 := by
    rw [hb.tag, hn]; cases utc
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hutc : decide (s.tag.number = 23#u32) = utc := by
    rw [hb.tag, hn]; cases utc <;> decide
  have hc := content_time_effect s b hnum
  rw [time_byte_effect s b, hutc] at hc
  unfold timeBad
  obtain ⟨sh⟩ := hsh
  cases sh.tail with
  | digits hrest hph hfr =>
    have hpD : p = sh.D := sh.eq.trans (by rw [hrest]; simp)
    rw [hpD] at hb ⊢
    by_cases hdig : IsDig b
    · rw [ite_true_of _ _ (show 48 ≤ b.val ∧ b.val ≤ 57 from hdig), time_digit_phase0_effect s b utc hph] at hc
      have hd10 : (core.num.U8.saturating_sub b 48#u8).val < 10 := by
        rw [sat_sub_val b hdig.1]; unfold IsDig at hdig; omega
      by_cases hlt : sh.D.length < full utc
      · obtain ⟨dd⟩ := date_digit_ok_effect s _ utc hd10 (by rw [sh.tdEq]; exact hlt)
          (by rw [sh.tvEq, sh.tdEq]; exact dec_lt sh.D sh.allDig)
        rw [dd.call] at hc
        have hgood : timeGood utc sh.D b := Or.inl ⟨sh.allDig, Or.inl ⟨hdig, hlt⟩⟩
        refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
        obtain ⟨st⟩ := (step_time_with t sh.D s b hb hr hcls _ _ hc rfl rfl rfl rfl).2 rfl
        exists st.s'
        refine ⟨st.stepEq, st.resOk, st.base, ⟨{
          D := sh.D ++ [b], rest := [], eq := by simp
          allDig := by rw [allDig_append]; exact ⟨sh.allDig, fun y hy => by simp at hy; subst hy; exact hdig⟩
          lenLe := by simp; omega
          tdEq := by rw [st.tdEq, dd.nVal, sh.tdEq]; simp
          tvEq := by rw [st.tvEq, dd.vVal, dec_snoc, sat_sub_val b hdig.1, sh.tvEq]
          tail := .digits rfl (by rw [st.tpEq]; exact hph) (by rw [st.frEq]; exact hfr)
        }⟩⟩
      · rw [date_digit_full_effect s _ utc (by rw [sh.tdEq]; unfold full at hlt; unfold fullDigits; omega)] at hc
        have hbad : ¬ timeGood utc sh.D b := by
          rintro (⟨_, ⟨_, h⟩ | ⟨h46, _⟩ | h90⟩ | ⟨hsplit, _⟩)
          · exact hlt h
          · exact not_dig_of b (Or.inl h46) hdig
          · exact not_dig_of b (Or.inr h90) hdig
          · exact no_split_of_allDig sh.D sh.allDig hsplit
        exact ⟨fun _ => (step_time_with t sh.D s b hb hr hcls _ _ hc rfl rfl rfl rfl).1 .Time rfl,
          fun h => absurd hbad h⟩
    · rw [ite_false_of _ _ (show ¬ (48 ≤ b.val ∧ b.val ≤ 57) from hdig), time_mark_der_effect] at hc
      by_cases h46 : b.val = 46 ∧ utc = false
      · rw [ite_true_of _ _ ⟨h46.1, hph, h46.2⟩] at hc
        have hgood : timeGood utc sh.D b := timeGood_dot sh.allDig h46
        refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
        obtain ⟨st⟩ := (step_time_with t sh.D s b hb hr hcls _ _ hc rfl rfl rfl rfl).2 rfl
        exists st.s'
        refine ⟨st.stepEq, st.resOk, st.base, ⟨{
          D := sh.D, rest := [b], eq := rfl
          allDig := sh.allDig, lenLe := sh.lenLe
          tdEq := by rw [st.tdEq]; exact sh.tdEq
          tvEq := by rw [st.tvEq]; exact sh.tvEq
          tail := .frac {
            dot := b, frac := [], eq := rfl, dotVal := h46.1
            fracDig := fun _ h => by simp at h, notUtc := h46.2
            phaseEq := st.tpEq, fracLenEq := by rw [st.frEq, hfr]; simp
          }
        }⟩⟩
      · rw [ite_false_of _ _ (fun h => h46 ⟨h.1, h.2.2⟩)] at hc
        by_cases h90 : b.val = 90
        · rw [ite_true_of _ _ ⟨h90, Or.inl hph⟩] at hc
          have hgood : timeGood utc sh.D b := timeGood_zone sh.allDig h90
          refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
          obtain ⟨st⟩ := (step_time_with t sh.D s b hb hr hcls _ _ hc rfl rfl rfl rfl).2 rfl
          exists st.s'
          refine ⟨st.stepEq, st.resOk, st.base, ⟨{
            D := sh.D, rest := [b], eq := rfl
            allDig := sh.allDig, lenLe := sh.lenLe
            tdEq := by rw [st.tdEq]; exact sh.tdEq
            tvEq := by rw [st.tvEq]; exact sh.tvEq
            tail := .zone b rfl h90 st.tpEq
          }⟩⟩
        · rw [ite_false_of _ _ (fun h => h90 h.1)] at hc
          have hbad : ¬ timeGood utc sh.D b := by
            rintro (⟨_, ⟨h, _⟩ | h | h⟩ | ⟨hsplit, _⟩)
            · exact hdig h
            · exact h46 h
            · exact h90 h
            · exact no_split_of_allDig sh.D sh.allDig hsplit
          exact ⟨fun _ => (step_time_with t sh.D s b hb hr hcls _ _ hc rfl rfl rfl rfl).1 .Time rfl,
            fun h => absurd hbad h⟩
  | frac ft =>
    have hpF : p = sh.D ++ ft.dot :: ft.frac := sh.eq.trans (congrArg (sh.D ++ ·) ft.eq)
    rw [hpF] at hb ⊢
    have hsplit : ∃ D' x' F', sh.D ++ ft.dot :: ft.frac = D' ++ x' :: F' ∧
        AllDig D' ∧ x'.val = 46 ∧ AllDig F' := by
      exists sh.D, ft.dot, ft.frac
      exact ⟨rfl, sh.allDig, ft.dotVal, ft.fracDig⟩
    have hnot : ¬ AllDig (sh.D ++ ft.dot :: ft.frac) :=
      not_allDig_of_mem _ ft.dot (by simp) (Or.inl ft.dotVal)
    by_cases hdig : IsDig b
    · rw [ite_true_of _ _ (show 48 ≤ b.val ∧ b.val ≤ 57 from hdig)] at hc
      obtain ⟨n, hnv, hd1⟩ := time_digit_phase1_effect s b utc ft.phaseEq
      rw [hd1] at hc
      have hgood : timeGood utc (sh.D ++ ft.dot :: ft.frac) b := Or.inr ⟨hsplit, Or.inl hdig⟩
      refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
      obtain ⟨st⟩ := (step_time_with t _ s b hb hr hcls _ _ hc rfl rfl rfl rfl).2 rfl
      exists st.s'
      refine ⟨st.stepEq, st.resOk, st.base, ⟨{
        D := sh.D, rest := ft.dot :: (ft.frac ++ [b]), eq := by simp
        allDig := sh.allDig, lenLe := sh.lenLe
        tdEq := by rw [st.tdEq]; exact sh.tdEq
        tvEq := by rw [st.tvEq]; exact sh.tvEq
        tail := .frac {
          dot := ft.dot, frac := ft.frac ++ [b], eq := rfl, dotVal := ft.dotVal
          fracDig := by rw [allDig_append]; exact ⟨ft.fracDig, fun y hy => by simp at hy; subst hy; exact hdig⟩
          notUtc := ft.notUtc
          phaseEq := by rw [st.tpEq]; exact ft.phaseEq
          fracLenEq := by rw [st.frEq, hnv, ft.fracLenEq, List.length_append, List.length_singleton]; omega
        }
      }⟩⟩
    · rw [ite_false_of _ _ (show ¬ (48 ≤ b.val ∧ b.val ≤ 57) from hdig), time_mark_der_effect] at hc
      have hph0 : ¬ s.time_phase = 0#u8 := by rw [ft.phaseEq]; decide
      rw [ite_false_of _ _ (fun h => hph0 h.2.1)] at hc
      by_cases hB : b.val = 90 ∧ ft.frac ≠ [] ∧ ∀ l, ft.frac.getLast? = some l → l.val ≠ 48
      · obtain ⟨h90, hFne, hFl⟩ := hB
        obtain ⟨l, hl⟩ : ∃ l, ft.frac.getLast? = some l := by
          cases h : ft.frac.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp h) hFne
          | some l => exact ⟨l, rfl⟩
        have hlast : s.last = l := hb.last l (by rw [getLast_split, ite_false_of _ _ hFne, hl])
        have hcond : b.val = 90 ∧ (s.time_phase = 0#u8 ∨
            (s.time_phase = 1#u8 ∧ s.fraction.val ≠ 0 ∧ s.last.val ≠ 48)) := by
          refine ⟨h90, Or.inr ⟨ft.phaseEq, ?_, ?_⟩⟩
          · rw [ft.fracLenEq]; intro h
            have := usize_max_ge
            exact hFne (List.length_eq_zero_iff.mp (by omega))
          · rw [hlast]; exact hFl l hl
        rw [ite_true_of _ _ hcond] at hc
        have hgood : timeGood utc (sh.D ++ ft.dot :: ft.frac) b := by
          refine Or.inr ⟨hsplit, Or.inr ⟨h90, ?_⟩⟩
          exists l
          exact ⟨by rw [getLast_split, ite_false_of _ _ hFne, hl],
            ft.fracDig l (List.mem_of_getLast? hl), hFl l hl⟩
        refine ⟨fun h => absurd hgood h, fun _ => ?_⟩
        obtain ⟨st⟩ := (step_time_with t _ s b hb hr hcls _ _ hc rfl rfl rfl rfl).2 rfl
        exists st.s'
        refine ⟨st.stepEq, st.resOk, st.base, ⟨{
          D := sh.D, rest := ft.dot :: (ft.frac ++ [b]), eq := by simp
          allDig := sh.allDig, lenLe := sh.lenLe
          tdEq := by rw [st.tdEq]; exact sh.tdEq
          tvEq := by rw [st.tvEq]; exact sh.tvEq
          tail := .fracZone {
            endData := {
              dot := ft.dot, frac := ft.frac, zone := b, eq := rfl, dotVal := ft.dotVal
              fracDig := ft.fracDig, fracNe := hFne, fracLast := hFl, zoneVal := h90, notUtc := ft.notUtc
            }
            phaseEq := st.tpEq
          }
        }⟩⟩
      · have hcond : ¬ (b.val = 90 ∧ (s.time_phase = 0#u8 ∨
            (s.time_phase = 1#u8 ∧ s.fraction.val ≠ 0 ∧ s.last.val ≠ 48))) := by
          rintro ⟨h90, h | ⟨_, hf0, hl48⟩⟩
          · exact hph0 h
          · apply hB
            have hFne : ft.frac ≠ [] := fun h => hf0 (by rw [ft.fracLenEq, h]; simp)
            refine ⟨h90, hFne, fun l hl => ?_⟩
            have : s.last = l := hb.last l (by rw [getLast_split, ite_false_of _ _ hFne, hl])
            rw [← this]; exact hl48
        rw [ite_false_of _ _ hcond] at hc
        have hbad : ¬ timeGood utc (sh.D ++ ft.dot :: ft.frac) b := by
          rintro (⟨h, _⟩ | ⟨_, h | h3⟩)
          · exact hnot h
          · exact hdig h
          · cases h3 with
            | intro h90 h4 =>
              cases h4 with
              | intro l hrest =>
                have hl := hrest.1
                have hld := hrest.2.1
                have hl48 := hrest.2.2
                apply hB
                have hFne : ft.frac ≠ [] := by
                  intro h0
                  rw [getLast_split, ite_true_of _ _ h0] at hl; cases hl
                  exact not_dig_of ft.dot (Or.inl ft.dotVal) hld
                rw [getLast_split, ite_false_of _ _ hFne] at hl
                exact ⟨h90, hFne, fun l' hl' => by rw [hl'] at hl; cases hl; exact hl48⟩
        exact ⟨fun _ => (step_time_with t _ s b hb hr hcls _ _ hc rfl rfl rfl rfl).1 .Time rfl,
          fun h => absurd hbad h⟩
  | zone z hrest hz hph =>
    have hpZ : p = sh.D ++ [z] := sh.eq.trans (congrArg (sh.D ++ ·) hrest)
    rw [hpZ] at hb ⊢
    have hph0 : ¬ s.time_phase = 0#u8 := by rw [hph]; decide
    have hph1 : ¬ s.time_phase = 1#u8 := by rw [hph]; decide
    have herr : asn1.Check.content_byte s b .Der = ok (.Err .Time, s) := by
      rw [hc]
      by_cases hdig : IsDig b
      · rw [ite_true_of _ _ (show 48 ≤ b.val ∧ b.val ≤ 57 from hdig), time_digit_phase3_effect s b utc hph]
      · rw [ite_false_of _ _ (show ¬ (48 ≤ b.val ∧ b.val ≤ 57) from hdig), time_mark_der_effect, ite_false_of _ _ (fun h => hph0 h.2.1),
          ite_false_of _ _ (fun h => h.2.elim hph0 (fun h' => hph1 h'.1))]
    refine ⟨fun _ => (step_time_with t _ s b hb hr hcls _ _ herr rfl rfl rfl rfl).1 .Time rfl,
      fun h => absurd ?_ h⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact not_allDig_of_mem _ z (by simp) (Or.inr hz) h
    · exact no_split_of_last _ z hz (by simp) h
  | fracZone fzt =>
    have hpFZ : p = sh.D ++ fzt.endData.dot :: (fzt.endData.frac ++ [fzt.endData.zone]) :=
      sh.eq.trans (congrArg (sh.D ++ ·) fzt.endData.eq)
    rw [hpFZ] at hb ⊢
    have hph0 : ¬ s.time_phase = 0#u8 := by rw [fzt.phaseEq]; decide
    have hph1 : ¬ s.time_phase = 1#u8 := by rw [fzt.phaseEq]; decide
    have herr : asn1.Check.content_byte s b .Der = ok (.Err .Time, s) := by
      rw [hc]
      by_cases hdig : IsDig b
      · rw [ite_true_of _ _ (show 48 ≤ b.val ∧ b.val ≤ 57 from hdig), time_digit_phase3_effect s b utc fzt.phaseEq]
      · rw [ite_false_of _ _ (show ¬ (48 ≤ b.val ∧ b.val ≤ 57) from hdig), time_mark_der_effect, ite_false_of _ _ (fun h => hph0 h.2.1),
          ite_false_of _ _ (fun h => h.2.elim hph0 (fun h' => hph1 h'.1))]
    refine ⟨fun _ => (step_time_with t _ s b hb hr hcls _ _ herr rfl rfl rfl rfl).1 .Time rfl,
      fun h => absurd ?_ h⟩
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact not_allDig_of_mem _ fzt.endData.zone (by simp) (Or.inr fzt.endData.zoneVal) h
    · exact no_split_of_last _ fzt.endData.zone fzt.endData.zoneVal (by rw [getLast_split]; simp) h

theorem time_run (utc : Bool) (t : asn1.Tag) (hcls : t.class = .Universal)
    (hn : t.number = if utc then 23#u32 else 24#u32) (c : List U8) :
    (do let s ← asn1.Check.new t
        let s ← c.foldlM stepF s
        finishF s) =
      ok (if AllGood (timeBad utc) [] c then (if TimeEnd utc c then .Ok () else .Err .Time)
        else .Err .Time) := by
  obtain ⟨cn⟩ := check_new_effect t
  refine run_eq t c cn.s0 cn.call (fun p s => Base t p s ∧ TimeShape utc p s) (timeBad utc) .Time
    ?_ ?_ cn.resultEq _ ?_
  · intro p s b ⟨hb, hsh⟩ hr
    exact time_step utc t hcls hn p s b hb hsh hr
  · refine ⟨base_init t cn.s0 cn.tagEq cn.countEq, ⟨{
      D := [], rest := [], eq := rfl
      allDig := fun _ h => by simp at h
      lenLe := Nat.zero_le _
      tdEq := by simp [cn.timeDigitsEq]
      tvEq := by simp [cn.timeValueEq, dec]
      tail := .digits rfl cn.timePhaseEq (by simp [cn.fractionEq])
    }⟩⟩
  · intro _ s ⟨hb, ⟨sh⟩⟩ _
    have hcls' : s.tag.class = .Universal := by rw [hb.tag]; exact hcls
    have hnum' : s.tag.number = if utc then 23#u32 else 24#u32 := by rw [hb.tag]; exact hn
    have hnum2 : s.tag.number = 23#u32 ∨ s.tag.number = 24#u32 := by
      rw [hnum']; cases utc
      · exact Or.inr rfl
      · exact Or.inl rfl
    rw [finish_time_effect s hcls' hnum2]
    have hutc : decide (s.tag.number = 23#u32) = utc := by rw [hnum']; cases utc <;> decide
    have hv14 : s.time_value.val < 10 ^ 14 := by
      rw [sh.tvEq]
      calc dec sh.D < 10 ^ sh.D.length := dec_lt sh.D sh.allDig
        _ ≤ 10 ^ 14 := Nat.pow_le_pow_right (by decide)
            (by have := sh.lenLe; unfold full at this; split at this <;> omega)
    have hph : s.time_phase = 0#u8 ∨ s.time_phase = 1#u8 ∨ s.time_phase = 3#u8 := by
      cases sh.tail with
      | digits _ h _ => left; exact h
      | frac ft => right; left; exact ft.phaseEq
      | zone _ _ _ h => right; right; exact h
      | fracZone fzt => right; right; exact fzt.phaseEq
    rw [time_finish_eq s utc hutc (by rw [sh.tdEq]; exact sh.lenLe) hv14 hph]
    have hrest : ∀ y r0, sh.rest = y :: r0 → ¬ IsDig y := by
      intro y r0 hreq
      cases sh.tail with
      | digits h _ _ => rw [h] at hreq; cases hreq
      | frac ft =>
        rw [ft.eq] at hreq; simp only [List.cons.injEq] at hreq
        rw [← hreq.1]; exact not_dig_of ft.dot (Or.inl ft.dotVal)
      | zone z h hz _ =>
        rw [h] at hreq; simp only [List.cons.injEq] at hreq
        rw [← hreq.1]; exact not_dig_of z (Or.inr hz)
      | fracZone fzt =>
        rw [fzt.endData.eq] at hreq; simp only [List.cons.injEq] at hreq
        rw [← hreq.1]; exact not_dig_of fzt.endData.dot (Or.inl fzt.endData.dotVal)
    have hiff : (s.time_digits.val = full utc ∧ CalOkNat utc s.time_value.val ∧ s.time_phase = 3#u8) ↔
        TimeEnd utc c := by
      rw [calOk_iff_nat]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have htailEnd : TimeEndTail utc sh.rest := by
          cases sh.tail with
          | digits _ h _ => rw [h] at h3; exact absurd h3 (by decide)
          | frac ft => rw [ft.phaseEq] at h3; exact absurd h3 (by decide)
          | zone z h hz _ => exact .zone z h hz
          | fracZone fzt => exact .fracZone fzt.endData
        exact ⟨{
          digits := sh.D, rest := sh.rest, eq := sh.eq, allDig := sh.allDig
          lenEq := by rw [← sh.tdEq]; exact h1
          calOk := by rw [← sh.tvEq]; exact h2
          tail := htailEnd
        }⟩
      · rintro ⟨ed⟩
        have hrest' : ∀ y r0, ed.rest = y :: r0 → ¬ IsDig y := by
          intro y r0 hreq
          cases ed.tail with
          | zone z h hz =>
            rw [h] at hreq; simp only [List.cons.injEq] at hreq
            rw [← hreq.1]; exact not_dig_of z (Or.inr hz)
          | fracZone fz =>
            rw [fz.eq] at hreq; simp only [List.cons.injEq] at hreq
            rw [← hreq.1]; exact not_dig_of fz.dot (Or.inl fz.dotVal)
        obtain ⟨hDeq, hReq⟩ := digits_unique sh.D ed.digits sh.rest ed.rest sh.allDig ed.allDig
          hrest hrest' (sh.eq.symm.trans ed.eq)
        refine ⟨by rw [sh.tdEq, hDeq]; exact ed.lenEq, by rw [sh.tvEq, hDeq]; exact ed.calOk, ?_⟩
        cases sh.tail with
        | digits h1 _ _ =>
          rw [h1] at hReq
          cases ed.tail with
          | zone _ h2 _ => rw [h2] at hReq; cases hReq
          | fracZone fz => rw [fz.eq] at hReq; cases hReq
        | frac ft =>
          have hft := ft.eq
          cases ed.tail with
          | zone z h2 hz =>
            rw [hft, h2] at hReq; simp only [List.cons.injEq] at hReq
            have := ft.dotVal; rw [hReq.1] at this; omega
          | fracZone fz =>
            rw [hft, fz.eq] at hReq; simp only [List.cons.injEq] at hReq
            have : fz.zone ∈ ft.frac := by rw [hReq.2]; simp
            exact absurd (ft.fracDig fz.zone this) (not_dig_of fz.zone (Or.inr fz.zoneVal))
        | zone _ _ _ h => exact h
        | fracZone fzt => exact fzt.phaseEq
    by_cases h : TimeEnd utc c
    · rw [ite_true_of _ _ (hiff.2 h), ite_true_of _ _ h]
    · rw [ite_false_of _ _ (fun h' => h (hiff.1 h')), ite_false_of _ _ h]

/-! ## The top theorem -/

/-- X.680 46, 47 and X.690 11.7, 11.8, receiver side, for the contents of a
primitive DER encoding of UTCTime and GeneralizedTime of any length. The
translated contents check, run as
`Check::step` runs it and closed with `finish`, accepts exactly the
contents `Asn1Spec.PrimDecodes` gives a value (`UtcTimeContent`,
`GenTimeContent`: YYMMDDhhmmssZ, or YYYYMMDDhhmmss with an optional fraction
not ending in 0, then Z, of a valid date and time), and when it refuses
them its error names the rule `Asn1Spec.PrimError` says they break. -/
theorem time_decode_rfc (k : Asn1Spec.PrimKind) (hk : k = .utcTime ∨ k = .generalizedTime)
    (t : asn1.Tag) (hcls : t.class = .Universal) (hnum : t.number.val = k.tagNumber)
    (c : List U8) :
    ∃ r, (do let s ← asn1.Check.new t
             let s ← c.foldlM (fun (s : asn1.Check) (b : U8) => match s.result with
               | .Ok () => do
                 let (r, s') ← asn1.Check.advance_byte s b .Der
                 ok { s' with result := r }
               | .Err _ => ok s) s
             match s.result with
             | .Ok () => asn1.Check.finish s .Der
             | .Err e => ok (.Err e)) = ok r ∧
      (r = .Ok () ↔ ∃ v, Asn1Spec.PrimDecodes k (c.map fun b => UInt8.ofNat b.val) v) ∧
      ∀ e, r = .Err e → ∃ e', Asn1Spec.PrimError k (c.map fun b => UInt8.ofNat b.val) e' ∧
        (match e with
         | .Boolean => e' = .invalidBoolean
         | .Integer => e' = .integerEmpty ∨ e' = .integerNotMinimal
         | .Null => e' = .nullNotEmpty
         | .Bits => e' = .bitStringEmpty ∨ e' = .bitStringUnusedTooLarge ∨
             e' = .bitStringUnusedInEmpty ∨ e' = .bitStringPaddingNotZero ∨
             e' = .bitStringTrailingZero
         | .Oid => e' = .oidEmpty ∨ e' = .oidTruncated ∨ e' = .oidSubidentifierNotMinimal
         | .Charset => e' = .invalidString
         | .Time => e' = .invalidTime
         | _ => False) := by
  rcases hk with rfl | rfl
  · exact kind_result _ c _ _ .Time _ (utc_spec c) (fun e' he' => he') _
      (time_run true t hcls (UScalar.eq_of_val_eq hnum) c)
  · exact kind_result _ c _ _ .Time _ (gen_spec c) (fun e' he' => he') _
      (time_run false t hcls (UScalar.eq_of_val_eq hnum) c)

#print axioms time_decode_rfc

end Asn1Time
