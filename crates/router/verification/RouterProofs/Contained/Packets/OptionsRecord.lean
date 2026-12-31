import FictionetRouter.Groups.options_stamp
import FictionetRouter.Groups.options_RECORD
import RouterProofs.Contained.Packets.OptionsRoute

/-! # Recording and stamping IPv4 options

Semantic specifications for `options.stamp` and `options.record` against
`RouterAccept.Wrote` and the option-by-option `RecordRel` relation. -/

open Aeneas Aeneas.Std Result
open fictionet_router FictionetSpec.Ip

set_option autoImplicit false

namespace RouterProofs.Contained.Packets

/-! ## `RecordRel` and slice helpers -/

/-- Option-by-option relation produced by `options.record`: every non-route
option satisfies `Wrote (some w)` preserving type/length, while source routes
stay untouched for `options.follow_route`. -/
inductive RecordRel (w : RouterAccept.Writer) : RouterAccept.Octets → RouterAccept.Octets → Prop where
  | none : RecordRel w [] []
  | ended (rest : RouterAccept.Octets) : RecordRel w (0#u8 :: rest) (0#u8 :: rest)
  | blank {rest rest' : RouterAccept.Octets} : RecordRel w rest rest' → RecordRel w (1#u8 :: rest) (1#u8 :: rest')
  | wrote {o o' rest rest' : RouterAccept.Octets} (option : RouterAccept.IsOption o)
      (other : ¬ RouterAccept.IsRoute o) (written : RouterAccept.Wrote (some w) o o')
      (sameLen : o'.length = o.length) (same0 : RouterAccept.byte o' 0 = RouterAccept.byte o 0)
      (same1 : RouterAccept.byte o' 1 = RouterAccept.byte o 1)
      (more : RecordRel w rest rest') : RecordRel w (o ++ rest) (o' ++ rest')
  | route {o rest rest' : RouterAccept.Octets} (option : RouterAccept.IsOption o)
      (route : RouterAccept.IsRoute o) (more : RecordRel w rest rest') :
      RecordRel w (o ++ rest) (o ++ rest')

private theorem setSlice_pair (o a b : List U8) (s : Nat) :
    (o.setSlice! s a).setSlice! (s + a.length) b = o.setSlice! s (a ++ b) := by
  apply List.ext_getElem
  · simp [List.length_setSlice!]
  · intro i hi1 hi2
    have hlo : i < o.length := by simpa [List.length_setSlice!] using hi2
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hi1, ← List.getElem?_eq_getElem hi2]
    by_cases h1 : i < s
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega), List.setSlice!_getElem?_prefix _ _ _ _ h1,
        List.setSlice!_getElem?_prefix _ _ _ _ h1]
    · by_cases h2 : i < s + a.length
      · rw [List.setSlice!_getElem?_prefix _ _ _ _ h2,
          List.setSlice!_getElem?_middle o a s i ⟨by omega, by omega, hlo⟩,
          List.setSlice!_getElem?_middle o (a ++ b) s i ⟨by omega, by simp; omega, hlo⟩,
          List.getElem?_append_left (by omega)]
      · by_cases h3 : i < s + a.length + b.length
        · rw [List.setSlice!_getElem?_middle _ b (s + a.length) i ⟨by omega, by omega, by simp [List.length_setSlice!]; omega⟩,
            List.setSlice!_getElem?_middle o (a ++ b) s i ⟨by omega, by simp; omega, hlo⟩,
            List.getElem?_append_right (by omega), show i - s - a.length = i - (s + a.length) by omega]
        · rw [List.setSlice!_getElem?_suffix _ b (s + a.length) i (by omega),
            List.setSlice!_getElem?_suffix o a s i (by omega),
            List.setSlice!_getElem?_suffix o (a ++ b) s i (by simp; omega)]

private theorem setSlice_skip4 (o b : List U8) (s : Nat) (h : s + 4 + b.length ≤ o.length) :
    o.setSlice! (s + 4) b = o.setSlice! s (RouterAccept.part o s 4 ++ b) := by
  have hplen : (RouterAccept.part o s 4).length = 4 := by simp [RouterAccept.part]; omega
  apply List.ext_getElem
  · simp [List.length_setSlice!]
  · intro i hi1 hi2
    have hlo : i < o.length := by simpa [List.length_setSlice!] using hi1
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem hi1, ← List.getElem?_eq_getElem hi2]
    by_cases h1 : i < s
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega), List.setSlice!_getElem?_prefix _ _ _ _ h1]
    · by_cases h2 : i < s + 4
      · rw [List.setSlice!_getElem?_prefix _ _ _ _ h2,
          List.setSlice!_getElem?_middle o _ s i ⟨by omega, by simp [hplen]; omega, hlo⟩,
          List.getElem?_append_left (by omega)]
        simp [RouterAccept.part, List.getElem?_take_of_lt (by omega : i - s < 4),
          List.getElem?_drop, Nat.add_sub_cancel' (by omega : s ≤ i)]
      · by_cases h3 : i < s + 4 + b.length
        · rw [List.setSlice!_getElem?_middle o b (s + 4) i ⟨by omega, by omega, hlo⟩,
            List.setSlice!_getElem?_middle o _ s i ⟨by omega, by simp [hplen]; omega, hlo⟩,
            List.getElem?_append_right (by omega), hplen, show i - s - 4 = i - (s + 4) by omega]
        · rw [List.setSlice!_getElem?_suffix o b (s + 4) i (by omega),
            List.setSlice!_getElem?_suffix o _ s i (by simp [hplen]; omega)]

private theorem getElem!_of_drop_append (l a b : List U8) (j off : Nat)
    (hd : l.drop j = a ++ b) (hoff : off < a.length) :
    l[j + off]!.val = RouterAccept.byte a off := by
  have h1 : l[j + off]! = (l.drop j)[off]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  rw [h1, hd, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hoff,
    ← List.getElem!_eq_getElem?_getD, optByte_eq_getElem! a off hoff]

/-- Every framed options area satisfies `RecordRel w opts opts` via `Wrote.stays`. -/
theorem recordRel_refl (w : RouterAccept.Writer) (opts : RouterAccept.Octets) (hfr : OptionsFramed opts) :
    RecordRel w opts opts := by
  generalize hk : opts.length = k
  induction k using Nat.strong_induction_on generalizing opts with
  | _ k ih =>
    subst hk
    match opts with
    | [] => exact .none
    | b :: rest =>
      unfold OptionsFramed at hfr
      by_cases h0 : b.val = 0
      · rw [show b = 0#u8 from UScalar.eq_of_val_eq h0]; exact .ended rest
      · simp only [h0, ↓reduceIte] at hfr
        by_cases h1 : b.val = 1
        · simp only [h1, ↓reduceIte] at hfr
          rw [show b = 1#u8 from UScalar.eq_of_val_eq h1]; exact .blank (ih rest.length (by simp) rest hfr rfl)
        · simp only [h1, ↓reduceIte] at hfr
          match rest with
          | [] => exact False.elim hfr
          | len :: tail =>
            obtain ⟨h2, hfit, hrest⟩ := hfr
            let o : RouterAccept.Octets := b :: len :: tail.take (len.val - 2)
            let rem : RouterAccept.Octets := tail.drop (len.val - 2)
            have hsplit : b :: len :: tail = o ++ rem := by simp only [o, rem, List.cons_append, List.take_append_drop]
            have hol : o.length = len.val := by simp [o]; omega
            have hIsOpt : RouterAccept.IsOption o := ⟨by omega, (by rw [hol]; rfl), show 2 ≤ b.val by omega⟩
            have hmore := ih rem.length (by simp [rem]; omega) rem hrest rfl
            rw [hsplit]
            by_cases hrt : RouterAccept.IsRoute o
            · exact .route hIsOpt hrt hmore
            · exact .wrote hIsOpt hrt (.stays (some w) o) rfl rfl rfl hmore

/-! ## `options.stamp` -> `RouterAccept.Wrote` -/

theorem stamp_wrote_spec {D : Type} {w : RouterAccept.Writer}
    {ports : Slice (interface.Port D)} {orig : rules.Origin}
    (hOwns : OwnsV4Spec ports orig w.mine) (option : Slice U8) (me : Array U8 4#usize) (clock : U32)
    (hme : w.me me.val) (hclk : w.clock = (core.num.U32.to_be_bytes clock).val)
    (h40 : option.length ≤ 40) (hb0 : option.val[0]!.val = 68) (hsz_eq : option.val[1]!.val = option.length)
    (hok : RouterProofs.Effect.Options.TimestampOptOk option.val[1]!.val option.val[2]!.val option.val[3]!.val) :
    options.stamp option ports orig me clock ⦃ opt' =>
      opt'.length = option.length ∧ opt'.val[0]! = option.val[0]! ∧ opt'.val[1]! = option.val[1]! ∧
      RouterAccept.Wrote (some w) option.val opt'.val ⦄ := by
  have hmax : option.length ≤ Usize.max := option.property
  have hme4 : me.val.length = 4 := by simp
  have htime_len : (core.num.U32.to_be_bytes clock).val.length = 4 := by simp
  have hoptlen : option.val.length = option.length := rfl
  obtain ⟨h4, h5, hfl_cases, hovf, hentry⟩ := hok
  have hlen4 : 4 ≤ option.length := by omega
  have hbyte0 : RouterAccept.byte option.val 0 = 68 := by rw [optByte_eq_getElem! _ 0 (by omega), hb0]
  have hbyte2 : RouterAccept.byte option.val 2 = option.val[2]!.val := optByte_eq_getElem! _ 2 (by omega)
  have hbyte3 : RouterAccept.byte option.val 3 = option.val[3]!.val := optByte_eq_getElem! _ 3 (by omega)
  unfold options.stamp
  step as ⟨b3, hb3⟩; have hb3_eq : b3 = option.val[3]! := by rw [hb3, getElem!_pos option.val 3 (by omega)]
  simp only [lift, bind_ok]
  have hflag_val : (b3 &&& 15#u8).val = option.val[3]!.val % 16 := by
    rw [UScalar.val_and, hb3_eq, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨b2, hb2⟩; have hb2_eq : b2 = option.val[2]! := by rw [hb2, getElem!_pos option.val 2 (by omega)]
  step as ⟨b1, hb1⟩; have hb1_eq : b1 = option.val[1]! := by rw [hb1, getElem!_pos option.val 1 (by omega)]
  by_cases hgt : b2 > b1
  · simp only [hgt, ↓reduceIte]
    have hlt_sz : option.val[1]!.val < option.val[2]!.val := by
      have hltb : b1.val < b2.val := by scalar_tac
      rwa [hb1_eq, hb2_eq] at hltb
    have hovf15 : option.val[3]!.val / 16 < 15 := hovf hlt_sz
    have hb3_lt : b3.val + 16 < 256 := by rw [hb3_eq]; omega
    by_cases hne3 : (b3 &&& 15#u8) != 3#u8
    · simp only [hne3, ↓reduceIte]
      step as ⟨i3, hi3⟩; step as ⟨opt', hopt'⟩
      have hi3_wb : i3 = Wire.byte (RouterAccept.byte option.val 3 + 16) :=
        u8_eq_wire_byte i3 _ (by rw [hi3, hb3_eq, hbyte3]) (by omega)
      refine ⟨(by show opt'.val.length = option.val.length; rw [hopt', Slice.set_val_eq, List.length_set]),
        (by rw [hopt', Slice.set_val_eq]; simp [List.getElem!_eq_getElem?_getD]),
        (by rw [hopt', Slice.set_val_eq]; simp [List.getElem!_eq_getElem?_getD]), ?_⟩
      rw [hopt', Slice.set_val_eq, hi3_wb]
      exact RouterAccept.Wrote.overflowed hbyte0 (by omega) (by omega)
    · simp only [hne3, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, trivial, .stays (some w) option.val⟩
  · simp only [hgt, ↓reduceIte]
    have hple : option.val[2]!.val ≤ option.val[1]!.val := by
      have hleb : b2.val ≤ b1.val := by scalar_tac
      rwa [hb1_eq, hb2_eq] at hleb
    obtain ⟨_, hroom⟩ := hentry hple
    have hi3_val : (UScalar.cast .Usize b2 : Usize).val = option.val[2]!.val :=
      (U8.cast_Usize_val_eq b2).trans (congrArg UScalar.val hb2_eq)
    step as ⟨slot, hslot⟩
    have hslot_val : slot.val = option.val[2]!.val - 1 := by omega
    by_cases hf0 : (b3 &&& 15#u8) = 0#u8
    · simp only [hf0, ↓reduceIte]
      have hm0 : option.val[3]!.val % 16 = 0 := by rw [← hflag_val, hf0]; rfl
      have hslot4 : slot.val + 4 ≤ option.length := by simp only [hm0, ↓reduceIte] at hroom; omega
      step as ⟨i4, hi4⟩; step as ⟨s, back, hs, hsl, hback⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U32.to_be_bytes clock))
        (by simp [hsl, hi4, Slice.length, Array.val_to_slice, htime_len]) as ⟨s2, hs2⟩
      have hlen1 : (back s2).length = option.length := by
        show (back s2).val.length = option.val.length; rw [hback, Slice.setSlice!_val]; simp [List.length_setSlice!]
      have hblen1 : (back s2).val.length = (back s2).length := rfl
      have hpre1 : ∀ k, k < slot.val → (back s2).val[k]! = option.val[k]! := fun k hk => by
        rw [hback, Slice.setSlice!_val]; simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hk]
      step as ⟨i5, hi5⟩
      have hi5_eq : i5 = option.val[2]! := by
        rw [show i5 = (back s2).val[2]! by rw [hi5, getElem!_pos (back s2).val 2 (by omega)], hpre1 2 (by omega)]
      step as ⟨i6, hi6⟩; step as ⟨opt', hopt'⟩
      have hi6_wb : i6 = Wire.byte (RouterAccept.byte option.val 2 + w.clock.length) :=
        u8_eq_wire_byte i6 _ (by rw [hi6, hi5_eq, hbyte2, hclk, htime_len]) (by rw [hclk, htime_len]; omega)
      refine ⟨(by show opt'.val.length = option.val.length; rw [hopt', Slice.set_val_eq, List.length_set]; exact hlen1),
        (by rw [hopt', Slice.set_val_eq, ← hpre1 0 (by omega)]; simp [List.getElem!_eq_getElem?_getD]),
        (by rw [hopt', Slice.set_val_eq, ← hpre1 1 (by omega)]; simp [List.getElem!_eq_getElem?_getD]), ?_⟩
      rw [hopt', Slice.set_val_eq, hback, Slice.setSlice!_val, hs2, Array.val_to_slice, ← hclk,
        hslot_val, ← hbyte2, hi6_wb, show (2#usize).val = 2 from rfl,
        setSlice_set2_eq_writeSlot _ _ (by omega) (by rw [hclk, htime_len]; omega)]
      exact RouterAccept.Wrote.timed hbyte0 (by omega) ⟨by omega, by omega⟩
    · simp only [hf0, ↓reduceIte]
      have hm_ne0 : option.val[3]!.val % 16 ≠ 0 := fun h => hf0 (UScalar.eq_of_val_eq (by rw [hflag_val, h]; rfl))
      have hslot8 : slot.val + 8 ≤ option.length := by simp only [hm_ne0, ↓reduceIte] at hroom; omega
      by_cases hf1 : (b3 &&& 15#u8) = 1#u8
      · simp only [hf1, ↓reduceIte]
        have hm1 : option.val[3]!.val % 16 = 1 := by rw [← hflag_val, hf1]; rfl
        step as ⟨i4, hi4⟩; step as ⟨s, back, hs, hsl, hback⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice me)
          (by simp [hsl, hi4, Slice.length, Array.val_to_slice, hme4]) as ⟨s2, hs2⟩
        have hlen1 : (back s2).length = option.length := by
          show (back s2).val.length = option.val.length; rw [hback, Slice.setSlice!_val]; simp [List.length_setSlice!]
        step as ⟨i5, hi5⟩; step as ⟨s3, back1, hs3, hsl3, hback1⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s3 (Array.to_slice (core.num.U32.to_be_bytes clock))
          (by simp [hsl3, hi5, hi4, Slice.length, Array.val_to_slice, htime_len]) as ⟨s5, hs5⟩
        have hb1_eq' : (back1 s5).val = option.val.setSlice! slot.val (me.val ++ w.clock) := by
          rw [hback1, Slice.setSlice!_val, hback, Slice.setSlice!_val, hs2, hs5, Array.val_to_slice,
            Array.val_to_slice, ← hclk, hi4, show slot.val + 4 = slot.val + me.val.length by omega]
          exact setSlice_pair option.val me.val w.clock slot.val
        have hlen2 : (back1 s5).length = option.length := by
          show (back1 s5).val.length = option.val.length; rw [hb1_eq', List.length_setSlice!]
        have hblen2 : (back1 s5).val.length = (back1 s5).length := rfl
        have hpre2 : ∀ k, k < slot.val → (back1 s5).val[k]! = option.val[k]! := fun k hk => by
          rw [hb1_eq']; simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hk]
        step as ⟨i6, hi6⟩
        have hi6_eq : i6 = option.val[2]! := by
          rw [show i6 = (back1 s5).val[2]! by rw [hi6, getElem!_pos (back1 s5).val 2 (by omega)], hpre2 2 (by omega)]
        step as ⟨i7, hi7⟩; step as ⟨opt', hopt'⟩
        have hi7_wb : i7 = Wire.byte (RouterAccept.byte option.val 2 + (me.val ++ w.clock).length) :=
          u8_eq_wire_byte i7 _ (by rw [hi7, hi6_eq, hbyte2]; simp [hme4, hclk, htime_len])
            (by simp [hme4, hclk, htime_len]; omega)
        refine ⟨(by show opt'.val.length = option.val.length; rw [hopt', Slice.set_val_eq, List.length_set]; exact hlen2),
          (by rw [hopt', Slice.set_val_eq, ← hpre2 0 (by omega)]; simp [List.getElem!_eq_getElem?_getD]),
          (by rw [hopt', Slice.set_val_eq, ← hpre2 1 (by omega)]; simp [List.getElem!_eq_getElem?_getD]), ?_⟩
        rw [hopt', Slice.set_val_eq, hb1_eq', hslot_val, ← hbyte2, hi7_wb, show (2#usize).val = 2 from rfl,
          setSlice_set2_eq_writeSlot _ _ (by omega) (by simp only [List.length_append, hme4, hclk, htime_len]; omega)]
        exact RouterAccept.Wrote.registered hbyte0 (by omega) ⟨by omega, by omega⟩ hme
      · simp only [hf1, ↓reduceIte]
        step with RouterProofs.Effect.Options.quad_spec option slot (by omega) as ⟨a, ha⟩
        have ha_slot : a.val = RouterAccept.slot option.val 4 := by
          rw [ha, ← part_eq_quad option.val slot.val (by omega)]; unfold RouterAccept.slot; rw [hslot_val, hbyte2]
        step with hOwns a as ⟨b, hb⟩
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; exact ⟨trivial, trivial, trivial, .stays (some w) option.val⟩
        | true =>
          simp only [↓reduceIte]
          have hmine : w.mine (RouterAccept.slot option.val 4) := by rw [← ha_slot]; exact hb.mp rfl
          step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩; step as ⟨s, back, hs, hsl, hback⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice (core.num.U32.to_be_bytes clock))
            (by simp [hsl, hi4, hi5, Slice.length, Array.val_to_slice, htime_len]) as ⟨s2, hs2⟩
          have hb1_eq' : (back s2).val = option.val.setSlice! slot.val (RouterAccept.slot option.val 4 ++ w.clock) := by
            rw [hback, Slice.setSlice!_val, hs2, Array.val_to_slice, ← hclk, hi4]
            have hsk := setSlice_skip4 option.val w.clock slot.val (by rw [hclk, htime_len]; omega)
            rwa [show RouterAccept.part option.val slot.val 4 = RouterAccept.slot option.val 4 by
              unfold RouterAccept.slot; rw [hslot_val, hbyte2]] at hsk
          have hlen1 : (back s2).length = option.length := by
            show (back s2).val.length = option.val.length; rw [hb1_eq', List.length_setSlice!]
          have hblen1 : (back s2).val.length = (back s2).length := rfl
          have hpre1 : ∀ k, k < slot.val → (back s2).val[k]! = option.val[k]! := fun k hk => by
            rw [hb1_eq']; simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hk]
          step as ⟨i6, hi6⟩
          have hi6_eq : i6 = option.val[2]! := by
            rw [show i6 = (back s2).val[2]! by rw [hi6, getElem!_pos (back s2).val 2 (by omega)], hpre1 2 (by omega)]
          step as ⟨i7, hi7⟩; step as ⟨opt', hopt'⟩
          have hsl4 : (RouterAccept.slot option.val 4).length = 4 := by
            unfold RouterAccept.slot RouterAccept.part; simp; omega
          have hi7_wb : i7 = Wire.byte (RouterAccept.byte option.val 2 + (RouterAccept.slot option.val 4 ++ w.clock).length) :=
            u8_eq_wire_byte i7 _ (by rw [hi7, hi6_eq, hbyte2]; simp [hsl4, hclk, htime_len])
              (by simp [hsl4, hclk, htime_len]; omega)
          refine ⟨(by show opt'.val.length = option.val.length; rw [hopt', Slice.set_val_eq, List.length_set]; exact hlen1),
            (by rw [hopt', Slice.set_val_eq, ← hpre1 0 (by omega)]; simp [List.getElem!_eq_getElem?_getD]),
            (by rw [hopt', Slice.set_val_eq, ← hpre1 1 (by omega)]; simp [List.getElem!_eq_getElem?_getD]), ?_⟩
          rw [hopt', Slice.set_val_eq, hb1_eq', hslot_val, ← hbyte2, hi7_wb, show (2#usize).val = 2 from rfl,
            setSlice_set2_eq_writeSlot _ _ (by omega) (by simp only [List.length_append, hsl4, hclk, htime_len]; omega)]
          exact RouterAccept.Wrote.named hbyte0 ⟨by omega, by omega⟩ hmine

/-! ## `options.record` -> `RecordRel` -/

private theorem optionsOkFrom_congr' (h1 h2 : Slice U8) (j : Nat)
    (hlen : h1.length = h2.length) (hdrop : h1.val.drop j = h2.val.drop j)
    (hok : RouterProofs.Effect.Options.OptionsOkFrom h1 j) :
    RouterProofs.Effect.Options.OptionsOkFrom h2 j := by
  generalize hk : h1.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    have heq : ∀ idx, j ≤ idx → idx < h1.length → h1.val[idx]! = h2.val[idx]! := fun idx hge _ => by
      have : ∀ (l : List U8), l[idx]! = (l.drop j)[idx - j]! := fun l => by
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hge]
      rw [this h1.val, hdrop, ← this h2.val]
    unfold RouterProofs.Effect.Options.OptionsOkFrom at hok ⊢
    by_cases hj : j < h1.length
    · have hj2 : j < h2.length := by omega
      simp only [hj, ↓reduceDIte] at hok; simp only [hj2, ↓reduceDIte]
      rw [← heq j (Nat.le_refl _) hj]
      split at hok <;> rename_i hk0
      · simp only [hk0, ↓reduceIte]
      · simp only [hk0, ↓reduceIte]
        split at hok <;> rename_i hk1
        · simp only [hk1, ↓reduceIte]
          exact ih (h1.length - (j + 1)) (by omega) (j + 1)
            (by have := congrArg (List.drop 1) hdrop; rwa [List.drop_drop, List.drop_drop] at this) hok rfl
        · simp only [hk1, ↓reduceIte]
          obtain ⟨h1lt, h2sz, hle, hrt, hts, hrest⟩ := hok
          rw [← heq (j + 1) (by omega) h1lt]
          refine ⟨by omega, h2sz, by omega, fun hrk => ?_, fun htk => ?_, fun _ => ?_⟩
          · have hrt' := hrt hrk; rw [← heq (j + 2) (by omega) (by have := hrt'.1; omega)]; exact hrt'
          · have hts' := hts htk; rw [← heq (j + 2) (by omega) (by have := hts'.1; omega),
              ← heq (j + 3) (by omega) (by have := hts'.1; omega)]; exact hts'
          · exact ih (h1.length - (j + h1.val[j + 1]!.val)) (by omega) _
              (by have := congrArg (List.drop h1.val[j + 1]!.val) hdrop; rwa [List.drop_drop, List.drop_drop] at this)
              (hrest h2sz) rfl
    · simp only [show ¬ j < h2.length by omega, ↓reduceDIte]

/-- Semantic loop specification for `options.record_loop` proving `RecordRel`. -/
theorem record_loop_semantic {D : Type} {w : RouterAccept.Writer}
    {ports : Slice (interface.Port D)} {orig : rules.Origin}
    (hOwns : OwnsV4Spec ports orig w.mine) (header : Slice U8) (me : Array U8 4#usize) (clock : U32) (j : Usize)
    (hme : w.me me.val) (hclk : w.clock = (core.num.U32.to_be_bytes clock).val)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60) (hj20 : 20 ≤ j.val)
    (hok : RouterProofs.Effect.Options.OptionsOkFrom header j.val) :
    options.record_loop header ports orig me clock j ⦃ header' =>
      header'.length = header.length ∧ header'.val.take j.val = header.val.take j.val ∧
      RouterProofs.Effect.Options.SourceRoutesOkFrom header' j.val ∧
      RecordRel w (header.val.drop j.val) (header'.val.drop j.val) ⦄ := by
  have hme4 : me.val.length = 4 := by simp
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing header j with
  | _ k ih =>
    subst hk; have hfit : header.length + 256 ≤ Usize.max := by scalar_tac
    have hlen_val : header.val.length = header.length := rfl
    rw [options.record_loop]
    by_cases hlt : j < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hj : j.val < header.length := by scalar_tac
      step with RouterProofs.Effect.Options.end_of_spec header j hj hfit as ⟨e, hlt_e, hle_e, he0, he1, he2⟩
      step as ⟨kind, hkind⟩
      have hkind_eq : kind = header.val[j.val]! := by rw [hkind, getElem!_pos header.val j.val hj]
      have hdrop_j : header.val.drop j.val = kind :: header.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hj, ← hkind]
      unfold RouterProofs.Effect.Options.OptionsOkFrom at hok; simp only [hj, ↓reduceDIte] at hok
      have step_wrap : ∀ (mid : Slice U8) (o' : RouterAccept.Octets),
          mid.length = header.length → mid.val.take j.val = header.val.take j.val →
          mid.val.drop e.val = header.val.drop e.val → mid.val.drop j.val = o' ++ header.val.drop e.val →
          o'.length = e.val - j.val → RouterProofs.Effect.Options.OptionsOkFrom mid e.val →
          options.record_loop mid ports orig me clock e ⦃ header' =>
            header'.length = header.length ∧ header'.val.take j.val = header.val.take j.val ∧
            header'.val.drop j.val = o' ++ header'.val.drop e.val ∧
            RouterProofs.Effect.Options.SourceRoutesOkFrom header' e.val ∧
            RecordRel w (header.val.drop e.val) (header'.val.drop e.val) ⦄ := by
        intro mid o' hml hm_tj hm_de hm_dj ho'len hok_e
        apply WP.spec_mono (ih (mid.length - e.val) (by omega) mid e (by omega) (by omega) (by omega) hok_e rfl)
        rintro h' ⟨hlen', ht', hsr', hrel'⟩
        have ht_mid : mid.val.take e.val = header.val.take j.val ++ o' := by
          conv_lhs => rw [← List.take_append_drop j.val mid.val, hm_tj, hm_dj, ← List.append_assoc]
          have hlp : (header.val.take j.val ++ o').length = e.val := by simp [ho'len]; omega
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hlt_j : (header.val.take j.val).length = j.val := by simp; omega
        refine ⟨hlen'.trans hml, ?_, ?_, hsr', by rwa [hm_de] at hrel'⟩
        · have := congrArg (List.take j.val) (ht'.trans ht_mid)
          rwa [List.take_take, Nat.min_eq_left (by omega), List.take_append_of_le_length (by omega),
            List.take_take, Nat.min_self] at this
        · conv_lhs => rw [← List.take_append_drop e.val h'.val]
          rw [ht', ht_mid, List.append_assoc, List.drop_append_of_le_length (by omega),
            List.drop_eq_nil_of_le (by omega), List.nil_append]
      by_cases hrec : kind = options.RECORD
      · simp only [hrec, ↓reduceIte]
        have hkval : header.val[j.val]!.val = 7 := by rw [← hkind_eq, hrec]; unfold options.RECORD; rfl
        have hk0 : header.val[j.val]!.val ≠ 0 := by omega
        have hk1 : header.val[j.val]!.val ≠ 1 := by omega
        simp only [hk0, hk1, ↓reduceIte] at hok
        obtain ⟨h1lt, h2sz, hfit_e, hrt, _, hrest⟩ := hok
        have hrt7 := hrt (.inl hkval); have hsz3 : 3 ≤ header.val[j.val + 1]!.val := hrt7.1
        have he_eq : e.val = j.val + header.val[j.val + 1]!.val :=
          he2 (fun hc => hk0 (congrArg UScalar.val hc)) (fun hc => hk1 (congrArg UScalar.val hc)) h1lt h2sz hfit_e
        set o : RouterAccept.Octets := (header.val.drop j.val).take header.val[j.val + 1]!.val
        have ho_len : o.length = header.val[j.val + 1]!.val := by simp only [o, List.length_take, List.length_drop, hlen_val]; omega
        have ho_split : header.val.drop j.val = o ++ header.val.drop e.val := by
          dsimp only [o]; rw [← show (header.val.drop j.val).drop header.val[j.val + 1]!.val = header.val.drop e.val by
            rw [List.drop_drop, he_eq], List.take_append_drop]
        have ho_b0 : RouterAccept.byte o 0 = 7 := by
          have := getElem!_of_drop_append header.val o _ j.val 0 ho_split (by omega); simp only [Nat.add_zero] at this; omega
        have ho_b1 : RouterAccept.byte o 1 = o.length := by
          have := getElem!_of_drop_append header.val o _ j.val 1 ho_split (by omega); omega
        have ho_b2 : RouterAccept.byte o 2 = header.val[j.val + 2]!.val :=
          (getElem!_of_drop_append header.val o _ j.val 2 ho_split (by omega)).symm
        have ho_opt : RouterAccept.IsOption o := ⟨by omega, ho_b1, by omega⟩
        have ho_nrt : ¬ RouterAccept.IsRoute o := by unfold RouterAccept.IsRoute; omega
        step as ⟨i2, hi2⟩; step as ⟨ptr, hptr⟩
        have hptr_eq : ptr = header.val[j.val + 2]! := by rw [hptr, ← getElem!_pos header.val i2.val (by omega), hi2]
        step as ⟨i4, hi4⟩; step as ⟨sz, hsz⟩
        have hsz_eq : sz = header.val[j.val + 1]! := by rw [hsz, ← getElem!_pos header.val i4.val (by omega), hi4]
        by_cases hle : ptr <= sz
        · simp only [hle, ↓reduceIte]
          have hple : header.val[j.val + 2]!.val ≤ header.val[j.val + 1]!.val := by
            have hlep : ptr.val ≤ sz.val := by scalar_tac
            rwa [hptr_eq, hsz_eq] at hlep
          obtain ⟨_, hroom⟩ := hrt7.2.2.2 hple; have hp4 : 4 ≤ header.val[j.val + 2]!.val := hrt7.2.2.1
          step as ⟨i6, hi6⟩; have hi6_eq : i6 = header.val[j.val + 2]! := by rw [hi6, ← getElem!_pos header.val i2.val (by omega), hi2]
          step as ⟨i7, hi7⟩; have hi7_val : i7.val = header.val[j.val + 2]!.val := by rw [hi7, U8.cast_Usize_val_eq, hi6_eq]
          step as ⟨i8, hi8⟩; step as ⟨slot, hslot⟩
          step as ⟨i9, hi9⟩; step as ⟨s, back, hs, hsl, hback⟩; simp only [lift, bind_ok]
          step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice me)
            (by simp [hsl, hi9, Slice.length, Array.val_to_slice, hme4]) as ⟨s2, hs2⟩
          have hlen1 : (back s2).length = header.length := by
            show (back s2).val.length = header.val.length; rw [hback, Slice.setSlice!_val]; simp [List.length_setSlice!]
          have hblen1 : (back s2).val.length = (back s2).length := rfl
          have hpre1 : ∀ idx, idx < slot.val → (back s2).val[idx]! = header.val[idx]! := fun idx hidx => by
            rw [hback, Slice.setSlice!_val]; simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hidx]
          step as ⟨i10, hi10⟩
          have hi10_eq : i10 = header.val[j.val + 2]! := by
            rw [show i10 = (back s2).val[j.val + 2]! by rw [hi10, ← getElem!_pos (back s2).val i2.val (by omega), hi2],
              hpre1 (j.val + 2) (by omega)]
          step as ⟨i11, hi11⟩; step as ⟨s3, hs3⟩
          have hi11_wb : i11 = Wire.byte (header.val[j.val + 2]!.val + me.val.length) :=
            u8_eq_wire_byte i11 _ (by rw [hi11, hi10_eq, hme4]) (by omega)
          have hs3_eq : s3.val = (header.val.setSlice! (j.val + header.val[j.val + 2]!.val - 1) me.val).set
              (j.val + 2) (Wire.byte (header.val[j.val + 2]!.val + me.val.length)) := by
            rw [hs3, Slice.set_val_eq, hback, Slice.setSlice!_val, hs2, Array.val_to_slice,
              show slot.val = j.val + header.val[j.val + 2]!.val - 1 by omega, hi2, hi11_wb]
          obtain ⟨hs3_len, hs3_tj, hs3_de, hs3_opt⟩ :=
            header_writeSlot_at header.val j.val header.val[j.val + 1]!.val me.val hfit_e hp4 (by omega)
          rw [← hs3_eq] at hs3_len hs3_tj hs3_de hs3_opt
          rw [← he_eq] at hs3_de
          have hs3_dj : s3.val.drop j.val = RouterAccept.writeSlot o me.val ++ header.val.drop e.val := by
            rw [← hs3_opt, ← hs3_de, ← show (s3.val.drop j.val).drop header.val[j.val + 1]!.val = s3.val.drop e.val by
              rw [List.drop_drop, he_eq], List.take_append_drop]
          have hws_len : (RouterAccept.writeSlot o me.val).length = o.length :=
            writeSlot_length o me.val (by omega) (by omega)
          have hok_e : RouterProofs.Effect.Options.OptionsOkFrom s3 e.val :=
            optionsOkFrom_congr' header s3 e.val hs3_len.symm hs3_de.symm (by rw [he_eq]; exact hrest h2sz)
          apply WP.spec_mono (step_wrap s3 (RouterAccept.writeSlot o me.val) hs3_len hs3_tj hs3_de hs3_dj (by omega) hok_e)
          rintro h' ⟨hlen', ht', hdj', hsr', hrel'⟩
          have hws_b0 : RouterAccept.byte (RouterAccept.writeSlot o me.val) 0 = RouterAccept.byte o 0 := by
            unfold RouterAccept.writeSlot; simp only [List.append_assoc]
            rw [byte_append_left (o.take 2) _ 0 (by simp; omega), optByte_eq_getElem! _ 0 (by simp; omega),
              optByte_eq_getElem! o 0 (by omega), List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
              List.getElem?_take_of_lt (by decide : 0 < 2)]
          have hws_b1 : RouterAccept.byte (RouterAccept.writeSlot o me.val) 1 = RouterAccept.byte o 1 := by
            unfold RouterAccept.writeSlot; simp only [List.append_assoc]
            rw [byte_append_left (o.take 2) _ 1 (by simp; omega), optByte_eq_getElem! _ 1 (by simp; omega),
              optByte_eq_getElem! o 1 (by omega), List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
              List.getElem?_take_of_lt (by decide : 1 < 2)]
          refine ⟨hlen', ht', ?_, ?_⟩
          · unfold RouterProofs.Effect.Options.SourceRoutesOkFrom; simp only [show j.val < h'.length by omega, ↓reduceDIte]
            have h0' := getElem!_of_drop_append h'.val _ _ j.val 0 hdj' (by omega)
            have h1' := getElem!_of_drop_append h'.val _ _ j.val 1 hdj' (by omega)
            simp only [Nat.add_zero, hws_b0, ho_b0, hws_b1, ho_b1] at h0' h1'
            simp only [h0', h1', show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, (fun h => by omega), fun _ => ?_⟩
            rw [ho_len, ← he_eq]; exact hsr'
          · rw [ho_split, hdj']
            exact .wrote ho_opt ho_nrt (.recorded ho_b0 ⟨by omega, by omega⟩ hme) hws_len hws_b0 hws_b1 hrel'
        · simp only [hle, ↓reduceIte]
          apply WP.spec_mono (step_wrap header o rfl rfl rfl ho_split (by omega) (by rw [he_eq]; exact hrest h2sz))
          rintro h' ⟨hlen', ht', hdj', hsr', hrel'⟩
          refine ⟨hlen', ht', ?_, ?_⟩
          · unfold RouterProofs.Effect.Options.SourceRoutesOkFrom; simp only [show j.val < h'.length by omega, ↓reduceDIte]
            have h0' := getElem!_of_drop_append h'.val _ _ j.val 0 hdj' (by omega)
            have h1' := getElem!_of_drop_append h'.val _ _ j.val 1 hdj' (by omega)
            simp only [Nat.add_zero, ho_b0, ho_b1] at h0' h1'
            simp only [h0', h1', show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide, ↓reduceIte]
            refine ⟨by omega, by omega, by omega, (fun h => by omega), fun _ => ?_⟩
            rw [ho_len, ← he_eq]; exact hsr'
          · rw [ho_split, hdj']
            exact .wrote ho_opt ho_nrt (.stays (some w) o) rfl rfl rfl hrel'
      · simp only [hrec, ↓reduceIte]
        by_cases hts : kind = options.TIMESTAMP
        · simp only [hts, ↓reduceIte]
          have hkval : header.val[j.val]!.val = 68 := by rw [← hkind_eq, hts]; unfold options.TIMESTAMP; rfl
          have hk0 : header.val[j.val]!.val ≠ 0 := by omega
          have hk1 : header.val[j.val]!.val ≠ 1 := by omega
          simp only [hk0, hk1, ↓reduceIte] at hok
          obtain ⟨h1lt, h2sz, hfit_e, _, htsOk, hrest⟩ := hok
          have hts68 := htsOk hkval
          have he_eq : e.val = j.val + header.val[j.val + 1]!.val :=
            he2 (fun hc => hk0 (congrArg UScalar.val hc)) (fun hc => hk1 (congrArg UScalar.val hc)) h1lt h2sz hfit_e
          step as ⟨s, back, hs, hsl, hback⟩
          have hs_val : s.val = (header.val.drop j.val).take header.val[j.val + 1]!.val := by
            rw [hs]; simp only [List.slice, he_eq, Nat.add_sub_cancel_left]
          have hs_len : s.length = header.val[j.val + 1]!.val := by rw [hsl, he_eq]; omega
          have hs_get : ∀ off, off < s.length → s.val[off]! = header.val[j.val + off]! := fun off hoff => by
            rw [hs]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_slice j.val e.val off header.val ⟨by omega, by omega⟩]
          have hs0 : s.val[0]!.val = 68 := by rw [hs_get 0 (by have := hts68.1; omega)]; simpa using hkval
          have hs1 : s.val[1]!.val = s.length := by rw [hs_get 1 (by have := hts68.1; omega), hs_len]
          have hsOk : RouterProofs.Effect.Options.TimestampOptOk s.val[1]!.val s.val[2]!.val s.val[3]!.val := by
            have h4 : 4 ≤ s.length := by have := hts68.1; omega
            rw [hs_get 1 (by omega), hs_get 2 (by omega), hs_get 3 (by omega)]; exact hts68
          step with stamp_wrote_spec hOwns s me clock hme hclk (by omega) hs0 hs1 hsOk as ⟨s1, hs1_len, hs1_b0, hs1_b1, hs1_wrote⟩
          have hh1_val : (back s1).val = header.val.take j.val ++ s1.val ++ header.val.drop e.val := by
            rw [hback, Slice.setSlice!_val, setSlice_eq' header.val s1.val j.val (by show j.val + s1.length ≤ header.length; omega),
              show j.val + s1.val.length = e.val by show j.val + s1.length = e.val; omega]
          have hh1_len : (back s1).length = header.length := by
            have hs1_vlen : s1.val.length = s1.length := rfl
            show (back s1).val.length = header.val.length; rw [hh1_val]
            simp only [List.length_append, List.length_take, List.length_drop, hlen_val, hs1_vlen]; omega
          have ht_j : (header.val.take j.val).length = j.val := by simp; omega
          have ht_e : (header.val.take j.val ++ s1.val).length = e.val := by simp [ht_j]; show j.val + s1.length = e.val; omega
          have hh1_tj : (back s1).val.take j.val = header.val.take j.val := by
            rw [hh1_val, List.append_assoc, List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
          have hh1_de : (back s1).val.drop e.val = header.val.drop e.val := by
            rw [hh1_val, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
          have hh1_dj : (back s1).val.drop j.val = s1.val ++ header.val.drop e.val := by
            rw [hh1_val, List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]
          have ho_split : header.val.drop j.val = s.val ++ header.val.drop e.val := by
            rw [hs_val, ← show (header.val.drop j.val).drop header.val[j.val + 1]!.val = header.val.drop e.val by
              rw [List.drop_drop, he_eq], List.take_append_drop]
          have hok_e : RouterProofs.Effect.Options.OptionsOkFrom (back s1) e.val :=
            optionsOkFrom_congr' header (back s1) e.val hh1_len.symm hh1_de.symm (by rw [he_eq]; exact hrest h2sz)
          apply WP.spec_mono (step_wrap (back s1) s1.val hh1_len hh1_tj hh1_de hh1_dj (by show s1.length = e.val - j.val; omega) hok_e)
          rintro h' ⟨hlen', ht', hdj', hsr', hrel'⟩
          have hs_b0 : RouterAccept.byte s.val 0 = 68 := by rw [optByte_eq_getElem! s.val 0 (by show 0 < s.length; have := hts68.1; omega), hs0]
          have hs_b1 : RouterAccept.byte s.val 1 = s.val.length := by rw [optByte_eq_getElem! s.val 1 (by show 1 < s.length; have := hts68.1; omega), hs1]
          have hs1_byte0 : RouterAccept.byte s1.val 0 = RouterAccept.byte s.val 0 := by
            rw [optByte_eq_getElem! s1.val 0 (by show 0 < s1.length; have := hts68.1; omega),
              optByte_eq_getElem! s.val 0 (by show 0 < s.length; have := hts68.1; omega), hs1_b0]
          have hs1_byte1 : RouterAccept.byte s1.val 1 = RouterAccept.byte s.val 1 := by
            rw [optByte_eq_getElem! s1.val 1 (by show 1 < s1.length; have := hts68.1; omega),
              optByte_eq_getElem! s.val 1 (by show 1 < s.length; have := hts68.1; omega), hs1_b1]
          refine ⟨hlen', ht', ?_, ?_⟩
          · unfold RouterProofs.Effect.Options.SourceRoutesOkFrom; simp only [show j.val < h'.length by omega, ↓reduceDIte]
            have h0' := getElem!_of_drop_append h'.val _ _ j.val 0 hdj' (by show 0 < s1.length; have := hts68.1; omega)
            have h1' := getElem!_of_drop_append h'.val _ _ j.val 1 hdj' (by show 1 < s1.length; have := hts68.1; omega)
            simp only [Nat.add_zero, hs1_byte0, hs_b0, hs1_byte1, hs_b1] at h0' h1'
            simp only [h0', h1', show (68 : Nat) ≠ 0 by decide, show (68 : Nat) ≠ 1 by decide, ↓reduceIte]
            refine ⟨by omega, (by show 2 ≤ s.length; omega), (by show j.val + s.length ≤ h'.length; omega),
              (fun h => by omega), fun _ => ?_⟩
            rw [show j.val + s.val.length = e.val by show j.val + s.length = e.val; omega]; exact hsr'
          · rw [ho_split, hdj']
            exact .wrote ⟨by show 2 ≤ s.length; have := hts68.1; omega, hs_b1, by omega⟩
              (by unfold RouterAccept.IsRoute; omega) hs1_wrote hs1_len hs1_byte0 hs1_byte1 hrel'
        · simp only [hts, ↓reduceIte]
          by_cases hk0 : header.val[j.val]!.val = 0
          · have he_end : e.val = header.length := he0 (UScalar.eq_of_val_eq hk0)
            rw [options.record_loop]; simp only [show ¬ (e < Slice.len header) by scalar_tac, ↓reduceIte, WP.spec_ok]
            refine ⟨trivial, trivial, (by unfold RouterProofs.Effect.Options.SourceRoutesOkFrom; simp only [hj, hk0, ↓reduceDIte, ↓reduceIte]), ?_⟩
            rw [hdrop_j, show kind = 0#u8 by rw [hkind_eq]; exact UScalar.eq_of_val_eq hk0]; exact .ended _
          · simp only [hk0, ↓reduceIte] at hok
            by_cases hk1 : header.val[j.val]!.val = 1
            · simp only [hk1, ↓reduceIte] at hok
              have he_1 : e.val = j.val + 1 := he1 (UScalar.eq_of_val_eq hk1)
              have ho_split : header.val.drop j.val = [1#u8] ++ header.val.drop e.val := by
                rw [he_1, hdrop_j, show kind = 1#u8 by rw [hkind_eq]; exact UScalar.eq_of_val_eq hk1]; rfl
              apply WP.spec_mono (step_wrap header [1#u8] rfl rfl rfl ho_split (by simp; omega) (by rw [he_1]; exact hok))
              rintro h' ⟨hlen', ht', hdj', hsr', hrel'⟩
              refine ⟨hlen', ht', ?_, ?_⟩
              · unfold RouterProofs.Effect.Options.SourceRoutesOkFrom; simp only [show j.val < h'.length by omega, ↓reduceDIte]
                have h0' := getElem!_of_drop_append h'.val [1#u8] _ j.val 0 hdj' (by decide)
                simp only [Nat.add_zero] at h0'
                have h0v : h'.val[j.val]!.val = 1 := by rw [h0']; rfl
                simp only [h0v, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [← he_1]; exact hsr'
              · rw [ho_split, hdj']; exact .blank hrel'
            · simp only [hk1, ↓reduceIte] at hok
              obtain ⟨h1lt, h2sz, hfit_e, hrt, _, hrest⟩ := hok
              have he_eq : e.val = j.val + header.val[j.val + 1]!.val :=
                he2 (fun hc => hk0 (congrArg UScalar.val hc)) (fun hc => hk1 (congrArg UScalar.val hc)) h1lt h2sz hfit_e
              set o : RouterAccept.Octets := (header.val.drop j.val).take header.val[j.val + 1]!.val
              have ho_len : o.length = header.val[j.val + 1]!.val := by simp only [o, List.length_take, List.length_drop, hlen_val]; omega
              have ho_split : header.val.drop j.val = o ++ header.val.drop e.val := by
                dsimp only [o]; rw [← show (header.val.drop j.val).drop header.val[j.val + 1]!.val = header.val.drop e.val by
                  rw [List.drop_drop, he_eq], List.take_append_drop]
              have ho_b0 : RouterAccept.byte o 0 = header.val[j.val]!.val := by
                have := getElem!_of_drop_append header.val o _ j.val 0 ho_split (by omega); simp only [Nat.add_zero] at this; exact this.symm
              have ho_b1 : RouterAccept.byte o 1 = o.length := by
                have := getElem!_of_drop_append header.val o _ j.val 1 ho_split (by omega); omega
              have ho_opt : RouterAccept.IsOption o := ⟨by omega, ho_b1, by omega⟩
              apply WP.spec_mono (step_wrap header o rfl rfl rfl ho_split (by omega) (by rw [he_eq]; exact hrest h2sz))
              rintro h' ⟨hlen', ht', hdj', hsr', hrel'⟩
              have hget_o : ∀ off, off < o.length → h'.val[j.val + off]! = header.val[j.val + off]! := fun off hoff => by
                have h1 : h'.val[j.val + off]! = (h'.val.drop j.val)[off]! := by
                  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
                rw [h1, hdj', List.getElem!_eq_getElem?_getD, List.getElem?_append_left hoff,
                  show o[off]? = header.val[j.val + off]? by dsimp only [o]; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop],
                  ← List.getElem!_eq_getElem?_getD]
              refine ⟨hlen', ht', ?_, ?_⟩
              · unfold RouterProofs.Effect.Options.SourceRoutesOkFrom; simp only [show j.val < h'.length by omega, ↓reduceDIte]
                have h0' : h'.val[j.val]! = header.val[j.val]! := by simpa using hget_o 0 (by omega)
                have h1' : h'.val[j.val + 1]! = header.val[j.val + 1]! := hget_o 1 (by omega)
                rw [h0', h1']; simp only [hk0, hk1, ↓reduceIte]
                refine ⟨by omega, h2sz, by omega, fun hsrk => ?_, fun _ => ?_⟩
                · have hrt' := hrt (.inr hsrk)
                  rw [hget_o 2 (by have := hrt'.1; omega)]; exact hrt'
                · rw [← he_eq]; exact hsr'
              · rw [ho_split, hdj']
                by_cases hrt_o : RouterAccept.IsRoute o
                · exact .route ho_opt hrt_o hrel'
                · exact .wrote ho_opt hrt_o (.stays (some w) o) rfl rfl rfl hrel'
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hge : header.length ≤ j.val := by scalar_tac
      refine ⟨trivial, trivial, (by unfold RouterProofs.Effect.Options.SourceRoutesOkFrom; simp only [show ¬ j.val < header.length by omega, ↓reduceDIte]), ?_⟩
      rw [List.drop_eq_nil_of_le (by rw [hlen_val]; exact hge)]; exact .none

/-- Semantic specification for `options.record` at offset 20. -/
theorem record_semantic {D : Type} {w : RouterAccept.Writer}
    {ports : Slice (interface.Port D)} {orig : rules.Origin}
    (hOwns : OwnsV4Spec ports orig w.mine) (header : Slice U8) (me : Array U8 4#usize) (clock : U32)
    (hme : w.me me.val) (hclk : w.clock = (core.num.U32.to_be_bytes clock).val)
    (hok : RouterProofs.Effect.Options.OptionsOk header) :
    options.record header ports orig me clock ⦃ header' =>
      header'.length = header.length ∧ header'.val.take 20 = header.val.take 20 ∧
      RouterProofs.Effect.Options.SourceRoutesOk header' ∧
      RecordRel w (header.val.drop 20) (header'.val.drop 20) ⦄ := by
  apply WP.spec_mono (record_loop_semantic hOwns header me clock 20#usize hme hclk hok.1 hok.2.1 (by decide) hok.2.2)
  rintro h' ⟨hlen, ht20, hsr, hrel⟩
  exact ⟨hlen, ht20, ⟨by rw [hlen]; exact hok.1, by rw [hlen]; exact hok.2.1, hsr⟩, hrel⟩

end RouterProofs.Contained.Packets
