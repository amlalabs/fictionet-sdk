import FictionetRouter.Groups.options_stamp
import Library
import CoreProofs.Lemmas.CountedLength
import RouterProofs.Effect.Options.Quad
import RouterProofs.Effect.Options.FollowOne

/-! # Stamping an IPv4 Internet Timestamp option

`options.stamp` terminates, preserves the option slice length, and leaves the
option type and length bytes (`0` and `1`) untouched whenever the timestamp
option satisfies `TimestampOptOk` and `interface.owns` is total. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem stamp_spec {D : Type} (hOwns : OwnsTotal D)
    (option : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32)
    (h40 : option.length ≤ 40)
    (hsz_eq : option.val[1]!.val = option.length)
    (hok : TimestampOptOk option.val[1]!.val option.val[2]!.val option.val[3]!.val) :
    options.stamp option ports orig me clock ⦃ opt' =>
      opt'.length = option.length ∧
      opt'.val[0]! = option.val[0]! ∧
      opt'.val[1]! = option.val[1]! ⦄ := by
  have hmax : option.length ≤ Usize.max := option.property
  have hoptlen : option.val.length = option.length := rfl
  obtain ⟨h4, h5, hfl_cases, hovf, hentry⟩ := hok
  have hlen4 : 4 ≤ option.length := by omega
  unfold options.stamp
  step as ⟨b3, hb3⟩
  have hb3_eq : b3 = option.val[3]! := by
    rw [hb3, getElem!_pos option.val 3 (by omega)]
  simp only [lift, bind_ok]
  have hflag_val : (b3 &&& 15#u8).val = option.val[3]!.val % 16 := by
    rw [UScalar.val_and, hb3_eq, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨b2, hb2⟩
  have hb2_eq : b2 = option.val[2]! := by
    rw [hb2, getElem!_pos option.val 2 (by omega)]
  step as ⟨b1, hb1⟩
  have hb1_eq : b1 = option.val[1]! := by
    rw [hb1, getElem!_pos option.val 1 (by omega)]
  by_cases hgt : b2 > b1
  · simp only [hgt, ↓reduceIte]
    have hlt_sz : option.val[1]!.val < option.val[2]!.val := by
      have : b1.val < b2.val := by scalar_tac
      rw [hb1_eq, hb2_eq] at this; exact this
    have hovf15 : option.val[3]!.val / 16 < 15 := hovf hlt_sz
    have hb3_lt : b3.val + 16 < 256 := by rw [hb3_eq]; omega
    by_cases hne3 : (b3 &&& 15#u8) != 3#u8
    · simp only [hne3, ↓reduceIte]
      step as ⟨i3, hi3⟩
      step as ⟨opt', hopt'⟩
      refine ⟨by show opt'.val.length = option.val.length; rw [hopt', Slice.set_val_eq, List.length_set], ?_, ?_⟩
      · rw [hopt', Slice.set_val_eq]
        simp [List.getElem!_eq_getElem?_getD]
      · rw [hopt', Slice.set_val_eq]
        simp [List.getElem!_eq_getElem?_getD]
    · simp only [hne3, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, trivial, trivial⟩
  · simp only [hgt, ↓reduceIte]
    have hple : option.val[2]!.val ≤ option.val[1]!.val := by
      have : b2.val ≤ b1.val := by scalar_tac
      rw [hb1_eq, hb2_eq] at this; exact this
    obtain ⟨_, hroom⟩ := hentry hple
    have hi3_val : (UScalar.cast .Usize b2 : Usize).val = option.val[2]!.val :=
      (U8.cast_Usize_val_eq b2).trans (congrArg UScalar.val hb2_eq)
    step as ⟨slot, hslot⟩
    have hslot_val : slot.val = option.val[2]!.val - 1 := by omega
    have hslot_ge : 4 ≤ slot.val := by omega
    by_cases hf0 : (b3 &&& 15#u8) = 0#u8
    · simp only [hf0, ↓reduceIte]
      have hm0 : option.val[3]!.val % 16 = 0 := by rw [← hflag_val, hf0]; rfl
      have hslot4 : slot.val + 4 ≤ option.length := by
        simp only [hm0, ↓reduceIte] at hroom; omega
      step as ⟨i4, hi4⟩
      step as ⟨s, back, hs, hsl, hback⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s
        (Array.to_slice (core.num.U32.to_be_bytes clock))
        (by have hlt : (Array.to_slice (core.num.U32.to_be_bytes clock)).length = 4 := by
              simp [Array.to_slice, Slice.length]
            omega) as ⟨s2, hs2⟩
      have hlen1 : (back s2).length = option.length := by
        show (back s2).val.length = option.val.length
        rw [hback, Slice.setSlice!_val]; simp [List.length_setSlice!]
      have hlen1v : (back s2).val.length = option.length := hlen1
      have hpre1 : ∀ k, k < slot.val → (back s2).val[k]! = option.val[k]! := by
        intro k hk
        rw [hback, Slice.setSlice!_val]
        simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hk]
      step as ⟨i5, hi5⟩
      have hi5_eq : i5 = option.val[2]! := by
        have : i5 = (back s2).val[2]! := by
          rw [hi5, getElem!_pos (back s2).val 2 (by omega)]
        rw [this, hpre1 2 (by omega)]
      have hi5_le : i5.val + 4 < 256 := by rw [hi5_eq]; omega
      step as ⟨i6, hi6⟩
      step as ⟨opt', hopt'⟩
      refine ⟨by show opt'.val.length = option.val.length; rw [hopt', Slice.set_val_eq, List.length_set]; exact hlen1, ?_, ?_⟩
      · rw [hopt', Slice.set_val_eq, ← hpre1 0 (by omega)]
        simp [List.getElem!_eq_getElem?_getD]
      · rw [hopt', Slice.set_val_eq, ← hpre1 1 (by omega)]
        simp [List.getElem!_eq_getElem?_getD]
    · simp only [hf0, ↓reduceIte]
      have hm_ne0 : option.val[3]!.val % 16 ≠ 0 := fun h =>
        hf0 (UScalar.eq_of_val_eq (by rw [hflag_val, h]; rfl))
      have hslot8 : slot.val + 8 ≤ option.length := by
        simp only [hm_ne0, ↓reduceIte] at hroom; omega
      by_cases hf1 : (b3 &&& 15#u8) = 1#u8
      · simp only [hf1, ↓reduceIte]
        step as ⟨i4, hi4⟩
        step as ⟨s, back, hs, hsl, hback⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice me)
          (by have hlm : (Array.to_slice me).length = 4 := by
                simp [Array.to_slice, Slice.length]
              omega) as ⟨s2, hs2⟩
        have hlen1 : (back s2).length = option.length := by
          show (back s2).val.length = option.val.length
          rw [hback, Slice.setSlice!_val]; simp [List.length_setSlice!]
        have hpre1 : ∀ k, k < slot.val → (back s2).val[k]! = option.val[k]! := by
          intro k hk
          rw [hback, Slice.setSlice!_val]
          simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hk]
        step as ⟨i5, hi5⟩
        step as ⟨s3, back1, hs3, hsl3, hback1⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s3
          (Array.to_slice (core.num.U32.to_be_bytes clock))
          (by have hlt : (Array.to_slice (core.num.U32.to_be_bytes clock)).length = 4 := by
                simp [Array.to_slice, Slice.length]
              omega) as ⟨s5, hs5⟩
        have hlen2 : (back1 s5).length = option.length := by
          show (back1 s5).val.length = option.val.length
          rw [hback1, Slice.setSlice!_val]; simp [List.length_setSlice!, Slice.length, hlen1]
        have hlen2v : (back1 s5).val.length = option.length := hlen2
        have hpre2 : ∀ k, k < slot.val → (back1 s5).val[k]! = option.val[k]! := by
          intro k hk
          rw [← hpre1 k hk, hback1, Slice.setSlice!_val]
          simp [List.getElem!_eq_getElem?_getD,
            List.setSlice!_getElem?_prefix _ _ _ _ (by omega : k < i4.val)]
        step as ⟨i6, hi6⟩
        have hi6_eq : i6 = option.val[2]! := by
          have : i6 = (back1 s5).val[2]! := by
            rw [hi6, getElem!_pos (back1 s5).val 2 (by omega)]
          rw [this, hpre2 2 (by omega)]
        have hi6_le : i6.val + 8 < 256 := by rw [hi6_eq]; omega
        step as ⟨i7, hi7⟩
        step as ⟨opt', hopt'⟩
        refine ⟨by show opt'.val.length = option.val.length; rw [hopt', Slice.set_val_eq, List.length_set]; exact hlen2, ?_, ?_⟩
        · rw [hopt', Slice.set_val_eq, ← hpre2 0 (by omega)]
          simp [List.getElem!_eq_getElem?_getD]
        · rw [hopt', Slice.set_val_eq, ← hpre2 1 (by omega)]
          simp [List.getElem!_eq_getElem?_getD]
      · simp only [hf1, ↓reduceIte]
        step with quad_spec option slot (by omega) as ⟨a, _⟩
        obtain ⟨b, hb⟩ := hOwns ports orig (fictionet_core.addresses.Address.V4 a)
        rw [hb, bind_ok]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨trivial, trivial, trivial⟩
        | true =>
          simp only [↓reduceIte]
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          step as ⟨s, back, hs, hsl, hback⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s
            (Array.to_slice (core.num.U32.to_be_bytes clock))
            (by have hlt : (Array.to_slice (core.num.U32.to_be_bytes clock)).length = 4 := by
                  simp [Array.to_slice, Slice.length]
                omega) as ⟨s2, hs2⟩
          have hlen1 : (back s2).length = option.length := by
            show (back s2).val.length = option.val.length
            rw [hback, Slice.setSlice!_val]; simp [List.length_setSlice!]
          have hlen1v : (back s2).val.length = option.length := hlen1
          have hpre1 : ∀ k, k < i4.val → (back s2).val[k]! = option.val[k]! := by
            intro k hk
            rw [hback, Slice.setSlice!_val]
            simp [List.getElem!_eq_getElem?_getD, List.setSlice!_getElem?_prefix _ _ _ _ hk]
          step as ⟨i6, hi6⟩
          have hi6_eq : i6 = option.val[2]! := by
            have : i6 = (back s2).val[2]! := by
              rw [hi6, getElem!_pos (back s2).val 2 (by omega)]
            rw [this, hpre1 2 (by omega)]
          have hi6_le : i6.val + 8 < 256 := by rw [hi6_eq]; omega
          step as ⟨i7, hi7⟩
          step as ⟨opt', hopt'⟩
          refine ⟨by show opt'.val.length = option.val.length; rw [hopt', Slice.set_val_eq, List.length_set]; exact hlen1, ?_, ?_⟩
          · rw [hopt', Slice.set_val_eq, ← hpre1 0 (by omega)]
            simp [List.getElem!_eq_getElem?_getD]
          · rw [hopt', Slice.set_val_eq, ← hpre1 1 (by omega)]
            simp [List.getElem!_eq_getElem?_getD]

private theorem slice_update_ok_len {s s' : Slice U8} {i : Usize} {v : U8}
    (h : Slice.update s i v = ok s') : s'.length = s.length := by
  unfold Slice.update at h
  split at h
  · simp at h
  · simp only [ok.injEq] at h; subst h; simp [Slice.length]

/-- Unconditional length preservation whenever `options.stamp` succeeds. -/
theorem stamp_ok_length {D : Type}
    (option opt' : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (clock : U32)
    (hok : options.stamp option ports orig me clock = ok opt') :
    opt'.length = option.length := by
  unfold options.stamp at hok
  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
  dsimp only at hok
  split at hok
  · split at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      exact slice_update_ok_len hok
    · simp only [ok.injEq] at hok; subst hok; rfl
  · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
    split at hok
    · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨⟨s, back⟩, hi, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨s2, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
      exact (slice_update_ok_len hok).trans ((Counted.len_index_mut_range hi).2.2 s2)
    · split at hok
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨⟨s, back⟩, hi, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨s2, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨⟨s3, back1⟩, hi1, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨s5, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        exact (slice_update_ok_len hok).trans
          (((Counted.len_index_mut_range hi1).2.2 s5).trans ((Counted.len_index_mut_range hi).2.2 s2))
      · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
        obtain ⟨b, _, hok⟩ := Library.bind_ok_inv hok
        split at hok
        · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨⟨s, back⟩, hi, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨s2, _, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hok
          exact (slice_update_ok_len hok).trans ((Counted.len_index_mut_range hi).2.2 s2)
        · simp only [ok.injEq] at hok; subst hok; rfl

end RouterProofs.Effect.Options
