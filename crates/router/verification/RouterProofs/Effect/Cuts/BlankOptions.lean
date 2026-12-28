import FictionetRouter.Groups.cuts_blank_options_loop
import Library

/-! # Effect of `cuts::blank_options`

`cuts::blank_options_loop` replaces every IPv4 option whose copy flag is clear
with No Operation octets. Given that `options::end_of` advances strictly within
the header slice, the loop returns without error and preserves the header
length. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Cuts

/-- Progress contract of `options::end_of` needed by `cuts::blank_options`. -/
def EndOfProgress (bound : Nat) : Prop :=
  ∀ (header : Slice U8) (at_ : Usize),
    header.length ≤ bound → at_.val < header.length →
    ∃ end_, options.end_of header at_ = ok end_ ∧ at_.val < end_.val ∧ end_.val ≤ header.length

theorem blank_options_loop_spec {bound : Nat} (hend : EndOfProgress bound)
    (header : Slice U8) (at_ : Usize) (hbound : header.length ≤ bound) :
    cuts.blank_options_loop header at_ ⦃ out => out.length = header.length ⦄ := by
  generalize hk : header.length - at_.val = k
  induction k using Nat.strong_induction_on generalizing header at_ with
  | _ k ih =>
    rw [cuts.blank_options_loop]
    by_cases hlt : at_ < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < header.length := by scalar_tac
      obtain ⟨end_, hend_eq, hgt, hle⟩ := hend header at_ hbound hlt'
      rw [hend_eq, bind_ok]
      step as ⟨b, hb⟩
      simp only [lift, bind_ok]
      by_cases hblank : (b != 0#u8) && ((b &&& 128#u8) = 0#u8)
      · simp only [hblank, ↓reduceIte]
        step as ⟨s, back, hs, _, hback⟩
        obtain ⟨s1, hs1, _, _⟩ :=
          Library.ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s 1#u8 (by simp [liftFun1]))
        rw [hs1, bind_ok]
        have hlen1 : (back s1).length = header.length := by
          rw [hback s1]
          simp [Slice.length]
        have hrec := ih ((back s1).length - end_.val) (by omega) (back s1) end_ (by omega) rfl
        apply WP.spec_mono hrec
        intro out hout
        omega
      · simp only [hblank, Bool.false_eq_true, ↓reduceIte]
        exact ih (header.length - end_.val) (by omega) header end_ hbound rfl
    · simp only [hlt, ↓reduceIte, WP.spec_ok]

theorem blank_options_spec {bound : Nat} (hend : EndOfProgress bound)
    (header : Slice U8) (hbound : header.length ≤ bound) :
    cuts.blank_options header ⦃ out => out.length = header.length ⦄ :=
  blank_options_loop_spec hend header 20#usize hbound

theorem blank_options_ok {bound : Nat} (hend : EndOfProgress bound)
    (header : Slice U8) (hbound : header.length ≤ bound) :
    ∃ out, cuts.blank_options header = ok out ∧ out.length = header.length :=
  Library.ok_of_spec (blank_options_spec hend header hbound)

end RouterProofs.Cuts
