import RouterAcceptance.Packets
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Contained.Packets.Header
import RouterProofs.Contained.Flows.UpperPorts
import RouterProofs.Contained.Messages.Encode6
import RouterProofs.Effect.Cuts.Piece
import RouterProofs.Effect.Cuts.HaveOffsets
import RouterProofs.Effect.Cuts.Seal
import RouterProofs.Effect.Cuts.BlankOptions
import RouterProofs.Effect.Cuts.Write
import RouterProofs.Effect.Options.EndOf
import RouterProofs.Effect.Options.Valid
import CodecMeaning.Checksum.Internet
import CodecMeaning.Checksum.Folding

/-! # IPv4 fragmentation, option blanking, and header sealing

Semantic specifications for `cuts.{seal, blank_options, piece, write}` against
`RouterAccept.{Holds, Options, Fragment, Piece}`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept
open RouterProofs.Contained.Packets

set_option autoImplicit false

namespace RouterProofs.Contained.Packets

/-! ## Option framing invariant for IPv4 headers -/

namespace Cuts

/-- All IPv4 options in `header` from offset `j` onward are well-framed: each
non-EOL/non-NOP option has a length byte `≥ 2` that fits within `header`. -/
def OptionsFramedFrom (header : Octets) (j : Nat) : Prop :=
  if _hj : j < header.length then
    if byte header j = 0 then True
    else if byte header j = 1 then OptionsFramedFrom header (j + 1)
    else
      j + 1 < header.length ∧
      2 ≤ byte header (j + 1) ∧ j + byte header (j + 1) ≤ header.length ∧
      (2 ≤ byte header (j + 1) → OptionsFramedFrom header (j + byte header (j + 1)))
  else True
termination_by header.length - j
decreasing_by
  all_goals omega

/-- Well-framed IPv4 header options (`20 ≤ header.length ≤ 60`). -/
def OptionsFramed (header : Octets) : Prop :=
  20 ≤ header.length ∧ header.length ≤ 60 ∧ OptionsFramedFrom header 20

theorem optionsOkFrom_to_framed (header : Slice U8) (j : Nat)
    (hok : RouterProofs.Effect.Options.OptionsOkFrom header j) :
    OptionsFramedFrom header.val j := by
  generalize hk : header.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk; unfold RouterProofs.Effect.Options.OptionsOkFrom at hok; unfold OptionsFramedFrom
    by_cases hj : j < header.length
    · have hjv : j < header.val.length := hj
      simp only [hj, ↓reduceDIte] at hok; simp only [hjv, ↓reduceDIte, byte_eq_getElem! hjv]
      by_cases h0 : header.val[j]!.val = 0
      · simp only [h0, ↓reduceIte]
      · simp only [h0, ↓reduceIte] at hok ⊢
        by_cases h1 : header.val[j]!.val = 1
        · simp only [h1, ↓reduceIte] at hok ⊢
          exact ih (header.length - (j + 1)) (by omega) (j + 1) hok rfl
        · simp only [h1, ↓reduceIte] at hok ⊢
          obtain ⟨h1lt, h2sz, hfit, _, _, hrest⟩ := hok
          rw [byte_eq_getElem! h1lt]
          exact ⟨h1lt, h2sz, hfit, fun _ =>
            ih (header.length - (j + header.val[j + 1]!.val)) (by omega) _ (hrest h2sz) rfl⟩
    · simp only [show ¬ j < header.val.length from hj, ↓reduceDIte]

theorem optionsOk_to_framed (header : Slice U8)
    (hok : RouterProofs.Effect.Options.OptionsOk header) :
    OptionsFramed header.val :=
  ⟨hok.1, hok.2.1, optionsOkFrom_to_framed header 20 hok.2.2⟩

private theorem part_isOption {header : Octets} {j : Nat}
    (hj : j < header.length) (h0 : byte header j ≠ 0) (h1 : byte header j ≠ 1)
    (h1lt : j + 1 < header.length) (h2sz : 2 ≤ byte header (j + 1))
    (hfit : j + byte header (j + 1) ≤ header.length) :
    IsOption (part header j (byte header (j + 1))) := by
  set sz := byte header (j + 1)
  have hplen : (part header j sz).length = sz := by simp [part, List.length_take, List.length_drop]; omega
  have hb0 : byte (part header j sz) 0 = byte header j := by
    rw [byte_eq_getElem (by omega), byte_eq_getElem hj]
    simp only [part, List.getElem_take, List.getElem_drop, Nat.add_zero]
  have hb1 : byte (part header j sz) 1 = sz := by
    rw [byte_eq_getElem (by omega)]
    simp only [part, List.getElem_take, List.getElem_drop]
    exact (byte_eq_getElem h1lt).symm
  exact ⟨by omega, by rw [hb1, hplen], by omega⟩

/-- Any well-framed IPv4 options area satisfies `Options none false` identically. -/
theorem options_none_false_of_framed (header : Octets) (dest : Octets) (j : Nat)
    (hfr : OptionsFramedFrom header j) :
    Options none false dest (header.drop j) dest (header.drop j) := by
  generalize hk : header.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    unfold OptionsFramedFrom at hfr
    by_cases hj : j < header.length
    · simp only [hj, ↓reduceDIte] at hfr
      by_cases h0 : byte header j = 0
      · rw [List.drop_eq_getElem_cons hj, show header[j]'hj = 0#u8 from
          UScalar.eq_of_val_eq (by rw [← byte_eq_getElem hj, h0]; rfl)]
        exact Options.ended dest _
      · simp only [h0, ↓reduceIte] at hfr
        by_cases h1 : byte header j = 1
        · simp only [h1, ↓reduceIte] at hfr
          rw [List.drop_eq_getElem_cons hj, show header[j]'hj = 1#u8 from
            UScalar.eq_of_val_eq (by rw [← byte_eq_getElem hj, h1]; rfl)]
          exact Options.blank (ih (header.length - (j + 1)) (by omega) (j + 1) hfr rfl)
        · simp only [h1, ↓reduceIte] at hfr
          obtain ⟨h1lt, h2sz, hfit, hrest⟩ := hfr
          set sz := byte header (j + 1)
          have hsplit : header.drop j = part header j sz ++ header.drop (j + sz) := by
            unfold part; rw [← List.drop_drop, List.take_append_drop]
          have hisOpt := part_isOption hj h0 h1 h1lt h2sz hfit
          rw [hsplit]
          have hmore := ih (header.length - (j + sz)) (by omega) (j + sz) (hrest h2sz) rfl
          by_cases hrt : IsRoute (part header j sz)
          · exact Options.route hisOpt hrt (Follows.ends (fun _ hm => nomatch hm)) hmore
          · exact Options.wrote hisOpt hrt (fun h => by cases h) (Wrote.stays none _) hmore
    · rw [List.drop_eq_nil_iff.mpr (by omega)]
      exact Options.none dest

end Cuts

open _root_.RouterProofs.Contained.Packets.Cuts

private theorem setSlice_outside {l s : Octets} {at_ i : Nat}
    (h : i < at_ ∨ at_ + s.length ≤ i) : (l.setSlice! at_ s)[i]! = l[i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
  rcases h with hlt | hge
  · rw [List.setSlice!_getElem?_prefix l s at_ i hlt]
  · rw [List.setSlice!_getElem?_suffix l s at_ i hge]

private theorem setSlice_inside {l s : Octets} {at_ i : Nat}
    (h1 : at_ ≤ i) (h2 : i - at_ < s.length) (h3 : i < l.length) :
    (l.setSlice! at_ s)[i]! = s[i - at_]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.setSlice!_getElem?_middle l s at_ i ⟨h1, h2, h3⟩]

/-! ## `cuts.seal` -/

theorem cuts_seal_holds (header : Slice U8) (h12 : 12 ≤ header.length) :
    cuts.seal header ⦃ out =>
      out.length = header.length ∧
      Holds out.val ∧
      ∀ i, i < header.length → i ≠ 10 → i ≠ 11 → out.val[i]! = header.val[i]! ⦄ := by
  unfold cuts.seal
  have hlen_v : header.val.length = header.length := rfl
  step as ⟨_, back, _, _, hback⟩
  step as ⟨_, hs1⟩
  step as ⟨s2, hs2⟩
  have h1val : (back s2).val = header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12 := by
    rw [hback, Slice.setSlice!_val, hs2, hs1]
    simp [List.setSlice!, Array.val_to_slice, Array.repeat,
      Nat.min_eq_left (by omega : 2 ≤ header.val.length - 10)]
  have h1len : (back s2).length = header.length := by
    show (back s2).val.length = header.val.length; rw [h1val]; simp [List.length_take, List.length_drop]; omega
  step with CodecMeaning.internet_spec (back s2) as ⟨sum, hsum⟩
  step as ⟨_, back1, _, _, hback1⟩
  step as ⟨a1, ha1⟩
  step as ⟨_, hs4⟩
  step as ⟨s5, hs5⟩
  have hs5_val : s5.val = Wire.beBytes 2 sum.val := by
    rw [hs5, hs4, Array.val_to_slice, ha1]
    have hv : (core.num.U16.to_be_bytes sum).val = sum.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
      simp only [core.num.U16.to_be_bytes, Std.Array.from_val, UScalarTy.U8_numBits_eq]
    rw [← hv]; exact RouterProofs.Contained.Flows.u16_to_be_bytes sum
  have hout_val : (back1 s5).val = header.val.take 10 ++ Wire.beBytes 2 sum.val ++ header.val.drop 12 := by
    rw [hback1, Slice.setSlice!_val, hs5_val, h1val, List.setSlice!]
    have hpre : (header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12).take 10 = header.val.take 10 := by
      rw [List.append_assoc, List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
    have h1vlen : (header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12).length = header.length := by rw [← h1val]; exact h1len
    have hmin : min (Wire.beBytes 2 sum.val).length ((header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12).length - 10) = 2 := by
      rw [Wire.length_beBytes, h1vlen]; omega
    have hdrop : (header.val.take 10 ++ [0#u8, 0#u8] ++ header.val.drop 12).drop (10 + 2) = header.val.drop 12 := by
      have h12' : (header.val.take 10 ++ [0#u8, 0#u8]).length = 12 := by simp [List.length_take]; omega
      rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_iff.mpr (by omega), List.nil_append]
    rw [hpre, hmin,
      List.take_of_length_le (l := Wire.beBytes 2 sum.val) (by rw [Wire.length_beBytes]), hdrop]
  refine ⟨by show (back1 s5).val.length = header.val.length; rw [hout_val]; simp [Wire.length_beBytes, List.length_take, List.length_drop]; omega, ?_, ?_⟩
  · rw [hout_val, show Wire.beBytes 2 sum.val = [Wire.byte (sum.val / 256), Wire.byte sum.val] by simp [Wire.beBytes]]
    apply RouterProofs.Contained.Messages.holds_of_internetChecksum (by rw [List.length_take]; omega)
    have hsum_lt : sum.val < 65536 := by have := sum.hBounds; simp only [UScalarTy.numBits] at this; exact this
    rw [Wire.byte_val, Wire.byte_val, ← h1val, ← hsum]; omega
  · intro i _ h10 h11
    rw [hback1, Slice.setSlice!_val, setSlice_outside (by rw [hs5_val, Wire.length_beBytes]; omega),
      hback, Slice.setSlice!_val, setSlice_outside (by rw [hs2, hs1]; simp [Array.val_to_slice, Array.repeat]; omega)]

/-! ## `cuts.blank_options` -/

private theorem optionsFramedFrom_congr {h1 h2 : Octets} {j : Nat}
    (hlen : h1.length = h2.length)
    (heq : ∀ idx, j ≤ idx → idx < h1.length → h1[idx]! = h2[idx]!)
    (hfr : OptionsFramedFrom h1 j) : OptionsFramedFrom h2 j := by
  generalize hk : h1.length - j = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk; unfold OptionsFramedFrom at hfr ⊢
    by_cases hj : j < h1.length
    · have hj2 : j < h2.length := by omega
      simp only [hj, ↓reduceDIte] at hfr; simp only [hj2, ↓reduceDIte]
      rw [show byte h2 j = byte h1 j by rw [byte_eq_getElem! hj2, byte_eq_getElem! hj, heq j (le_refl _) hj]]
      by_cases h0 : byte h1 j = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte] at hfr ⊢
        by_cases h1' : byte h1 j = 1
        · simp only [h1', ↓reduceIte] at hfr ⊢
          exact ih (h1.length - (j + 1)) (by omega) (fun idx hge hlt => heq idx (by omega) hlt) hfr rfl
        · simp only [h1', ↓reduceIte] at hfr ⊢
          obtain ⟨h1lt, h2sz, hfit, hrest⟩ := hfr
          rw [show byte h2 (j + 1) = byte h1 (j + 1) by
            rw [byte_eq_getElem! (by omega), byte_eq_getElem! h1lt, heq (j + 1) (by omega) h1lt]]
          exact ⟨by omega, h2sz, by omega, fun _ =>
            ih (h1.length - (j + byte h1 (j + 1))) (by omega)
              (fun idx hge hlt => heq idx (by omega) hlt) (hrest h2sz) rfl⟩
    · simp only [show ¬ j < h2.length by omega, ↓reduceDIte]

private theorem cuts_blank_options_loop_spec (header : Slice U8) (dest : Octets) (j : Usize)
    (h60 : header.length ≤ 60) (hfr : OptionsFramedFrom header.val j.val) :
    cuts.blank_options_loop header j ⦃ out =>
      out.length = header.length ∧
      (∀ i, i < j.val → out.val[i]! = header.val[i]!) ∧
      Options none true dest (header.val.drop j.val) dest (out.val.drop j.val) ⦄ := by
  generalize hk : header.length - j.val = k
  induction k using Nat.strong_induction_on generalizing header j with
  | _ k ih =>
    subst hk
    have hfit : header.length + 256 ≤ Usize.max := by scalar_tac
    rw [cuts.blank_options_loop]
    by_cases hlt : j < Slice.len header
    · simp only [hlt, ↓reduceIte]
      have hlen_hv : header.val.length = header.length := rfl
      have hj : j.val < header.length := by scalar_tac
      have hjv : j.val < header.val.length := hj
      step with RouterProofs.Effect.Options.end_of_spec header j hj hfit as ⟨e, hlt_e, hle_e, he0, he1, he2⟩
      step as ⟨b, hb⟩
      have hb_eq : b = header.val[j.val]! := by rw [hb, getElem!_pos header.val j.val hjv]
      simp only [lift, Std.bind_ok]
      unfold OptionsFramedFrom at hfr
      simp only [hjv, ↓reduceDIte] at hfr
      by_cases h0 : byte header.val j.val = 0
      · have hb0 : b = 0#u8 := UScalar.eq_of_val_eq (by rw [hb_eq, ← byte_eq_getElem! hjv, h0]; rfl)
        have hcond : ((b != 0#u8) && ((b &&& 128#u8) = 0#u8)) = false := by simp [hb0]
        rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have he_end : e.val = header.length := he0 (by rw [← hb_eq]; exact hb0)
        have hfr_e : OptionsFramedFrom header.val e.val := by
          unfold OptionsFramedFrom
          have hnot : ¬ e.val < header.val.length := by show ¬ e.val < header.length; omega
          simp only [hnot, ↓reduceDIte]
        apply WP.spec_mono (ih (header.length - e.val) (by omega) header e h60 hfr_e rfl)
        rintro out ⟨hlen', hpre', _⟩
        refine ⟨hlen', fun i hi => hpre' i (by omega), ?_⟩
        have hsame : out.val = header.val := by
          apply List.ext_getElem (by show out.length = header.length; exact hlen')
          intro i hi1 hi2
          rw [← getElem!_pos out.val i hi1, ← getElem!_pos header.val i hi2]
          exact hpre' i (by omega)
        rw [hsame, List.drop_eq_getElem_cons hjv]
        have hget0 : header.val[j.val]'hjv = 0#u8 := by rw [← getElem!_pos header.val j.val hjv, ← hb_eq, hb0]
        rw [hget0]
        exact Options.ended dest _
      · simp only [h0, ↓reduceIte] at hfr
        by_cases h1 : byte header.val j.val = 1
        · simp only [h1, ↓reduceIte] at hfr
          have hb1 : b = 1#u8 := UScalar.eq_of_val_eq (by rw [hb_eq, ← byte_eq_getElem! hjv, h1]; rfl)
          have he_1 : e.val = j.val + 1 := he1 (by rw [← hb_eq]; exact hb1)
          have hcond : ((b != 0#u8) && ((b &&& 128#u8) = 0#u8)) = true := by rw [hb1]; decide
          rw [hcond]; simp only [↓reduceIte]
          step as ⟨s, back, _, hsl, hback⟩
          obtain ⟨s1, hs1, hs1l, hs1f⟩ :=
            Library.ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s 1#u8 (by simp [liftFun1]))
          rw [hs1, Std.bind_ok]
          have hback_eq : (back s1).val = header.val := by
            apply List.ext_getElem (by rw [hback, Slice.setSlice!_val, List.length_setSlice!])
            intro i hi1 hi2
            rw [← getElem!_pos _ i hi1, ← getElem!_pos header.val i hi2, hback, Slice.setSlice!_val]
            by_cases hij : i = j.val
            · subst hij
              rw [setSlice_inside (le_refl _) (by rw [Nat.sub_self]; show 0 < s1.length; omega) hjv, Nat.sub_self,
                hs1f, getElem!_pos _ 0 (by rw [List.length_replicate]; omega), List.getElem_replicate, ← hb1, hb_eq]
            · exact setSlice_outside (by show i < j.val ∨ j.val + s1.length ≤ i; omega)
          have hback_slice : back s1 = header := (Slice.eq_iff _ _).mpr hback_eq
          rw [hback_slice]
          apply WP.spec_mono (ih (header.length - e.val) (by omega) header e h60 (by rw [he_1]; exact hfr) rfl)
          rintro out ⟨hlen', hpre', hopt'⟩
          refine ⟨hlen', fun i hi => hpre' i (by omega), ?_⟩
          have hj_out : j.val < out.val.length := by show j.val < out.length; omega
          rw [List.drop_eq_getElem_cons hjv, List.drop_eq_getElem_cons hj_out]
          have hget_h : header.val[j.val]'hjv = 1#u8 := by rw [← getElem!_pos header.val j.val hjv, ← hb_eq, hb1]
          have hget_o : out.val[j.val]'hj_out = 1#u8 := by
            rw [← getElem!_pos out.val j.val hj_out, hpre' j.val (by omega), ← hb_eq, hb1]
          rw [hget_h, hget_o]
          exact Options.blank (by rw [← he_1]; exact hopt')
        · simp only [h1, ↓reduceIte] at hfr
          obtain ⟨h1lt, h2sz, hfit_e, hrest⟩ := hfr
          set sz := byte header.val (j.val + 1)
          have hsz_eq : sz = header.val[j.val + 1]!.val := byte_eq_getElem! h1lt
          have he_eq : e.val = j.val + sz := by
            rw [hsz_eq]
            exact he2 (fun hc => h0 (by rw [byte_eq_getElem! hjv, hc]; rfl))
              (fun hc => h1 (by rw [byte_eq_getElem! hjv, hc]; rfl)) h1lt
              (by rw [← hsz_eq]; exact h2sz) (by rw [← hsz_eq]; exact hfit_e)
          have hsplit_h : header.val.drop j.val = part header.val j.val sz ++ header.val.drop e.val := by
            rw [he_eq]; unfold part; rw [← List.drop_drop, List.take_append_drop]
          have hisOpt := part_isOption hjv h0 h1 h1lt h2sz hfit_e
          have h128 : (b &&& 128#u8) = 0#u8 ↔ byte header.val j.val < 128 := by
            have hv : (b &&& 128#u8).val = b.val &&& 128 := by rw [UScalar.val_and]; rfl
            have hb_lt : b.val < 256 := b.hBounds
            rw [byte_eq_getElem! hjv, ← hb_eq]
            constructor
            · intro heq
              have htb := congrArg (fun n => n.testBit 7) (by rw [← hv, heq]; rfl : b.val &&& 128 = 0)
              rw [Nat.testBit_and, show (128 : Nat).testBit 7 = true by decide, Bool.and_true,
                Nat.zero_testBit, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
              omega
            · intro hlt128
              apply UScalar.eq_of_val_eq; rw [hv]; change b.val &&& 128 = 0
              apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
              by_cases hi : i = 7
              · subst hi; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false (by omega), Bool.false_and]
              · rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.testBit_two_pow, decide_eq_false (Ne.symm hi),
                  Bool.and_false]
          have hb0_part : byte (part header.val j.val sz) 0 = byte header.val j.val := by
            rw [byte_eq_getElem (by simp [part, List.length_take, List.length_drop]; omega), byte_eq_getElem hjv]
            simp only [part, List.getElem_take, List.getElem_drop, Nat.add_zero]
          by_cases hlt128 : byte header.val j.val < 128
          · have hcond : ((b != 0#u8) && ((b &&& 128#u8) = 0#u8)) = true := by
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
              exact ⟨fun hc => h0 (by rw [byte_eq_getElem! hjv, ← hb_eq, hc]; rfl), h128.mpr hlt128⟩
            rw [hcond]; simp only [↓reduceIte]
            step as ⟨s, back, _, hsl, hback⟩
            obtain ⟨s1, hs1, hs1l, hs1f⟩ :=
              Library.ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s 1#u8 (by simp [liftFun1]))
            rw [hs1, Std.bind_ok]
            have hlen1 : (back s1).length = header.length := by
              show (back s1).val.length = header.val.length; rw [hback, Slice.setSlice!_val, List.length_setSlice!]
            have hpre1 : ∀ i, i < j.val → (back s1).val[i]! = header.val[i]! := fun i hi => by
              rw [hback, Slice.setSlice!_val]; exact setSlice_outside (Or.inl hi)
            have hpost1 : ∀ i, e.val ≤ i → i < header.length → (back s1).val[i]! = header.val[i]! := fun i hi _ => by
              rw [hback, Slice.setSlice!_val]; exact setSlice_outside (Or.inr (by show j.val + s1.length ≤ i; omega))
            have hfr1 := optionsFramedFrom_congr hlen1.symm (fun i hge hlt' => (hpost1 i hge hlt').symm)
              (by rw [he_eq]; exact hrest h2sz)
            apply WP.spec_mono (ih ((back s1).length - e.val) (by omega) (back s1) e (by omega) hfr1 rfl)
            rintro out ⟨hlen', hpre', hopt'⟩
            refine ⟨hlen'.trans hlen1, fun i hi => by rw [hpre' i (by omega), hpre1 i hi], ?_⟩
            have hdrop_eq : (back s1).val.drop e.val = header.val.drop e.val := by
              have hlen1v : (back s1).val.length = (back s1).length := rfl
              apply List.ext_getElem (by simp only [List.length_drop, hlen1v, hlen_hv]; omega)
              intro idx hi1 hi2
              have hidx1 : idx < (back s1).length - e.val := by simp only [List.length_drop, hlen1v] at hi1; exact hi1
              have hidx2 : idx < header.length - e.val := by simp only [List.length_drop, hlen_hv] at hi2; exact hi2
              rw [List.getElem_drop, List.getElem_drop,
                ← getElem!_pos _ (e.val + idx) (by rw [hlen1v]; omega),
                ← getElem!_pos _ (e.val + idx) (by rw [hlen_hv]; omega)]
              exact hpost1 (e.val + idx) (by omega) (by omega)
            rw [hdrop_eq] at hopt'
            have hlen_ov : out.val.length = out.length := rfl
            have hout_mid : part out.val j.val sz = List.replicate (part header.val j.val sz).length 1#u8 := by
              rw [show (part header.val j.val sz).length = sz by simp only [part, List.length_take, List.length_drop, hlen_hv]; omega]
              apply List.ext_getElem (by simp only [part, List.length_take, List.length_drop, List.length_replicate, hlen_ov]; omega)
              intro idx hi1 _
              have hidx_sz : idx < sz := by simp [part, List.length_take, List.length_drop] at hi1; omega
              simp only [part, List.getElem_take, List.getElem_drop, List.getElem_replicate]
              rw [← getElem!_pos out.val (j.val + idx) (by rw [hlen_ov]; omega),
                hpre' (j.val + idx) (by omega), hback, Slice.setSlice!_val,
                setSlice_inside (Nat.le_add_right _ _) (by rw [Nat.add_sub_cancel_left]; show idx < s1.length; omega) (by rw [hlen_hv]; omega),
                Nat.add_sub_cancel_left, hs1f, getElem!_pos _ idx (by rw [List.length_replicate]; omega), List.getElem_replicate]
            rw [hsplit_h, show out.val.drop j.val = part out.val j.val sz ++ out.val.drop e.val by
              rw [he_eq]; unfold part; rw [← List.drop_drop, List.take_append_drop], hout_mid]
            exact Options.dropped hisOpt ⟨rfl, hb0_part ▸ hlt128⟩ hopt'
          · have hcond : ((b != 0#u8) && ((b &&& 128#u8) = 0#u8)) = false := by
              have hne : (b &&& 128#u8) ≠ 0#u8 := fun heq => hlt128 (h128.mp heq); simp [hne]
            rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
            apply WP.spec_mono (ih (header.length - e.val) (by omega) header e h60 (by rw [he_eq]; exact hrest h2sz) rfl)
            rintro out ⟨hlen', hpre', hopt'⟩
            refine ⟨hlen', fun i hi => hpre' i (by omega), ?_⟩
            have hlen_ov : out.val.length = out.length := rfl
            have hout_mid : part out.val j.val sz = part header.val j.val sz := by
              apply List.ext_getElem (by simp only [part, List.length_take, List.length_drop, hlen_ov, hlen_hv]; omega)
              intro idx hi1 _
              have hidx_sz : idx < sz := by simp [part, List.length_take, List.length_drop] at hi1; omega
              simp only [part, List.getElem_take, List.getElem_drop]
              rw [← getElem!_pos out.val (j.val + idx) (by rw [hlen_ov]; omega),
                ← getElem!_pos header.val (j.val + idx) (by rw [hlen_hv]; omega)]
              exact hpre' (j.val + idx) (by omega)
            rw [hsplit_h, show out.val.drop j.val = part out.val j.val sz ++ out.val.drop e.val by
              rw [he_eq]; unfold part; rw [← List.drop_drop, List.take_append_drop], hout_mid]
            by_cases hrt : IsRoute (part header.val j.val sz)
            · exact Options.route hisOpt hrt (Follows.ends (fun _ hm => nomatch hm)) hopt'
            · exact Options.wrote hisOpt hrt (fun _ => by rw [hb0_part]; omega) (Wrote.stays none _) hopt'
    · rw [ite_eq_right hlt, WP.spec_ok]
      have hjge : header.length ≤ j.val := by scalar_tac
      have hnil : header.val.drop j.val = [] := List.drop_eq_nil_iff.mpr hjge
      rw [hnil]
      exact ⟨rfl, fun _ _ => rfl, Options.none dest⟩

theorem cuts_blank_options_spec (header : Slice U8) (dest : Octets)
    (hfr : Cuts.OptionsFramed header.val) :
    cuts.blank_options header ⦃ out =>
      out.length = header.length ∧
      (∀ i, i < 20 → out.val[i]! = header.val[i]!) ∧
      Options none true dest (header.val.drop 20) dest (out.val.drop 20) ⦄ :=
  cuts_blank_options_loop_spec header dest 20#usize hfr.2.1 hfr.2.2

/-! ## `cuts.piece` and `cuts.write` -/

private theorem usize_and_not7_eq (x : Usize) :
    (x &&& ~~~ 7#usize).val = x.val - x.val % 8 := by
  have hnb : 3 ≤ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have hlt : x.val < 2 ^ UScalarTy.Usize.numBits := x.hBounds
  have hnot : (~~~ 7#usize).val = 2 ^ UScalarTy.Usize.numBits - 8 := by
    show (~~~ (7#usize).bv).toNat = _; rw [BitVec.toNat_not]; change 2 ^ UScalarTy.Usize.numBits - 1 - 7 = _; omega
  have hpow : 2 ^ UScalarTy.Usize.numBits = 2 ^ (UScalarTy.Usize.numBits - 3) * 8 := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, Nat.sub_add_cancel hnb]
  have hpos : 1 ≤ 2 ^ (UScalarTy.Usize.numBits - 3) := Nat.one_le_pow _ _ (by decide)
  rw [UScalar.val_and, hnot, show 2 ^ UScalarTy.Usize.numBits - 8 = (2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8 by omega,
    show x.val - x.val % 8 = (x.val / 8) * 8 by omega]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases hi : i < 3
  · have hdiv8 : ∀ k, (k * 8).testBit i = false := fun k => by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      match i, hi with | 0, _ | 1, _ | 2, _ => exact decide_eq_false (by omega) | _ + 3, h => exact absurd h (by omega)
    rw [hdiv8, hdiv8, Bool.and_false]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
    have hdiv : ∀ k, (k * 8) / 2 ^ (j + 3) = k / 2 ^ j := fun k => by
      rw [show 2 ^ (j + 3) = 2 ^ j * 8 by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add], Nat.mul_div_mul_right _ _ (by decide)]
    have hmask : ((2 ^ (UScalarTy.Usize.numBits - 3) - 1) * 8).testBit (j + 3) = decide (j < UScalarTy.Usize.numBits - 3) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_two_pow_sub_one]
    have hrhs : (x.val / 8 * 8).testBit (j + 3) = x.val.testBit (j + 3) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.div_div_eq_div_mul, Nat.mul_comm 8,
        show 2 ^ j * 8 = 2 ^ (j + 3) by rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add], ← Nat.testBit_eq_decide_div_mod_eq]
    rw [hmask, hrhs]
    by_cases hlti : j + 3 < UScalarTy.Usize.numBits
    · rw [decide_eq_true (by omega), Bool.and_true]
    · rw [decide_eq_false (by omega), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false]

/-- Exact field-level specification of `cuts.piece`. -/
theorem cuts_piece_exact (octets : Slice U8) (sent : Usize) (mtu : U32)
    (hw : Whole octets.val) (hmtu : 68 ≤ mtu.val)
    (hfit : (if IsV4 octets.val then headerLength octets.val else 0) + sent.val ≤ octets.length) :
    cuts.piece octets sent mtu ⦃ pc =>
      pc.header.val = (if IsV4 octets.val then headerLength octets.val else 0) ∧
      pc.start.val = pc.header.val + sent.val ∧
      (pc.more = true ↔ IsV4 octets.val ∧ mtu.val < octets.length - sent.val) ∧
      (pc.more = true → pc.data.val = (mtu.val - pc.header.val) - (mtu.val - pc.header.val) % 8) ∧
      (pc.more = false → pc.data.val = octets.length - pc.start.val) ⦄ := by
  have hpos : 0 < octets.length := by
    by_cases hv4 : IsV4 octets.val <;> (simp only [Whole, hv4, ↓reduceIte] at hw; show 0 < octets.val.length; omega)
  have hlen_o : (Slice.len octets).val = octets.length := Slice.len_val octets
  have hmtuU : (UScalar.cast .Usize mtu : Usize).val = mtu.val := by
    have h1 : mtu.val < 2 ^ 32 := mtu.hBounds
    have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  unfold cuts.piece; step as ⟨b0, hb0⟩; step as ⟨ver, hver, _⟩
  have hvv : ver.val = byte octets.val 0 / 16 := by rw [hver, hb0, Nat.shiftRight_eq_div_pow, byte_eq_getElem hpos]
  by_cases hv4 : IsV4 octets.val
  · have hveq : ver = 4#u8 := UScalar.eq_of_val_eq (by rw [hvv]; exact hv4)
    simp only [hveq, ↓reduceIte]
    step with ipv4_header_len_eq octets hpos hv4 as ⟨hl, hhl, hhl60⟩
    simp only [hv4, ↓reduceIte] at hfit
    step as ⟨start, hstart⟩
    step as ⟨left, hleft⟩
    simp only [lift, Std.bind_ok]
    set room := core.num.Usize.saturating_sub (UScalar.cast .Usize mtu) hl
    have hroom : room.val = mtu.val - hl.val := by
      rw [show room = _ from rfl, Library.usize_saturating_sub_val, hmtuU]
    have hcond : (left > room) ↔ mtu.val < octets.length - sent.val := by
      have : (left > room) ↔ room.val < left.val := by scalar_tac
      rw [this, hroom]; omega
    by_cases hmore : left > room
    · simp only [hmore, decide_true, Bool.and_self, ↓reduceIte, WP.spec_ok, hv4, true_and]
      have hand := usize_and_not7_eq room
      refine ⟨hhl, hstart, ⟨fun _ => hcond.mp hmore, fun _ => trivial⟩,
        fun _ => by rw [hand, hroom], (fun h => by cases h)⟩
    · simp only [hmore, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, hv4, true_and]
      refine ⟨hhl, hstart, ⟨(fun h => by cases h), fun hm => absurd (hcond.mpr hm) hmore⟩,
        (fun h => by cases h), fun _ => by omega⟩
  · have hvne : ver ≠ 4#u8 := fun heq => hv4 (by rw [IsV4, ← hvv, heq]; rfl)
    simp only [hvne, ↓reduceIte, hv4] at hfit ⊢
    step as ⟨start, hstart⟩
    step as ⟨left, hleft⟩
    simp only [lift, Std.bind_ok, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    exact ⟨rfl, hstart, ⟨(fun h => by cases h), fun ⟨h4, _⟩ => h4.elim⟩,
      (fun h => by cases h), fun _ => by omega⟩

private theorem usize_gt_zero_iff (x : Usize) : (x > 0#usize) ↔ 0 < x.val := by scalar_tac

private theorem place_or_more_val (p6 : Nat) (g8 : Nat) (more : Bool)
    (hno_ovf : p6 % 0x2000 + g8 < 0x2000) :
    let place : U16 := ⟨BitVec.ofNat 16 (p6 % 0x8000 + g8)⟩
    (if more then place ||| cuts.MORE else place).val =
      p6 % 0x8000 + g8 + if more ∧ p6 / 0x2000 % 2 = 0 then 0x2000 else 0 := by
  have hmore_val : (cuts.MORE : U16).val = 0x2000 := by unfold cuts.MORE; rfl
  have hpl_val : (⟨BitVec.ofNat 16 (p6 % 0x8000 + g8)⟩ : U16).val = p6 % 0x8000 + g8 := by
    show (BitVec.ofNat 16 _).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases more with
  | false => simp [hpl_val]
  | true =>
    simp only [↓reduceIte, true_and]; rw [UScalar.val_or, hpl_val, hmore_val]
    set s := p6 % 0x8000 + g8
    have hbit13 : s / 0x2000 % 2 = p6 / 0x2000 % 2 := by omega
    by_cases hmf : p6 / 0x2000 % 2 = 0
    · simp only [hmf, ↓reduceIte]
      have hdecomp : s = (s / 0x4000) * 0x4000 + s % 0x2000 := by omega
      have h1 := Ipv6Write.lor_eq_add (s / 0x4000 * 0x4000 + 0x2000) (s % 0x2000) 13 (by omega) (by omega)
      have h2 := Ipv6Write.lor_eq_add (s / 0x4000 * 0x4000) 0x2000 14 (by omega) (by decide)
      have h3 := Ipv6Write.lor_eq_add (s / 0x4000 * 0x4000) (s % 0x2000) 13 (by omega) (by omega)
      rw [hdecomp, ← h3, Nat.or_assoc, Nat.or_comm (s % 0x2000), ← Nat.or_assoc, h2, h1]; omega
    · simp only [hmf, ↓reduceIte, Nat.add_zero]
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
      by_cases hi : i = 13
      · subst hi
        have ht : s.testBit 13 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 13 = 0x2000 by decide, hbit13]
          exact decide_eq_true (by omega)
        rw [ht]; simp
      · rw [show (0x2000 : Nat).testBit i = false by
          rw [show (0x2000 : Nat) = 2 ^ 13 by decide, Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hi),
          Bool.or_false]

private theorem cuts_write_frag_hdr_spec (octets : Slice U8) (sent sent' : Usize)
    (piece : cuts.Piece) (hdr : Slice U8) (back2 : Slice U8 → Slice U8)
    (hw4 : 20 ≤ headerLength octets.val ∧ headerLength octets.val ≤ octets.val.length ∧
      pair octets.val 2 = octets.val.length)
    (hfr4 : Cuts.OptionsFramed (octets.val.take (headerLength octets.val)))
    (hno_ovf : pair octets.val 6 % 0x2000 + sent.val / 8 < 0x2000)
    (hhdr_v4 : piece.header.val = headerLength octets.val)
    (hhdr_val : hdr.val = octets.val.take (headerLength octets.val))
    (hhdr_len : hdr.length = headerLength octets.val)
    (hsent_eq : sent'.val = sent.val)
    (hdata_in : piece.start.val + piece.data.val ≤ octets.length)
    (hstart_eq : piece.start.val = piece.header.val + sent.val)
    (hi1_max : piece.header.val + piece.data.val ≤ Usize.max) :
    (do
      let header1 ← if sent' > 0#usize then cuts.blank_options hdr else ok hdr
      let i1 ← piece.header + piece.data
      let total ← lift (UScalar.cast .U16 i1)
      let i2 ← Slice.index_usize octets 6#usize
      let i3 ← lift (i2 &&& 127#u8)
      let i4 ← Slice.index_usize octets 7#usize
      let i5 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [ i3, i4 ]))
      let i6 ← sent' / 8#usize
      let i7 ← lift (UScalar.cast .U16 i6)
      let place ← i5 + i7
      let place1 ← if piece.more then ok (place ||| cuts.MORE) else ok place
      let (s6, index_mut_back3) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) header1
          { start := 2#usize, «end» := 4#usize }
      let a ← lift (core.num.U16.to_be_bytes total)
      let s7 ← lift (Array.to_slice a)
      let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
      let header2 := index_mut_back3 s8
      let (s9, index_mut_back4) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice U8) header2
          { start := 6#usize, «end» := 8#usize }
      let a1 ← lift (core.num.U16.to_be_bytes place1)
      let s10 ← lift (Array.to_slice a1)
      let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
      let header3 := index_mut_back4 s11
      let header4 ← cuts.seal header3
      ok (back2 header4)) ⦃ res =>
        ∃ hdr4 : Slice U8, res = back2 hdr4 ∧ hdr4.length = headerLength octets.val ∧
          Fragment octets.val sent.val piece.data.val piece.more hdr4.val ⦄ := by
  have hoct_vlen : octets.val.length = octets.length := rfl
  have hhdr1_spec : (if sent' > 0#usize then cuts.blank_options hdr else ok hdr) ⦃ h1 =>
      h1.length = headerLength octets.val ∧
      (∀ i, i < 20 → h1.val[i]! = octets.val[i]!) ∧
      Options none (decide (0 < sent.val)) (destination octets.val)
        (part octets.val 20 (headerLength octets.val - 20)) (destination octets.val)
        (h1.val.drop 20) ⦄ := by
    have hopts_eq : hdr.val.drop 20 = part octets.val 20 (headerLength octets.val - 20) := by
      rw [hhdr_val, part, List.drop_take]
    have hhdr_pre : ∀ i, i < 20 → hdr.val[i]! = octets.val[i]! := fun i hi => by
      rw [hhdr_val, getElem!_pos _ i (by rw [List.length_take]; omega),
        List.getElem_take, getElem!_pos octets.val i (by omega)]
    by_cases hgt0 : sent' > 0#usize
    · have hpos : 0 < sent.val := by rw [← hsent_eq]; exact (usize_gt_zero_iff sent').mp hgt0
      rw [ite_eq_left hgt0]
      apply WP.spec_mono (cuts_blank_options_spec hdr (destination octets.val) (by rw [hhdr_val]; exact hfr4))
      rintro h1 ⟨hl1, hpre1, hopt1⟩
      exact ⟨by omega, fun i hi => (hpre1 i hi).trans (hhdr_pre i hi),
        by rw [decide_eq_true hpos, ← hopts_eq]; exact hopt1⟩
    · have hzero : ¬ 0 < sent.val := by rw [← hsent_eq]; exact fun h => hgt0 ((usize_gt_zero_iff sent').mpr h)
      rw [ite_eq_right hgt0, WP.spec_ok]
      exact ⟨by omega, hhdr_pre, by
        rw [decide_eq_false hzero, ← hopts_eq]
        exact options_none_false_of_framed hdr.val (destination octets.val) 20 (by rw [hhdr_val]; exact hfr4.2.2)⟩
  step with hhdr1_spec as ⟨hdr1, hhdr1_len, hhdr1_pre, hhdr1_opts⟩
  step as ⟨i1, hi1⟩
  simp only [lift, Std.bind_ok]
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  step with Usize.div_spec (x := sent') (y := 8#usize) (by decide) as ⟨i6, hi6⟩
  set i3 := i2 &&& 127#u8
  set i5 := core.num.U16.from_be_bytes (Array.make 2#usize [i3, i4])
  set i7 := UScalar.cast .U16 i6
  have hi5_val : i5.val = pair octets.val 6 % 0x8000 := by
    rw [show i5 = _ from rfl, CodecMeaning.u16_from_be_bytes]
    simp only [Array.make, Array.from_val, Wire.beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
    have hi3v : i3.val = byte octets.val 6 % 128 := by
      rw [show i3 = _ from rfl, UScalar.val_and, show (127#u8 : U8).val = 2 ^ 7 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod, byte_eq_getElem (by omega), ← hi2]
    have hi4v : i4.val = byte octets.val 7 := by rw [byte_eq_getElem (by omega), ← hi4]
    have hlt6 : byte octets.val 6 < 256 := (octets.val.getD 6 0#u8).hBounds
    have hlt7 : byte octets.val 7 < 256 := (octets.val.getD 7 0#u8).hBounds
    have h7 : byte octets.val (6 + 1) = byte octets.val 7 := rfl
    rw [hi3v, hi4v]; unfold pair; rw [h7]; omega
  have hi7_val : i7.val = sent.val / 8 := by
    rw [show i7 = _ from rfl, UScalar.cast_val_eq, hi6, hsent_eq]; simp only [UScalarTy.numBits]; omega
  have hi5_le : i5.val ≤ 32767 := by omega
  have hi7_le : i7.val ≤ 8191 := by omega
  step as ⟨place, hplace⟩
  have hplace_eq : place = ⟨BitVec.ofNat 16 (pair octets.val 6 % 0x8000 + sent.val / 8)⟩ :=
    UScalar.eq_of_val_eq (by
      rw [hplace, hi5_val, hi7_val]; show _ = (BitVec.ofNat 16 _).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := pair octets.val 6 % 0x8000 + sent.val / 8) (by omega)])
  have hplace1_spec : (if piece.more then ok (place ||| cuts.MORE) else ok place) ⦃ pl1 =>
      pl1.val = pair octets.val 6 % 0x8000 + sent.val / 8 +
        if piece.more ∧ pair octets.val 6 / 0x2000 % 2 = 0 then 0x2000 else 0 ⦄ := by
    have hpm := place_or_more_val (pair octets.val 6) (sent.val / 8) piece.more hno_ovf
    dsimp only at hpm; rw [← hplace_eq] at hpm
    cases hm : piece.more with
    | false => simp only [hm, Bool.false_eq_true, ↓reduceIte, WP.spec_ok] at hpm ⊢; exact hpm
    | true => simp only [hm, ↓reduceIte, WP.spec_ok] at hpm ⊢; exact hpm
  step with hplace1_spec as ⟨place1, hplace1⟩
  step as ⟨s6, back3, _, hs6len, hback3⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s6
    (Array.to_slice (core.num.U16.to_be_bytes (UScalar.cast .U16 i1)))
    (by simp [hs6len, Array.to_slice, Slice.length]) as ⟨s8, hs8⟩
  have hhdr2_len : (back3 s8).length = headerLength octets.val := by
    show (back3 s8).val.length = _; rw [hback3, Slice.setSlice!_val, List.length_setSlice!]; exact hhdr1_len
  step as ⟨s9, back4, _, hs9len, hback4⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s9
    (Array.to_slice (core.num.U16.to_be_bytes place1))
    (by simp [hs9len, Array.to_slice, Slice.length]) as ⟨s11, hs11⟩
  have hhdr3_len : (back4 s11).length = headerLength octets.val := by
    show (back4 s11).val.length = _; rw [hback4, Slice.setSlice!_val, List.length_setSlice!]; exact hhdr2_len
  step with cuts_seal_holds (back4 s11) (by omega) as ⟨hdr4, hhdr4_len, hhdr4_holds, hhdr4_bytes⟩
  have htot_lt : headerLength octets.val + piece.data.val < 65536 := by
    have h2 : byte octets.val 2 < 256 := (octets.val.getD 2 0#u8).hBounds
    have h3 : byte octets.val (2 + 1) < 256 := (octets.val.getD 3 0#u8).hBounds
    unfold pair at hw4; omega
  have hfrag_hdr : Fragment octets.val sent.val piece.data.val piece.more hdr4.val := by
    have hwb_tot : (core.num.U16.to_be_bytes (UScalar.cast .U16 i1)).val =
        Wire.beBytes 2 (headerLength octets.val + piece.data.val) := by
      rw [RouterProofs.Contained.Flows.u16_to_be_bytes, UScalar.cast_val_eq, hi1, hhdr_v4]
      simp only [UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt (by omega : headerLength octets.val + piece.data.val < 2 ^ 16)]
    have hwb_pl : (core.num.U16.to_be_bytes place1).val = Wire.beBytes 2 place1.val :=
      RouterProofs.Contained.Flows.u16_to_be_bytes place1
    have hs8_len : s8.val.length = 2 := by rw [hs8, Array.val_to_slice, hwb_tot, Wire.length_beBytes]
    have hs11_len : s11.val.length = 2 := by rw [hs11, Array.val_to_slice, hwb_pl, Wire.length_beBytes]
    have h2_at : ∀ k, k ≠ 2 → k ≠ 3 → (back3 s8).val[k]! = hdr1.val[k]! := fun k h2 h3 => by
      rw [hback3, Slice.setSlice!_val]; exact setSlice_outside (by omega)
    have h3_at : ∀ k, k ≠ 6 → k ≠ 7 → (back4 s11).val[k]! = (back3 s8).val[k]! := fun k h6 h7 => by
      rw [hback4, Slice.setSlice!_val]; exact setSlice_outside (by omega)
    refine ⟨by show hdr4.length = _; omega, ?_, ?_, ?_, hhdr4_holds, ?_⟩
    · intro k hk20 hnotin
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnotin
      obtain ⟨h2, h3, h6, h7, h10, h11⟩ := hnotin
      rw [byte_eq_getElem! (by show k < hdr4.length; omega), byte_eq_getElem! (by omega),
        hhdr4_bytes k (by omega) h10 h11, h3_at k h6 h7, h2_at k h2 h3, hhdr1_pre k hk20]
    · unfold pair
      rw [byte_eq_getElem! (by show 2 < hdr4.length; omega), byte_eq_getElem! (by show 3 < hdr4.length; omega),
        hhdr4_bytes 2 (by omega) (by decide) (by decide), hhdr4_bytes 3 (by omega) (by decide) (by decide),
        h3_at 2 (by decide) (by decide), h3_at 3 (by decide) (by decide), hback3, Slice.setSlice!_val,
        setSlice_inside (le_refl _) (by omega) (by show 2 < hdr1.length; omega),
        setSlice_inside (by decide) (by omega) (by show 3 < hdr1.length; omega),
        hs8, Array.val_to_slice, hwb_tot]
      simp [Wire.beBytes, Wire.byte_val]; omega
    · rw [show pair hdr4.val 6 = byte hdr4.val 6 * 256 + byte hdr4.val 7 from rfl,
        byte_eq_getElem! (by show 6 < hdr4.length; omega), byte_eq_getElem! (by show 7 < hdr4.length; omega),
        hhdr4_bytes 6 (by omega) (by decide) (by decide), hhdr4_bytes 7 (by omega) (by decide) (by decide),
        hback4, Slice.setSlice!_val,
        setSlice_inside (le_refl _) (by omega) (by show 6 < (back3 s8).length; omega),
        setSlice_inside (by decide) (by omega) (by show 7 < (back3 s8).length; omega),
        hs11, Array.val_to_slice, hwb_pl]
      have hlt : place1.val < 65536 := by have := place1.hBounds; simp only [UScalarTy.numBits] at this; exact this
      simp [Wire.beBytes, Wire.byte_val]; rw [← hplace1]; omega
    · have hdrop20 : hdr4.val.drop 20 = hdr1.val.drop 20 := by
        have hhdr1_vlen : hdr1.val.length = hdr1.length := rfl
        apply List.ext_getElem (by simp only [List.length_drop]; show hdr4.length - 20 = hdr1.length - 20; omega)
        intro k _ hk2
        have hlt20 : 20 + k < headerLength octets.val := by simp only [List.length_drop, hhdr1_vlen] at hk2; omega
        rw [List.getElem_drop, List.getElem_drop,
          ← getElem!_pos hdr4.val (20 + k) (by show 20 + k < hdr4.length; omega),
          ← getElem!_pos hdr1.val (20 + k) (by show 20 + k < hdr1.length; omega),
          hhdr4_bytes (20 + k) (by omega) (by omega) (by omega),
          h3_at (20 + k) (by omega) (by omega), h2_at (20 + k) (by omega) (by omega)]
      rw [hdrop20]; exact hhdr1_opts
  exact ⟨hdr4, rfl, by omega, hfrag_hdr⟩

private theorem piece_of_frag_hdr {octets hdr4 : Octets} {sent mtu hdrLen start dataLen : Nat}
    {more : Bool}
    (hv4 : IsV4 octets)
    (hcut_ok : pair octets 6 / 0x4000 % 2 = 0)
    (hfrag : 0 < sent ∨ more = true)
    (hhdr_v4 : hdrLen = headerLength octets)
    (hstart_eq : start = hdrLen + sent)
    (hmore_iff : more = true ↔ IsV4 octets ∧ mtu < octets.length - sent)
    (hdata_more : more = true → dataLen = (mtu - hdrLen) - (mtu - hdrLen) % 8)
    (hdata_last : more = false → dataLen = octets.length - start)
    (hdata_in : start + dataLen ≤ octets.length)
    (hmtu : 68 ≤ mtu)
    (hhd_le60 : headerLength octets ≤ 60)
    (hfrag_hdr : Fragment octets sent dataLen more hdr4) :
    Piece octets sent mtu (hdr4 ++ part octets start dataLen)
      (if more then some (sent + dataLen) else none) := by
  have hpart_len : (part octets start dataLen).length = dataLen := by
    simp [part, List.length_take, List.length_drop]; omega
  cases hm : more with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < sent := hfrag.elim id (fun h => by rw [hm] at h; cases h)
    have hpart_eq : part octets start dataLen = (body octets).drop sent := by
      unfold body part
      rw [List.drop_drop, ← hhdr_v4, ← hstart_eq, hdata_last hm,
        List.take_of_length_le (by rw [List.length_drop])]
    have hfits : headerLength octets + (part octets start dataLen).length ≤ mtu := by
      rw [hpart_len, hdata_last hm]; by_contra hgt
      have := hmore_iff.mpr ⟨hv4, by omega⟩; rw [hm] at this; cases this
    rw [hm] at hfrag_hdr
    have hfrag' : Fragment octets sent (part octets start dataLen).length false hdr4 := by
      rw [hpart_len]; exact hfrag_hdr
    exact Piece.last hv4 hpos hpart_eq hfits hfrag'
  | true =>
    simp only [↓reduceIte]
    have hbig_lt := (hmore_iff.mp hm).2
    have hbig : mtu < headerLength octets + (body octets).length - sent := by
      unfold body; rw [List.length_drop]; omega
    have hdm := hdata_more hm
    have hbody_drop : part octets start dataLen <+: (body octets).drop sent := by
      unfold body part; rw [List.drop_drop, ← hhdr_v4, ← hstart_eq]; exact List.take_prefix _ _
    have hne : part octets start dataLen ≠ [] := fun hnil => by
      have := congrArg List.length hnil; rw [hpart_len] at this; simp at this; omega
    have hlt_body : sent + (part octets start dataLen).length < (body octets).length := by
      rw [hpart_len, hdm]; unfold body; rw [List.length_drop]; omega
    rw [hm] at hfrag_hdr
    have hfrag' : Fragment octets sent (part octets start dataLen).length true hdr4 := by
      rw [hpart_len]; exact hfrag_hdr
    have hcut := Piece.cut hv4 hcut_ok hbig hbody_drop
      ⟨hne, by rw [hpart_len, hdm]; omega, hlt_body⟩
      (by rw [hpart_len, hdm]; omega) hfrag'
    rw [hpart_len] at hcut
    exact hcut

/-- Unified semantic specification for `cuts.piece` + `cuts.write`: writes either
the whole packet (`Piece.whole`), the last fragment (`Piece.last`), or an
8-octet-aligned fragment (`Piece.cut`), carrying the explicit non-overflow
premise `pair octets.val 6 % 0x2000 + sent.val / 8 < 0x2000` for fragmented IPv4 packets. -/
theorem cuts_piece_write_spec (octets : Slice U8) (sent : Usize) (mtu : U32)
    (piece : cuts.Piece) (out : Slice U8)
    (hw : Whole octets.val) (hmtu : 68 ≤ mtu.val)
    (hfit : (if IsV4 octets.val then headerLength octets.val else 0) + sent.val ≤ octets.length)
    (hpc : cuts.piece octets sent mtu = ok piece)
    (hout_len : out.length = piece.header.val + piece.data.val)
    (hfr : IsV4 octets.val → Cuts.OptionsFramed (octets.val.take (headerLength octets.val)))
    (hmay_cut : (0 < sent.val ∨ piece.more = true) →
      IsV4 octets.val ∧ pair octets.val 6 / 0x4000 % 2 = 0 ∧
      sent.val % 8 = 0 ∧ pair octets.val 6 % 0x2000 + sent.val / 8 < 0x2000)
    (hv6_fits : ¬ IsV4 octets.val → sent.val = 0 ∧ octets.length ≤ mtu.val) :
    cuts.write octets piece out ⦃ res =>
      res.length = out.length ∧
      Piece octets.val sent.val mtu.val res.val
        (if piece.more then some (sent.val + piece.data.val) else none) ⦄ := by
  have hpc_spec := cuts_piece_exact octets sent mtu hw hmtu hfit
  rw [hpc, WP.spec_ok] at hpc_spec
  obtain ⟨hhdr_eq, hstart_eq, hmore_iff, hdata_more, hdata_last⟩ := hpc_spec
  have hoct_vlen : octets.val.length = octets.length := rfl
  have hout_vlen : out.val.length = out.length := rfl
  have hhdr_le_oct : piece.header.val ≤ octets.length := by
    by_cases hv4 : IsV4 octets.val
    · simp only [Whole, hv4, ↓reduceIte] at hw; rw [hhdr_eq]; simp only [hv4, ↓reduceIte]; exact hw.2.1
    · rw [hhdr_eq]; simp [hv4]
  have hdata_in : piece.start.val + piece.data.val ≤ octets.length := by
    cases hm : piece.more with
    | true => have hbig := (hmore_iff.mp hm).2; rw [hdata_more hm]; omega
    | false => rw [hdata_last hm]; omega
  unfold cuts.write; step as ⟨_, back, _, _, hback⟩; step as ⟨_, hs1, _⟩; step as ⟨s2, hs2⟩
  have hout1_val : (back s2).val = octets.val.take piece.header.val ++ out.val.drop piece.header.val := by
    rw [hback, hs2, hs1, List.setSlice!]
    have htlen : (List.slice 0 piece.header.val octets.val).length = piece.header.val := by
      simp only [List.slice, List.length_take, List.length_drop, Nat.sub_zero]; omega
    simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add, htlen,
      Nat.min_eq_left (by omega : piece.header.val ≤ out.val.length)]
    rw [List.take_of_length_le (l := List.slice 0 piece.header.val octets.val) (by rw [htlen]),
      List.slice, List.drop_zero, Nat.sub_zero]
  have hout1_len : (back s2).length = out.length := by
    show (back s2).val.length = out.val.length; rw [hout1_val]; simp [List.length_take, List.length_drop]; omega
  step as ⟨s3, back1, _, hs3len, hback1⟩; step as ⟨iend, hiend⟩; step as ⟨s4, hs4, hs4len⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s3 s4 (by omega) as ⟨s5, hs5⟩
  have hdata_val : s4.val = part octets.val piece.start.val piece.data.val := by
    rw [hs4]; simp only [List.slice, part, hiend, Nat.add_sub_cancel_left]
  have hpart_len : (part octets.val piece.start.val piece.data.val).length = piece.data.val := by
    simp [part, List.length_take, List.length_drop]; omega
  have hout2_val : (back1 s5).val = octets.val.take piece.header.val ++ part octets.val piece.start.val piece.data.val := by
    rw [hback1, hs5, hdata_val, hout1_val, List.setSlice!]
    have h1vlen : (octets.val.take piece.header.val ++ out.val.drop piece.header.val).length = out.length := by
      rw [← hout1_val]; exact hout1_len
    have hpre : (octets.val.take piece.header.val ++ out.val.drop piece.header.val).take piece.header.val =
        octets.val.take piece.header.val := by
      rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
    have hmin : min (part octets.val piece.start.val piece.data.val).length
        ((octets.val.take piece.header.val ++ out.val.drop piece.header.val).length - piece.header.val) = piece.data.val := by
      rw [hpart_len, h1vlen]; omega
    have hdrop : (octets.val.take piece.header.val ++ out.val.drop piece.header.val).drop (piece.header.val + piece.data.val) = [] := by
      rw [List.drop_eq_nil_iff, h1vlen]; omega
    rw [hpre, hmin,
      List.take_of_length_le (l := part octets.val piece.start.val piece.data.val) (by rw [hpart_len]),
      hdrop, List.append_nil]
  have hout2_len : (back1 s5).length = out.length := by
    show (back1 s5).val.length = out.val.length; rw [hout2_val]; simp [List.length_take, hpart_len]; omega
  step as ⟨sent', hsent'⟩
  have hsent_eq : sent'.val = sent.val := by omega
  by_cases hwhole : (sent' = 0#usize) && (¬ piece.more)
  · simp only [hwhole, ↓reduceIte, WP.spec_ok]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwhole
    obtain ⟨hs0, hm0⟩ := hwhole
    have hm0' : piece.more = false := Bool.eq_false_iff.mpr hm0
    have hs0v : sent.val = 0 := by rw [← hsent_eq, hs0]; rfl
    have heq_oct : (back1 s5).val = octets.val := by
      rw [hout2_val, hstart_eq, hs0v, Nat.add_zero, hdata_last hm0', hstart_eq, hs0v, Nat.add_zero]
      unfold part
      rw [List.take_of_length_le (l := octets.val.drop piece.header.val) (by rw [List.length_drop]),
        List.take_append_drop]
    have hfits : octets.val.length ≤ mtu.val := by
      by_cases hv4 : IsV4 octets.val
      · by_contra hgt; have := hmore_iff.mpr ⟨hv4, by omega⟩; rw [hm0'] at this; cases this
      · exact (hv6_fits hv4).2
    rw [heq_oct, hm0']; exact ⟨hout2_len, Piece.whole hs0v hfits⟩
  · simp only [hwhole, Bool.false_eq_true, ↓reduceIte]
    have hfrag : 0 < sent.val ∨ piece.more = true := by
      cases hm : piece.more with
      | true => exact Or.inr rfl
      | false =>
        have hne : sent' ≠ 0#usize := fun hz => hwhole (by simp [hz, hm])
        have hpos : sent'.val ≠ 0 := fun hz => hne (UScalar.eq_of_val_eq hz)
        exact Or.inl (by omega)
    obtain ⟨hv4, hcut_ok, _, hno_ovf⟩ := hmay_cut hfrag
    have hw4 := hw; simp only [Whole, hv4, ↓reduceIte] at hw4
    have hhdr_v4 : piece.header.val = headerLength octets.val := by rw [hhdr_eq]; simp [hv4]
    have hfr4 := hfr hv4
    step as ⟨hdr, back2, hhdr, hhdr_len, hback2⟩
    have hhdr_val : hdr.val = octets.val.take (headerLength octets.val) := by
      rw [hhdr, hout2_val, hhdr_v4]; simp only [List.slice, List.drop_zero, Nat.sub_zero]
      rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
    apply WP.spec_mono (cuts_write_frag_hdr_spec octets sent sent' piece hdr back2
      hw4 hfr4 hno_ovf hhdr_v4 hhdr_val (by rw [hhdr_len, hhdr_v4]) hsent_eq hdata_in hstart_eq
      (by have := out.property; omega))
    rintro res ⟨hdr4, rfl, hhdr4_len, hfrag_hdr⟩
    have hfin_val : (back2 hdr4).val = hdr4.val ++ part octets.val piece.start.val piece.data.val := by
      rw [hback2, hout2_val, List.setSlice!]
      have hhdr4_vlen : hdr4.val.length = piece.header.val := by show hdr4.length = _; omega
      have h2vlen : (octets.val.take piece.header.val ++ part octets.val piece.start.val piece.data.val).length = out.length := by
        rw [← hout2_val]; exact hout2_len
      simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add, hhdr4_vlen, h2vlen,
        Nat.min_eq_left (by omega : piece.header.val ≤ out.length)]
      rw [List.take_of_length_le (l := hdr4.val) (by omega),
        List.drop_append_of_le_length (by rw [List.length_take]; omega),
        List.drop_eq_nil_iff.mpr (by rw [List.length_take]; omega), List.nil_append]
    have hfin_len : (back2 hdr4).length = out.length := by
      show (back2 hdr4).val.length = out.val.length
      rw [hback2, List.length_setSlice!]; exact hout2_len
    have hhd_le60 : headerLength octets.val ≤ 60 := by have := hfr4.2.1; rw [List.length_take] at this; omega
    refine ⟨hfin_len, ?_⟩
    rw [hfin_val]
    exact piece_of_frag_hdr hv4 hcut_ok hfrag hhdr_v4 hstart_eq hmore_iff hdata_more hdata_last
      hdata_in hmtu hhd_le60 hfrag_hdr

/-- Exact 13-bit fragment-offset condition checked by `cuts::have_offsets`
when an IPv4 packet exceeds `mtu`. -/
def CutsHaveOffsets (octets : Octets) (mtu : Nat) : Prop :=
  68 ≤ mtu →
    let blocks := (mtu - headerLength octets) / 8
    let before_last := (octets.length - mtu - 1) / (blocks * 8) + 1
    pair octets 6 % 0x2000 + before_last * blocks < 0x2000

/-- Offset alignment maintained across `send_from_loop` cuts of an IPv4 packet
longer than `mtu`. -/
def SentAligned (octets : Octets) (mtu sent : Nat) : Prop :=
  sent = 0 ∨
    (mtu < octets.length ∧
      (68 ≤ mtu →
        let blocks := (mtu - headerLength octets) / 8
        let before_last := (octets.length - mtu - 1) / (blocks * 8) + 1
        sent % (blocks * 8) = 0 ∧ sent ≤ before_last * blocks * 8))

theorem cuts_have_offsets_semantic (octets : Slice U8) (mtu : U32)
    (h4 : IsV4 octets.val) (h68 : 68 ≤ mtu.val) (hlong : mtu.val < octets.length) :
    ∃ b, cuts.have_offsets octets mtu = ok b ∧ (b = true ↔ CutsHaveOffsets octets.val mtu.val) := by
  obtain ⟨b, hb⟩ := RouterProofs.Cuts.have_offsets_ok octets mtu h68 hlong
  refine ⟨b, hb, ?_⟩
  have hlimit := octets.property
  have hol : octets.val.length = octets.length := rfl
  have hstep : cuts.have_offsets octets mtu ⦃ r => r = true ↔ CutsHaveOffsets octets.val mtu.val ⦄ := by
    unfold cuts.have_offsets
    step as ⟨mtu1, hmtu1⟩
    have hmtu1v : mtu1.val = mtu.val := by rw [hmtu1]; exact U32.cast_Usize_val_eq mtu
    step with RouterProofs.Effect.Header.ipv4_header_len_spec octets (by omega) as ⟨hl, hhlv, hhl60⟩
    have hhl_eq : hl.val = headerLength octets.val := by
      simp only [headerLength, h4, ↓reduceIte, hhlv, byte_eq_getElem! (b := octets.val) (i := 0) (by omega)]
    step as ⟨room, hroom⟩
    step as ⟨blocks, hblocks⟩
    have hblocks_eq : blocks.val = (mtu.val - headerLength octets.val) / 8 := by rw [hblocks, hroom, hmtu1v, hhl_eq]
    have hblocks_pos : 1 ≤ blocks.val := by omega
    step as ⟨rest, hrest⟩
    step as ⟨rest1, hrest1⟩
    step as ⟨part, hpart⟩
    have hpart_eq : part.val = blocks.val * 8 := by rw [hpart]
    step as ⟨parts, hparts⟩
    have hfew : parts.val ≤ rest1.val := hparts ▸ Nat.div_le_self _ _
    step as ⟨before_last, hbefore⟩
    have hbl_eq : before_last.val = (octets.val.length - mtu.val - 1) / (blocks.val * 8) + 1 := by
      rw [hbefore, hparts, hrest1, hrest, hmtu1v, hpart_eq]; rfl
    have hsent_le : before_last.val * blocks.val * 8 ≤ octets.length := by
      have := Nat.div_mul_le_self rest1.val part.val
      rw [← hparts, hpart, ← Nat.mul_assoc] at this
      rw [hbefore, Nat.succ_mul]; scalar_tac
    step as ⟨b6, hb6⟩
    step as ⟨b7, hb7⟩
    simp only [lift, Std.bind_ok]
    set field := core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7])
    set first := field &&& 8191#u16
    have hfirst_eq : first.val = pair octets.val 6 % 0x2000 := by
      have hb6' : b6 = octets.val[6]! := by rw [hb6, getElem!_pos octets.val 6 (by omega)]
      have hb7' : b7 = octets.val[7]! := by rw [hb7, getElem!_pos octets.val 7 (by omega)]
      rw [show first = field &&& 8191#u16 from rfl,
        show field = core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7]) from rfl,
        UScalar.val_and, CodecMeaning.u16_from_be_bytes,
        show (8191#u16 : U16).val = 2 ^ 13 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      unfold pair
      rw [byte_eq_getElem! (b := octets.val) (i := 6) (by omega), byte_eq_getElem! (b := octets.val) (i := 7) (by omega)]
      simp [Array.make, Array.from_val, Wire.beNat, hb6', hb7']
    set offset := UScalar.cast .Usize first
    have hoff_eq : offset.val = pair octets.val 6 % 0x2000 := by
      rw [show offset = UScalar.cast .Usize first from rfl, U16.cast_Usize_val_eq, hfirst_eq]
    step as ⟨blocks_sent, hbs⟩
    step as ⟨total, htot⟩
    simp only [CutsHaveOffsets, h68, forall_true_left, decide_eq_true_eq]
    change total.val ≤ 8191 ↔ _
    rw [htot, hoff_eq, hbs, hbl_eq, hblocks_eq]; omega
  rw [hb, WP.spec_ok] at hstep; exact hstep

theorem cutsHaveOffsets_step {octets : Octets} {mtu sent : Nat}
    (h68 : 68 ≤ mtu) (hhl60 : headerLength octets ≤ 60)
    (hcho : mtu < octets.length → CutsHaveOffsets octets mtu)
    (hsa : SentAligned octets mtu sent) :
    pair octets 6 % 0x2000 + sent / 8 < 0x2000 ∧
    (mtu < octets.length - sent →
      SentAligned octets mtu (sent + ((mtu - headerLength octets) / 8) * 8)) := by
  set blocks := (mtu - headerLength octets) / 8
  set before_last := (octets.length - mtu - 1) / (blocks * 8) + 1
  have hbp : 0 < blocks * 8 := by omega
  constructor
  · rcases hsa with rfl | ⟨hlong, hal⟩
    · simp only [Nat.zero_div, Nat.add_zero]; exact Nat.mod_lt _ (by decide)
    · have hcho' := hcho hlong h68
      obtain ⟨_, hle⟩ := hal h68
      have hdiv : sent / 8 ≤ before_last * blocks := by
        calc sent / 8 ≤ (before_last * blocks * 8) / 8 := Nat.div_le_div_right hle
          _ = before_last * blocks := Nat.mul_div_cancel _ (by decide)
      omega
  · intro hbig
    right; refine ⟨by omega, fun _ => ?_⟩
    rcases hsa with rfl | ⟨_, hal⟩
    · refine ⟨by dsimp only [blocks]; rw [Nat.zero_add]; exact Nat.mod_self _, ?_⟩
      have h1 : 1 ≤ before_last := Nat.le_add_left 1 _
      calc 0 + blocks * 8 = 1 * (blocks * 8) := by omega
        _ ≤ before_last * (blocks * 8) := Nat.mul_le_mul_right _ h1
        _ = before_last * blocks * 8 := (Nat.mul_assoc _ _ _).symm
    · obtain ⟨hmod, _⟩ := hal h68
      refine ⟨by dsimp only [blocks] at hmod ⊢; rw [Nat.add_mod_right]; exact hmod, ?_⟩
      have hks : sent = (sent / (blocks * 8)) * (blocks * 8) := by
        have := Nat.div_add_mod sent (blocks * 8); rw [hmod, Nat.add_zero] at this; rw [Nat.mul_comm]; exact this.symm
      have hk_le : sent / (blocks * 8) ≤ (octets.length - mtu - 1) / (blocks * 8) :=
        Nat.div_le_div_right (by omega)
      have hsucc : sent / (blocks * 8) + 1 ≤ before_last := Nat.succ_le_succ hk_le
      calc sent + blocks * 8 = (sent / (blocks * 8) + 1) * (blocks * 8) := by rw [Nat.succ_mul, ← hks]
        _ ≤ before_last * (blocks * 8) := Nat.mul_le_mul_right _ hsucc
        _ = before_last * blocks * 8 := (Nat.mul_assoc _ _ _).symm

end RouterProofs.Contained.Packets
