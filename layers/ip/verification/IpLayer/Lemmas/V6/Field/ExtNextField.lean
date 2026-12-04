import IpLayer.Lemmas.V6.Base.ForUs6Loop

/-! # IP layer proofs: V6 Field

This file: `frag_nonatom_not_upper`, `walkChain_upper_pos_le`, `walkChain_unrecognized_of_upper`, `walkOptions_congr_opt`, `ext_never_end`, `ext_next_field`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6
open scoped Classical

theorem frag_nonatom_not_upper {e : Ipv6ExtEntry} {s errs : List Ipv6Error} {pos pr at_ : Nat}
    (h : (if errs = [] then ({ exts := [e], soft := s, result := Except.ok (.fragmentData (pos + 8)) } : ChainWalk)
      else ({ exts := [], soft := s, result := Except.error errs } : ChainWalk)).result = .ok (.upper pr at_)) : False := by
  by_cases he : errs = []
  · rw [v6_if_t he] at h; cases h
  · rw [v6_if_f he] at h; cases h

/-! ## Tracking `h.field` through `ipv6.decode` for `Refused.Protocol` (`HandBack6`) -/

private theorem walkChain_upper_pos_le :
    ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      pos ≤ at_ := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ (pl nh nhPos pos basePl : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      pos ≤ at_) (fun l ih => ?_) l
  intro pl nh nhPos pos basePl fromHdr pr at_ hr
  rw [walkChain.eq_def] at hr
  by_cases c1 : nh = nhNoNext
  · rw [v6_if_t c1] at hr; cases hr
  rw [v6_if_f c1] at hr
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [v6_if_t c2] at hr; cases hr
  rw [v6_if_f c2] at hr
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3] at hr
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2] at hr; cases hr
    rw [v6_if_f hl2] at hr
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit] at hr
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43] at hr
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl] at hr; cases hr
        · rw [v6_if_f hsl] at hr
          have := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            pl (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) basePl false pr at_ hr
          omega
      · rw [v6_if_f h43] at hr; dsimp only at hr
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hr; cases hr
        | none =>
          rw [hws] at hr
          have := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            pl (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) basePl false pr at_ hr
          omega
    · rw [v6_dif_f hfit] at hr; cases hr
  rw [v6_if_f c3] at hr
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4] at hr
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl] at hr; cases hr
    rw [v6_if_f hpl] at hr
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8] at hr; cases hr
    rw [v6_dif_f hl8] at hr
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00] at hr; cases hr
    rw [v6_if_f h00] at hr
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom] at hr
      have := ih (l.drop 8) (by simp [List.length_drop]; omega)
        pl (byteAt l 0) pos (pos + 8) basePl false pr at_ hr
      omega
    · rw [v6_if_f hatom] at hr
      exact (frag_nonatom_not_upper hr).elim
  rw [v6_if_f c4] at hr
  by_cases c5 : nh = nhAuth
  · rw [v6_if_t c5] at hr
    cases h : (ahMeaning true l).isSome <;> simp [h] at hr
  rw [v6_if_f c5] at hr
  by_cases c6 : nh = 50
  · rw [v6_if_t c6] at hr
    cases h : (espMeaning l).isSome <;> simp [h] at hr
  rw [v6_if_f c6] at hr
  have hrec : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [v6_if_t hrec] at hr
  injection hr with h1; injection h1 with _ h2; omega

private theorem walkChain_unrecognized_of_upper (cfg : Ipv6Config) (pr : Nat)
    (hpr58 : pr ≠ 58) (hpr50 : pr ≠ 50) (hpr51 : pr ≠ 51)
    (hopt : ∀ n, cfg.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (hup : ∀ n, cfg.recognizesUpper n = decide (n ≠ pr)) :
    ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr pos) →
      (walkChain cfg pl nh nhPos fromHdr pos l basePl).result = .error [.nextHeaderUnrecognized nhPos] := by
  intro l pl nh nhPos pos basePl fromHdr hres
  rw [walkChain.eq_def] at hres ⊢
  by_cases h59 : nh = nhNoNext
  · rw [v6_if_t h59] at hres; cases hres
  rw [v6_if_f h59] at hres ⊢
  by_cases h0f : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [v6_if_t h0f] at hres; cases hres
  rw [v6_if_f h0f] at hres ⊢
  by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · exfalso
    rw [v6_if_t hext] at hres
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2] at hres; cases hres
    rw [v6_if_f hl2] at hres
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit] at hres
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43] at hres
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl] at hres; cases hres
        · rw [v6_if_f hsl] at hres
          have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
      · rw [v6_if_f h43] at hres; dsimp only at hres
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hres; cases hres
        | none =>
          rw [hws] at hres
          have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
    · rw [v6_dif_f hfit] at hres; cases hres
  rw [v6_if_f hext] at hres ⊢
  by_cases h44 : nh = nhFragment
  · exfalso
    rw [v6_if_t h44] at hres
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl] at hres; cases hres
    rw [v6_if_f hpl] at hres
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8] at hres; cases hres
    rw [v6_dif_f hl8] at hres
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00] at hres; cases hres
    rw [v6_if_f h00] at hres
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom] at hres
      have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
    · rw [v6_if_f hatom] at hres
      exact frag_nonatom_not_upper hres
  rw [v6_if_f h44] at hres ⊢
  by_cases h51 : nh = nhAuth
  · rw [v6_if_t h51] at hres; cases h : (ahMeaning true l).isSome <;> simp [h] at hres
  rw [v6_if_f h51] at hres ⊢
  by_cases h50 : nh = 50
  · rw [v6_if_t h50] at hres; cases h : (espMeaning l).isSome <;> simp [h] at hres
  rw [v6_if_f h50] at hres ⊢
  have hrec_c : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [v6_if_t hrec_c] at hres
  injection hres with h1; injection h1 with hpr_eq _
  subst hpr_eq
  have hne58 : nh ≠ nhIcmpv6 := hpr58
  have hnu : cfg.recognizesUpper nh = false := by rw [hup]; simp
  have hnot_rec : ¬ (nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true) := by simp [hne58, hnu]
  rw [v6_if_f hnot_rec]

theorem walkOptions_congr_opt (cfg1 cfg2 : Ipv6Config)
    (hopt : ∀ n, cfg1.recognizesOption n = cfg2.recognizesOption n)
    (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) :
    walkOptions cfg1 isHbh hdrPos basePl pos b = walkOptions cfg2 isHbh hdrPos basePl pos b := by
  refine v6_bytes_strong_rec (P := fun b => ∀ pos,
      walkOptions cfg1 isHbh hdrPos basePl pos b = walkOptions cfg2 isHbh hdrPos basePl pos b) ?_ b pos
  intro b ih pos
  rw [walkOptions.eq_def, walkOptions.eq_def]
  cases b with
  | nil => rfl
  | cons t rest =>
    dsimp only
    by_cases ht0 : t.toNat = 0
    · simp only [ht0, ↓reduceIte]; rw [ih rest (by simp)]
    · simp only [ht0, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons len data =>
        dsimp only
        by_cases hgt : len.toNat > data.length
        · simp only [hgt, ↓reduceIte]
        · simp only [hgt, ↓reduceIte]
          have hrec := ih (data.drop len.toNat) (by simp; omega) (pos + 2 + len.toNat)
          simp only [hrec, hopt]

section
open fictionet_proto_ip

/-- Direct recursive proof for `ipv6.step` + `ipv6.walk_loop` tracking `field`:
when `ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd` returns `.Ok (.Upper pr at_, fld)` with `pr.val ≠ 58`,
`fld.val < bd.end.val` and `walkChain cfg' ... = .error [.nextHeaderUnrecognized fld.val]`. -/
theorem ext_never_end (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (t : ipv6.Tail) :
    ipv6.extension fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f ≠ ok (.End t) := by
  intro hg
  unfold ipv6.extension at hg
  cases hi : bd.end - a with
  | div => rw [hi] at hg; simp at hg
  | vis _ _ => rw [hi] at hg; simp at hg
  | ret i =>
    rw [hi, bind_ok] at hg
    split at hg
    · simp at hg
    · cases hi1 : a + 1#usize with
      | div => rw [hi1] at hg; simp at hg
      | vis _ _ => rw [hi1] at hg; simp at hg
      | ret i1 =>
        rw [hi1, bind_ok] at hg
        cases hi2 : Slice.index_usize p i1 with
        | div => rw [hi2] at hg; simp at hg
        | vis _ _ => rw [hi2] at hg; simp at hg
        | ret i2 =>
          rw [hi2, bind_ok, lift, bind_ok] at hg
          cases hi4 : 8#usize * UScalar.cast .Usize i2 with
          | div => rw [hi4] at hg; simp at hg
          | vis _ _ => rw [hi4] at hg; simp at hg
          | ret i4 =>
            rw [hi4, bind_ok] at hg
            cases hsz : 8#usize + i4 with
            | div => rw [hsz] at hg; simp at hg
            | vis _ _ => rw [hsz] at hg; simp at hg
            | ret size =>
              rw [hsz, bind_ok] at hg
              split at hg
              · simp at hg
              · split at hg
                · cases hi5 : a + 3#usize with
                  | div => rw [hi5] at hg; simp at hg
                  | vis _ _ => rw [hi5] at hg; simp at hg
                  | ret i5 =>
                    rw [hi5, bind_ok] at hg
                    cases hi6 : Slice.index_usize p i5 with
                    | div => rw [hi6] at hg; simp at hg
                    | vis _ _ => rw [hi6] at hg; simp at hg
                    | ret i6 =>
                      rw [hi6, bind_ok] at hg
                      split at hg
                      · cases hi7 : a + 2#usize with
                        | div => rw [hi7] at hg; simp at hg
                        | vis _ _ => rw [hi7] at hg; simp at hg
                        | ret i7 => rw [hi7, bind_ok] at hg; simp at hg
                      · cases hi7 : Slice.index_usize p a with
                        | div => rw [hi7] at hg; simp at hg
                        | vis _ _ => rw [hi7] at hg; simp at hg
                        | ret i7 =>
                          rw [hi7, bind_ok] at hg
                          cases hi8 : a + size with
                          | div => rw [hi8] at hg; simp at hg
                          | vis _ _ => rw [hi8] at hg; simp at hg
                          | ret i8 => rw [hi8, bind_ok] at hg; simp at hg
                · cases hcar : (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) with
                  | div => rw [hcar] at hg; simp at hg
                  | vis _ _ => rw [hcar] at hg; simp at hg
                  | ret car =>
                    rw [hcar, bind_ok] at hg
                    cases hi5 : a + 2#usize with
                    | div => rw [hi5] at hg; simp at hg
                    | vis _ _ => rw [hi5] at hg; simp at hg
                    | ret i5 =>
                      rw [hi5, bind_ok] at hg
                      cases hi6 : a + size with
                      | div => rw [hi6] at hg; simp at hg
                      | vis _ _ => rw [hi6] at hg; simp at hg
                      | ret i6 =>
                        rw [hi6, bind_ok] at hg
                        cases hr : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 i6 car bd.base with
                        | div => rw [hr] at hg; simp at hg
                        | vis _ _ => rw [hr] at hg; simp at hg
                        | ret r =>
                          rw [hr, bind_ok] at hg
                          cases r with
                          | Err _ => simp at hg
                          | Ok _ =>
                            cases hi7 : Slice.index_usize p a with
                            | div => rw [hi7] at hg; simp at hg
                            | vis _ _ => rw [hi7] at hg; simp at hg
                            | ret i7 => rw [hi7, bind_ok] at hg; simp at hg

theorem ext_next_field (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (hle : a.val ≤ bd.end.val)
    (hcext : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting)
    (h0f : ¬ (nx.val = nhHopByHop ∧ ¬ fst = true))
    (cfg' : Ipv6Config) (hopt : ∀ n, cfg'.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (n' : U8) (a' f' : Usize) (hg : ipv6.extension fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f = ok (.Next n' a' f')) :
    f'.val = a.val ∧
      (walkChain cfg' bd.payload.val nx.val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
      (walkChain cfg' bd.payload.val n'.val f'.val false a'.val
        (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result := by
  have hE' : bd.end.val ≤ (wire p.val).length := by simpa [Slice.length] using hE
  have hseglen := Ipv6Walk.seg_length (wire p.val) a.val bd.end.val hE'
  have h59 : nx.val ≠ nhNoNext := by unfold nhNoNext nhHopByHop nhDestination nhRouting at *; omega
  unfold ipv6.extension at hg
  obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := bd.end) (y := a) (by scalar_tac))
  rw [hi, bind_ok] at hg
  by_cases hi2 : i < 2#usize
  · rw [v6_if_t hi2] at hg; simp at hg
  rw [v6_if_f hi2] at hg
  have hge2 : 2 ≤ bd.end.val - a.val := by
    have h2i : ¬ i.val < 2 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1v' : i1.val = a.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using hi1v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
  change b1.val = byteAt (wire p.val) i1.val at hb1v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by
    rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  have hi4v' : i4.val = 8 * b1.val := by
    rw [hi4v, U8.cast_Usize_val_eq]; rfl
  obtain ⟨size, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by
    have := u8_lt b1; scalar_tac))
  have hszv' : size.val = 8 + 8 * b1.val := by
    rw [hszv, hi4v']; rfl
  rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg
  by_cases hgt : size > i
  · rw [v6_if_t hgt] at hg; simp at hg
  rw [v6_if_f hgt] at hg
  have hfit_sz : size.val ≤ bd.end.val - a.val := by
    have hsi : size.val ≤ i.val := by scalar_tac
    omega
  have hb1_seg : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 = b1.val := by
    rw [Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 1 hE' (by omega), ← hi1v', hb1v]
  have hb0_seg : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = byteAt (wire p.val) a.val := by
    rw [Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 0 hE' (by omega), Nat.add_zero]
  have hfit_wc : 8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 ≤
      (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length := by rw [hb1_seg, hseglen]; omega
  have hnl2 : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2 := by rw [hseglen]; omega
  have hdrop_eq : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop (8 + 8 * b1.val) =
      Ipv6Walk.seg (wire p.val) (a.val + size.val) bd.end.val := by
    rw [Ipv6Walk.seg_drop, hszv']
  have hcontent : slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * b1.val - 2) =
      Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + size.val) := by
    rw [Ipv6Walk.slice_seg]
    unfold Ipv6Walk.seg
    rw [List.take_drop, List.drop_drop, List.take_take]
    congr 1; congr 1; omega
  by_cases h43 : nx = ipv6.ROUTING
  · rw [v6_if_t h43] at hg
    have h43v : nx.val = nhRouting := by rw [h43, Ipv6Walk.k_routing]; rfl
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 3#usize) (by scalar_tac))
    have hi5v' : i5.val = a.val + 3 := by simpa [show (3#usize : Usize).val = 3 from rfl] using hi5v
    obtain ⟨b3, hb3, hb3v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i5 (by omega))
    change b3.val = byteAt (wire p.val) i5.val at hb3v
    rw [hi5, bind_ok, hb3, bind_ok] at hg
    by_cases hsl : b3 != 0#u8
    · rw [v6_if_t hsl] at hg
      obtain ⟨i7, hi7, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
      rw [hi7, bind_ok] at hg; simp at hg
    rw [v6_if_f hsl] at hg
    have hb3_0 : b3.val = 0 := by simpa using hsl
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    change i7.val = byteAt (wire p.val) a.val at hi7v
    obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := size) (by scalar_tac))
    rw [hi7, bind_ok, hi8, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    refine ⟨rfl, ?_⟩
    rw [walkChain.eq_def]
    rw [v6_if_f h59, v6_if_f h0f, v6_if_t hcext, v6_if_f hnl2, v6_dif_t hfit_wc, v6_if_t h43v]
    have hseg0 : ¬ byteAt (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2
        (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2)) 1 ≠ 0 := by
      rw [hb1_seg, hcontent, Ipv6Walk.byteAt_segk (wire p.val) (a.val + 2) (a.val + size.val) 1 (by omega) (by omega)]
      rw [show a.val + 2 + 1 = i5.val by omega, ← hb3v, hb3_0]; omega
    rw [v6_if_f hseg0]
    dsimp only
    rw [hb1_seg, hb0_seg, ← hi7v, hdrop_eq, ← hszv', ← hi8v]
  · rw [v6_if_f h43] at hg
    have h43v : nx.val ≠ nhRouting := by
      intro h; apply h43; rw [Ipv6Walk.k_routing]; exact UScalar.eq_of_val_eq h
    let car := if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination
    have hcar_eq : (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) = ok car := by
      dsimp only [car]; split_ifs <;> rfl
    have hcar_hbh : car = ipv6.Carrier.HopByHop ↔ nx.val = nhHopByHop := by
      dsimp only [car]; rw [Ipv6Walk.k_hbh]
      by_cases h0 : nx = 0#u8
      · simp [h0, nhHopByHop]
      · have h0' : nx.val ≠ nhHopByHop := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp [h0, h0']
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
    have hi5v' : i5.val = a.val + 2 := by simpa [show (2#usize : Usize).val = 2 from rfl] using hi5v
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := size) (by scalar_tac))
    rw [hcar_eq, bind_ok, hi5, bind_ok, hi6, bind_ok] at hg
    have hopts : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 i6 car bd.base ⦃ r =>
        Ipv6Walk.OptRel r (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop))
          a.val bd.base.val (a.val + 2) (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + size.val))).stop ⦄ := by
      unfold ipv6.options
      have h := Ipv6Walk.options_loop_spec Ipv6Walk.receiver_represents p i6 bd.base (decide (nx.val = nhHopByHop)) a.val
        (by omega) (i6.val - i5.val) i5 (le_refl _) (by omega)
      rw [hi5v', hi6v] at h
      change ipv6.options_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i6 bd.base (decide (nx.val = nhHopByHop)) i5 ⦃ r => Ipv6Walk.OptRel r (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop)) a.val bd.base.val (a.val + 2) (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + size.val))).stop ⦄ at h
      cases hcar : car with
      | HopByHop =>
        have h0 : nx.val = nhHopByHop := hcar_hbh.mp hcar
        simpa [h0] using h
      | Destination =>
        have h0 : nx.val ≠ nhHopByHop := fun e => by have := hcar_hbh.mpr e; rw [hcar] at this; cases this
        simpa [h0] using h
    obtain ⟨r_opt, hropt, hopt_rel⟩ := ok_of_spec hopts
    rw [hropt, bind_ok] at hg
    cases r_opt with
    | Err _ => simp at hg
    | Ok _ =>
      have hstop_none : (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop))
          a.val bd.base.val (a.val + 2) (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + size.val))).stop = none := by
        simpa [Ipv6Walk.OptRel] using hopt_rel
      obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
      change i7.val = byteAt (wire p.val) a.val at hi7v
      change (do let i7 ← p.index_usize a; ok (ipv6.Step.Next i7 i6 a)) = ok (ipv6.Step.Next n' a' f') at hg
      rw [hi7, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
      obtain ⟨rfl, rfl, rfl⟩ := hg
      refine ⟨rfl, ?_⟩
      rw [walkChain.eq_def]
      rw [v6_if_f h59, v6_if_f h0f, v6_if_t hcext, v6_if_f hnl2, v6_dif_t hfit_wc, v6_if_f h43v]
      have hstop_cfg : (walkOptions cfg' (decide (nx.val = nhHopByHop)) a.val bd.base.val (a.val + 2)
          (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2
            (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2))).stop = none := by
        rw [hb1_seg, hcontent, walkOptions_congr_opt cfg' Ipv6Walk.C hopt]
        exact hstop_none
      dsimp only
      rw [hstop_cfg]
      dsimp only
      rw [hb1_seg, hb0_seg, ← hi7v, hdrop_eq, ← hszv', ← hi6v]

theorem frag_next_field (p : Slice U8) (bd : ipv6.Bounds) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (hle : a.val ≤ bd.end.val) (cfg' : Ipv6Config)
    (n' : U8) (a' f' : Usize) (hg : ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a f = ok (.Next n' a' f')) :
    f'.val = a.val ∧
      (walkChain cfg' bd.payload.val nhFragment f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
      (walkChain cfg' bd.payload.val n'.val f'.val false a'.val
        (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result := by
  have hE' : bd.end.val ≤ (wire p.val).length := by simpa [Slice.length] using hE
  have hseglen := Ipv6Walk.seg_length (wire p.val) a.val bd.end.val hE'
  unfold ipv6.fragment at hg
  by_cases hpl : bd.payload > ipv6.PAYLOAD_MAX
  · rw [v6_if_t hpl] at hg; simp at hg
  rw [v6_if_f hpl] at hg
  have hnpl : ¬ bd.payload.val > 65535 := by
    rw [Ipv6Walk.k_pmax] at hpl; scalar_tac
  obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := bd.end) (y := a) (by scalar_tac))
  rw [hi, bind_ok] at hg
  by_cases hi8 : i < 8#usize
  · rw [v6_if_t hi8] at hg; simp at hg
  rw [v6_if_f hi8] at hg
  have hge8 : 8 ≤ bd.end.val - a.val := by
    have h8i : ¬ i.val < 8 := by scalar_tac
    omega
  obtain ⟨next, hnx, hnxv⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
  change next.val = byteAt (wire p.val) a.val at hnxv
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  have hi1v' : i1.val = a.val + 2 := by simpa [show (2#usize : Usize).val = 2 from rfl] using hi1v
  have hi1_fit : i1.val + 2 ≤ p.length := by omega
  obtain ⟨word, hword, hwordv⟩ := ok_of_spec (Ipv6Walk.be16_spec p i1 (by scalar_tac))
  change word.val = be16 (wire p.val) i1.val at hwordv
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U16.div_spec (x := word) (y := 8#u16) (by decide))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U16.rem_spec (x := word) (y := 2#u16) (by decide))
  rw [hnx, bind_ok, hi1, bind_ok, hword, bind_ok, hi2, bind_ok, lift, bind_ok, hi3, bind_ok] at hg
  set offset : Usize := UScalar.cast .Usize i2
  have hoff_v : offset.val = be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 := by
    rw [U16.cast_Usize_val_eq, hi2v, show (8#u16 : U16).val = 8 from rfl, hwordv, hi1v',
      Ipv6Walk.be16_segk (wire p.val) a.val bd.end.val 2 hE' (by omega)]
  have hi3_v : i3.val = be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 % 2 := by
    rw [hi3v, show (2#u16 : U16).val = 2 from rfl, hwordv, hi1v',
      Ipv6Walk.be16_segk (wire p.val) a.val bd.end.val 2 hE' (by omega)]
  by_cases h00 : ((offset = 0#usize) && (next = ipv6.HOP_BY_HOP)) = true
  · rw [v6_if_t h00] at hg; simp at hg
  rw [v6_if_f h00] at hg
  have hn00 : ¬ (be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 ∧
      byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = nhHopByHop) := by
    intro ⟨h1, h2⟩; apply h00
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 0 hE' (by omega), Nat.add_zero] at h2
    refine ⟨UScalar.eq_of_val_eq (by rw [hoff_v, h1]; rfl),
      by rw [Ipv6Walk.k_hbh]; exact UScalar.eq_of_val_eq (by rw [hnxv, h2]; rfl)⟩
  by_cases hatom : ((offset = 0#usize) && decide (¬ i3 = 1#u16)) = true
  · rw [v6_if_t hatom] at hg
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
    have hi4v' : i4.val = a.val + 8 := by simpa [show (8#usize : Usize).val = 8 from rfl] using hi4v
    rw [hi4, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    refine ⟨rfl, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hatom
    have hatom' : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 ∧
        ¬ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 % 2 = 1 :=
      ⟨by rw [← hoff_v, hatom.1]; rfl,
       fun h => hatom.2 (UScalar.eq_of_val_eq (by rw [hi3_v, h]; rfl))⟩
    rw [walkChain.eq_def]
    have h44_1 : nhFragment ≠ nhNoNext := by decide
    have h44_2 : ¬ (nhFragment = nhHopByHop ∧ ¬ fst = true) := by intro h; cases h.1
    have h44_3 : ¬ (nhFragment = nhHopByHop ∨ nhFragment = nhDestination ∨ nhFragment = nhRouting) := by decide
    have hnl8 : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 8 := by rw [hseglen]; omega
    rw [v6_if_f h44_1, v6_if_f h44_2, v6_if_f h44_3, v6_if_t rfl, v6_if_f hnpl, v6_dif_f hnl8, v6_if_f hn00, v6_if_t hatom']
    dsimp only
    rw [Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 0 hE' (by omega), Nat.add_zero, ← hnxv,
      Ipv6Walk.seg_drop, ← hi4v']
  · exfalso
    rw [v6_if_f hatom] at hg
    obtain ⟨len, hlen, _⟩ := ok_of_spec (Usize.sub_spec (x := i) (y := 8#usize) (by scalar_tac))
    rw [hlen, bind_ok] at hg
    cases hb : core.num.Usize.is_multiple_of len 8#usize with
    | div => rw [hb] at hg; simp at hg
    | vis _ _ => rw [hb] at hg; simp at hg
    | ret b =>
      rw [hb, bind_ok] at hg
      split at hg
      · simp at hg
      · cases hbef : a - ipv6.HEADER with
        | div => rw [hbef] at hg; simp at hg
        | vis _ _ => rw [hbef] at hg; simp at hg
        | ret bef =>
          rw [hbef, bind_ok] at hg
          cases hi4 : 8#usize * offset with
          | div => rw [hi4] at hg; simp at hg
          | vis _ _ => rw [hi4] at hg; simp at hg
          | ret i4 =>
            rw [hi4, bind_ok] at hg
            cases hi5 : bef + i4 with
            | div => rw [hi5] at hg; simp at hg
            | vis _ _ => rw [hi5] at hg; simp at hg
            | ret i5 =>
              rw [hi5, bind_ok] at hg
              cases hi6 : i5 + len with
              | div => rw [hi6] at hg; simp at hg
              | vis _ _ => rw [hi6] at hg; simp at hg
              | ret i6 =>
                rw [hi6, bind_ok] at hg
                split at hg
                · simp at hg
                · cases hi7 : a + 8#usize with
                  | div => rw [hi7] at hg; simp at hg
                  | vis _ _ => rw [hi7] at hg; simp at hg
                  | ret i7 =>
                    rw [hi7, bind_ok] at hg
                    cases hcc : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p next i7 bd.end with
                    | div => rw [hcc] at hg; simp at hg
                    | vis _ _ => rw [hcc] at hg; simp at hg
                    | ret b1 => rw [hcc, bind_ok] at hg; split at hg <;> simp at hg

private theorem frag_never_end_upper (p : Slice U8) (bd : ipv6.Bounds) (a f : Usize) (pr : U8) (at_ : Usize) :
    ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a f ≠ ok (.End (.Upper pr at_)) := by
  intro hg
  unfold ipv6.fragment at hg
  split at hg
  · simp at hg
  · cases hi : bd.end - a with
    | div => rw [hi] at hg; simp at hg
    | vis _ _ => rw [hi] at hg; simp at hg
    | ret i =>
      rw [hi, bind_ok] at hg
      split at hg
      · simp at hg
      · cases hnx : Slice.index_usize p a with
        | div => rw [hnx] at hg; simp at hg
        | vis _ _ => rw [hnx] at hg; simp at hg
        | ret nx =>
          rw [hnx, bind_ok] at hg
          cases hi1 : a + 2#usize with
          | div => rw [hi1] at hg; simp at hg
          | vis _ _ => rw [hi1] at hg; simp at hg
          | ret i1 =>
            rw [hi1, bind_ok] at hg
            cases hw : ipv6.be16 p i1 with
            | div => rw [hw] at hg; simp at hg
            | vis _ _ => rw [hw] at hg; simp at hg
            | ret w =>
              rw [hw, bind_ok] at hg
              cases hi2 : w / 8#u16 with
              | div => rw [hi2] at hg; simp at hg
              | vis _ _ => rw [hi2] at hg; simp at hg
              | ret i2 =>
                rw [hi2, bind_ok, lift, bind_ok] at hg
                cases hi3 : w % 2#u16 with
                | div => rw [hi3] at hg; simp at hg
                | vis _ _ => rw [hi3] at hg; simp at hg
                | ret i3 =>
                  rw [hi3, bind_ok] at hg
                  split at hg
                  · simp at hg
                  · split at hg
                    · cases hi4 : a + 8#usize with
                      | div => rw [hi4] at hg; simp at hg
                      | vis _ _ => rw [hi4] at hg; simp at hg
                      | ret i4 => rw [hi4, bind_ok] at hg; simp at hg
                    · cases hlen : i - 8#usize with
                      | div => rw [hlen] at hg; simp at hg
                      | vis _ _ => rw [hlen] at hg; simp at hg
                      | ret len =>
                        rw [hlen, bind_ok] at hg
                        cases hb : core.num.Usize.is_multiple_of len 8#usize with
                        | div => rw [hb] at hg; simp at hg
                        | vis _ _ => rw [hb] at hg; simp at hg
                        | ret b =>
                          rw [hb, bind_ok] at hg
                          split at hg
                          · simp at hg
                          · cases hbef : a - ipv6.HEADER with
                            | div => rw [hbef] at hg; simp at hg
                            | vis _ _ => rw [hbef] at hg; simp at hg
                            | ret bef =>
                              rw [hbef, bind_ok] at hg
                              cases hi4 : 8#usize * UScalar.cast .Usize i2 with
                              | div => rw [hi4] at hg; simp at hg
                              | vis _ _ => rw [hi4] at hg; simp at hg
                              | ret i4 =>
                                rw [hi4, bind_ok] at hg
                                cases hi5 : bef + i4 with
                                | div => rw [hi5] at hg; simp at hg
                                | vis _ _ => rw [hi5] at hg; simp at hg
                                | ret i5 =>
                                  rw [hi5, bind_ok] at hg
                                  cases hi6 : i5 + len with
                                  | div => rw [hi6] at hg; simp at hg
                                  | vis _ _ => rw [hi6] at hg; simp at hg
                                  | ret i6 =>
                                    rw [hi6, bind_ok] at hg
                                    split at hg
                                    · simp at hg
                                    · cases hi7 : a + 8#usize with
                                      | div => rw [hi7] at hg; simp at hg
                                      | vis _ _ => rw [hi7] at hg; simp at hg
                                      | ret i7 =>
                                        rw [hi7, bind_ok] at hg
                                        cases hcc : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p nx i7 bd.end with
                                        | div => rw [hcc] at hg; simp at hg
                                        | vis _ _ => rw [hcc] at hg; simp at hg
                                        | ret b1 => rw [hcc, bind_ok] at hg; split at hg <;> simp at hg

/-- Direct recursive proof for `ipv6.step` + `ipv6.walk_loop` tracking `field`:
when `ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd` returns `.Ok (.Upper pr at_, fld)` with `pr.val ≠ 58`,
`fld.val < bd.end.val` and `walkChain cfg' ... = .error [.nextHeaderUnrecognized fld.val]`. -/
theorem step_field_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (pr : U8) (hpr58 : pr.val ≠ 58)
    (cfg' : Ipv6Config)
    (hopt : ∀ n, cfg'.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (hup : ∀ n, cfg'.recognizesUpper n = decide (n ≠ pr.val)) :
    ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst ⦃ g =>
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val g ∧
      (∀ n' a' f', g = .Next n' a' f' → f'.val = a.val ∧
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          (walkChain cfg' bd.payload.val n'.val f'.val false a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result) ∧
      (∀ at_, g = .End (.Upper pr at_) →
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          .error [.nextHeaderUnrecognized f.val]) ⦄ := by
  have hs := Ipv6Walk.step_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p bd nx a f fst hE h40 hle hend
  obtain ⟨g, hg, hrel⟩ := ok_of_spec hs
  rw [hg, WP.spec_ok]
  refine ⟨hrel, ?_, ?_⟩
  · intro n' a' f' hgn
    subst hgn
    unfold ipv6.step at hg
    rw [Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
      Ipv6Walk.k_frag, Ipv6Walk.k_ah, Ipv6Walk.k_esp] at hg
    split at hg
    · simp at hg
    split at hg
    · simp at hg
    split at hg
    · rename_i hnot59 hnot0f hx
      have hcext : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
        rcases hx with (rfl | rfl) | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
      have h0f : ¬ (nx.val = nhHopByHop ∧ ¬ fst = true) := by
        intro ⟨h0, hf⟩; apply hnot0f
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        exact ⟨UScalar.eq_of_val_eq (by rw [h0]; rfl), hf⟩
      exact ext_next_field p bd nx a f fst hE hle hcext h0f cfg' hopt n' a' f' hg
    split at hg
    · rename_i h44
      have h44v : nx.val = nhFragment := by rw [h44]; rfl
      rw [h44v]
      exact frag_next_field p bd a f fst hE hle cfg' n' a' f' hg
    split at hg
    · exfalso
      unfold ipv6.ah at hg
      cases hi : bd.end - a with
      | div => rw [hi] at hg; simp at hg
      | vis _ _ => rw [hi] at hg; simp at hg
      | ret i =>
        rw [hi, bind_ok] at hg; split at hg; · simp at hg
        cases hi1 : a + 1#usize with
        | div => rw [hi1] at hg; simp at hg
        | vis _ _ => rw [hi1] at hg; simp at hg
        | ret i1 =>
          rw [hi1, bind_ok] at hg
          cases hl1 : Slice.index_usize p i1 with
          | div => rw [hl1] at hg; simp at hg
          | vis _ _ => rw [hl1] at hg; simp at hg
          | ret l1 =>
            rw [hl1, bind_ok] at hg
            cases hsz : ipv6.extension_size ipv6.AH l1 with
            | div => rw [hsz] at hg; simp at hg
            | vis _ _ => rw [hsz] at hg; simp at hg
            | ret sz =>
              rw [hsz, bind_ok] at hg
              cases hm : ipv6.ah_misaligned ipv6.AH sz with
              | div => rw [hm] at hg; simp at hg
              | vis _ _ => rw [hm] at hg; simp at hg
              | ret m =>
                rw [hm, bind_ok] at hg; split at hg; · simp at hg
                split at hg; · simp at hg
                cases hi3 : a + 4#usize with
                | div => rw [hi3] at hg; simp at hg
                | vis _ _ => rw [hi3] at hg; simp at hg
                | ret i3 =>
                  rw [hi3, bind_ok] at hg
                  cases hspi : ipv6.be32 p i3 with
                  | div => rw [hspi] at hg; simp at hg
                  | vis _ _ => rw [hspi] at hg; simp at hg
                  | ret spi => rw [hspi, bind_ok] at hg; split at hg <;> simp at hg
    split at hg
    · exfalso
      unfold ipv6.esp at hg
      cases hi : bd.end - a with
      | div => rw [hi] at hg; simp at hg
      | vis _ _ => rw [hi] at hg; simp at hg
      | ret i =>
        rw [hi, bind_ok] at hg; split at hg; · simp at hg
        cases hspi : ipv6.be32 p a with
        | div => rw [hspi] at hg; simp at hg
        | vis _ _ => rw [hspi] at hg; simp at hg
        | ret spi => rw [hspi, bind_ok] at hg; split at hg <;> simp at hg
    · simp at hg
  · intro at_ hge
    subst hge
    have hwc_ok : (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result = .ok (.upper pr.val at_.val) := by
      simpa [wire, Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] using hrel
    unfold ipv6.step at hg
    rw [Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
      Ipv6Walk.k_frag, Ipv6Walk.k_ah, Ipv6Walk.k_esp] at hg
    split at hg; · simp at hg
    split at hg; · simp at hg
    split at hg; · exact absurd hg (ext_never_end p bd nx a f _)
    split at hg; · exact absurd hg (frag_never_end_upper p bd a f pr at_)
    split at hg
    · exfalso
      have hah := Ipv6Walk.ah_spec (cfg := Ipv6Walk.C) p bd a f.val fst hE hle
      rw [hg, WP.spec_ok] at hah
      simp only [Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] at hah
      rw [walkChain.eq_def] at hah
      have h1 : nhAuth ≠ nhNoNext := by decide
      have h2 : ¬ (nhAuth = nhHopByHop ∧ ¬ fst = true) := by intro h; cases h.1
      have h3 : ¬ (nhAuth = nhHopByHop ∨ nhAuth = nhDestination ∨ nhAuth = nhRouting) := by decide
      have h4 : nhAuth ≠ nhFragment := by decide
      rw [v6_if_f h1, v6_if_f h2, v6_if_f h3, v6_if_f h4, v6_if_t rfl] at hah
      split at hah <;> simp at hah
    split at hg
    · exfalso
      have hesp := Ipv6Walk.esp_spec (cfg := Ipv6Walk.C) p bd a f.val fst hE hle
      rw [hg, WP.spec_ok] at hesp
      simp only [Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] at hesp
      rw [walkChain.eq_def] at hesp
      have h1 : (50 : Nat) ≠ nhNoNext := by decide
      have h2 : ¬ ((50 : Nat) = nhHopByHop ∧ ¬ fst = true) := by intro h; cases h.1
      have h3 : ¬ ((50 : Nat) = nhHopByHop ∨ 50 = nhDestination ∨ 50 = nhRouting) := by decide
      have h4 : (50 : Nat) ≠ nhFragment := by decide
      have h5 : (50 : Nat) ≠ nhAuth := by decide
      rw [v6_if_f h1, v6_if_f h2, v6_if_f h3, v6_if_f h4, v6_if_f h5, v6_if_t rfl] at hesp
      split at hesp <;> simp at hesp
    · rename_i _ _ _ _ hne51 hne50
      simp only [ok.injEq, ipv6.Step.End.injEq, ipv6.Tail.Upper.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have hpr50 : nx.val ≠ 50 := fun e => hne50 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have hpr51 : nx.val ≠ 51 := fun e => hne51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      exact walkChain_unrecognized_of_upper cfg' nx.val hpr58 hpr50 hpr51 hopt hup
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.payload.val nx.val f.val a.val bd.base.val fst hwc_ok

theorem walk_loop_field_unrec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) (pr : U8) (hpr58 : pr.val ≠ 58)
    (cfg' : Ipv6Config)
    (hopt : ∀ n, cfg'.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (hup : ∀ n, cfg'.recognizesUpper n = decide (n ≠ pr.val)) :
    ∀ n (going : ipv6.Step) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - a.val ≤ n → 40 ≤ a.val → a.val ≤ bd.end.val → f.val < bd.end.val →
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val going →
      (∀ n' a' f', going = .Next n' a' f' → f'.val = a.val ∧
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          (walkChain cfg' bd.payload.val n'.val f'.val false a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result) →
      (∀ at_, going = .End (.Upper pr at_) →
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          .error [.nextHeaderUnrecognized f.val]) →
      ipv6.walk_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes going p bd nx a f fst ⦃ r =>
        ∀ at_, r.2 = .End (.Upper pr at_) →
          r.1.val < bd.end.val ∧
          (walkChain cfg' bd.payload.val nx.val f.val fst a.val
            (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
            .error [.nextHeaderUnrecognized r.1.val] ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nx a f fst hn h40 hle hf hrel hnext hend_u
    cases going with
    | Next _ _ _ => simp only [Ipv6Walk.StepRel] at hrel; omega
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]
      intro at_ ht; injection ht with ht; subst ht
      exact ⟨hf, hend_u at_ rfl⟩
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h
  | succ n ih =>
    intro going nx a f fst hn h40 hle hf hrel hnext hend_u
    cases going with
    | Next n' a' f' =>
      obtain ⟨hlt, hle', _, _⟩ := hrel
      obtain ⟨hf'eq, hwc_step⟩ := hnext n' a' f' rfl
      rw [ipv6.walk_loop]
      apply WP.spec_bind (step_field_spec p bd n' a' f' false hE (by omega) hle' hend pr hpr58 cfg' hopt hup)
      intro g ⟨hgrel, hgnext, hgend⟩
      have hrec := ih g n' a' f' false (by omega) (by omega) hle' (by omega) hgrel hgnext hgend
      apply WP.spec_mono hrec
      intro r hr at_ hat
      obtain ⟨hr1, hr2⟩ := hr at_ hat
      exact ⟨hr1, hwc_step.trans hr2⟩
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]
      intro at_ ht; injection ht with ht; subst ht
      exact ⟨hf, hend_u at_ rfl⟩
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h

end

end IpLayerV6
