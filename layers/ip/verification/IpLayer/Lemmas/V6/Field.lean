import IpLayer.Lemmas.V6.Base

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

open scoped Classical

private theorem frag_nonatom_not_upper {e : Ipv6ExtEntry} {s errs : List Ipv6Error} {pos pr at_ : Nat}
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

private theorem walkOptions_congr_opt (cfg1 cfg2 : Ipv6Config)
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
private theorem ext_never_end (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (t : ipv6.Tail) :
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

private theorem ext_next_field (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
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

private theorem frag_next_field (p : Slice U8) (bd : ipv6.Bounds) (a f : Usize) (fst : Bool)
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
private theorem step_field_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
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

private theorem walk_loop_field_unrec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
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

/-- When `ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)` with `h.tail = .Upper pr at_` and `pr ≠ 58`,
then `h.field.val < h.end.val` and in the config `cfg'` where `pr` is no longer
recognized as an upper protocol, `Ipv6HasError cfg' (wire p.val) (.nextHeaderUnrecognized h.field.val)`. -/
theorem decode_field_unrecognized (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (h : ipv6.Packet) (pr : U8) (at_ : Usize)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) (htail : h.tail = .Upper pr at_) (hpr58 : pr.val ≠ 58) :
    h.field.val < h.end.val ∧
      let cfg' : HostConfig :=
        { hostOf c e4 e6 g4 g6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6 g4 g6).upper6 n }
      Ipv6HasError (protocolConfig6 cfg') (wire p.val) (.nextHeaderUnrecognized h.field.val) := by
  let cfg' : HostConfig :=
    { hostOf c e4 e6 g4 g6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6 g4 g6).upper6 n }
  -- Use `ipv6_packet_decode` for the basic header facts:
  have hspec := Ipv6Walk.ipv6_packet_decode p
  rw [hdec, WP.spec_ok] at hspec
  obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hspec
  have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
      v6Version (wire p.val) = 6 := by
    unfold ipv6Meaning at hmean
    by_contra hc
    have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
    rw [v6_if_f hneg] at hmean; cases hmean
  have h40 : 40 ≤ p.length := by simpa [Slice.length] using hcond.1
  have hfit : 40 + v6PacketPayloadLength (wire p.val) ≤ p.length := by simpa [Slice.length] using hcond.2.1
  have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro hmj
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
        v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
        v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
    unfold ipv6Meaning ipv6Walk at hmean
    rw [v6_if_t hcond', v6_if_t hmj'] at hmean
    by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
        48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
    · rw [v6_if_t h48] at hmean
      dsimp only at hmean
      cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
          true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
          (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
        (rw [hws] at hmean; cases hmean)
    · rw [v6_if_f h48] at hmean; cases hmean
  -- Show `h.field` came from `ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd`:
  have hwalk_ok : ∃ bd : ipv6.Bounds, bd.end = h.end ∧ bd.end.val ≤ p.length ∧
      bd.end.val = 40 + bd.payload.val ∧ bd.payload.val = v6PacketPayloadLength (wire p.val) ∧
      bd.base.val = v6PayloadLength (wire p.val) ∧
      ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd = ok (.Ok (h.tail, h.field)) := by
    unfold ipv6.decode at hdec
    rw [Ipv6Walk.k_header] at hdec
    have hn40 : ¬ Slice.len p < 40#usize := by scalar_tac
    simp only [hn40, ↓reduceIte] at hdec
    obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 0#usize (by scalar_tac))
    obtain ⟨ver, hver, hverv, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b0 4#i32 (by decide) (by decide))
    have hver6 : ver = 6#u8 := UScalar.eq_of_val_eq (by
      rw [hverv, Nat.shiftRight_eq_div_pow, hb0v]; exact hcond.2.2)
    obtain ⟨base16, hbase16, hbase16v⟩ := ok_of_spec (Ipv6Walk.be16_spec p 4#usize (by scalar_tac))
    obtain ⟨nh, hnh, hnhv⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
    have h48 : (40#usize : Usize) + 8#usize = ok 48#usize := by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
      rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
    rw [hb0, bind_ok, hver, bind_ok, v6_if_f (by simp [hver6]), hbase16, bind_ok, lift, bind_ok,
      hnh, bind_ok, h48, bind_ok] at hdec
    set base : Usize := UScalar.cast .Usize base16
    have hbasev : base.val = v6PayloadLength (wire p.val) := by
      rw [U16.cast_Usize_val_eq, hbase16v]; rfl
    -- Skip past the early HBH check (either branch leads to `payload_length` since `hdec = ok (.Ok h)`):
    have htail_dec : (do
        let payload ← ipv6.payload_length p base
        let i13 := Slice.len p
        let i14 ← i13 - 40#usize
        if i14 < payload then ok (core.result.Result.Err ipv6.Error.Truncated)
        else if ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (payload <= ipv6.PAYLOAD_MAX)
          then do let e ← ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p; ok (core.result.Result.Err e)
          else do
            let i15 ← 40#usize + payload
            let r1 ← ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload, base }
            match r1 with
            | core.result.Result.Ok p1 =>
              let (tail, field) := p1
              let i16 ← ipv6.be128 p 8#usize
              let i17 ← ipv6.be128 p 24#usize
              ok (core.result.Result.Ok ({ «end» := i15, tail, field, source := i16, destination := i17 } : ipv6.Packet))
            | core.result.Result.Err error => ok (core.result.Result.Err error)) = ok (core.result.Result.Ok h) := by
      by_cases hcand : ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (Slice.len p >= 48#usize)
      · simp only [hcand, ↓reduceIte] at hdec
        have h41 : (40#usize : Usize) + 1#usize = ok 41#usize := by
          obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 1#usize) (by scalar_tac))
          rw [hv, show v = 41#usize from UScalar.eq_of_val_eq hvv]
        rw [h41, bind_ok] at hdec
        have hge48 : 48 ≤ p.length := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcand; scalar_tac
        obtain ⟨b41, hb41, _⟩ := ok_of_spec (Ipv6Walk.idx_spec p 41#usize (by scalar_tac))
        obtain ⟨x1, hx1, hx1v⟩ := ok_of_spec (UScalar.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b41) (by
          rw [U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
        obtain ⟨he, hhe, _⟩ := ok_of_spec (UScalar.add_spec (x := 48#usize) (y := x1) (by
          rw [hx1v, U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
        rw [hb41, bind_ok, lift, bind_ok, hx1, bind_ok, hhe, bind_ok] at hdec
        by_cases hle_e : Slice.len p >= he
        · simp only [hle_e, ↓reduceIte] at hdec
          have h42 : (40#usize : Usize) + 2#usize = ok 42#usize := by
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 2#usize) (by scalar_tac))
            rw [hv, show v = 42#usize from UScalar.eq_of_val_eq hvv]
          rw [h42, bind_ok] at hdec
          cases ho : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p 42#usize he ipv6.Carrier.HopByHop 0#usize with
          | ret res =>
            rw [ho, bind_ok] at hdec
            cases res with
            | Ok _ => exact hdec
            | Err _ => simp at hdec
          | vis _ _ => rw [ho] at hdec; simp at hdec
          | div => rw [ho] at hdec; simp at hdec
        · simp only [hle_e, ↓reduceIte] at hdec; exact hdec
      · simp only [hcand, ↓reduceIte] at hdec; exact hdec
    obtain ⟨pay, hpay, hpayv⟩ := ok_of_spec (Ipv6Walk.payload_length_spec p base h40 hbasev)
    obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len p) (y := 40#usize) (by scalar_tac))
    rw [hpay, bind_ok] at htail_dec
    dsimp only at htail_dec
    rw [hrem, bind_ok] at htail_dec
    have hnot_lt : ¬ rem < pay := by
      intro hlt; rw [v6_if_t hlt] at htail_dec; simp at htail_dec
    have hnot_mj : ¬ (((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (pay <= ipv6.PAYLOAD_MAX)) = true := by
      intro hmj; rw [v6_if_f hnot_lt, v6_if_t hmj] at htail_dec
      cases hmj_e : ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p with
      | ret _ => rw [hmj_e, bind_ok] at htail_dec; simp at htail_dec
      | vis _ _ => rw [hmj_e] at htail_dec; simp at htail_dec
      | div => rw [hmj_e] at htail_dec; simp at htail_dec
    rw [v6_if_f hnot_lt, v6_if_f hnot_mj] at htail_dec
    obtain ⟨i15, hi15, hi15v⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := pay) (by scalar_tac))
    rw [hi15, bind_ok] at htail_dec
    cases hw : ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload := pay, base := base } with
    | ret res =>
      rw [hw, bind_ok] at htail_dec
      cases res with
      | Err _ => simp at htail_dec
      | Ok tf =>
        rcases tf with ⟨t1, f1⟩
        obtain ⟨s128, hs128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 8#usize (by scalar_tac))
        obtain ⟨d128, hd128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 24#usize (by scalar_tac))
        change (do
          let i16 ← ipv6.be128 p 8#usize
          let i17 ← ipv6.be128 p 24#usize
          ok (core.result.Result.Ok ({ «end» := i15, tail := t1, field := f1, source := i16, destination := i17 } : ipv6.Packet))) =
          ok (core.result.Result.Ok h) at htail_dec
        rw [hs128, bind_ok, hd128, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at htail_dec
        subst htail_dec
        have h40_v : (40#usize : Usize).val = 40 := rfl
        have hplen_v : (Slice.len p).val = p.length := rfl
        rw [h40_v] at hi15v hremv
        rw [hplen_v] at hremv
        have hpay_le : pay.val ≤ p.length - 40 := by
          by_contra hlt
          exact hnot_lt (by show rem.val < pay.val; omega)
        exact ⟨{ «end» := i15, payload := pay, base := base }, rfl, by dsimp only; omega, by dsimp only; omega, hpayv, hbasev, hw⟩
    | vis _ _ => rw [hw] at htail_dec; simp at htail_dec
    | div => rw [hw] at htail_dec; simp at htail_dec
  obtain ⟨bd, hbd_end, hbd_le, hbd_40, hbd_pay, hbd_base, hwalk⟩ := hwalk_ok
  -- Check `walkChain cfg'` matches `cfg'`:
  have hopt_cfg' : ∀ n, (protocolConfig6 cfg').recognizesOption n = Ipv6Walk.C.recognizesOption n := fun _ => rfl
  -- Note: `walkChain` only queries `recognizesUpper` when `nh ∉ {59, 0, 60, 43, 44, 51, 50, 58}`,
  -- where `(protocolConfig6 cfg').recognizesUpper n = decide (n ≠ pr.val)`!
  let cfg2 : Ipv6Config :=
    { recognizesOption := fun _ => false
      recognizesUpper := fun n => decide (n ≠ pr.val)
      upperHeaderLen := (protocolConfig6 cfg').upperHeaderLen }
  have hwc_cfg'_eq : ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
      (walkChain (protocolConfig6 cfg') pl nh nhPos fromHdr pos l basePl).result =
        (walkChain cfg2 pl nh nhPos fromHdr pos l basePl).result := by
    intro l
    refine v6_bytes_strong_rec (P := fun l => ∀ (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
        (walkChain (protocolConfig6 cfg') pl nh nhPos fromHdr pos l basePl).result =
          (walkChain cfg2 pl nh nhPos fromHdr pos l basePl).result) (fun l ih => ?_) l
    intro pl nh nhPos pos basePl fromHdr
    conv_lhs => rw [walkChain.eq_def]
    conv_rhs => rw [walkChain.eq_def]
    by_cases c1 : nh = nhNoNext
    · rw [v6_if_t c1, v6_if_t c1]
    rw [v6_if_f c1, v6_if_f c1]
    by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
    · rw [v6_if_t c2, v6_if_t c2]
    rw [v6_if_f c2, v6_if_f c2]
    by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [v6_if_t c3, v6_if_t c3]
      by_cases hl2 : l.length < 2
      · rw [v6_if_t hl2, v6_if_t hl2]
      rw [v6_if_f hl2, v6_if_f hl2]
      by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
      · rw [v6_dif_t hfit, v6_dif_t hfit]
        by_cases h43 : nh = nhRouting
        · rw [v6_if_t h43, v6_if_t h43]
          by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
          · rw [v6_if_t hsl, v6_if_t hsl]
          · rw [v6_if_f hsl, v6_if_f hsl]
            exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
        · rw [v6_if_f h43, v6_if_f h43]; dsimp only
          rw [walkOptions_congr_opt (protocolConfig6 cfg') cfg2 (fun _ => rfl)]
          cases (walkOptions cfg2 (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop
          · exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
          · rfl
      · rw [v6_dif_f hfit, v6_dif_f hfit]
    rw [v6_if_f c3, v6_if_f c3]
    by_cases c4 : nh = nhFragment
    · rw [v6_if_t c4, v6_if_t c4]
      by_cases hpl : pl > 65535
      · rw [v6_if_t hpl, v6_if_t hpl]
      rw [v6_if_f hpl, v6_if_f hpl]
      by_cases hl8 : l.length < 8
      · rw [v6_dif_t hl8, v6_dif_t hl8]
      rw [v6_dif_f hl8, v6_dif_f hl8]
      by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
      · rw [v6_if_t h00, v6_if_t h00]
      rw [v6_if_f h00, v6_if_f h00]
      by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
      · rw [v6_if_t hatom, v6_if_t hatom]
        exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ _
      · rw [v6_if_f hatom, v6_if_f hatom]
        have hcc : chainComplete (protocolConfig6 cfg') (byteAt l 0) (l.drop 8) =
            chainComplete cfg2 (byteAt l 0) (l.drop 8) := by
          have hup_eq : ∀ n, (protocolConfig6 cfg').upperHeaderLen n = cfg2.upperHeaderLen n := fun _ => rfl
          unfold chainComplete
          congr 1
          have hch : ∀ nh_ b_, chainHeaderSize (protocolConfig6 cfg') nh_ b_ = chainHeaderSize cfg2 nh_ b_ := by
            intro nh_ b_
            refine v6_bytes_strong_rec (P := fun b_ => ∀ nh_, chainHeaderSize (protocolConfig6 cfg') nh_ b_ = chainHeaderSize cfg2 nh_ b_) (fun b_ ih_ nh_ => ?_) b_ nh_
            conv_lhs => rw [chainHeaderSize.eq_def]
            conv_rhs => rw [chainHeaderSize.eq_def]
            by_cases k0 : nh_ = nhNoNext
            · rw [v6_if_t k0, v6_if_t k0]
            rw [v6_if_f k0, v6_if_f k0]
            by_cases k1 : nh_ = nhHopByHop ∨ nh_ = nhRouting ∨ nh_ = nhDestination ∨ nh_ = nhFragment ∨ nh_ = nhAuth
            · rw [v6_if_t k1, v6_if_t k1]
              by_cases hlt : b_.length < 2
              · rw [v6_if_t hlt, v6_if_t hlt]
              rw [v6_if_f hlt, v6_if_f hlt]
              by_cases hfit : extSize nh_ (byteAt b_ 1) ≤ b_.length
              · rw [v6_dif_t hfit, v6_dif_t hfit]
                have hpos : 0 < extSize nh_ (byteAt b_ 1) := by unfold extSize; split_ifs <;> omega
                rw [ih_ (b_.drop (extSize nh_ (byteAt b_ 1))) (by simp [List.length_drop]; omega)]
              · rw [v6_dif_f hfit, v6_dif_f hfit]
            · rw [v6_if_f k1, v6_if_f k1]
              unfold upperHeaderSize; rw [hup_eq]
          rw [hch]
        simp only [hcc]
    rw [v6_if_f c4, v6_if_f c4]
    by_cases c5 : nh = nhAuth
    · rw [v6_if_t c5, v6_if_t c5]
    rw [v6_if_f c5, v6_if_f c5]
    by_cases c6 : nh = 50
    · rw [v6_if_t c6, v6_if_t c6]
    rw [v6_if_f c6, v6_if_f c6]
    have hru : (nh = nhIcmpv6 ∨ (protocolConfig6 cfg').recognizesUpper nh = true) ↔
        (nh = nhIcmpv6 ∨ cfg2.recognizesUpper nh = true) := by
      simp only [protocolConfig6, cfg', cfg2, hostOf, RfcFormIpReading.ipHostOf, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, nhIcmpv6, nhAuth] at c5 c6 ⊢
      omega
    by_cases hr : nh = nhIcmpv6 ∨ cfg2.recognizesUpper nh = true
    · rw [v6_if_t (hru.mpr hr), v6_if_t hr]
    · have hr' : ¬ (nh = nhIcmpv6 ∨ (protocolConfig6 cfg').recognizesUpper nh = true) := fun h => hr (hru.mp h)
      rw [v6_if_f hr', v6_if_f hr]
  -- Run `walk_loop_field_unrec` on `hwalk`:
  unfold ipv6.walk at hwalk
  obtain ⟨nx0, hnx0, hnx0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
  change nx0.val = byteAt (wire p.val) 6 at hnx0v
  rw [hnx0, bind_ok, Ipv6Walk.k_header] at hwalk
  have h40_v : (40#usize : Usize).val = 40 := rfl
  have h6_v : (6#usize : Usize).val = 6 := rfl
  obtain ⟨g0, hg0, hg0_rel, hg0_next, hg0_end⟩ :=
    ok_of_spec (step_field_spec p bd nx0 40#usize 6#usize true hbd_le (by omega) (by omega) hbd_40 pr hpr58 cfg2 (fun _ => rfl) (fun _ => rfl))
  rw [hg0, bind_ok] at hwalk
  obtain ⟨⟨fld1, g1⟩, hloop, hloop_post⟩ := ok_of_spec (walk_loop_field_unrec p bd hbd_le hbd_40 pr hpr58 cfg2
    (fun _ => rfl) (fun _ => rfl) (bd.end.val - 40) g0 nx0 40#usize 6#usize true (by omega) (by omega) (by omega)
    (by omega) hg0_rel hg0_next hg0_end)
  rw [hloop, bind_ok] at hwalk
  change (match g1 with
    | ipv6.Step.Next _ _ _ => ok (core.result.Result.Err ipv6.Error.Truncated)
    | ipv6.Step.End tail => ok (core.result.Result.Ok (tail, fld1))
    | ipv6.Step.Refused error => ok (core.result.Result.Err error)) =
    ok (core.result.Result.Ok (h.tail, h.field)) at hwalk
  cases g1 with
  | Next _ _ _ => simp at hwalk
  | Refused _ => simp at hwalk
  | End t1 =>
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨ht1, hf1⟩ := hwalk
    subst hf1
    have hgt := hloop_post at_ (by rw [ht1, htail])
    refine ⟨by rw [← hbd_end]; exact hgt.1, ?_⟩
    have hres_cfg2 : (ipv6Walk cfg2 (wire p.val)).result = .error [.nextHeaderUnrecognized h.field.val] := by
      unfold ipv6Walk v6Payload
      rw [v6_if_f hno_mj]
      unfold v6NextHeader
      have hseg_eq : slice (wire p.val) 40 (v6PacketPayloadLength (wire p.val)) =
          Ipv6Walk.seg (wire p.val) 40 bd.end.val := by
        rw [Ipv6Walk.slice_seg, hbd_40, hbd_pay]
      rw [hseg_eq, ← hbd_pay, ← hbd_base, ← hnx0v]
      have hgt2 := hgt.2
      rw [h40_v, h6_v] at hgt2
      exact hgt2
    have hres_cfg' : (ipv6Walk (protocolConfig6 cfg') (wire p.val)).result = .error [.nextHeaderUnrecognized h.field.val] := by
      unfold ipv6Walk at hres_cfg2 ⊢
      simp only [hno_mj, ↓reduceIte] at hres_cfg2 ⊢
      rw [hwc_cfg'_eq]
      exact hres_cfg2
    unfold Ipv6HasError
    refine ⟨hcond.1, hcond.2.2, Or.inr ⟨hcond.2.1, Or.inr ⟨[.nextHeaderUnrecognized h.field.val], hres_cfg', List.mem_singleton_self _⟩⟩⟩

private theorem decode_walk_ok (p : Slice U8) (h : ipv6.Packet)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) :
    (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
    v6Version (wire p.val) = 6 ∧
    ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
       v6ValidJumboField (wire p.val) = none) ∧
    ∃ bd : ipv6.Bounds, bd.end = h.end ∧ bd.end.val ≤ p.length ∧
      bd.end.val = 40 + bd.payload.val ∧ bd.payload.val = v6PacketPayloadLength (wire p.val) ∧
      bd.base.val = v6PayloadLength (wire p.val) ∧
      ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd = ok (.Ok (h.tail, h.field)) := by
  have hspec := Ipv6Walk.ipv6_packet_decode p
  rw [hdec, WP.spec_ok] at hspec
  obtain ⟨m, hmean, _, _, _, _⟩ := hspec
  have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
      v6Version (wire p.val) = 6 := by
    unfold ipv6Meaning at hmean
    by_contra hc
    have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
    rw [v6_if_f hneg] at hmean; cases hmean
  have h40 : 40 ≤ p.length := by simpa [Slice.length] using hcond.1
  have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro hmj
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
        v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
        v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
    unfold ipv6Meaning ipv6Walk at hmean
    rw [v6_if_t hcond', v6_if_t hmj'] at hmean
    by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
        48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
    · rw [v6_if_t h48] at hmean; dsimp only at hmean
      cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
          true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
          (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
        (rw [hws] at hmean; cases hmean)
    · rw [v6_if_f h48] at hmean; cases hmean
  refine ⟨hcond.1, hcond.2.1, hcond.2.2, hno_mj, ?_⟩
  unfold ipv6.decode at hdec; rw [Ipv6Walk.k_header] at hdec
  have hn40 : ¬ Slice.len p < 40#usize := by scalar_tac
  simp only [hn40, ↓reduceIte] at hdec
  obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 0#usize (by scalar_tac))
  obtain ⟨ver, hver, hverv, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b0 4#i32 (by decide) (by decide))
  have hver6 : ver = 6#u8 := UScalar.eq_of_val_eq (by rw [hverv, Nat.shiftRight_eq_div_pow, hb0v]; exact hcond.2.2)
  obtain ⟨base16, hbase16, hbase16v⟩ := ok_of_spec (Ipv6Walk.be16_spec p 4#usize (by scalar_tac))
  obtain ⟨nh, hnh, hnhv⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
  have h48 : (40#usize : Usize) + 8#usize = ok 48#usize := by
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
    rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
  rw [hb0, bind_ok, hver, bind_ok, v6_if_f (by simp [hver6]), hbase16, bind_ok, lift, bind_ok,
    hnh, bind_ok, h48, bind_ok] at hdec
  set base : Usize := UScalar.cast .Usize base16
  have hbasev : base.val = v6PayloadLength (wire p.val) := by rw [U16.cast_Usize_val_eq, hbase16v]; rfl
  have htail_dec : (do
      let payload ← ipv6.payload_length p base
      let i13 := Slice.len p
      let i14 ← i13 - 40#usize
      if i14 < payload then ok (core.result.Result.Err ipv6.Error.Truncated)
      else if ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (payload <= ipv6.PAYLOAD_MAX)
        then do let e ← ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p; ok (core.result.Result.Err e)
        else do
          let i15 ← 40#usize + payload
          let r1 ← ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload, base }
          match r1 with
          | core.result.Result.Ok p1 =>
            let (tail, field) := p1
            let i16 ← ipv6.be128 p 8#usize
            let i17 ← ipv6.be128 p 24#usize
            ok (core.result.Result.Ok ({ «end» := i15, tail, field, source := i16, destination := i17 } : ipv6.Packet))
          | core.result.Result.Err error => ok (core.result.Result.Err error)) = ok (core.result.Result.Ok h) := by
    by_cases hcand : ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (Slice.len p >= 48#usize)
    · simp only [hcand, ↓reduceIte] at hdec
      have h41 : (40#usize : Usize) + 1#usize = ok 41#usize := by
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 1#usize) (by scalar_tac))
        rw [hv, show v = 41#usize from UScalar.eq_of_val_eq hvv]
      rw [h41, bind_ok] at hdec
      have hge48 : 48 ≤ p.length := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcand; scalar_tac
      obtain ⟨b41, hb41, _⟩ := ok_of_spec (Ipv6Walk.idx_spec p 41#usize (by scalar_tac))
      obtain ⟨x1, hx1, hx1v⟩ := ok_of_spec (UScalar.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b41) (by
        rw [U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
      obtain ⟨he, hhe, _⟩ := ok_of_spec (UScalar.add_spec (x := 48#usize) (y := x1) (by
        rw [hx1v, U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
      rw [hb41, bind_ok, lift, bind_ok, hx1, bind_ok, hhe, bind_ok] at hdec
      by_cases hle_e : Slice.len p >= he
      · simp only [hle_e, ↓reduceIte] at hdec
        have h42 : (40#usize : Usize) + 2#usize = ok 42#usize := by
          obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 2#usize) (by scalar_tac))
          rw [hv, show v = 42#usize from UScalar.eq_of_val_eq hvv]
        rw [h42, bind_ok] at hdec
        cases ho : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p 42#usize he ipv6.Carrier.HopByHop 0#usize with
        | ret res => rw [ho, bind_ok] at hdec; cases res with | Ok _ => exact hdec | Err _ => simp at hdec
        | vis _ _ => rw [ho] at hdec; simp at hdec
        | div => rw [ho] at hdec; simp at hdec
      · simp only [hle_e, ↓reduceIte] at hdec; exact hdec
    · simp only [hcand, ↓reduceIte] at hdec; exact hdec
  obtain ⟨pay, hpay, hpayv⟩ := ok_of_spec (Ipv6Walk.payload_length_spec p base h40 hbasev)
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len p) (y := 40#usize) (by scalar_tac))
  rw [hpay, bind_ok] at htail_dec; dsimp only at htail_dec; rw [hrem, bind_ok] at htail_dec
  have hnot_lt : ¬ rem < pay := fun hlt => by rw [v6_if_t hlt] at htail_dec; simp at htail_dec
  have hnot_mj : ¬ (((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (pay <= ipv6.PAYLOAD_MAX)) = true := by
    intro hmj; rw [v6_if_f hnot_lt, v6_if_t hmj] at htail_dec
    cases hmj_e : ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p with
    | ret _ => rw [hmj_e, bind_ok] at htail_dec; simp at htail_dec
    | vis _ _ => rw [hmj_e] at htail_dec; simp at htail_dec
    | div => rw [hmj_e] at htail_dec; simp at htail_dec
  rw [v6_if_f hnot_lt, v6_if_f hnot_mj] at htail_dec
  obtain ⟨i15, hi15, hi15v⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := pay) (by scalar_tac))
  rw [hi15, bind_ok] at htail_dec
  cases hw : ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload := pay, base := base } with
  | ret res =>
    rw [hw, bind_ok] at htail_dec
    cases res with
    | Err _ => simp at htail_dec
    | Ok tf =>
      rcases tf with ⟨t1, f1⟩
      obtain ⟨s128, hs128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 8#usize (by scalar_tac))
      obtain ⟨d128, hd128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 24#usize (by scalar_tac))
      change (do
        let i16 ← ipv6.be128 p 8#usize
        let i17 ← ipv6.be128 p 24#usize
        ok (core.result.Result.Ok ({ «end» := i15, tail := t1, field := f1, source := i16, destination := i17 } : ipv6.Packet))) =
        ok (core.result.Result.Ok h) at htail_dec
      rw [hs128, bind_ok, hd128, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at htail_dec
      subst htail_dec
      have h40_v : (40#usize : Usize).val = 40 := rfl
      have hplen_v : (Slice.len p).val = p.length := rfl
      rw [h40_v] at hi15v hremv; rw [hplen_v] at hremv
      have hpay_le : pay.val ≤ p.length - 40 := by
        by_contra hlt; exact hnot_lt (by show rem.val < pay.val; omega)
      exact ⟨{ «end» := i15, payload := pay, base := base }, rfl, by dsimp only; omega, by dsimp only; omega, hpayv, hbasev, hw⟩
  | vis _ _ => rw [hw] at htail_dec; simp at htail_dec
  | div => rw [hw] at htail_dec; simp at htail_dec

private theorem firstHeaderEnd_isSome_eq_chainComplete (cfg : HostConfig) (p : Bytes) (limit : Nat)
    (hfit : limit ≤ p.length)
    (hu : ∀ n, cfg.upperHeader n = if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0) :
    ∀ fuel nh pos, pos ≤ limit → limit - pos < fuel →
      (firstHeaderEnd cfg p limit fuel nh pos).isSome =
        chainComplete Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ f ih =>
    intro nh pos hle hf
    rw [firstHeaderEnd, chainComplete, chainHeaderSize.eq_def]
    have hsl : (Ipv6Walk.seg p pos limit).length = limit - pos := Ipv6Walk.seg_length p pos limit hfit
    have hsb : ∀ k, pos + k < limit → byteAt (Ipv6Walk.seg p pos limit) k = byteAt p (pos + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg p pos limit k hfit]; simp [hk]
    rw [v6_if_f (by omega : ¬ pos > limit)]
    by_cases h59 : nh = 59
    · have h59' : nh = nhNoNext := h59
      rw [v6_if_t h59, v6_if_t h59']; rfl
    · have h59' : nh ≠ nhNoNext := h59
      rw [v6_if_f h59, v6_if_f h59']
      by_cases hext : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51
      · have hext' : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := hext
        rw [v6_if_t hext, v6_if_t hext']
        by_cases hl2 : limit < pos + 2
        · have hl2' : (Ipv6Walk.seg p pos limit).length < 2 := by omega
          rw [v6_if_t (Or.inl (by omega : pos + 2 > limit)), v6_if_t hl2']
        · have hl2' : ¬ (Ipv6Walk.seg p pos limit).length < 2 := by omega
          have hb1 := hsb 1 (by omega)
          have hb0 := hsb 0 (by omega); simp only [Nat.add_zero] at hb0
          have hsz_eq : (if nh = 44 then 8 else if nh = 51 then 4 * (byteAt p (pos + 1) + 2) else 8 * (byteAt p (pos + 1) + 1)) =
              extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) := by
            rw [hb1]; unfold extSize nhFragment nhAuth; split_ifs <;> omega
          rw [v6_if_f hl2', hsz_eq]
          by_cases hfit_s : extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) ≤ (Ipv6Walk.seg p pos limit).length
          · have hn_ov : ¬ (pos + 2 > limit ∨ pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) > limit) := by omega
            rw [v6_if_f hn_ov]
            by_cases hah : nh = 51 ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)
            · have hah' : nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0) := hah
              rw [v6_if_t hah, v6_if_t hah']
            · have hah' : ¬ (nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)) := hah
              rw [v6_if_f hah, v6_if_f hah', v6_dif_t hfit_s, Option.isSome_map]
              have hpos_sz := extSize_pos nh (byteAt (Ipv6Walk.seg p pos limit) 1)
              have hdrop : (Ipv6Walk.seg p pos limit).drop (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) =
                  Ipv6Walk.seg p (pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) limit :=
                Ipv6Walk.seg_drop p pos limit (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1))
              rw [hdrop, hb0]
              exact ih (byteAt p pos) (pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1)) (by omega) (by omega)
          · have hov : pos + 2 > limit ∨ pos + extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) > limit := Or.inr (by omega)
            rw [v6_if_t hov]
            by_cases hah : nh = nhAuth ∧ (extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) < 12 ∨ extSize nh (byteAt (Ipv6Walk.seg p pos limit) 1) % 8 ≠ 0)
            · rw [v6_if_t hah]
            · rw [v6_if_f hah, v6_dif_f hfit_s]
      · have hext' : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := hext
        rw [v6_if_f hext, v6_if_f hext']
        have hseg_sl : slice p pos (limit - pos) = Ipv6Walk.seg p pos limit := by rw [Ipv6Walk.slice_seg]; congr 1; omega
        rw [hseg_sl]
        have hu_eq : upperHeaderSize (protocolConfig6 cfg) nh (Ipv6Walk.seg p pos limit) =
            upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) := by
          unfold upperHeaderSize protocolConfig6 Ipv6Walk.C
          split_ifs <;> simp_all [hu]
        rw [hu_eq]
        by_cases hle_u : upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ (Ipv6Walk.seg p pos limit).length
        · rw [v6_if_t (by omega : pos + upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ limit), v6_if_t hle_u]; rfl
        · rw [v6_if_f (by omega : ¬ pos + upperHeaderSize Ipv6Walk.C nh (Ipv6Walk.seg p pos limit) ≤ limit), v6_if_f hle_u]

private theorem frag_end_fragment_props (p : Slice U8) (bd : ipv6.Bounds) (a f at_f : Usize)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val)
    (hg : ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a f = ok (.End (.Fragment at_f))) :
    at_f = a ∧ bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧
    ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) ∧
    (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0) ∧
    (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 ∧
    (be16 (wire p.val) (a.val + 2) / 8 = 0 →
      byteAt (wire p.val) a.val ≠ nhHopByHop ∧
      chainComplete Ipv6Walk.C (byteAt (wire p.val) a.val) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) = true) := by
  unfold ipv6.fragment at hg
  rw [Ipv6Walk.k_pmax] at hg
  by_cases hp : bd.payload > 65535#usize
  · rw [v6_if_t hp] at hg; simp at hg
  rw [v6_if_f hp] at hg
  have hpl_le : bd.payload.val ≤ 65535 := by scalar_tac
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
  rw [hrem, bind_ok] at hg
  by_cases hlt8 : rem < 8#usize
  · rw [v6_if_t hlt8] at hg; simp at hg
  rw [v6_if_f hlt8] at hg
  have ha8 : a.val + 8 ≤ bd.end.val := by
    have : ¬ rem.val < 8 := by scalar_tac
    omega
  obtain ⟨nx, hnx, hnxv⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  obtain ⟨word, hword, hwordv⟩ := ok_of_spec (Ipv6Walk.be16_spec p i1 (by scalar_tac))
  rw [hi1v] at hwordv
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U16.div_spec (x := word) (y := 8#u16) (by decide))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U16.rem_spec (x := word) (y := 2#u16) (by decide))
  rw [hnx, bind_ok, hi1, bind_ok, hword, bind_ok, hi2, bind_ok, lift, bind_ok, hi3, bind_ok] at hg
  set offU : Usize := UScalar.cast .Usize i2
  have hoff_v : offU.val = be16 (wire p.val) (a.val + 2) / 8 := by
    rw [U16.cast_Usize_val_eq, hi2v, hwordv]; rfl
  have hm_v : i3.val = be16 (wire p.val) (a.val + 2) % 2 := by
    rw [hi3v, hwordv]; rfl
  by_cases h0hbh : ((offU = 0#usize) && (nx = ipv6.HOP_BY_HOP)) = true
  · rw [v6_if_t h0hbh] at hg; simp at hg
  rw [v6_if_f h0hbh] at hg
  by_cases hatom : ((offU = 0#usize) && (¬ (i3 = 1#u16))) = true
  · rw [v6_if_t hatom] at hg
    obtain ⟨a8, ha8_ok, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
    rw [ha8_ok, bind_ok] at hg; simp at hg
  rw [v6_if_f hatom] at hg
  have hnatom : ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) := by
    rintro ⟨ho0, hnm⟩; apply hatom; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UScalar.eq_of_val_eq (by rw [hoff_v]; exact ho0), fun e => hnm (by rw [← hm_v, e]; rfl)⟩
  obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (UScalar.sub_spec (x := rem) (y := 8#usize) (by scalar_tac))
  obtain ⟨b_m, hb_m, hb_mv⟩ := ok_of_spec (core.num.Usize.is_multiple_of.spec lenU 8#usize)
  rw [hlenU, bind_ok, hb_m, bind_ok] at hg
  by_cases hmis : ((i3 = 1#u16) && (¬ b_m)) = true
  · rw [v6_if_t hmis] at hg; simp at hg
  rw [v6_if_f hmis] at hg
  have hlen_v : lenU.val = bd.end.val - (a.val + 8) := by
    rw [hlenUv.1, hremv.1]; change (bd.end.val - a.val) - 8 = _; omega
  have halign : be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0 := by
    intro hm1
    have hi3_1 : i3 = 1#u16 := UScalar.eq_of_val_eq (by rw [hm_v, hm1]; rfl)
    have hbt : b_m = true := by
      cases hbm : b_m with
      | true => rfl
      | false => exfalso; apply hmis; simp [hi3_1, hbm]
    rw [hbt] at hb_mv
    have : 8 ∣ lenU.val := by simpa [Nat.dvd_iff_mod_eq_zero] using hb_mv.mp rfl
    omega
  obtain ⟨bef, hbef, hbefv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := ipv6.HEADER) (by rw [Ipv6Walk.k_header]; scalar_tac))
  have hbef_v : bef.val = a.val - 40 := by rw [hbefv.1, Ipv6Walk.k_header]; rfl
  have hoff_lt : offU.val < 8192 := by
    rw [hoff_v]; have : be16 (wire p.val) (a.val + 2) < 65536 := by unfold be16; exact IpLayerWire.beNat_lt _ _ 2
    omega
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := offU) (by clear * - hoff_lt; scalar_tac))
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := bef) (y := i4) (by clear * - hbef_v hpl_le hle hend hoff_lt hi4v; scalar_tac))
  obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := i5) (y := lenU) (by clear * - hbef_v hpl_le hle hend hoff_lt hi4v hi5v hlen_v; scalar_tac))
  rw [hbef, bind_ok, hi4, bind_ok, hi5, bind_ok, hi6, bind_ok] at hg
  by_cases htl : i6 > 65535#usize
  · rw [v6_if_t htl] at hg; simp at hg
  rw [v6_if_f htl] at hg
  have htot_le : (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 := by
    have : ¬ i6.val > 65535 := by scalar_tac
    have : i6.val = (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) := by
      rw [hi6v, hi5v, hi4v, hbef_v, hoff_v, hlen_v]; rfl
    omega
  obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
  have ha8_eq : a8.val = a.val + 8 := ha8v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.chain_complete_spec fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes Ipv6Walk.C Ipv6Walk.receiver_represents p nx a8 bd.end (by omega) hE (by scalar_tac))
  have hcc_eq : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p nx a8 bd.end = ok b1 := hb1
  rw [ha8_ok, bind_ok, hcc_eq, bind_ok] at hg
  by_cases hinc : ((offU = 0#usize) && (¬ b1)) = true
  · rw [v6_if_t hinc] at hg; simp at hg
  rw [v6_if_f hinc] at hg
  simp only [ok.injEq, ipv6.Step.End.injEq, ipv6.Tail.Fragment.injEq] at hg
  refine ⟨hg.symm, hpl_le, ha8, hnatom, halign, htot_le, fun ho0 => ?_⟩
  have hoff0 : offU = 0#usize := UScalar.eq_of_val_eq (by rw [hoff_v]; exact ho0)
  have hnh_ne0 : byteAt (wire p.val) a.val ≠ nhHopByHop := by
    intro h0; apply h0hbh; simp only [Bool.and_eq_true, decide_eq_true_eq]
    have hnxv' : nx.val = byteAt (wire p.val) a.val := hnxv
    exact ⟨hoff0, UScalar.eq_of_val_eq (by rw [hnxv', h0, Ipv6Walk.k_hbh]; rfl)⟩
  have hb1t : b1 = true := by
    cases hb1' : b1 with
    | true => rfl
    | false => exfalso; apply hinc; simp [hoff0, hb1']
  rw [hb1t, ha8_eq, hnxv] at hb1v
  exact ⟨hnh_ne0, hb1v.symm⟩

private theorem ah_never_next (p : Slice U8) (e a : Usize) (hE : e.val ≤ p.length) (hle : a.val ≤ e.val)
    (u : U8) (a' f' : Usize) (h : ipv6.ah p e a = ok (.Next u a' f')) : False := by
  unfold ipv6.ah at h
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := e) (y := a) hle)
  rw [hi, bind_ok] at h
  by_cases h12 : i < 12#usize
  · rw [v6_if_t h12] at h; simp at h
  rw [v6_if_f h12] at h
  have ha12 : a.val + 12 ≤ e.val := by
    have : ¬ i.val < 12 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1_eq : i1.val = a.val + 1 := hi1v
  obtain ⟨i2, hi2, _⟩ := ok_of_spec (Slice.index_usize_spec p i1 (by omega))
  obtain ⟨sz, hsz, _⟩ := ok_of_spec (Ipv6Walk.extsize_spec ipv6.AH i2)
  obtain ⟨bm, hbm, _⟩ := ok_of_spec (Ipv6Walk.ahmis_eq ipv6.AH sz)
  rw [hi1, bind_ok, hi2, bind_ok, hsz, bind_ok, hbm, bind_ok] at h
  by_cases hbm_t : bm = true
  · rw [v6_if_t hbm_t] at h; simp at h
  rw [v6_if_f hbm_t] at h
  by_cases hgt : sz > i
  · rw [v6_if_t hgt] at h; simp at h
  rw [v6_if_f hgt] at h
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 4#usize) (by scalar_tac))
  obtain ⟨i4, hi4, _⟩ := ok_of_spec (Ipv6Walk.be32_spec p i3 (by scalar_tac))
  rw [hi3, bind_ok, hi4, bind_ok] at h
  by_cases h0 : i4 = 0#u32 <;> simp [h0] at h

private theorem esp_never_next (p : Slice U8) (e a : Usize) (hE : e.val ≤ p.length) (hle : a.val ≤ e.val)
    (u : U8) (a' f' : Usize) (h : ipv6.esp p e a = ok (.Next u a' f')) : False := by
  unfold ipv6.esp at h
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := e) (y := a) hle)
  rw [hi, bind_ok] at h
  by_cases h8 : i < 8#usize
  · rw [v6_if_t h8] at h; simp at h
  rw [v6_if_f h8] at h
  have ha8 : a.val + 8 ≤ e.val := by
    have : ¬ i.val < 8 := by scalar_tac
    omega
  obtain ⟨i1, hi1, _⟩ := ok_of_spec (Ipv6Walk.be32_spec p a (by scalar_tac))
  rw [hi1, bind_ok] at h
  by_cases h0 : i1 = 0#u32 <;> simp [h0] at h

private theorem step_frag_next_atom_spec (p : Slice U8) (bd : ipv6.Bounds) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (n' : U8) (a' f' : Usize)
    (hlt : a.val < a'.val) (hle' : a'.val ≤ bd.end.val)
    (hg : ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a f = ok (.Next n' a' f')) :
    f' = a ∧ a.val < a'.val ∧ a'.val ≤ bd.end.val ∧
    ((44#u8 : U8).val = nhHopByHop ∨ (44#u8 : U8).val = nhDestination ∨ (44#u8 : U8).val = nhRouting ∨ (44#u8 : U8).val = nhFragment) ∧
    (∃ e_hd, (walkChain Ipv6Walk.C bd.payload.val (44#u8 : U8).val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts =
      e_hd :: (walkChain Ipv6Walk.C bd.payload.val n'.val f'.val false a'.val
        (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).exts) ∧
    chainUpperAt (44#u8 : U8).val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
      chainUpperAt n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) := by
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
  have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
    Ipv6Walk.seg_length _ _ _ hE'
  have hseg_b : ∀ k, a.val + k < bd.end.val → byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) k = byteAt (wire p.val) (a.val + k) :=
    fun k hk => by rw [Ipv6Walk.byteAt_seg _ _ _ _ hE']; simp [hk]
  obtain ⟨hf'eq, _⟩ := frag_next_field p bd a f fst hE hle Ipv6Walk.C n' a' f' hg
  have hf'_u : f' = a := UScalar.eq_of_val_eq hf'eq
  subst f'
  have hatom_vals : bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧ a'.val = a.val + 8 ∧
      n'.val = byteAt (wire p.val) a.val ∧
      be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1 ∧
      byteAt (wire p.val) a.val ≠ nhHopByHop := by
    unfold ipv6.fragment at hg; rw [Ipv6Walk.k_pmax] at hg
    by_cases hp : bd.payload > 65535#usize; · rw [v6_if_t hp] at hg; simp at hg
    rw [v6_if_f hp] at hg
    obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
    rw [hrem, bind_ok] at hg
    by_cases hlt8 : rem < 8#usize; · rw [v6_if_t hlt8] at hg; simp at hg
    rw [v6_if_f hlt8] at hg
    have ha8 : a.val + 8 ≤ bd.end.val := by
      have : ¬ rem.val < 8 := by scalar_tac
      omega
    obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
    obtain ⟨word, hword, hwordv⟩ := ok_of_spec (Ipv6Walk.be16_spec p i1 (by scalar_tac))
    rw [hi1v] at hwordv
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U16.div_spec (x := word) (y := 8#u16) (by decide))
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U16.rem_spec (x := word) (y := 2#u16) (by decide))
    rw [hnx1, bind_ok, hi1, bind_ok, hword, bind_ok, hi2, bind_ok, lift, bind_ok, hi3, bind_ok] at hg
    set offU : Usize := UScalar.cast .Usize i2
    have hoff_v : offU.val = be16 (wire p.val) (a.val + 2) / 8 := by
      rw [U16.cast_Usize_val_eq, hi2v, hwordv]; rfl
    have hm_v : i3.val = be16 (wire p.val) (a.val + 2) % 2 := by
      rw [hi3v, hwordv]; rfl
    by_cases h0hbh : ((offU = 0#usize) && (nx1 = ipv6.HOP_BY_HOP)) = true
    · rw [v6_if_t h0hbh] at hg; simp at hg
    rw [v6_if_f h0hbh] at hg
    by_cases hat : ((offU = 0#usize) && (¬ (i3 = 1#u16))) = true
    · rw [v6_if_t hat] at hg
      obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
      rw [ha8_ok, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hat
      have hnx1v' : nx1.val = byteAt (wire p.val) a.val := hnx1v
      refine ⟨by scalar_tac, ha8, by rw [← hg.2.1, ha8v]; rfl, by rw [← hg.1, hnx1v'],
        by rw [← hoff_v, hat.1]; rfl, fun h1 => hat.2 (UScalar.eq_of_val_eq (by rw [hm_v, h1]; rfl)),
        fun h0 => h0hbh (by
          have hnx_hbh : nx1 = ipv6.HOP_BY_HOP := UScalar.eq_of_val_eq (by rw [hnx1v', h0, Ipv6Walk.k_hbh]; rfl)
          simp [hat.1, hnx_hbh])⟩
    · rw [v6_if_f hat] at hg
      exfalso
      obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (UScalar.sub_spec (x := rem) (y := 8#usize) (by scalar_tac))
      obtain ⟨bm, hbm, _⟩ := ok_of_spec (core.num.Usize.is_multiple_of.spec lenU 8#usize)
      rw [hlenU, bind_ok, hbm, bind_ok] at hg
      split at hg; · simp at hg
      obtain ⟨bef, hbef, hbefv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := ipv6.HEADER) (by rw [Ipv6Walk.k_header]; scalar_tac))
      have hbef_v : bef.val = a.val - 40 := by rw [hbefv.1, Ipv6Walk.k_header]; rfl
      have hpl_le : bd.payload.val ≤ 65535 := by scalar_tac
      have hlen_v : lenU.val = bd.end.val - (a.val + 8) := by rw [hlenUv.1, hremv.1]; change (bd.end.val - a.val) - 8 = _; omega
      have hoff_lt : offU.val < 8192 := by rw [hoff_v]; have := IpLayerWire.beNat_lt (wire p.val) (a.val + 2) 2; unfold be16; omega
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := offU) (by clear * - hoff_lt; scalar_tac))
      obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := bef) (y := i4) (by clear * - hbef_v hle hend hpl_le hoff_lt hi4v; scalar_tac))
      obtain ⟨i6, hi6, _⟩ := ok_of_spec (Usize.add_spec (x := i5) (y := lenU) (by clear * - hbef_v hle hend hpl_le hoff_lt hi4v hi5v hlen_v; scalar_tac))
      rw [hbef, bind_ok, hi4, bind_ok, hi5, bind_ok, hi6, bind_ok] at hg
      split at hg; · simp at hg
      obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
      have ha8_eq : a8.val = a.val + 8 := ha8v
      obtain ⟨b1, hb1, _⟩ := ok_of_spec (Ipv6Walk.chain_complete_spec fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes Ipv6Walk.C Ipv6Walk.receiver_represents p nx1 a8 bd.end (by omega) hE (by scalar_tac))
      have hcc_eq : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p nx1 a8 bd.end = ok b1 := hb1
      rw [ha8_ok, bind_ok, hcc_eq, bind_ok] at hg; split at hg <;> simp at hg
  obtain ⟨hpl65, ha8, ha'eq, hn'eq, ho0, hnm, hnh0⟩ := hatom_vals
  have hbe2_s : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 = be16 (wire p.val) (a.val + 2) := by
    rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
  have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = n'.val := by
    rw [hseg_b 0 (by omega), Nat.add_zero, hn'eq]
  have hdrop8 : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop 8 = Ipv6Walk.seg (wire p.val) a'.val bd.end.val := by
    rw [Ipv6Walk.seg_drop, ha'eq]
  refine ⟨rfl, hlt, hle', Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
  · refine ⟨⟨a.val, .fragment 0 false (BitVec.ofNat 32 (be32 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 4)), n'.val⟩, ?_⟩
    rw [walkChain.eq_def]
    have h1 : (44#u8 : U8).val = nhFragment := rfl
    rw [h1, v6_if_f (by decide : ¬ nhFragment = nhNoNext),
      v6_if_f (fun h : nhFragment = nhHopByHop ∧ ¬ fst = true => by cases h.1),
      v6_if_f (by decide : ¬ (nhFragment = nhHopByHop ∨ nhFragment = nhDestination ∨ nhFragment = nhRouting)),
      v6_if_t rfl, v6_if_f (by omega : ¬ bd.payload.val > 65535),
      v6_dif_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 8),
      hbe2_s, hb0_s, v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ n'.val = nhHopByHop => hnh0 (hn'eq ▸ h.2)),
      v6_if_t ⟨ho0, hnm⟩, hdrop8, ← ha'eq]
    simp only [ho0, hnm, decide_false]
  · rw [chainUpperAt.eq_def]
    have h1 : (44#u8 : U8).val = nhFragment := rfl
    have hsz8 : extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = 8 := rfl
    have hbe2_0 : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 := by rw [hbe2_s]; exact ho0
    rw [h1, v6_if_f (by decide : ¬ (nhFragment = nhNoNext ∨ nhFragment = 50)),
      v6_if_t (by simp : nhFragment = nhHopByHop ∨ nhFragment = nhRouting ∨ nhFragment = nhDestination ∨ nhFragment = nhFragment ∨ nhFragment = nhAuth),
      v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
      v6_if_f (fun h : nhFragment = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0 => h.2 hbe2_0),
      v6_if_f (fun h : nhFragment = nhAuth ∧ (extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨ extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0) => by cases h.1),
      hsz8,
      v6_dif_t (by omega : 8 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length),
      hb0_s, hdrop8, ← ha'eq]

private theorem step_frag_next_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (n' : U8) (a' f' : Usize)
    (hg : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' f'))
    (hrel : Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val (.Next n' a' f')) :
    f' = a ∧ a.val < a'.val ∧ a'.val ≤ bd.end.val ∧
    (nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting ∨ nx.val = nhFragment) ∧
    (∃ e_hd, (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts =
      e_hd :: (walkChain Ipv6Walk.C bd.payload.val n'.val f'.val false a'.val
        (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).exts) ∧
    chainUpperAt nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
      chainUpperAt n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) := by
  · obtain ⟨hlt, hle', _, _⟩ := hrel
    have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
    have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
      Ipv6Walk.seg_length _ _ _ hE'
    have hseg_b : ∀ k, a.val + k < bd.end.val → byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) k = byteAt (wire p.val) (a.val + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg _ _ _ _ hE']; simp [hk]
    unfold ipv6.step at hg
    rw [Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
      Ipv6Walk.k_frag, Ipv6Walk.k_ah, Ipv6Walk.k_esp] at hg
    split at hg; · simp at hg
    split at hg; · simp at hg
    split at hg
    · rename_i hne59 hnh0f hcext
      have hcext_v : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hcext
        rcases hcext with (rfl | rfl) | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have h0f : ¬ (nx.val = nhHopByHop ∧ ¬ fst = true) := by
        rintro ⟨h0, hnf⟩; apply hnh0f
        have hnx0 : nx = 0#u8 := UScalar.eq_of_val_eq h0
        have hfstf : fst = false := Bool.eq_false_iff.mpr hnf
        simp [hnx0, hfstf]
      obtain ⟨hf'eq, _⟩ := ext_next_field p bd nx a f fst hE hle hcext_v h0f Ipv6Walk.C (fun _ => rfl) n' a' f' hg
      have hf'_u : f' = a := UScalar.eq_of_val_eq hf'eq
      subst f'
      -- Unfold `ipv6.extension` to get `a'.val = a.val + extSize nx.val (byteAt p (a.val + 1))` and `n'.val = byteAt p a.val`:
      have hnext_vals : a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val := by
        unfold ipv6.extension at hg
        obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
        rw [hrem, bind_ok] at hg
        by_cases hlt2 : rem < 2#usize; · rw [v6_if_t hlt2] at hg; simp at hg
        rw [v6_if_f hlt2] at hg
        have ha2 : a.val + 2 ≤ bd.end.val := by
          have : ¬ rem.val < 2 := by scalar_tac
          omega
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        have hi1_eq : i1.val = a.val + 1 := hi1v
        obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
        rw [hi1_eq] at hb1v
        obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
        obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
        rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg
        by_cases hgt_s : sz > rem; · rw [v6_if_t hgt_s] at hg; simp at hg
        rw [v6_if_f hgt_s] at hg
        have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
        have hsz_le : a.val + sz.val ≤ bd.end.val := by
          have : ¬ sz.val > rem.val := by scalar_tac
          omega
        obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
        obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
        by_cases h43 : nx = ipv6.ROUTING
        · rw [v6_if_t h43] at hg
          obtain ⟨i5, hi5, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 3#usize) (by scalar_tac))
          obtain ⟨b3, hb3, _⟩ := ok_of_spec (Ipv6Walk.idx_spec p i5 (by scalar_tac))
          rw [hi5, bind_ok, hb3, bind_ok] at hg
          by_cases hs0 : b3 != 0#u8
          · rw [v6_if_t hs0] at hg; obtain ⟨i7, hi7, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac)); rw [hi7, bind_ok] at hg; simp at hg
          · rw [v6_if_f hs0, hnx1, bind_ok, ha1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
            exact ⟨by rw [← hg.2.1, ha1v, hsz_val], by rw [← hg.1, hnx1v]; rfl⟩
        · rw [v6_if_f h43] at hg
          obtain ⟨i5, hi5, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
          rw [show (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) =
              ok (if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination) from by split_ifs <;> rfl,
              bind_ok, hi5, bind_ok, ha1, bind_ok] at hg
          cases ho : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 a1 (if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination) bd.base with
          | ret res =>
            rw [ho, bind_ok] at hg
            cases res with
            | Err _ => simp at hg
            | Ok _ =>
              rw [hnx1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
              exact ⟨by rw [← hg.2.1, ha1v, hsz_val], by rw [← hg.1, hnx1v]; rfl⟩
          | vis _ _ => rw [ho] at hg; simp at hg
          | div => rw [ho] at hg; simp at hg
      have hfit_s : 8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length := by
        rw [hseg_b 1 (by omega), hseglen]; omega
      have hdrop_s : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) =
          Ipv6Walk.seg (wire p.val) a'.val bd.end.val := by
        rw [Ipv6Walk.seg_drop, hseg_b 1 (by omega), ← hnext_vals.1]
      have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = n'.val := by
        rw [hseg_b 0 (by omega), Nat.add_zero, hnext_vals.2]
      refine ⟨rfl, hlt, hle', by rcases hcext_v with h | h | h <;> simp [h], ?_, ?_⟩
      · -- `walkChain` `.exts`:
        have h1 : nx.val ≠ nhNoNext := by rcases hcext_v with h | h | h <;> rw [h] <;> decide
        have h2 : ¬ (nx.val = nhHopByHop ∧ ¬ fst = true) := by
          intro ⟨h0, hnf⟩; apply hnh0f; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨UScalar.eq_of_val_eq h0, by cases fst <;> simp_all⟩
        have ha'_eq : a.val + (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = a'.val := by
          rw [hseg_b 1 (by omega)]; exact hnext_vals.1.symm
        by_cases h43 : nx.val = nhRouting
        · have hsl : ¬ byteAt (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2)) 1 ≠ 0 := by
            intro hsl
            unfold ipv6.extension at hg
            obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
            rw [hrem, bind_ok, v6_if_f (by show ¬ rem.val < 2; omega)] at hg
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
            have hi1_eq : i1.val = a.val + 1 := hi1v
            obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
            rw [hi1_eq] at hb1v
            obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
            obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
            have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
            rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok,
              v6_if_f (by show ¬ sz.val > rem.val; omega),
              v6_if_t (UScalar.eq_of_val_eq (by rw [h43, Ipv6Walk.k_routing]; rfl))] at hg
            obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 3#usize) (by scalar_tac))
            have hi5_eq : i5.val = a.val + 3 := hi5v
            obtain ⟨b3, hb3, hb3v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i5 (by omega))
            rw [hi5, bind_ok, hb3, bind_ok] at hg
            by_cases hb3z : b3 != 0#u8
            · rw [v6_if_t hb3z] at hg
              obtain ⟨i7, hi7, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac)); rw [hi7, bind_ok] at hg; simp at hg
            · have hb3_0 : b3.val = 0 := by simpa using hb3z
              have hsl0 : byteAt (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2)) 1 = 0 := by
                unfold slice byteAt
                rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 2 + 1 = 3 from rfl]
                change byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 3 = 0
                rw [hseg_b 3 (by omega), ← hi5_eq]
                exact (show byteAt (wire p.val) i5.val = b3.val from hb3v.symm).trans hb3_0
              exact hsl hsl0
          rw [walkChain.eq_def, v6_if_f h1, v6_if_f h2, v6_if_t hcext_v,
            v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
            v6_dif_t hfit_s]; dsimp only
          rw [hdrop_s, hb0_s, ha'_eq, v6_if_t h43, v6_if_f hsl]
          exact ⟨_, rfl⟩
        · have hws_none : (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop)) a.val bd.base.val (a.val + 2)
              (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2))).stop = none := by
            unfold ipv6.extension at hg
            obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle)
            rw [hrem, bind_ok, v6_if_f (by show ¬ rem.val < 2; omega)] at hg
            obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
            have hi1_eq : i1.val = a.val + 1 := hi1v
            obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
            rw [hi1_eq] at hb1v
            obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
            obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
            have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
            rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok,
              v6_if_f (by show ¬ sz.val > rem.val; omega),
              v6_if_f (fun e => h43 (by rw [e, Ipv6Walk.k_routing]; rfl))] at hg
            obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
            have hi5_eq : i5.val = a.val + 2 := hi5v
            obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
            rw [show (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) =
                ok (if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination) from by split_ifs <;> rfl,
                bind_ok, hi5, bind_ok, ha1, bind_ok] at hg
            obtain ⟨ro, hro, hro_spec⟩ := ok_of_spec (Ipv6Walk.options_loop_spec Ipv6Walk.receiver_represents p a1 bd.base (decide (nx.val = nhHopByHop)) a.val
              (by omega) (a1.val - i5.val) i5 (by omega) (by omega))
            have hopt_eq : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 a1 (if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination) bd.base = ok ro := by
              unfold ipv6.options
              by_cases h0 : nx = ipv6.HOP_BY_HOP
              · have h0v : nx.val = nhHopByHop := by rw [h0, Ipv6Walk.k_hbh]; rfl
                have hdec : decide (nx.val = nhHopByHop) = true := decide_eq_true h0v
                rw [hdec] at hro
                simp only [h0, ↓reduceIte, bind_ok]
                exact hro
              · have h0v : nx.val ≠ nhHopByHop := fun e => h0 (UScalar.eq_of_val_eq (by rw [e, Ipv6Walk.k_hbh]; rfl))
                have hdec : decide (nx.val = nhHopByHop) = false := decide_eq_false h0v
                rw [hdec] at hro
                simp only [h0, ↓reduceIte, bind_ok]
                exact hro
            rw [hopt_eq, bind_ok] at hg
            cases ro with
            | Err _ => simp at hg
            | Ok _ =>
              simp only [Ipv6Walk.OptRel] at hro_spec
              have hle_sz : a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ≤ bd.end.val := by omega
              have hseg_sl : Ipv6Walk.seg (wire p.val) i5.val a1.val =
                  slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2) := by
                rw [hseg_b 1 (by omega), hi5_eq, ha1v, hsz_val]
                unfold Ipv6Walk.seg slice
                rw [List.drop_drop, List.take_drop, List.take_take]
                congr 2; omega
              change (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop)) a.val bd.base.val i5.val
                (Ipv6Walk.seg (wire p.val) i5.val a1.val)).stop = none at hro_spec
              rw [hseg_sl, hi5_eq] at hro_spec; exact hro_spec
          rw [walkChain.eq_def, v6_if_f h1, v6_if_f h2, v6_if_t hcext_v,
            v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
            v6_dif_t hfit_s]; dsimp only
          rw [hdrop_s, hb0_s, ha'_eq, v6_if_f h43, hws_none]
          exact ⟨_, rfl⟩
      · -- `chainUpperAt`:
        rw [chainUpperAt.eq_def]
        have h1 : ¬ (nx.val = nhNoNext ∨ nx.val = 50) := by rcases hcext_v with h | h | h <;> rw [h] <;> decide
        have h2 : nx.val = nhHopByHop ∨ nx.val = nhRouting ∨ nx.val = nhDestination ∨ nx.val = nhFragment ∨ nx.val = nhAuth := by
          rcases hcext_v with h | h | h <;> simp [h]
        have hnf : ¬ (nx.val = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0) := by
          intro ⟨h, _⟩; rcases hcext_v with h0 | h0 | h0 <;> (rw [h0] at h; cases h)
        have hnah : ¬ (nx.val = nhAuth ∧ (extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨
            extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0)) := by
          intro ⟨h, _⟩; rcases hcext_v with h0 | h0 | h0 <;> (rw [h0] at h; cases h)
        have hsz_e : extSize nx.val (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) =
            8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 := by
          unfold extSize; rcases hcext_v with h | h | h <;> simp [h, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
        rw [v6_if_f h1, v6_if_t h2, v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
          v6_if_f hnf, v6_if_f hnah, hsz_e, v6_dif_t hfit_s, hb0_s, hdrop_s,
          show a.val + (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = a'.val by
            rw [hseg_b 1 (by omega)]; exact hnext_vals.1.symm]
    split at hg
    · rename_i hne59 hnh0f hnext_ext h44
      subst h44
      exact step_frag_next_atom_spec p bd a f fst hE h40 hle hend n' a' f' hlt hle' hg
    split at hg
    · exfalso; exact ah_never_next p bd.end a hE hle n' a' f' hg
    split at hg
    · exfalso; exact esp_never_next p bd.end a hE hle n' a' f' hg
    · simp at hg

private theorem step_frag_end_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (at_f : Usize)
    (hg : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.End (.Fragment at_f))) :
    nx.val = nhFragment ∧ at_f = a ∧ bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧
    ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) ∧
    (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0) ∧
    (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 ∧
    (be16 (wire p.val) (a.val + 2) / 8 = 0 →
      byteAt (wire p.val) a.val ≠ nhHopByHop ∧
      chainComplete Ipv6Walk.C (byteAt (wire p.val) a.val) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) = true ∧
      (∃ e ∈ (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
          (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts, ∃ i, e.ext = .fragment 0 true i) ∧
      chainUpperAt nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
        chainUpperAt (byteAt (wire p.val) a.val) (a.val + 8) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val)) := by
  have hE' : bd.end.val ≤ (wire p.val).length := by rw [wire_length]; exact hE
  have hseglen : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length = bd.end.val - a.val :=
    Ipv6Walk.seg_length _ _ _ hE'
  have hseg_b : ∀ k, a.val + k < bd.end.val → byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) k = byteAt (wire p.val) (a.val + k) :=
    fun k hk => by rw [Ipv6Walk.byteAt_seg _ _ _ _ hE']; simp [hk]
  unfold ipv6.step at hg
  rw [Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
    Ipv6Walk.k_frag, Ipv6Walk.k_ah, Ipv6Walk.k_esp] at hg
  split at hg; · simp at hg
  split at hg; · simp at hg
  split at hg; · exact absurd hg (ext_never_end p bd nx a f _)
  split at hg
  · rename_i _ _ _ h44
    subst h44
    obtain ⟨hat_eq, hpl65, ha8, hnatom, halign, htot, hzero⟩ :=
      frag_end_fragment_props p bd a f at_f hE h40 hle hend hg
    subst at_f
    refine ⟨rfl, rfl, hpl65, ha8, hnatom, halign, htot, fun ho0 => ?_⟩
    obtain ⟨hnh0, hcc⟩ := hzero ho0
    have hm1 : be16 (wire p.val) (a.val + 2) % 2 = 1 := by by_contra h; exact hnatom ⟨ho0, h⟩
    have hbe2_s : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 = be16 (wire p.val) (a.val + 2) := by
      rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
    have hb0_s : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = byteAt (wire p.val) a.val := by
      rw [hseg_b 0 (by omega), Nat.add_zero]
    have hdrop8 : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop 8 = Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val :=
      Ipv6Walk.seg_drop (wire p.val) a.val bd.end.val 8
    refine ⟨hnh0, hcc, ?_, ?_⟩
    · rw [walkChain.eq_def]
      have herrs_nil :
          ((if be16 (wire p.val) (a.val + 2) % 2 = 1 ∧ ((Ipv6Walk.seg (wire p.val) a.val bd.end.val).length - 8) % 8 ≠ 0
            then [Ipv6Error.fragmentMisaligned] else []) ++
           (if (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + ((Ipv6Walk.seg (wire p.val) a.val bd.end.val).length - 8) > 65535
            then [Ipv6Error.fragmentTooLong (a.val + 2)] else [])) = [] := by
        have h1 := halign hm1
        simp [hseglen, show bd.end.val - a.val - 8 = bd.end.val - (a.val + 8) by omega, h1, show ¬ (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) > 65535 by omega]
      have h1 : (44#u8 : U8).val = nhFragment := rfl
      rw [h1, v6_if_f (by decide : ¬ nhFragment = nhNoNext),
        v6_if_f (fun h : nhFragment = nhHopByHop ∧ ¬ fst = true => by cases h.1),
        v6_if_f (by decide : ¬ (nhFragment = nhHopByHop ∨ nhFragment = nhDestination ∨ nhFragment = nhRouting)),
        v6_if_t rfl, v6_if_f (by omega : ¬ bd.payload.val > 65535),
        v6_dif_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 8),
        hbe2_s, hb0_s,
        v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ byteAt (wire p.val) a.val = nhHopByHop => hnh0 h.2),
        v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1 => h.2 hm1)]; dsimp only
      rw [herrs_nil]; simp only [↓reduceIte, ho0, hm1]
      exact ⟨_, List.mem_singleton_self _, _, rfl⟩
    · rw [chainUpperAt.eq_def]
      have h1 : (44#u8 : U8).val = nhFragment := rfl
      have hsz8 : extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) = 8 := rfl
      have hbe2_0 : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 := by rw [hbe2_s]; exact ho0
      rw [h1, v6_if_f (by decide : ¬ (nhFragment = nhNoNext ∨ nhFragment = 50)),
        v6_if_t (by simp : nhFragment = nhHopByHop ∨ nhFragment = nhRouting ∨ nhFragment = nhDestination ∨ nhFragment = nhFragment ∨ nhFragment = nhAuth),
        v6_if_f (by omega : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2),
        v6_if_f (fun h : nhFragment = nhFragment ∧ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 ≠ 0 => h.2 hbe2_0),
        v6_if_f (fun h : nhFragment = nhAuth ∧ (extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) < 12 ∨ extSize nhFragment (byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1) % 8 ≠ 0) => by cases h.1),
        hsz8,
        v6_dif_t (by omega : 8 ≤ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length),
        hb0_s, hdrop8]
  split at hg
  · exfalso
    have hah := Ipv6Walk.ah_spec (cfg := Ipv6Walk.C) p bd a f.val fst hE hle
    rw [hg, WP.spec_ok] at hah
    simp only [Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] at hah
    rw [walkChain.eq_def] at hah
    simp [nhAuth, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment] at hah
    split at hah <;> simp at hah
  split at hg
  · exfalso
    have hesp := Ipv6Walk.esp_spec (cfg := Ipv6Walk.C) p bd a f.val fst hE hle
    rw [hg, WP.spec_ok] at hesp
    simp only [Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] at hesp
    rw [walkChain.eq_def] at hesp
    simp [nhAuth, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment] at hesp
    split at hesp <;> simp at hesp
  · simp at hg

private theorem step_frag_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst ⦃ g =>
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val g ∧
      (∀ n' a' f', g = .Next n' a' f' →
        f' = a ∧ a.val < a'.val ∧ a'.val ≤ bd.end.val ∧
        (nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting ∨ nx.val = nhFragment) ∧
        (∃ e_hd, (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
            (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts =
          e_hd :: (walkChain Ipv6Walk.C bd.payload.val n'.val f'.val false a'.val
            (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).exts) ∧
        chainUpperAt nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
          chainUpperAt n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val)) ∧
      (∀ at_f, g = .End (.Fragment at_f) →
        nx.val = nhFragment ∧ at_f = a ∧ bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧
        ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) ∧
        (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0) ∧
        (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 ∧
        (be16 (wire p.val) (a.val + 2) / 8 = 0 →
          byteAt (wire p.val) a.val ≠ nhHopByHop ∧
          chainComplete Ipv6Walk.C (byteAt (wire p.val) a.val) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) = true ∧
          (∃ e ∈ (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
              (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts, ∃ i, e.ext = .fragment 0 true i) ∧
          chainUpperAt nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
            chainUpperAt (byteAt (wire p.val) a.val) (a.val + 8) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val))) ⦄ := by
  obtain ⟨g, hg, hrel⟩ := ok_of_spec (Ipv6Walk.step_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p bd nx a f fst hE h40 hle hend)
  rw [hg, WP.spec_ok]
  exact ⟨hrel,
    fun n' a' f' h => step_frag_next_spec p bd nx a f fst hE h40 hle hend n' a' f' (h ▸ hg) (h ▸ hrel),
    fun at_f h => step_frag_end_spec p bd nx a f fst hE h40 hle hend at_f (h ▸ hg)⟩

private theorem walk_loop_frag_props (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ∀ n (going : ipv6.Step) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - a.val ≤ n → 40 ≤ a.val → a.val ≤ bd.end.val →
      (f.val = 6 ∨ (40 ≤ f.val ∧ f.val < a.val)) →
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val going →
      (∀ n' a' f', going = .Next n' a' f' →
        f' = a ∧ a.val < a'.val ∧ a'.val ≤ bd.end.val ∧
        (nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting ∨ nx.val = nhFragment) ∧
        (∃ e_hd, (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
            (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts =
          e_hd :: (walkChain Ipv6Walk.C bd.payload.val n'.val f'.val false a'.val
            (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).exts) ∧
        chainUpperAt nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
          chainUpperAt n'.val a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val)) →
      (∀ at_f, going = .End (.Fragment at_f) →
        nx.val = nhFragment ∧ at_f = a ∧ bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧
        ¬ (be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (a.val + 2) % 2 = 1) ∧
        (be16 (wire p.val) (a.val + 2) % 2 = 1 → (bd.end.val - (a.val + 8)) % 8 = 0) ∧
        (a.val - 40) + 8 * (be16 (wire p.val) (a.val + 2) / 8) + (bd.end.val - (a.val + 8)) ≤ 65535 ∧
        (be16 (wire p.val) (a.val + 2) / 8 = 0 →
          byteAt (wire p.val) a.val ≠ nhHopByHop ∧
          chainComplete Ipv6Walk.C (byteAt (wire p.val) a.val) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val) = true ∧
          (∃ e ∈ (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
              (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts, ∃ i, e.ext = .fragment 0 true i) ∧
          chainUpperAt nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
            chainUpperAt (byteAt (wire p.val) a.val) (a.val + 8) (Ipv6Walk.seg (wire p.val) (a.val + 8) bd.end.val))) →
      ipv6.walk_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes going p bd nx a f fst ⦃ r =>
        ∀ at_f, r.2 = .End (.Fragment at_f) →
          40 ≤ at_f.val ∧ at_f.val + 8 ≤ bd.end.val ∧
          (r.1.val = 6 ∨ (40 ≤ r.1.val ∧ r.1.val < at_f.val)) ∧
          bd.payload.val ≤ 65535 ∧
          ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ ¬ be16 (wire p.val) (at_f.val + 2) % 2 = 1) ∧
          (be16 (wire p.val) (at_f.val + 2) % 2 = 1 → (bd.end.val - (at_f.val + 8)) % 8 = 0) ∧
          (at_f.val - 40) + 8 * (be16 (wire p.val) (at_f.val + 2) / 8) + (bd.end.val - (at_f.val + 8)) ≤ 65535 ∧
          (be16 (wire p.val) (at_f.val + 2) / 8 = 0 →
            chainComplete Ipv6Walk.C (byteAt (wire p.val) at_f.val) (Ipv6Walk.seg (wire p.val) (at_f.val + 8) bd.end.val) = true ∧
            (∃ e ∈ (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
                (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).exts, ∃ i, e.ext = .fragment 0 true i) ∧
            chainUpperAt nx.val a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) =
              chainUpperAt (byteAt (wire p.val) at_f.val) (at_f.val + 8) (Ipv6Walk.seg (wire p.val) (at_f.val + 8) bd.end.val)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nx a f fst hn h40 hle hf hrel _ hend_f
    cases going with
    | Next _ _ _ => simp only [Ipv6Walk.StepRel] at hrel; omega
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]; intro at_f ht; injection ht with ht; subst ht
      obtain ⟨_, rfl, hpl, ha8, hna, hal, htot, hz⟩ := hend_f at_f rfl
      exact ⟨h40, ha8, hf, hpl, hna, hal, htot, fun ho0 => let ⟨_, hcc, hex, hcu⟩ := hz ho0; ⟨hcc, hex, hcu⟩⟩
  | succ n ih =>
    intro going nx a f fst hn h40 hle hf hrel hnext hend_f
    cases going with
    | Next n' a' f' =>
      obtain ⟨hf'_eq, hlt, hle', _, ⟨ehd, hexts⟩, hcu_eq⟩ := hnext n' a' f' rfl
      subst f'
      rw [ipv6.walk_loop]
      obtain ⟨g, hg, hgrel, hgnext, hgend⟩ := ok_of_spec (step_frag_spec p bd n' a' a false hE (by omega) hle' hend)
      rw [hg, bind_ok]
      have hrec := ih g n' a' a false (by omega) (by omega) hle' (Or.inr ⟨h40, hlt⟩) hgrel hgnext hgend
      apply WP.spec_mono hrec
      intro r hr at_f hat
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr at_f hat
      refine ⟨h1, h2, h3, h4, h5, h6, h7, fun ho0 => ?_⟩
      obtain ⟨hcc, ⟨e, he, hi⟩, hcu⟩ := h8 ho0
      exact ⟨hcc, ⟨e, by rw [hexts]; exact List.mem_cons_of_mem _ he, hi⟩, hcu_eq.trans hcu⟩
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]; intro at_f ht; injection ht with ht; subst ht
      obtain ⟨_, rfl, hpl, ha8, hna, hal, htot, hz⟩ := hend_f at_f rfl
      exact ⟨h40, ha8, hf, hpl, hna, hal, htot, fun ho0 => let ⟨_, hcc, hex, hcu⟩ := hz ho0; ⟨hcc, hex, hcu⟩⟩

private theorem walk_match_frag_hbh (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val))
    (nx n' : U8) (a a' f : Usize) (fst : Bool)
    (hle' : a.val ≤ bd.end.val) (h0' : nx.val = 0) (hfst_t : fst = true)
    (hg_is : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' a)) :
    a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val ∧
    options (hostOf c e4 e6 g4 g6) (wire p.val) (multicast6 (destination6 (wire p.val))) true
      (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) = .ok := by
  unfold ipv6.step ipv6.extension at hg_is
  have hx0 : nx = 0#u8 := UScalar.eq_of_val_eq h0'
  simp only [hx0, hfst_t, Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
    show ¬ (0#u8 : U8) = 59#u8 from (by decide), show ¬ (0#u8 : U8) = 43#u8 from (by decide),
    Bool.not_true, Bool.and_false, Bool.false_eq_true, decide_true, Bool.true_or, ↓reduceIte] at hg_is
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle')
  rw [hrem, bind_ok] at hg_is
  by_cases hlt2 : rem < 2#usize; · rw [v6_if_t hlt2] at hg_is; simp at hg_is
  rw [v6_if_f hlt2] at hg_is
  have ha2 : a.val + 2 ≤ bd.end.val := by
    have : ¬ rem.val < 2 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1_eq : i1.val = a.val + 1 := hi1v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
  rw [hi1_eq] at hb1v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg_is
  by_cases hgt_s : sz > rem; · rw [v6_if_t hgt_s] at hg_is; simp at hg_is
  rw [v6_if_f hgt_s] at hg_is
  have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
  have hsz_le : a.val + sz.val ≤ bd.end.val := by
    have : ¬ sz.val > rem.val := by scalar_tac
    omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  have hi5_eq : i5.val = a.val + 2 := hi5v
  obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
  rw [bind_ok, hi5, bind_ok, ha1, bind_ok] at hg_is
  obtain ⟨ro, hro, hro_spec⟩ := ok_of_spec (Ipv6Walk.options_loop_spec Ipv6Walk.receiver_represents p a1 bd.base true a.val
    (by omega) (a1.val - i5.val) i5 (by omega) (by omega))
  have hopt_eq : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 a1 ipv6.Carrier.HopByHop bd.base = ok ro := by unfold ipv6.options; simp only [bind_ok]; exact hro
  rw [hopt_eq, bind_ok] at hg_is
  cases ro with
  | Err _ => simp at hg_is
  | Ok _ =>
    obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hg_is
    rw [hnx1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg_is
    simp only [Ipv6Walk.OptRel] at hro_spec
    have hstop_none : (walkOptions Ipv6Walk.C true a.val bd.base.val (a.val + 2)
        (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))))).stop = none := by
      rw [← hi5_eq, ← hsz_val, ← ha1v]; exact hro_spec
    refine ⟨by rw [← hg_is.2.1, ha1v, hsz_val], by rw [← hg_is.1, hnx1v]; rfl, ?_⟩
    exact (walkOptions_ok_iff_options_ok c e4 e6 g4 g6 (wire p.val) (multicast6 (destination6 (wire p.val)))
      true a.val bd.base.val hbd_base (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2)
      (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) (by rw [wire_length]; show _ ≤ p.length; omega) (by omega) (by omega)).mp hstop_none

private theorem walk_match_frag_dest (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val))
    (nx n' : U8) (a a' f : Usize) (fst : Bool)
    (hle' : a.val ≤ bd.end.val) (h60' : nx.val = 60)
    (hg_is : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' a)) :
    a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val ∧
    options (hostOf c e4 e6 g4 g6) (wire p.val) (multicast6 (destination6 (wire p.val))) false
      (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) = .ok := by
  unfold ipv6.step ipv6.extension at hg_is
  have hx60 : nx = 60#u8 := UScalar.eq_of_val_eq h60'
  simp only [hx60, Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
    show ¬ (60#u8 : U8) = 59#u8 from (by decide), show ¬ (60#u8 : U8) = 0#u8 from (by decide),
    show ¬ (60#u8 : U8) = 43#u8 from (by decide),
    Bool.false_and, Bool.false_eq_true, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte] at hg_is
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle')
  rw [hrem, bind_ok] at hg_is
  by_cases hlt2 : rem < 2#usize; · rw [v6_if_t hlt2] at hg_is; simp at hg_is
  rw [v6_if_f hlt2] at hg_is
  have ha2 : a.val + 2 ≤ bd.end.val := by
    have : ¬ rem.val < 2 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1_eq : i1.val = a.val + 1 := hi1v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
  rw [hi1_eq] at hb1v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg_is
  by_cases hgt_s : sz > rem; · rw [v6_if_t hgt_s] at hg_is; simp at hg_is
  rw [v6_if_f hgt_s] at hg_is
  have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
  have hsz_le : a.val + sz.val ≤ bd.end.val := by
    have : ¬ sz.val > rem.val := by scalar_tac
    omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  have hi5_eq : i5.val = a.val + 2 := hi5v
  obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
  rw [bind_ok, hi5, bind_ok, ha1, bind_ok] at hg_is
  obtain ⟨ro, hro, hro_spec⟩ := ok_of_spec (Ipv6Walk.options_loop_spec Ipv6Walk.receiver_represents p a1 bd.base false a.val
    (by omega) (a1.val - i5.val) i5 (by omega) (by omega))
  have hopt_eq : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 a1 ipv6.Carrier.Destination bd.base = ok ro := by unfold ipv6.options; simp only [bind_ok]; exact hro
  rw [hopt_eq, bind_ok] at hg_is
  cases ro with
  | Err _ => simp at hg_is
  | Ok _ =>
    obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    simp only [decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg_is
    rw [hnx1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg_is
    simp only [Ipv6Walk.OptRel] at hro_spec
    have hstop_none : (walkOptions Ipv6Walk.C false a.val bd.base.val (a.val + 2)
        (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))))).stop = none := by
      rw [← hi5_eq, ← hsz_val, ← ha1v]; exact hro_spec
    refine ⟨by rw [← hg_is.2.1, ha1v, hsz_val], by rw [← hg_is.1, hnx1v]; rfl, ?_⟩
    exact (walkOptions_ok_iff_options_ok c e4 e6 g4 g6 (wire p.val) (multicast6 (destination6 (wire p.val)))
      false a.val bd.base.val hbd_base (8 + 8 * byteAt (wire p.val) (a.val + 1) - 2) (a.val + 2)
      (a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))) (by rw [wire_length]; show _ ≤ p.length; omega) (by omega) (by omega)).mp hstop_none

private theorem walk_match_frag_rt (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (nx n' : U8) (a a' f : Usize) (fst : Bool)
    (hle' : a.val ≤ bd.end.val) (h43' : nx.val = 43)
    (hg_is : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' a)) :
    a'.val = a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1)) ∧ n'.val = byteAt (wire p.val) a.val ∧
    byteAt (wire p.val) (a.val + 3) = 0 := by
  unfold ipv6.step ipv6.extension at hg_is
  have hx43 : nx = 43#u8 := UScalar.eq_of_val_eq h43'
  simp only [hx43, Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
    show ¬ (43#u8 : U8) = 59#u8 from (by decide), show ¬ (43#u8 : U8) = 0#u8 from (by decide),
    Bool.false_and, Bool.false_eq_true, decide_true, Bool.or_true, ↓reduceIte] at hg_is
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle')
  rw [hrem, bind_ok] at hg_is
  by_cases hlt2 : rem < 2#usize; · rw [v6_if_t hlt2] at hg_is; simp at hg_is
  rw [v6_if_f hlt2] at hg_is
  have ha2 : a.val + 2 ≤ bd.end.val := by
    have : ¬ rem.val < 2 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1_eq : i1.val = a.val + 1 := hi1v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
  rw [hi1_eq] at hb1v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  obtain ⟨sz, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by rw [hi4v, U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg_is
  by_cases hgt_s : sz > rem; · rw [v6_if_t hgt_s] at hg_is; simp at hg_is
  rw [v6_if_f hgt_s] at hg_is
  have hsz_val : sz.val = 8 + 8 * byteAt (wire p.val) (a.val + 1) := by rw [hszv, hi4v, U8.cast_Usize_val_eq, hb1v]; rfl
  have hsz_le : a.val + sz.val ≤ bd.end.val := by
    have : ¬ sz.val > rem.val := by scalar_tac
    omega
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 3#usize) (by scalar_tac))
  have hi5_eq : i5.val = a.val + 3 := hi5v
  obtain ⟨b3, hb3, hb3v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i5 (by omega))
  rw [hi5, bind_ok, hb3, bind_ok] at hg_is
  by_cases hb3z : b3 != 0#u8
  · rw [v6_if_t hb3z] at hg_is; obtain ⟨i7, hi7, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac)); rw [hi7, bind_ok] at hg_is; simp at hg_is
  · rw [v6_if_f hb3z] at hg_is
    obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := sz) (by scalar_tac))
    simp only [decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hg_is
    rw [hnx1, bind_ok, ha1, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg_is
    exact ⟨by rw [← hg_is.2.1, ha1v, hsz_val], by rw [← hg_is.1, hnx1v]; rfl,
      (show byteAt (wire p.val) (a.val + 3) = b3.val from by rw [← hi5_eq]; exact hb3v.symm).trans (by simpa using hb3z)⟩

private theorem walk_match_frag_atom (p : Slice U8) (bd : ipv6.Bounds) (hbd_le : bd.end.val ≤ p.length)
    (hbd_40 : bd.end.val = 40 + bd.payload.val)
    (nx n' : U8) (a a' f : Usize) (fst : Bool)
    (h40a' : 40 ≤ a.val) (hle' : a.val ≤ bd.end.val) (h44' : nx.val = 44)
    (hg_is : ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok (.Next n' a' a)) :
    bd.payload.val ≤ 65535 ∧ a.val + 8 ≤ bd.end.val ∧ a'.val = a.val + 8 ∧
    n'.val = byteAt (wire p.val) a.val ∧
    be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ be16 (wire p.val) (a.val + 2) % 2 = 0 ∧
    byteAt (wire p.val) a.val ≠ 0 := by
  have hx44 : nx = 44#u8 := UScalar.eq_of_val_eq h44'
  have hg_frag : ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a f = ok (.Next n' a' a) := by
    unfold ipv6.step at hg_is
    rw [hx44, Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing, Ipv6Walk.k_frag] at hg_is
    rw [v6_if_f (by decide : ¬ (44#u8 : U8) = 59#u8),
      v6_if_f (by simp : ¬ ((decide ((44#u8 : U8) = 0#u8) && decide (¬ fst = true)) = true)),
      v6_if_f (by decide : ¬ (((decide ((44#u8 : U8) = 0#u8) || decide ((44#u8 : U8) = 60#u8)) || decide ((44#u8 : U8) = 43#u8)) = true)),
      v6_if_t rfl] at hg_is
    exact hg_is
  unfold ipv6.fragment at hg_frag; rw [Ipv6Walk.k_pmax] at hg_frag
  by_cases hp : bd.payload > 65535#usize; · rw [v6_if_t hp] at hg_frag; simp at hg_frag
  rw [v6_if_f hp] at hg_frag
  have hpl_le : bd.payload.val ≤ 65535 := by scalar_tac
  obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := bd.end) (y := a) hle')
  rw [hrem, bind_ok] at hg_frag
  by_cases hlt8 : rem < 8#usize; · rw [v6_if_t hlt8] at hg_frag; simp at hg_frag
  rw [v6_if_f hlt8] at hg_frag
  have ha8 : a.val + 8 ≤ bd.end.val := by
    have : ¬ rem.val < 8 := by scalar_tac
    omega
  obtain ⟨nx1, hnx1, hnx1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  obtain ⟨word, hword, hwordv⟩ := ok_of_spec (Ipv6Walk.be16_spec p i1 (by scalar_tac))
  rw [hi1v] at hwordv
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U16.div_spec (x := word) (y := 8#u16) (by decide))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U16.rem_spec (x := word) (y := 2#u16) (by decide))
  rw [hnx1, bind_ok, hi1, bind_ok, hword, bind_ok, hi2, bind_ok, lift, bind_ok, hi3, bind_ok] at hg_frag
  set offU : Usize := UScalar.cast .Usize i2
  have hoff_v : offU.val = be16 (wire p.val) (a.val + 2) / 8 := by
    rw [U16.cast_Usize_val_eq, hi2v, hwordv]; rfl
  have hm_v : i3.val = be16 (wire p.val) (a.val + 2) % 2 := by
    rw [hi3v, hwordv]; rfl
  by_cases h0hbh : ((offU = 0#usize) && (nx1 = ipv6.HOP_BY_HOP)) = true
  · rw [v6_if_t h0hbh] at hg_frag; simp at hg_frag
  rw [v6_if_f h0hbh] at hg_frag
  by_cases hat : ((offU = 0#usize) && (¬ (i3 = 1#u16))) = true
  · rw [v6_if_t hat] at hg_frag
    obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
    rw [ha8_ok, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg_frag
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hat
    have hne1 : be16 (wire p.val) (a.val + 2) % 2 ≠ 1 := fun h1 => hat.2 (UScalar.eq_of_val_eq (by rw [hm_v, h1]; rfl))
    have hnx1v' : nx1.val = byteAt (wire p.val) a.val := hnx1v
    refine ⟨hpl_le, ha8, by rw [← hg_frag.2.1, ha8v]; rfl, by rw [← hg_frag.1, hnx1v'],
      by rw [← hoff_v, hat.1]; rfl, by omega,
      fun h0 => h0hbh (by
        have hnx_hbh : nx1 = ipv6.HOP_BY_HOP := UScalar.eq_of_val_eq (by rw [hnx1v', h0, Ipv6Walk.k_hbh]; rfl)
        simp [hat.1, hnx_hbh])⟩
  · rw [v6_if_f hat] at hg_frag
    exfalso
    obtain ⟨lenU, hlenU, hlenUv⟩ := ok_of_spec (UScalar.sub_spec (x := rem) (y := 8#usize) (by scalar_tac))
    obtain ⟨bm, hbm, _⟩ := ok_of_spec (core.num.Usize.is_multiple_of.spec lenU 8#usize)
    rw [hlenU, bind_ok, hbm, bind_ok] at hg_frag; split at hg_frag; · simp at hg_frag
    obtain ⟨bef, hbef, hbefv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := ipv6.HEADER) (by rw [Ipv6Walk.k_header]; scalar_tac))
    have hbef_v : bef.val = a.val - 40 := by rw [hbefv.1, Ipv6Walk.k_header]; rfl
    have hlen_v : lenU.val = bd.end.val - (a.val + 8) := by rw [hlenUv.1, hremv.1]; change (bd.end.val - a.val) - 8 = _; omega
    have hoff_lt : offU.val < 8192 := by rw [hoff_v]; have := IpLayerWire.beNat_lt (wire p.val) (a.val + 2) 2; unfold be16; omega
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := offU) (by clear * - hoff_lt; scalar_tac))
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := bef) (y := i4) (by clear * - hbef_v hle' hbd_40 hpl_le hoff_lt hi4v; scalar_tac))
    obtain ⟨i6, hi6, _⟩ := ok_of_spec (Usize.add_spec (x := i5) (y := lenU) (by clear * - hbef_v hle' hbd_40 hpl_le hoff_lt hi4v hi5v hlen_v; scalar_tac))
    rw [hbef, bind_ok, hi4, bind_ok, hi5, bind_ok, hi6, bind_ok] at hg_frag; split at hg_frag; · simp at hg_frag
    obtain ⟨a8, ha8_ok, ha8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
    have ha8_eq : a8.val = a.val + 8 := ha8v
    obtain ⟨b1, hb1, _⟩ := ok_of_spec (Ipv6Walk.chain_complete_spec fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes Ipv6Walk.C Ipv6Walk.receiver_represents p nx1 a8 bd.end (by omega) hbd_le (by scalar_tac))
    have hcc_eq : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p nx1 a8 bd.end = ok b1 := hb1
    rw [ha8_ok, bind_ok, hcc_eq, bind_ok] at hg_frag; split at hg_frag <;> simp at hg_frag

private theorem walk_match_frag (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (bd : ipv6.Bounds) (at_f fld : Usize)
    (hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧ v6ValidJumboField (wire p.val) = none))
    (hbd_le : bd.end.val ≤ p.length) (hbd_40 : bd.end.val = 40 + bd.payload.val)
    (hbd_pay : bd.payload.val = v6PacketPayloadLength (wire p.val))
    (hbd_base : bd.base.val = v6PayloadLength (wire p.val))
    (hlim_eq : bd.end.val = limit6 (wire p.val)) :
    ∀ n (going : ipv6.Step) (nx : U8) (a f : Usize) (fst : Bool) (fuel : Nat),
      bd.end.val - a.val ≤ n → 40 ≤ a.val → a.val ≤ bd.end.val → bd.end.val - a.val < fuel →
      (fst = true → nx.val = v6NextHeader (wire p.val) ∧ a.val = 40) →
      ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst = ok going →
      ipv6.walk_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes going p bd nx a f fst = ok (fld, .End (.Fragment at_f)) →
      walk (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (multicast6 (destination6 (wire p.val)))
        fuel nx.val a.val f.val fst = .fragment at_f.val fld.val := by
  intro n
  induction n with
  | zero =>
    intro going nx a f fst fuel _ h40a' hle' _ _ hg_is hlp
    have hst := step_frag_spec p bd nx a f fst hbd_le h40a' hle' hbd_40
    rw [hg_is, WP.spec_ok] at hst
    cases going with
    | Next n' a' f' => have := (hst.2.1 n' a' f' rfl).2.1; have := (hst.2.1 n' a' f' rfl).2.2.1; omega
    | Refused _ => rw [ipv6.walk_loop] at hlp; simp at hlp
    | End t =>
      rw [ipv6.walk_loop, ok.injEq, Prod.mk.injEq, ipv6.Step.End.injEq] at hlp
      obtain ⟨rfl, rfl⟩ := hlp
      have := (hst.2.2 at_f rfl).2.2.2.1; omega
  | succ n ih =>
    intro going nx a f fst fuel hn' h40a' hle' hfl hfst hg_is hlp
    have hst := step_frag_spec p bd nx a f fst hbd_le h40a' hle' hbd_40
    rw [hg_is, WP.spec_ok] at hst
    cases fuel with
    | zero => omega
    | succ fl =>
      cases going with
      | Refused _ => rw [ipv6.walk_loop] at hlp; simp at hlp
      | End t =>
        rw [ipv6.walk_loop, ok.injEq, Prod.mk.injEq, ipv6.Step.End.injEq] at hlp
        obtain ⟨rfl, rfl⟩ := hlp
        obtain ⟨hnx44, rfl, hpl65', ha8', hna', _, _, hz0'⟩ := hst.2.2 at_f rfl
        rw [walk]
        have h44' : nx.val = 44 := hnx44
        have hpl_le' : ¬ payloadLength6 (wire p.val) > 65535 := by unfold payloadLength6; rw [← hbd_pay]; omega
        have hlim_ge' : ¬ limit6 (wire p.val) < at_f.val + 8 := by omega
        have hnot_0hbh : ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ byteAt (wire p.val) at_f.val = 0) :=
          fun ⟨ho0, h0⟩ => (hz0' ho0).1 h0
        have hnot_at : ¬ (be16 (wire p.val) (at_f.val + 2) / 8 = 0 ∧ be16 (wire p.val) (at_f.val + 2) % 2 = 0) :=
          fun ⟨ho0, hm0⟩ => hna' ⟨ho0, by omega⟩
        rw [h44', v6_if_f (by decide : ¬ (44 : Nat) = 59),
          v6_if_f (fun h : (44 : Nat) = 0 ∧ fst = false => by cases h.1),
          v6_if_t rfl, v6_if_f hpl_le', v6_if_f hlim_ge', v6_if_f hnot_0hbh, v6_if_f hnot_at]
      | Next n' a' f' =>
        obtain ⟨hf'_eq, hlt', hle'', hnx_ext, _, _⟩ := hst.2.1 n' a' f' rfl
        subst f'
        rw [ipv6.walk_loop] at hlp
        obtain ⟨g', hg', _⟩ := ok_of_spec (Ipv6Walk.step_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p bd n' a' a false hbd_le (by omega) hle'' hbd_40)
        rw [hg', bind_ok] at hlp
        have hrec := ih g' n' a' a false fl (by omega) (by omega) hle'' (by omega) (fun h => by cases h) hg' hlp
        rw [walk]
        rcases hnx_ext with h0 | h60 | h43 | h44
        · have h0' : nx.val = 0 := h0
          have hfst_t : fst = true := by
            cases hf_c : fst with
            | true => rfl
            | false =>
              exfalso; unfold ipv6.step at hg_is
              rw [Ipv6Walk.k_nonext, Ipv6Walk.k_hbh] at hg_is
              have hx0 : nx = 0#u8 := UScalar.eq_of_val_eq h0'
              simp [hx0, hf_c] at hg_is
          have hmj_f : (true && (0 == 0) && (v6PayloadLength (wire p.val) == 0) && (validJumbo6 (wire p.val)).isNone) = false := by
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, Option.isNone_iff_eq_none]
            by_cases hpl0 : v6PayloadLength (wire p.val) = 0
            · right
              cases hvj : validJumbo6 (wire p.val) with
              | none => exfalso; exact hno_mj ⟨hpl0, by rw [← (hfst hfst_t).1, h0']; rfl, by simp [validJumbo6] at hvj; exact hvj⟩
              | some _ => rfl
            · left; right; exact hpl0
          have hext_step := walk_match_frag_hbh c e4 e6 g4 g6 p bd hbd_le hbd_base nx n' a a' f fst hle' h0' hfst_t hg_is
          rw [h0', hfst_t, v6_if_f (by decide : ¬ (0 : Nat) = 59),
            v6_if_f (by decide : ¬ ((0 : Nat) = 0 ∧ true = false)),
            v6_if_f (by decide : ¬ (0 : Nat) = 44),
            v6_if_t (Or.inl rfl : (0 : Nat) = 0 ∨ (0 : Nat) = 60 ∨ (0 : Nat) = 43)]; dsimp only
          rw [hmj_f, v6_if_f (by decide : ¬ false = true),
            v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
            v6_if_f (by decide : ¬ (0 : Nat) = 43), show ((0 : Nat) == 0) = true from rfl,
            hext_step.2.2, v6_if_f (by decide : ¬ false = true), ← hext_step.1, ← hext_step.2.1]
          exact hrec
        · have h60' : nx.val = 60 := h60
          have hext_step := walk_match_frag_dest c e4 e6 g4 g6 p bd hbd_le hbd_base nx n' a a' f fst hle' h60' hg_is
          rw [h60', v6_if_f (by decide : ¬ (60 : Nat) = 59),
            v6_if_f (fun h : (60 : Nat) = 0 ∧ fst = false => by cases h.1),
            v6_if_f (by decide : ¬ (60 : Nat) = 44),
            v6_if_t (Or.inr (Or.inl rfl) : (60 : Nat) = 0 ∨ (60 : Nat) = 60 ∨ (60 : Nat) = 43)]; dsimp only
          rw [show ((60 : Nat) == 0) = false from rfl, Bool.and_false, Bool.false_and, Bool.false_and,
            v6_if_f (by decide : ¬ false = true),
            v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
            v6_if_f (by decide : ¬ (60 : Nat) = 43), hext_step.2.2, v6_if_f (by decide : ¬ false = true),
            ← hext_step.1, ← hext_step.2.1]
          exact hrec
        · have h43' : nx.val = 43 := h43
          have hrt_step := walk_match_frag_rt p bd hbd_le nx n' a a' f fst hle' h43' hg_is
          rw [h43', v6_if_f (by decide : ¬ (43 : Nat) = 59),
            v6_if_f (fun h : (43 : Nat) = 0 ∧ fst = false => by cases h.1),
            v6_if_f (by decide : ¬ (43 : Nat) = 44),
            v6_if_t (Or.inr (Or.inr rfl) : (43 : Nat) = 0 ∨ (43 : Nat) = 60 ∨ (43 : Nat) = 43)]; dsimp only
          rw [show ((43 : Nat) == 0) = false from rfl, Bool.and_false, Bool.false_and, Bool.false_and,
            v6_if_f (by decide : ¬ false = true),
            v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + (8 + 8 * byteAt (wire p.val) (a.val + 1))),
            v6_if_t rfl, v6_if_t hrt_step.2.2, ← hrt_step.1, ← hrt_step.2.1]
          exact hrec
        · have h44' : nx.val = 44 := h44
          have hat_step := walk_match_frag_atom p bd hbd_le hbd_40 nx n' a a' f fst h40a' hle' h44' hg_is
          rw [h44', v6_if_f (by decide : ¬ (44 : Nat) = 59),
            v6_if_f (fun h : (44 : Nat) = 0 ∧ fst = false => by cases h.1),
            v6_if_t rfl,
            v6_if_f (by unfold payloadLength6; rw [← hbd_pay]; omega : ¬ payloadLength6 (wire p.val) > 65535),
            v6_if_f (by omega : ¬ limit6 (wire p.val) < a.val + 8),
            v6_if_f (fun h : be16 (wire p.val) (a.val + 2) / 8 = 0 ∧ byteAt (wire p.val) a.val = 0 => hat_step.2.2.2.2.2.2 h.2),
            v6_if_t ⟨hat_step.2.2.2.2.1, hat_step.2.2.2.2.2.1⟩,
            ← hat_step.2.2.1, ← hat_step.2.2.2.1]
          exact hrec

/-- When `ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)` with `h.tail = .Fragment at_f`,
establishes `walkFrom = .fragment at_f h.field`, `Queueable`, field/offset bounds,
and (when offset = 0) the exact `ipv6Walk` Fragment entry and `chainUpperAt` shift
needed by `v6.gather`, `v6.timed_out`, and `v6.reassembled`. -/
theorem decode_fragment_props (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Slice U8) (h : ipv6.Packet) (at_f : Usize)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) (htail : h.tail = .Fragment at_f) :
    40 ≤ at_f.val ∧ at_f.val + 8 ≤ h.end.val ∧ h.end.val ≤ p.length ∧
    h.end.val = limit6 (wire p.val) ∧
    (h.field.val = 6 ∨ (40 ≤ h.field.val ∧ h.field.val < at_f.val)) ∧
    v6PacketPayloadLength (wire p.val) ≤ 65535 ∧
    walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true =
      .fragment at_f.val h.field.val ∧
    Queueable (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val ∧
    (fragOffset (wire p.val) at_f.val = 0 →
      fragMore (wire p.val) at_f.val = true ∧
      v6ErrorInspectLength ((wire p.val).take (limit6 (wire p.val))) = limit6 (wire p.val) ∧
      (∃ e ∈ (ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) ((wire p.val).take (limit6 (wire p.val)))).exts,
        ∃ i, e.ext = .fragment 0 true i) ∧
      chainUpperAt (v6NextHeader ((wire p.val).take (limit6 (wire p.val)))) 40
        (slice ((wire p.val).take (limit6 (wire p.val))) 40 (limit6 (wire p.val) - 40)) =
        (chainUpperAt (fragNext (wire p.val) at_f.val) 0 (((wire p.val).take (limit6 (wire p.val))).drop (at_f.val + 8))).map
          (fun pr => (pr.1, pr.2 + at_f.val + 8))) := by
  obtain ⟨h40w, hfitw, hv6, hno_mj, bd, hbd_end, hbd_le, hbd_40, hbd_pay, hbd_base, hwalk⟩ :=
    decode_walk_ok p h hdec
  have hlim_eq : bd.end.val = limit6 (wire p.val) := by unfold limit6 payloadLength6; omega
  have h40p : 40 ≤ p.length := by simpa [wire_length] using h40w
  unfold ipv6.walk at hwalk
  obtain ⟨nx0, hnx0, hnx0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
  change nx0.val = byteAt (wire p.val) 6 at hnx0v
  rw [hnx0, bind_ok, Ipv6Walk.k_header] at hwalk
  obtain ⟨g0, hg0, hg0_rel, hg0_next, hg0_end⟩ :=
    ok_of_spec (step_frag_spec p bd nx0 40#usize 6#usize true hbd_le (by scalar_tac) (by show 40 ≤ bd.end.val; omega) hbd_40)
  rw [hg0, bind_ok] at hwalk
  obtain ⟨⟨fld1, g1⟩, hloop, hloop_post⟩ := ok_of_spec (walk_loop_frag_props p bd hbd_le hbd_40
    (bd.end.val - 40) g0 nx0 40#usize 6#usize true (by scalar_tac) (by scalar_tac) (by show 40 ≤ bd.end.val; omega)
    (Or.inl rfl) hg0_rel hg0_next hg0_end)
  rw [hloop, bind_ok] at hwalk
  change (match g1 with
    | ipv6.Step.Next _ _ _ => ok (core.result.Result.Err ipv6.Error.Truncated)
    | ipv6.Step.End tail => ok (core.result.Result.Ok (tail, fld1))
    | ipv6.Step.Refused error => ok (core.result.Result.Err error)) =
    ok (core.result.Result.Ok (h.tail, h.field)) at hwalk
  cases g1 with
  | Next _ _ _ => simp at hwalk
  | Refused _ => simp at hwalk
  | End t1 =>
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨ht1, hf1⟩ := hwalk; subst hf1
    obtain ⟨h40a, ha8, hfld_pos, hpl65, hna, hal, htot, hz0⟩ := hloop_post at_f (by rw [ht1, htail])
    have h40_u : (40#usize : Usize).val = 40 := rfl
    have h6_u : (6#usize : Usize).val = 6 := rfl
    -- Also get `walkFrom = .fragment at_f.val h.field.val` directly via `walk_eq_walkFrom`:
    -- Actually, wait: `walkChain_to_walkFrom` already gives `∃ pos' fld', walkFrom = .fragment pos' fld'`!
    -- To get `pos' = at_f.val ∧ fld' = h.field.val`, track `walk` alongside `walk_loop_frag_props` —
    -- Wait: since `step_frag_spec` already matched every `.Next` step to `walkChain`, we can get `walkFrom` cleanly from `walkChain_to_walkFrom`?
    -- Better: prove `walkFrom = .fragment at_f.val h.field.val` directly by noting `walk` is deterministic and matches `ipv6.walk`!
    -- Let's check: does `walkChain_eq_walk_aux` ALREADY give `pos' = at_ - 8`?
    -- Wait: `hspec` says `(ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.fragmentData (at_f.val + 8))`!
    -- And in `walkChain`, `.fragmentData (pos + 8)` happens ONLY at `pos = at_f.val` with `nhPos` = the field pointing to `at_f`!
    -- Let's prove `walkFrom = .fragment at_f.val h.field.val` using a tiny 10-line helper on `walk`!
    have hwf_frag : walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true =
        .fragment at_f.val h.field.val := by
      unfold walkFrom
      rw [← hnx0v]
      exact walk_match_frag c e4 e6 g4 g6 p bd at_f h.field hno_mj hbd_le hbd_40 hbd_pay hbd_base hlim_eq
        (bd.end.val - 40) g0 nx0 40#usize 6#usize true (limit6 (wire p.val) + 1)
        (by scalar_tac) (by scalar_tac) (by show 40 ≤ bd.end.val; omega) (by omega)
        (fun _ => ⟨hnx0v, rfl⟩) hg0 (by rw [hloop, ht1, htail])
    have hlim_fit : limit6 (wire p.val) ≤ (wire p.val).length := by rw [← hlim_eq, wire_length]; exact hbd_le
    have hq_frag : Queueable (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) at_f.val := by
      unfold Queueable piece6 fragOffset fragMore
      have hlen_p : (slice (wire p.val) (at_f.val + 8) (limit6 (wire p.val) - (at_f.val + 8))).length = limit6 (wire p.val) - (at_f.val + 8) := by
        unfold slice; rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold Aligned; dsimp only; intro hm; rw [hlen_p]
        have hm1 : be16 (wire p.val) (at_f.val + 2) % 2 = 1 := by simpa using hm
        have := hal hm1; omega
      · unfold Fragment.finish; dsimp only; rw [hlen_p]
        split_ifs <;> omega
      · intro ho0
        unfold headersIncluded
        rw [firstHeaderEnd_isSome_eq_chainComplete (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) hlim_fit
          (fun _ => rfl) (limit6 (wire p.val) + 1) (fragNext (wire p.val) at_f.val) (at_f.val + 8) (by omega) (by omega)]
        rw [← hlim_eq]
        exact (hz0 ho0).1
      · intro ⟨ho0, hmf⟩
        apply hna; exact ⟨ho0, fun h1 => by rw [h1] at hmf; simp at hmf⟩
    refine ⟨h40a, by rw [← hbd_end]; exact ha8, by rw [← hbd_end]; exact hbd_le,
      by rw [← hbd_end]; exact hlim_eq, hfld_pos, by rw [← hbd_pay]; exact hpl65, hwf_frag, hq_frag, fun ho0 => ?_⟩
    obtain ⟨hcc0, hex0, hcu0⟩ := hz0 ho0
    have hm1 : be16 (wire p.val) (at_f.val + 2) % 2 = 1 := by by_contra h1; exact hna ⟨ho0, h1⟩
    have hmore_t : fragMore (wire p.val) at_f.val = true := by unfold fragMore; simp [hm1]
    set inv := (wire p.val).take (limit6 (wire p.val))
    have hinv_len : inv.length = limit6 (wire p.val) := by rw [List.length_take, Nat.min_eq_left hlim_fit]
    have h40_lim : 40 ≤ limit6 (wire p.val) := by omega
    have hinv_b : ∀ i < limit6 (wire p.val), byteAt inv i = byteAt (wire p.val) i := fun i hi => by
      unfold inv byteAt; rw [List.getElem?_take_of_lt hi]
    have hinv_pl : v6PayloadLength inv = v6PayloadLength (wire p.val) := by
      unfold v6PayloadLength be16 beNat; simp [List.range_succ, hinv_b 4 (by omega), hinv_b 5 (by omega)]
    have hinv_nh : v6NextHeader inv = v6NextHeader (wire p.val) := hinv_b 6 (by omega)
    have hnot_00 : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop) := by
      intro ⟨hpl0, hnh0⟩
      cases hvj : v6ValidJumboField (wire p.val) with
      | none => exact hno_mj ⟨hpl0, hnh0, hvj⟩
      | some j =>
        have hj_gt : 65535 < j.2 := by
          unfold v6ValidJumboField at hvj
          cases h1 : v6JumboField (wire p.val) with
          | none => rw [h1] at hvj; simp at hvj
          | some j0 =>
            rw [h1] at hvj; simp only [Option.filter, Option.bind_some] at hvj
            split at hvj
            · rename_i hg; simp only [Option.some.injEq] at hvj; subst hvj; exact of_decide_eq_true hg
            · simp at hvj
        have hppl_gt : 65535 < v6PacketPayloadLength (wire p.val) := by
          unfold v6PacketPayloadLength; rw [hpl0, hvj]; simp; omega
        omega
    have hpl_eq_ppl : v6PayloadLength (wire p.val) = v6PacketPayloadLength (wire p.val) := by
      unfold v6PacketPayloadLength
      by_cases hpl0 : v6PayloadLength (wire p.val) = 0
      · have hnh_ne : v6NextHeader (wire p.val) ≠ nhHopByHop := fun h => hnot_00 ⟨hpl0, h⟩
        have hj_none : v6ValidJumboField (wire p.val) = none := by
          unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => hnh_ne h.1)]; rfl
        rw [hpl0, hj_none]; rfl
      · rw [v6_if_f hpl0]
    have hnot_00_inv : ¬ (v6PayloadLength inv = 0 ∧ v6NextHeader inv = nhHopByHop) := by
      rw [hinv_pl, hinv_nh]; exact hnot_00
    have hinv_ppl : v6PacketPayloadLength inv = v6PacketPayloadLength (wire p.val) := by
      conv_lhs => unfold v6PacketPayloadLength
      by_cases hpl0 : v6PayloadLength inv = 0
      · have hnh_ne : v6NextHeader inv ≠ nhHopByHop := fun h => hnot_00_inv ⟨hpl0, h⟩
        have hj_none : v6ValidJumboField inv = none := by
          unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => hnh_ne h.1)]; rfl
        rw [v6_if_t hpl0, hj_none]
        have hpl0_w : v6PayloadLength (wire p.val) = 0 := by rw [← hinv_pl, hpl0]
        rw [← hpl_eq_ppl, hpl0_w]; rfl
      · rw [v6_if_f hpl0, hinv_pl, hpl_eq_ppl]
    have hinv_insp : v6ErrorInspectLength inv = limit6 (wire p.val) := by
      unfold v6ErrorInspectLength
      have hnmj_i : ¬ (v6PayloadLength inv = 0 ∧ v6NextHeader inv = nhHopByHop ∧ (v6ValidJumboField inv).isNone = true) :=
        fun h => hnot_00_inv ⟨h.1, h.2.1⟩
      rw [v6_if_f hnmj_i, hinv_len, hinv_ppl]
      unfold limit6 payloadLength6; omega
    have hinv_pay : v6Payload inv = Ipv6Walk.seg (wire p.val) 40 bd.end.val := by
      unfold v6Payload slice Ipv6Walk.seg
      rw [hinv_ppl, ← hbd_pay, show inv = (wire p.val).take bd.end.val by rw [hlim_eq],
        List.drop_take, List.take_take, show min bd.payload.val (bd.end.val - 40) = bd.end.val - 40 by omega]
    have hwalk_inv_exts : (ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) inv).exts =
        (walkChain Ipv6Walk.C bd.payload.val nx0.val 6 true 40 (Ipv6Walk.seg (wire p.val) 40 bd.end.val) bd.base.val).exts := by
      have hexts_eq : ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
          (walkChain (protocolConfig6 (hostOf c e4 e6 g4 g6)) pl nh nhPos fromHdr pos l basePl).exts =
            (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).exts := by
        intro l
        refine v6_bytes_strong_rec (P := fun l => ∀ pl nh nhPos pos basePl fromHdr,
            (walkChain (protocolConfig6 (hostOf c e4 e6 g4 g6)) pl nh nhPos fromHdr pos l basePl).exts =
              (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).exts) (fun l ih => ?_) l
        intro pl nh nhPos pos basePl fromHdr
        conv_lhs => rw [walkChain.eq_def]
        conv_rhs => rw [walkChain.eq_def]
        by_cases c1 : nh = nhNoNext; · rw [v6_if_t c1, v6_if_t c1]
        rw [v6_if_f c1, v6_if_f c1]
        by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr; · rw [v6_if_t c2, v6_if_t c2]
        rw [v6_if_f c2, v6_if_f c2]
        by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
        · rw [v6_if_t c3, v6_if_t c3]
          by_cases hl2 : l.length < 2; · rw [v6_if_t hl2, v6_if_t hl2]
          rw [v6_if_f hl2, v6_if_f hl2]
          by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
          · rw [v6_dif_t hfit, v6_dif_t hfit]
            by_cases h43 : nh = nhRouting
            · rw [v6_if_t h43, v6_if_t h43]
              by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
              · rw [v6_if_t hsl, v6_if_t hsl]
              · rw [v6_if_f hsl, v6_if_f hsl]; dsimp only; congr 1
                exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
            · rw [v6_if_f h43, v6_if_f h43]; dsimp only
              have hwo_eq := walkOptions_congr_opt (protocolConfig6 (hostOf c e4 e6 g4 g6)) Ipv6Walk.C (fun _ => rfl)
                (decide (nh = nhHopByHop)) pos basePl (pos + 2) (slice l 2 (8 + 8 * byteAt l 1 - 2))
              rw [hwo_eq]
              cases hst_w : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2) (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
              | some _ => rfl
              | none => dsimp only; congr 1; exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
          · rw [v6_dif_f hfit, v6_dif_f hfit]
        rw [v6_if_f c3, v6_if_f c3]
        by_cases c4 : nh = nhFragment
        · rw [v6_if_t c4, v6_if_t c4]
          by_cases hpl : pl > 65535; · rw [v6_if_t hpl, v6_if_t hpl]
          rw [v6_if_f hpl, v6_if_f hpl]
          by_cases hl8 : l.length < 8; · rw [v6_dif_t hl8, v6_dif_t hl8]
          rw [v6_dif_f hl8, v6_dif_f hl8]
          by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop; · rw [v6_if_t h00, v6_if_t h00]
          rw [v6_if_f h00, v6_if_f h00]
          by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
          · rw [v6_if_t hatom, v6_if_t hatom]; dsimp only; congr 1
            exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ _
          · rw [v6_if_f hatom, v6_if_f hatom]; dsimp only; split_ifs <;> rfl
        rw [v6_if_f c4, v6_if_f c4]
        by_cases c5 : nh = nhAuth; · rw [v6_if_t c5, v6_if_t c5]
        rw [v6_if_f c5, v6_if_f c5]
        by_cases c6 : nh = 50; · rw [v6_if_t c6, v6_if_t c6]
        rw [v6_if_f c6, v6_if_f c6]; split_ifs <;> rfl
      unfold ipv6Walk
      have hnmj_i : ¬ (v6PayloadLength inv = 0 ∧ v6NextHeader inv = nhHopByHop ∧ v6ValidJumboField inv = none) :=
        fun h => hnot_00_inv ⟨h.1, h.2.1⟩
      rw [v6_if_f hnmj_i, hexts_eq, hinv_ppl, ← hbd_pay, hinv_nh, show v6NextHeader (wire p.val) = nx0.val from hnx0v.symm,
        hinv_pay, hinv_pl, ← hbd_base]
    refine ⟨hmore_t, hinv_insp, ?_, ?_⟩
    · rw [hwalk_inv_exts]; rw [h40_u, h6_u] at hex0; exact hex0
    · rw [hinv_nh, show v6NextHeader (wire p.val) = nx0.val from hnx0v.symm]
      have hsl_eq : slice inv 40 (limit6 (wire p.val) - 40) = Ipv6Walk.seg (wire p.val) 40 bd.end.val := by
        unfold slice Ipv6Walk.seg
        rw [show inv = (wire p.val).take bd.end.val by rw [hlim_eq], List.drop_take, List.take_take, hlim_eq]
        congr 1; omega
      have hdrop_eq : inv.drop (at_f.val + 8) = Ipv6Walk.seg (wire p.val) (at_f.val + 8) bd.end.val := by
        unfold Ipv6Walk.seg; rw [show inv = (wire p.val).take bd.end.val by rw [hlim_eq]]
      rw [hsl_eq, hdrop_eq]
      rw [h40_u] at hcu0
      rw [hcu0]
      have hsh := chainUpperAt_shift (byteAt (wire p.val) at_f.val) 0 (at_f.val + 8)
        (Ipv6Walk.seg (wire p.val) (at_f.val + 8) bd.end.val)
      simp only [fragNext, Nat.zero_add, Nat.add_assoc] at hsh ⊢
      exact hsh

end

/-! ## Option-action and upper-header helpers for `v6.parameter` and `v6.refused` -/

private theorem walkOptions_unrec_action (cfg : Ipv6Config) (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos : Nat),
      (∀ e ∈ (walkOptions cfg hbh hs base pos l).soft, ∀ p a, e ≠ .optionUnrecognized p a) ∧
      (∀ p a, (walkOptions cfg hbh hs base pos l).stop = some (.optionUnrecognized p a) →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ pos,
      (∀ e ∈ (walkOptions cfg hbh hs base pos l).soft, ∀ p a, e ≠ .optionUnrecognized p a) ∧
      (∀ p a, (walkOptions cfg hbh hs base pos l).stop = some (.optionUnrecognized p a) →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a)) (fun l ih => ?_) l
  intro pos
  cases l with
  | nil =>
    rw [walkOptions.eq_def]; simp
  | cons b0 rest =>
    rw [walkOptions.eq_def]; dsimp only
    by_cases h0 : b0.toNat = 0
    · rw [v6_if_t h0]
      obtain ⟨hsoft, hstop⟩ := ih rest (by simp) (pos + 1)
      refine ⟨hsoft, fun p a hs' => ?_⟩
      obtain ⟨hge, hlt, hact⟩ := hstop p a hs'
      refine ⟨by omega, by simp; omega, ?_⟩
      have hidx : byteAt (b0 :: rest) (p - pos) = byteAt rest (p - (pos + 1)) := by
        unfold byteAt
        have heq : p - pos = (p - (pos + 1)) + 1 := by omega
        rw [heq]; rfl
      rw [hidx]; exact hact
    · rw [v6_if_f h0]
      cases rest with
      | nil => simp
      | cons b1 tail =>
        dsimp only
        by_cases hlen : b1.toNat > tail.length
        · rw [v6_if_t hlen]; simp
        · rw [v6_if_f hlen]
          have hstep_pos : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by
            simp [List.length_drop]; omega
          obtain ⟨hsoft_n, hstop_n⟩ := ih (tail.drop b1.toNat) hstep_pos (pos + 2 + b1.toNat)
          by_cases h1 : b0.toNat = 1
          · rw [v6_if_t h1]
            refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
            · simp only [List.mem_append, List.mem_map] at he
              rcases he with ⟨_, _, rfl⟩ | h2
              · intro h; cases h
              · exact hsoft_n e h2 p a
            · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
              refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
              have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                unfold byteAt
                have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
              rw [hidx]; exact hact
          · rw [v6_if_f h1]
            by_cases h5 : b0.toNat = 5 ∧ hbh = true
            · rw [v6_if_t h5]
              by_cases hl2 : b1.toNat ≠ 2
              · rw [v6_if_t hl2]; refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
              · rw [v6_if_f hl2]
                refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
                · simp only [List.mem_append] at he
                  rcases he with h1 | h2
                  · split_ifs at h1 <;> simp at h1; subst h1; intro h; cases h
                  · exact hsoft_n e h2 p a
                · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                  refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                  have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                    unfold byteAt
                    have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                    rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                  rw [hidx]; exact hact
            · rw [v6_if_f h5]
              by_cases h194 : b0.toNat = 194
              · rw [v6_if_t h194]
                by_cases hnhbh : ¬ hbh = true
                · rw [v6_if_t hnhbh]
                  refine ⟨fun _ h => by simp at h, fun p a hs' => ?_⟩
                  simp only [Option.some.injEq, Ipv6Error.optionUnrecognized.injEq] at hs'
                  obtain ⟨rfl, rfl⟩ := hs'
                  refine ⟨le_refl _, by simp, ?_⟩
                  simp [Nat.sub_self, byteAt, h194, optionAction]
                · rw [v6_if_f hnhbh]
                  split_ifs
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
                    · simp only [List.mem_append, List.mem_singleton] at he
                      rcases he with rfl | h2
                      · intro h; cases h
                      · exact hsoft_n e h2 p a
                    · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                      refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                      have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                        unfold byteAt
                        have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                        rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                      rw [hidx]; exact hact
                  · refine ⟨fun e he p a => hsoft_n e (by simpa using he) p a, fun p a hs' => ?_⟩
                    obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                    refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                    have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                      unfold byteAt
                      have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                      rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                    rw [hidx]; exact hact
              · rw [v6_if_f h194]
                by_cases hro : cfg.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
                · rw [v6_if_t hro]
                  refine ⟨hsoft_n, fun p a hs' => ?_⟩
                  obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                  refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                  have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                    unfold byteAt
                    have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                    rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                  rw [hidx]; exact hact
                · rw [v6_if_f hro]
                  refine ⟨fun _ h => by simp at h, fun p a hs' => ?_⟩
                  simp only [Option.some.injEq, Ipv6Error.optionUnrecognized.injEq] at hs'
                  obtain ⟨rfl, rfl⟩ := hs'
                  refine ⟨le_refl _, by simp, ?_⟩
                  simp [Nat.sub_self, byteAt]

private theorem walkChain_unrec_action (cfg : Ipv6Config) (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool),
      let cw := walkChain cfg pl nh nhPos fromHdr pos l basePl
      (∀ p a, Ipv6Error.optionUnrecognized p a ∈ cw.soft → False) ∧
      (∀ es p a, cw.result = .error es → Ipv6Error.optionUnrecognized p a ∈ es →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (fromHdr : Bool),
      let cw := walkChain cfg pl nh nhPos fromHdr pos l basePl
      (∀ p a, Ipv6Error.optionUnrecognized p a ∈ cw.soft → False) ∧
      (∀ es p a, cw.result = .error es → Ipv6Error.optionUnrecognized p a ∈ es →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr
  dsimp only
  rw [walkChain.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [v6_if_t c1]; refine ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
  rw [v6_if_f c1]
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [v6_if_t c2]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [v6_if_f c2]
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3]
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [v6_if_f hl2]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit]; dsimp only
      obtain ⟨hsoft_n, hres_n⟩ := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43]
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
        · rw [v6_if_f hsl]
          refine ⟨hsoft_n, fun es p a hr hm => ?_⟩
          obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
          refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
          have hidx : byteAt l (p - pos) = byteAt (l.drop (8 + 8 * byteAt l 1)) (p - (pos + (8 + 8 * byteAt l 1))) := by
            unfold byteAt
            have hsum : (8 + 8 * byteAt l 1) + (p - (pos + (8 + 8 * byteAt l 1))) = p - pos := by omega
            unfold byteAt at hsum
            rw [List.getElem?_drop, hsum]
          rw [hidx]; exact hact
      · rw [v6_if_f h43]
        obtain ⟨hwo_soft, hwo_stop⟩ :=
          walkOptions_unrec_action cfg (decide (nh = nhHopByHop)) pos basePl (slice l 2 (8 + 8 * byteAt l 1 - 2)) (pos + 2)
        cases hws : (walkOptions cfg (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some e =>
          refine ⟨fun p a hm => hwo_soft _ hm p a rfl, fun es p a hr hm => ?_⟩
          simp only [Except.error.injEq] at hr; subst hr
          simp only [List.mem_singleton] at hm; subst hm
          obtain ⟨hge, hlt, hact⟩ := hwo_stop p a hws
          have hclen : (slice l 2 (8 + 8 * byteAt l 1 - 2)).length = 8 + 8 * byteAt l 1 - 2 := by
            unfold slice; simp [List.length_take, List.length_drop]; omega
          rw [hclen] at hlt
          refine ⟨by omega, by omega, ?_⟩
          have hidx : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) (p - (pos + 2)) = byteAt l (p - pos) := by
            have hlt2 : p - (pos + 2) < 8 + 8 * byteAt l 1 - 2 := hlt
            unfold slice byteAt at hlt2 ⊢
            rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 2 + (p - (pos + 2)) = p - pos by omega]
          rw [← hidx]; exact hact
        | none =>
          refine ⟨fun p a hm => ?_, fun es p a hr hm => ?_⟩
          · simp only [List.mem_append] at hm
            rcases hm with hm1 | hm2
            · exact hwo_soft _ hm1 p a rfl
            · exact hsoft_n p a hm2
          · obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
            refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
            have hidx : byteAt l (p - pos) = byteAt (l.drop (8 + 8 * byteAt l 1)) (p - (pos + (8 + 8 * byteAt l 1))) := by
              unfold byteAt
              have hsum : (8 + 8 * byteAt l 1) + (p - (pos + (8 + 8 * byteAt l 1))) = p - pos := by omega
              unfold byteAt at hsum
              rw [List.getElem?_drop, hsum]
            rw [hidx]; exact hact
    · rw [v6_dif_f hfit]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [v6_if_f c3]
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4]
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [v6_if_f hpl]
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [v6_dif_f hl8]
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [v6_if_f h00]
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom]
      obtain ⟨hsoft_n, hres_n⟩ := ih (l.drop 8) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + 8) false
      refine ⟨hsoft_n, fun es p a hr hm => ?_⟩
      obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
      refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
      have hidx : byteAt l (p - pos) = byteAt (l.drop 8) (p - (pos + 8)) := by
        unfold byteAt; rw [List.getElem?_drop, show 8 + (p - (pos + 8)) = p - pos by omega]
      rw [hidx]; exact hact
    · rw [v6_if_f hatom]
      dsimp only
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos + 2)] else [])
      by_cases herrs : errs = []
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun p a hm => by split_ifs at hm <;> simp at hm, fun _ _ _ hr => by cases hr⟩
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun p a hm => by split_ifs at hm <;> simp at hm, fun es p a hr hm => ?_⟩
        simp only [Except.error.injEq] at hr; rw [← hr] at hm
        simp only [errs, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hm
        rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rw [v6_if_f c4]
  by_cases c5 : nh = nhAuth
  · rw [v6_if_t c5]; split_ifs
    · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
    · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [v6_if_f c5]
  by_cases c6 : nh = 50
  · rw [v6_if_t c6]; split_ifs
    · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
    · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [v6_if_f c6]
  split_ifs
  · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
  · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩

theorem ipv6HasError_optionUnrec_action (cfg : Ipv6Config) (pkt : Bytes) (pos a : Nat)
    (h : Ipv6HasError cfg pkt (.optionUnrecognized pos a)) :
    optionAction (byteAt pkt pos) = a := by
  obtain ⟨h40, hv6, hrest⟩ := h
  rcases hrest with he | ⟨hfit, hwalk⟩
  · unfold v6EarlyHbhError at he
    split_ifs at he with hc
    obtain ⟨_, hstop⟩ := walkOptions_unrec_action cfg true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42
    obtain ⟨hge, hlt, hact⟩ := hstop pos a he
    have hidx : byteAt (slice pkt 42 (6 + 8 * byteAt pkt 41)) (pos - 42) = byteAt pkt pos := by
      have hlt2 : pos - 42 < 6 + 8 * byteAt pkt 41 := by
        unfold slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
      unfold slice byteAt at hlt2 ⊢
      rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 42 + (pos - 42) = pos by omega]
    rw [← hidx]; exact hact
  · unfold ipv6Walk at hwalk
    by_cases hmj : v6PayloadLength pkt = 0 ∧ v6NextHeader pkt = nhHopByHop ∧ v6ValidJumboField pkt = none
    · rw [v6_if_t hmj] at hwalk
      by_cases h48 : pkt.length ≥ 48 + 8 * byteAt pkt 41
      · rw [v6_if_t h48] at hwalk; dsimp only at hwalk
        obtain ⟨hsoft, hstop⟩ := walkOptions_unrec_action cfg true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42
        cases hws : (walkOptions cfg true 40 0 42 (slice pkt 42 (6 + 8 * byteAt pkt 41))).stop with
        | some e =>
          rw [hws] at hwalk
          rcases hwalk with hsm | ⟨es, heq, hm⟩
          · exact False.elim (hsoft _ hsm pos a rfl)
          · simp only [Except.error.injEq] at heq; subst heq
            simp only [List.mem_singleton] at hm; subst hm
            obtain ⟨hge, hlt, hact⟩ := hstop pos a hws
            have hidx : byteAt (slice pkt 42 (6 + 8 * byteAt pkt 41)) (pos - 42) = byteAt pkt pos := by
              have hlt2 : pos - 42 < 6 + 8 * byteAt pkt 41 := by
                unfold slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
              unfold slice byteAt at hlt2 ⊢
              rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 42 + (pos - 42) = pos by omega]
            rw [← hidx]; exact hact
        | none =>
          rw [hws] at hwalk
          rcases hwalk with hsm | ⟨es, heq, hm⟩
          · exact False.elim (hsoft _ hsm pos a rfl)
          · simp only [Except.error.injEq] at heq; subst heq; simp at hm
      · rw [v6_if_f h48] at hwalk
        rcases hwalk with hsm | ⟨es, heq, hm⟩
        · simp at hsm
        · simp only [Except.error.injEq] at heq; subst heq; simp at hm
    · rw [v6_if_f hmj] at hwalk
      obtain ⟨hsoft, hres⟩ := walkChain_unrec_action cfg (v6PacketPayloadLength pkt) (v6PayloadLength pkt)
        (v6Payload pkt) (v6NextHeader pkt) 6 40 true
      rcases hwalk with hsm | ⟨es, heq, hm⟩
      · exact False.elim (hsoft pos a hsm)
      · obtain ⟨hge, hlt, hact⟩ := hres es pos a heq hm
        have hidx : byteAt (v6Payload pkt) (pos - 40) = byteAt pkt pos := by
          unfold v6Payload slice byteAt
          have hlt2 : pos - 40 < v6PacketPayloadLength pkt := by
            unfold v6Payload slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
          rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 40 + (pos - 40) = pos by omega]
        rw [← hidx]; exact hact

theorem chainUpperAt_of_walkChain_upper (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      chainUpperAt nh pos l = some (pr, at_) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      chainUpperAt nh pos l = some (pr, at_)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr pr at_ hres
  rw [walkChain.eq_def] at hres
  rw [chainUpperAt.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [v6_if_t c1] at hres; cases hres
  rw [v6_if_f c1] at hres
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [v6_if_t c2] at hres; cases hres
  rw [v6_if_f c2] at hres
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3] at hres
    have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by unfold nhHopByHop nhDestination nhRouting nhNoNext at *; omega
    have hc2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := by omega
    rw [v6_if_f hnc1, v6_if_t hc2]
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2] at hres; cases hres
    rw [v6_if_f hl2] at hres ⊢
    have hne44 : ¬ (nh = nhFragment ∧ be16 l 2 / 8 ≠ 0) := by
      unfold nhHopByHop nhDestination nhRouting nhFragment at *; intro h; omega
    rw [v6_if_f hne44]
    have hsz : extSize nh (byteAt l 1) = 8 + 8 * byteAt l 1 := by
      unfold extSize nhHopByHop nhDestination nhRouting nhFragment nhAuth at *
      rcases c3 with rfl | rfl | rfl <;> rfl
    have hne51 : ¬ (nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)) := by
      unfold nhHopByHop nhDestination nhRouting nhAuth at *; intro h; omega
    rw [v6_if_f hne51, hsz]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit] at hres
      rw [v6_dif_t hfit]
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43] at hres
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl] at hres; cases hres
        · rw [v6_if_f hsl] at hres
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false pr at_
            hres
      · rw [v6_if_f h43] at hres; dsimp only at hres
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hres; cases hres
        | none =>
          rw [hws] at hres
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false pr at_
            hres
    · rw [v6_dif_f hfit] at hres; cases hres
  rw [v6_if_f c3] at hres
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4] at hres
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
      have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by rw [c4]; decide
      have hc2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := by rw [c4]; simp
      have hl2 : ¬ l.length < 2 := by omega
      have hne44 : ¬ (nh = nhFragment ∧ be16 l 2 / 8 ≠ 0) := fun h => h.2 hatom.1
      have hne51 : ¬ (nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)) := by rw [c4]; intro h; cases h.1
      have hsz : extSize nh (byteAt l 1) = 8 := by rw [c4]; unfold extSize; simp
      have hfit : 8 ≤ l.length := by omega
      rw [v6_if_f hnc1, v6_if_t hc2, v6_if_f hl2, v6_if_f hne44, v6_if_f hne51, hsz, v6_dif_t hfit]
      exact ih (l.drop 8) (by simp [List.length_drop]; omega) (byteAt l 0) pos (pos + 8) false pr at_ hres
    · exfalso
      rw [v6_if_f hatom] at hres
      exact frag_nonatom_not_upper hres
  rw [v6_if_f c4] at hres
  by_cases c5 : nh = nhAuth
  · rw [v6_if_t c5] at hres; cases h : (ahMeaning true l).isSome <;> simp [h] at hres
  rw [v6_if_f c5] at hres
  by_cases c6 : nh = 50
  · rw [v6_if_t c6] at hres; cases h : (espMeaning l).isSome <;> simp [h] at hres
  rw [v6_if_f c6] at hres
  have hrec : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [v6_if_t hrec] at hres
  injection hres with h1; injection h1 with hpr hat
  subst hpr; subst hat
  have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by omega
  have hnc2 : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := by omega
  rw [v6_if_f hnc1, v6_if_f hnc2]

theorem not_carriesIcmp6ErrorOrRedirect_of_upper_ne58 (p : Bytes) (group anyc : Bool)
    (h40 : 40 ≤ p.length) (hfit : 40 + v6PacketPayloadLength p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none))
    (pr at_ : Nat)
    (hres : (ipv6Walk Ipv6Walk.C p).result = .ok (.upper pr at_)) (hne58 : pr ≠ 58) :
    ¬ carriesIcmp6ErrorOrRedirect ⟨p, group, anyc, false⟩ := by
  unfold carriesIcmp6ErrorOrRedirect; dsimp only
  have hlim : v6ErrorInspectLength p = 40 + v6PacketPayloadLength p := by
    unfold v6ErrorInspectLength
    have hneg : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ (v6ValidJumboField p).isNone = true) := by
      intro ⟨a, b, c⟩; exact hno_mj ⟨a, b, Option.isNone_iff_eq_none.mp c⟩
    rw [v6_if_f hneg]; omega
  rw [hlim, Nat.add_sub_cancel_left]
  unfold ipv6Walk at hres
  rw [v6_if_f hno_mj] at hres
  have hcu := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength p) (v6PayloadLength p)
    (v6Payload p) (v6NextHeader p) 6 40 true pr at_ hres
  rintro ⟨off, hcu', _⟩
  change chainUpperAt (v6NextHeader p) 40 (v6Payload p) = some (nhIcmpv6, off) at hcu'
  rw [hcu] at hcu'
  simp only [Option.some.injEq, Prod.mk.injEq, nhIcmpv6] at hcu'
  exact hne58 hcu'.1


/-! ## Pointer and fragment-offset bounds from `walkOptions` / `walkChain` -/

private theorem walkOptions_jumbo_pos (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos p : Nat), hs ≤ pos →
      (walkOptions Ipv6Walk.C hbh hs base pos l).stop = some (.jumboMalformed p) →
      p ≤ max 4 (pos + l.length) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ pos p, hs ≤ pos →
      (walkOptions Ipv6Walk.C hbh hs base pos l).stop = some (.jumboMalformed p) →
      p ≤ max 4 (pos + l.length)) (fun l ih => ?_) l
  intro pos p hsp hstop
  cases l with
  | nil => rw [walkOptions.eq_def] at hstop; simp at hstop
  | cons b0 rest =>
    rw [walkOptions.eq_def] at hstop; dsimp only at hstop
    by_cases h0 : b0.toNat = 0
    · rw [v6_if_t h0] at hstop
      have := ih rest (by simp) (pos + 1) p (by omega) hstop
      simp only [List.length_cons] at *; omega
    rw [v6_if_f h0] at hstop
    cases rest with
    | nil => simp at hstop
    | cons b1 tail =>
      dsimp only at hstop
      by_cases hlt : b1.toNat > tail.length
      · rw [v6_if_t hlt] at hstop; simp at hstop
      rw [v6_if_f hlt] at hstop
      have hdrop_lt : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by simp [List.length_drop]; omega
      have hdrop_len : (pos + 2 + b1.toNat) + (tail.drop b1.toNat).length = pos + (b0 :: b1 :: tail).length := by
        simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1
      · rw [v6_if_t h1] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [v6_if_f h1] at hstop
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [v6_if_t h5] at hstop
        by_cases hl2 : b1.toNat ≠ 2
        · rw [v6_if_t hl2] at hstop; simp at hstop
        · rw [v6_if_f hl2] at hstop
          have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [v6_if_f h5] at hstop
      by_cases h194 : b0.toNat = 194
      · rw [v6_if_t h194] at hstop
        by_cases hnhbh : ¬ hbh = true
        · rw [v6_if_t hnhbh] at hstop; simp at hstop
        rw [v6_if_f hnhbh] at hstop
        by_cases hl4 : b1.toNat ≠ 4
        · rw [v6_if_t hl4] at hstop; simp at hstop
        rw [v6_if_f hl4] at hstop
        by_cases hb0 : base ≠ 0
        · rw [v6_if_t hb0] at hstop; simp only [Option.some.injEq, Ipv6Error.jumboMalformed.injEq] at hstop; subst hstop; omega
        rw [v6_if_f hb0] at hstop
        by_cases hle65 : be32 (tail.take b1.toNat) 0 ≤ 65535
        · rw [v6_if_t hle65] at hstop; simp only [Option.some.injEq, Ipv6Error.jumboMalformed.injEq] at hstop; subst hstop; omega
        rw [v6_if_f hle65] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [v6_if_f h194] at hstop
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [v6_if_t hro] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      · rw [v6_if_f hro] at hstop; simp at hstop

private theorem walkOptions_stop_ne3 (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos' : Nat) (e : Ipv6Error),
      (walkOptions Ipv6Walk.C hbh hs base pos' l).stop = some e →
      (∀ p, e ≠ .hopByHopMisplaced p) ∧ (∀ p, e ≠ .routingUnrecognized p) ∧ (∀ p, e ≠ .fragmentTooLong p) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ pos' e,
      (walkOptions Ipv6Walk.C hbh hs base pos' l).stop = some e →
      (∀ p, e ≠ .hopByHopMisplaced p) ∧ (∀ p, e ≠ .routingUnrecognized p) ∧ (∀ p, e ≠ .fragmentTooLong p))
    (fun l ih => ?_) l
  intro pos' e hs'
  cases l with
  | nil => rw [walkOptions.eq_def] at hs'; simp at hs'
  | cons b0 r0 =>
    rw [walkOptions.eq_def] at hs'; dsimp only at hs'
    by_cases h0 : b0.toNat = 0; · rw [v6_if_t h0] at hs'; exact ih r0 (by simp) _ _ hs'
    rw [v6_if_f h0] at hs'
    cases r0 with
    | nil => simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
    | cons b1 t0 =>
      dsimp only at hs'
      by_cases hl : b1.toNat > t0.length
      · rw [v6_if_t hl] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
      rw [v6_if_f hl] at hs'
      have hlt' : (t0.drop b1.toNat).length < (b0 :: b1 :: t0).length := by simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1; · rw [v6_if_t h1] at hs'; exact ih _ hlt' _ _ hs'
      rw [v6_if_f h1] at hs'
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [v6_if_t h5] at hs'
        by_cases hl2 : b1.toNat ≠ 2
        · rw [v6_if_t hl2] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        · rw [v6_if_f hl2] at hs'; exact ih _ hlt' _ _ hs'
      rw [v6_if_f h5] at hs'
      by_cases h194 : b0.toNat = 194
      · rw [v6_if_t h194] at hs'
        by_cases hnhbh : ¬ hbh = true
        · rw [v6_if_t hnhbh] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [v6_if_f hnhbh] at hs'
        by_cases hl4 : b1.toNat ≠ 4
        · rw [v6_if_t hl4] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [v6_if_f hl4] at hs'
        by_cases hb0 : base ≠ 0
        · rw [v6_if_t hb0] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [v6_if_f hb0] at hs'
        by_cases hle65 : be32 (t0.take b1.toNat) 0 ≤ 65535
        · rw [v6_if_t hle65] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [v6_if_f hle65] at hs'
        exact ih _ hlt' _ _ hs'
      rw [v6_if_f h194] at hs'
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [v6_if_t hro] at hs'; exact ih _ hlt' _ _ hs'
      · rw [v6_if_f hro] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem walkChain_pos_bounds (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool), nhPos ≤ pos →
      let cw := walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl
      (∀ a, cw.result = .ok (.fragmentData a) → a ≤ pos + l.length) ∧
      (∀ es e, cw.result = .error es → e ∈ es →
        match e with
        | .hopByHopMisplaced p | .routingUnrecognized p | .fragmentTooLong p | .jumboMalformed p =>
          p ≤ max 4 (pos + l.length)
        | _ => True) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ nh nhPos pos fromHdr, nhPos ≤ pos →
      let cw := walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl
      (∀ a, cw.result = .ok (.fragmentData a) → a ≤ pos + l.length) ∧
      (∀ es e, cw.result = .error es → e ∈ es →
        match e with
        | .hopByHopMisplaced p | .routingUnrecognized p | .fragmentTooLong p | .jumboMalformed p =>
          p ≤ max 4 (pos + l.length)
        | _ => True)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr hnh_le
  dsimp only
  rw [walkChain.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [v6_if_t c1]; refine ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  rw [v6_if_f c1]
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [v6_if_t c2]
    refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
    simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm
    omega
  rw [v6_if_f c2]
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3]
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
    rw [v6_if_f hl2]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit]; dsimp only
      obtain ⟨hf_n, he_n⟩ := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false (by omega)
      have hlen_n : (pos + (8 + 8 * byteAt l 1)) + (l.drop (8 + 8 * byteAt l 1)).length = pos + l.length := by
        simp [List.length_drop]; omega
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43]
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl]
          refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
          simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
        · rw [v6_if_f hsl]
          exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
            have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
      · rw [v6_if_f h43]
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some err =>
          refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
          simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm
          cases e with
          | jumboMalformed p =>
            have hjb := walkOptions_jumbo_pos (decide (nh = nhHopByHop)) pos basePl
              (slice l 2 (8 + 8 * byteAt l 1 - 2)) (pos + 2) p (by omega) hws
            have hcl : (slice l 2 (8 + 8 * byteAt l 1 - 2)).length = 8 + 8 * byteAt l 1 - 2 := by
              unfold slice; simp [List.length_take, List.length_drop]; omega
            omega
          | hopByHopMisplaced _ | routingUnrecognized _ | fragmentTooLong _ =>
            exfalso
            obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 (decide (nh = nhHopByHop)) pos basePl _ (pos + 2) _ hws
            first | exact h1 _ rfl | exact h2 _ rfl | exact h3 _ rfl
          | _ => trivial
        | none =>
          exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
            have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
    · rw [v6_dif_f hfit]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [v6_if_f c3]
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4]
    by_cases hpl : pl > 65535
    · rw [v6_if_t hpl]
      refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
      simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
    rw [v6_if_f hpl]
    by_cases hl8 : l.length < 8
    · rw [v6_dif_t hl8]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
    rw [v6_dif_f hl8]
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [v6_if_t h00]
      refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
      simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
    rw [v6_if_f h00]
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom]
      obtain ⟨hf_n, he_n⟩ := ih (l.drop 8) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + 8) false (by omega)
      have hlen_n : (pos + 8) + (l.drop 8).length = pos + l.length := by simp [List.length_drop]; omega
      exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
        have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
    · rw [v6_if_f hatom]
      dsimp only
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos + 2)] else [])
      by_cases herrs : errs = []
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun a h => ?_, fun _ _ h => (by cases h)⟩
        simp only [Except.ok.injEq, Ipv6Tail.fragmentData.injEq] at h; omega
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
        simp only [Except.error.injEq] at h; rw [← h] at hm
        simp only [errs, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hm
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · trivial
        · omega
  rw [v6_if_f c4]
  by_cases c5 : nh = nhAuth
  · rw [v6_if_t c5]; split_ifs
    · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [v6_if_f c5]
  by_cases c6 : nh = 50
  · rw [v6_if_t c6]; split_ifs
    · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [v6_if_f c6]
  split_ifs
  · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩

private theorem walkOptions_soft_only (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos0 : Nat) (e : Ipv6Error),
      e ∈ (walkOptions Ipv6Walk.C hbh hs base pos0 l).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ pos0 e, e ∈ (walkOptions Ipv6Walk.C hbh hs base pos0 l).soft →
      (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x)) (fun l ih => ?_) l
  intro pos0 e he
  cases l with
  | nil => rw [walkOptions.eq_def] at he; simp at he
  | cons b0 rest =>
    rw [walkOptions.eq_def] at he; dsimp only at he
    by_cases h0 : b0.toNat = 0
    · rw [v6_if_t h0] at he; exact ih rest (by simp) _ _ he
    rw [v6_if_f h0] at he
    cases rest with
    | nil => simp at he
    | cons b1 tail =>
      dsimp only at he
      by_cases hl : b1.toNat > tail.length
      · rw [v6_if_t hl] at he; simp at he
      rw [v6_if_f hl] at he
      have hlt : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1
      · rw [v6_if_t h1] at he
        simp only [List.mem_append, List.mem_map] at he
        rcases he with ⟨_, _, rfl⟩ | hrest
        · exact Or.inl ⟨_, rfl⟩
        · exact ih _ hlt _ _ hrest
      rw [v6_if_f h1] at he
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [v6_if_t h5] at he
        by_cases hl2 : b1.toNat ≠ 2
        · rw [v6_if_t hl2] at he; simp at he
        · rw [v6_if_f hl2] at he
          simp only [List.mem_append] at he
          rcases he with hf | hrest
          · split_ifs at hf <;> simp at hf; exact Or.inr ⟨_, hf⟩
          · exact ih _ hlt _ _ hrest
      rw [v6_if_f h5] at he
      by_cases h194 : b0.toNat = 194
      · rw [v6_if_t h194] at he
        by_cases hnhbh : ¬ hbh = true; · rw [v6_if_t hnhbh] at he; simp at he
        rw [v6_if_f hnhbh] at he
        by_cases hl4 : b1.toNat ≠ 4; · rw [v6_if_t hl4] at he; simp at he
        rw [v6_if_f hl4] at he
        by_cases hb0 : base ≠ 0; · rw [v6_if_t hb0] at he; simp at he
        rw [v6_if_f hb0] at he
        by_cases hle65 : be32 (tail.take b1.toNat) 0 ≤ 65535; · rw [v6_if_t hle65] at he; simp at he
        rw [v6_if_f hle65] at he
        simp only [List.mem_append] at he
        rcases he with hf | hrest
        · split_ifs at hf <;> simp at hf; exact Or.inr ⟨_, hf⟩
        · exact ih _ hlt _ _ hrest
      rw [v6_if_f h194] at he
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [v6_if_t hro] at he; exact ih _ hlt _ _ he
      · rw [v6_if_f hro] at he; simp at he

private theorem walkChain_soft_only (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos0 : Nat) (fromHdr : Bool) (e : Ipv6Error),
      e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) ∨ e = .firstFragmentIncomplete := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ nh nhPos pos0 fromHdr e,
      e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) ∨ e = .firstFragmentIncomplete) (fun l ih => ?_) l
  intro nh nhPos pos0 fromHdr e he
  rw [walkChain.eq_def] at he
  by_cases c1 : nh = nhNoNext; · rw [v6_if_t c1] at he; simp at he
  rw [v6_if_f c1] at he
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true; · rw [v6_if_t c2] at he; simp at he
  rw [v6_if_f c2] at he
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [v6_if_t c3] at he
    by_cases hl2 : l.length < 2; · rw [v6_if_t hl2] at he; simp at he
    rw [v6_if_f hl2] at he
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [v6_dif_t hfit] at he; dsimp only at he
      by_cases h43 : nh = nhRouting
      · rw [v6_if_t h43] at he
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [v6_if_t hsl] at he; simp at he
        · rw [v6_if_f hsl] at he
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ he
      · rw [v6_if_f h43] at he
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos0 basePl (pos0 + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ =>
          rw [hws] at he
          rcases walkOptions_soft_only _ _ _ _ _ _ he with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        | none =>
          rw [hws] at he; simp only [List.mem_append] at he
          rcases he with h1 | h2
          · rcases walkOptions_soft_only _ _ _ _ _ _ h1 with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ h2
    · rw [v6_dif_f hfit] at he; simp at he
  rw [v6_if_f c3] at he
  by_cases c4 : nh = nhFragment
  · rw [v6_if_t c4] at he
    by_cases hpl : pl > 65535; · rw [v6_if_t hpl] at he; simp at he
    rw [v6_if_f hpl] at he
    by_cases hl8 : l.length < 8; · rw [v6_dif_t hl8] at he; simp at he
    rw [v6_dif_f hl8] at he
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop; · rw [v6_if_t h00] at he; simp at he
    rw [v6_if_f h00] at he
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [v6_if_t hatom] at he
      exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ he
    · rw [v6_if_f hatom] at he; dsimp only at he
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos0 - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos0 + 2)] else [])
      by_cases herrs : errs = [] <;> simp only [herrs, ↓reduceIte] at he <;>
        (split_ifs at he <;> simp at he; exact Or.inr (Or.inr he))
  rw [v6_if_f c4] at he
  by_cases c5 : nh = nhAuth; · rw [v6_if_t c5] at he; split_ifs at he <;> simp at he
  rw [v6_if_f c5] at he
  by_cases c6 : nh = 50; · rw [v6_if_t c6] at he; split_ifs at he <;> simp at he
  rw [v6_if_f c6] at he
  split_ifs at he <;> simp at he



/-- Any IPv6 header error with a byte pointer `pos > U32.max` can only arise on a
>4 GiB jumbogram (`2 ^ 32 ≤ limit6 pkt`). -/
theorem ipv6HasError_pos_le_limit6 (pkt : Bytes) (e : Ipv6Error)
    (he : Ipv6HasError Ipv6Walk.C pkt e) :
    match e with
    | .optionUnrecognized p _ | .hopByHopMisplaced p | .routingUnrecognized p
    | .fragmentTooLong p | .jumboMalformed p =>
      U32.max < p → 2 ^ 32 ≤ limit6 pkt
    | _ => True := by
  have h2100 : (2100 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
  have hu32 : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
  have hb41 : byteAt pkt 41 < 256 := by
    unfold byteAt; cases pkt[41]? with | none => simp | some b => simpa using b.toNat_lt
  cases e with
  | optionUnrecognized pos act =>
    intro hgt
    obtain ⟨_, _, hrest⟩ := he
    rcases hrest with hearly | ⟨_, hwalk_e⟩
    · unfold v6EarlyHbhError at hearly
      split_ifs at hearly with hc
      have hstop := (walkOptions_unrec_action Ipv6Walk.C true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42).2 pos act hearly
      have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by unfold slice; simp [List.length_take]
      omega
    · unfold ipv6Walk at hwalk_e
      by_cases hmj : v6PayloadLength pkt = 0 ∧ v6NextHeader pkt = nhHopByHop ∧ v6ValidJumboField pkt = none
      · rw [v6_if_t hmj] at hwalk_e
        by_cases h48 : pkt.length ≥ 48 + 8 * byteAt pkt 41
        · rw [v6_if_t h48] at hwalk_e; dsimp only at hwalk_e
          cases hws : (walkOptions Ipv6Walk.C true 40 0 42 (slice pkt 42 (6 + 8 * byteAt pkt 41))).stop with
          | some err =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · exact False.elim ((walkOptions_unrec_action Ipv6Walk.C true 40 0 _ 42).1 _ hs pos act rfl)
            · simp only [Except.error.injEq] at heq; subst heq; simp only [List.mem_singleton] at hm; subst hm
              have hstop := (walkOptions_unrec_action Ipv6Walk.C true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42).2 pos act hws
              have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by unfold slice; simp [List.length_take]
              omega
          | none =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · exact False.elim ((walkOptions_unrec_action Ipv6Walk.C true 40 0 _ 42).1 _ hs pos act rfl)
            · simp only [Except.error.injEq] at heq; subst heq; simp at hm
        · rw [v6_if_f h48] at hwalk_e
          rcases hwalk_e with hs | ⟨es, heq, hm⟩
          · simp at hs
          · simp only [Except.error.injEq] at heq; subst heq; simp at hm
      · rw [v6_if_f hmj] at hwalk_e
        obtain ⟨hsoft, hres⟩ := walkChain_unrec_action Ipv6Walk.C (v6PacketPayloadLength pkt) (v6PayloadLength pkt)
          (v6Payload pkt) (v6NextHeader pkt) 6 40 true
        rcases hwalk_e with hs | ⟨es, heq, hm⟩
        · exact False.elim (hsoft pos act hs)
        · obtain ⟨_, hlt, _⟩ := hres es pos act heq hm
          have hpl_l : (v6Payload pkt).length ≤ v6PacketPayloadLength pkt := by unfold v6Payload slice; simp [List.length_take]
          unfold limit6 payloadLength6; omega
  | hopByHopMisplaced pos | routingUnrecognized pos | fragmentTooLong pos | jumboMalformed pos =>
    intro hgt
    obtain ⟨_, _, hrest⟩ := he
    rcases hrest with hearly | ⟨_, hwalk_e⟩
    · unfold v6EarlyHbhError at hearly
      split_ifs at hearly with hc
      have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by unfold slice; simp [List.length_take]
      first
      | (have hjb := walkOptions_jumbo_pos true 40 0 _ 42 pos (by omega) hearly; omega)
      | (exfalso; obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 true 40 0 _ 42 _ hearly
         first | exact h1 pos rfl | exact h2 pos rfl | exact h3 pos rfl)
    · unfold ipv6Walk at hwalk_e
      by_cases hmj : v6PayloadLength pkt = 0 ∧ v6NextHeader pkt = nhHopByHop ∧ v6ValidJumboField pkt = none
      · rw [v6_if_t hmj] at hwalk_e
        by_cases h48 : pkt.length ≥ 48 + 8 * byteAt pkt 41
        · rw [v6_if_t h48] at hwalk_e; dsimp only at hwalk_e
          cases hws : (walkOptions Ipv6Walk.C true 40 0 42 (slice pkt 42 (6 + 8 * byteAt pkt 41))).stop with
          | some err =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · rcases walkOptions_soft_only _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · simp only [Except.error.injEq] at heq; subst heq; simp only [List.mem_singleton] at hm; subst hm
              have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by unfold slice; simp [List.length_take]
              first
              | (have hjb := walkOptions_jumbo_pos true 40 0 _ 42 pos (by omega) hws; omega)
              | (exfalso; obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 true 40 0 _ 42 _ hws
                 first | exact h1 pos rfl | exact h2 pos rfl | exact h3 pos rfl)
          | none =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · rcases walkOptions_soft_only _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · simp only [Except.error.injEq] at heq; subst heq; simp at hm; try (subst hm; omega)
        · rw [v6_if_f h48] at hwalk_e
          rcases hwalk_e with hs | ⟨es, heq, hm⟩
          · simp at hs
          · simp only [Except.error.injEq] at heq; subst heq; simp at hm; try (subst hm; omega)
      · rw [v6_if_f hmj] at hwalk_e
        rcases hwalk_e with hs | ⟨es, heq, hm⟩
        · rcases walkChain_soft_only _ _ _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h
        · have hb := (walkChain_pos_bounds (v6PacketPayloadLength pkt) (v6PayloadLength pkt)
            (v6Payload pkt) (v6NextHeader pkt) 6 40 true (by omega)).2 es _ heq hm
          have hpl_l : (v6Payload pkt).length ≤ v6PacketPayloadLength pkt := by unfold v6Payload slice; simp [List.length_take]
          dsimp only at hb; unfold limit6 payloadLength6; omega
  | _ => trivial

end IpLayerV6
