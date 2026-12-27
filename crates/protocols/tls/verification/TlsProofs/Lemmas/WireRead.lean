import TlsProofs.Lemmas.WireRead.Core

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord

namespace TlsWireRead

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! ## Readers of one grammar's values -/

/-- Propagating an error through `?`. -/
macro "err_simp" : tactic => `(tactic| simp only [core.result.Result.Insts.CoreOpsTry.branch,
  bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, WP.spec_ok, WP.uncurry'_pair])

theorem take_len (r : Rd) (w : Nat) (h : w ≤ (win r).length) : ((win r).take w).length = w := by
  rw [List.length_take]; omega

/-- A valid `opaqueVec` encoding: its length field, then the body. -/
theorem opaque_parts (lo hi w : Nat) (hwid : Tls.lenWidth hi = w) (pre : List U8) (x : Tls.Bytes)
    (hx : (Tls.opaqueVec ⟨lo, hi⟩).Parses (octs pre) x) :
    octs pre = Tls.be w x.length ++ x ∧ lo ≤ x.length ∧ x.length ≤ hi := by
  obtain ⟨⟨h1, h2⟩, he⟩ := hx
  refine ⟨?_, h1, h2⟩
  rw [← he]; simp only [Tls.opaqueVec, Tls.vec, hwid]

theorem vector_sound (w : Usize) (h3 : w.val ≤ 3) (hi : Nat) (hwid : Tls.lenWidth hi = w.val)
    (hhi : hi + 1 = 256 ^ w.val) :
    Sound (fun r => tls.wire.Reader.vector r w) (Tls.opaqueVec ⟨0, hi⟩) (fun _ => True) spanIs := by
  intro r hw
  refine WP.spec_mono (vector_spec r w hw h3) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc1 hc2
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨rfl, hm⟩ := h
    exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
  · obtain ⟨s, rfl, hs, he, hm⟩ := h
    have hlt := beOf_lt ((win r).take w.val)
    rw [take_len r w.val (by omega)] at hlt
    refine ⟨_, by omega, hm, fun v hv => ?_⟩
    cases hv
    exact ⟨_, vector_sound_core r w hw h3 0 hi hwid s r' hs he hm hc2 hc1 (by omega) (by omega),
      trivial, rfl⟩

theorem vector_complete (w : Usize) (h3 : w.val ≤ 3) (hi : Nat) (hwid : Tls.lenWidth hi = w.val)
    (hhi : hi < 256 ^ w.val) (lo : Nat) :
    Complete (fun r => tls.wire.Reader.vector r w) (Tls.opaqueVec ⟨lo, hi⟩) (fun _ => True)
      spanIs := by
  intro r hw pre tail x hwin hx _
  obtain ⟨hpre, -, hle⟩ := opaque_parts lo hi w.val hwid pre x hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val x hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  refine WP.spec_mono (vector_spec r w hw h3) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rw [hn] at h
  have c1 : ¬ (win r).length < w.val := by omega
  have c2 : ¬ (win r).length - w.val < x.length := by omega
  simp only [c1, c2, ↓reduceIte] at h
  obtain ⟨s, rfl, hs, he, hm⟩ := h
  refine ⟨s, rfl, by rw [← hlen]; exact hm, ?_⟩
  show octs (seg r.bytes.val s.start.val s.end.val) = x
  rw [seg_vector r r' w.val x.length s hw hs he hm (by omega), hbody]

theorem nonempty_eq (s : fictionet_codec.parse.Span) :
    tls.nonempty s = ok (if s.end.val ≤ s.start.val then .Err .Length else .Ok ()) := by
  unfold tls.nonempty fictionet_codec.parse.Span.is_empty
  simp only [bind_ok]
  by_cases h : s.end.val ≤ s.start.val
  · have h' : s.end ≤ s.start := h
    simp [h', h]
  · have h' : ¬ s.end ≤ s.start := h
    simp [h', h]

theorem read_nonempty_sound (w : Usize) (h3 : w.val ≤ 3) (hi : Nat)
    (hwid : Tls.lenWidth hi = w.val) (hhi : hi + 1 = 256 ^ w.val) :
    Sound (fun r => tls.read_nonempty r w) (Tls.opaqueVec ⟨1, hi⟩) (fun _ => True) spanIs := by
  intro r hw
  unfold tls.read_nonempty
  step with vector_spec r w hw h3 as ⟨out, r1, h⟩
  split_ifs at h with hc1 hc2
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨rfl, hm⟩ := h
    err_simp
    exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
  · obtain ⟨s, rfl, hs, he, hm⟩ := h
    have hlt := beOf_lt ((win r).take w.val)
    rw [take_len r w.val (by omega)] at hlt
    have hse : s.end.val = s.start.val + beOf 0 ((win r).take w.val) := by
      rw [he, hm.2.2, hs]; omega
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, nonempty_eq]
    by_cases h0 : s.end.val ≤ s.start.val
    · simp only [h0, ↓reduceIte]
      err_simp
      exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
    · simp only [h0, ↓reduceIte]
      err_simp
      refine ⟨_, by omega, hm, fun v hv => ?_⟩
      cases hv
      exact ⟨_, vector_sound_core r w hw h3 1 hi hwid s r1 hs he hm hc2 hc1 (by omega)
        (by omega), trivial, rfl⟩

theorem read_nonempty_complete (w : Usize) (h3 : w.val ≤ 3) (hi : Nat)
    (hwid : Tls.lenWidth hi = w.val) (hhi : hi < 256 ^ w.val) :
    Complete (fun r => tls.read_nonempty r w) (Tls.opaqueVec ⟨1, hi⟩) (fun _ => True) spanIs := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, hlo, -⟩ := opaque_parts 1 hi w.val hwid pre x hx
  unfold tls.read_nonempty
  step with vector_complete w h3 hi hwid hhi 1 r hw pre tail x hwin hx trivial as ⟨out, r1, h⟩
  obtain ⟨s, rfl, hm, hs⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, nonempty_eq]
  have h0 : ¬ s.end.val ≤ s.start.val := by
    intro h
    have : seg r.bytes.val s.start.val s.end.val = [] := by simp [seg]; omega
    have hx0 := hs
    simp only [spanIs, this] at hx0
    rw [← hx0] at hlo; simp [octs] at hlo
  simp only [h0, ↓reduceIte]
  err_simp
  exact ⟨s, rfl, hm, hs⟩

theorem within_eq (n lo hi : Usize) :
    tls.within n lo hi = ok (if n.val < lo.val ∨ hi.val < n.val then .Err .Length else .Ok ()) := by
  unfold tls.within
  by_cases h1 : n.val < lo.val
  · have : n < lo := h1
    simp [this, h1]
  · have : ¬ n < lo := h1
    by_cases h2 : hi.val < n.val
    · have : n > hi := h2
      simp [*]
    · have : ¬ n > hi := h2
      simp [*]

theorem pairs_eq (n lo hi : Usize) :
    tls.pairs n lo hi = ok (if n.val < lo.val ∨ hi.val < n.val ∨ n.val % 2 ≠ 0 then .Err .Length
      else .Ok ()) := by
  unfold tls.pairs
  by_cases h1 : n.val < lo.val
  · have : n < lo := h1
    simp [this, h1]
  · have : ¬ n < lo := h1
    by_cases h2 : hi.val < n.val
    · have : n > hi := h2
      simp [*]
    · have : ¬ n > hi := h2
      simp only [this, h1, h2, ↓reduceIte, bind_ok, core.num.Usize.is_multiple_of,
        UScalar.is_multiple_of, false_or]
      by_cases h3 : n.val % 2 = 0
      · simp [h3]; omega
      · simp [h3]

/-- `read_bounded`: a length of `w` octets at most `max`, then that many octets. -/
theorem read_bounded_sound (w : Usize) (h3 : w.val ≤ 3) (mx : Usize) (m : Nat) (hmv : mx.val = m)
    (hwid : Tls.lenWidth m = w.val) :
    Sound (fun r => tls.read_bounded r w mx) (Tls.opaqueVec ⟨0, m⟩) (fun _ => True) spanIs := by
  subst hmv
  intro r hw
  have hl := win_length r hw
  unfold tls.read_bounded
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have h24 := pow_le_24 w.val h3
    have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, within_eq]
    by_cases hw0 : (UScalar.cast .Usize v).val < (0#usize).val ∨ mx.val < (UScalar.cast .Usize v).val
    · simp only [hw0, ↓reduceIte]
      err_simp
      exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
    · simp only [hw0, ↓reduceIte, bind_ok]
      have hwf1 : Wf r1 := wf_moved hw hm (by omega)
      have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
      step with span_spec r1 (UScalar.cast .Usize v) hwf1 as ⟨out2, r2, h2⟩
      split_ifs at h2 with hc2
      · obtain ⟨rfl, rfl⟩ := h2
        exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
      · obtain ⟨rfl, hm2⟩ := h2
        have hmm := moved_trans hm hm2
        rw [hn, hv] at hmm
        refine ⟨_, by omega, hmm, fun s hs => ?_⟩
        cases hs
        rw [hn, hv] at hc2 hw0
        exact ⟨_, vector_sound_core r w hw h3 0 mx.val hwid _ r2 hm.2.2 rfl hmm (by omega) hc1
          (by omega) (by omega), trivial, rfl⟩

theorem read_bounded_complete (w : Usize) (h3 : w.val ≤ 3) (mx : Usize) (m : Nat) (hmv : mx.val = m)
    (hwid : Tls.lenWidth m = w.val) (hmx : m < 256 ^ w.val) :
    Complete (fun r => tls.read_bounded r w mx) (Tls.opaqueVec ⟨0, m⟩) (fun _ => True)
      spanIs := by
  subst hmv
  intro r hw pre tail x hwin hx _
  have hl := win_length r hw
  obtain ⟨hpre, -, hle⟩ := opaque_parts 0 mx.val w.val hwid pre x hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val x hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  unfold tls.read_bounded
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  have hc1 : ¬ (win r).length < w.val := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  have h24 := pow_le_24 w.val h3
  rw [hn] at hv
  have hcn : (UScalar.cast .Usize v).val = x.length := by rw [cast_usize_val v (by omega), hv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, within_eq]
  have hw0 : ¬ ((UScalar.cast .Usize v).val < (0#usize).val ∨ mx.val < (UScalar.cast .Usize v).val) := by
    rw [hcn]; simp; omega
  simp only [hw0, ↓reduceIte, bind_ok]
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
  step with span_spec r1 (UScalar.cast .Usize v) hwf1 as ⟨out2, r2, h2⟩
  have hc2 : ¬ (win r1).length < (UScalar.cast .Usize v).val := by omega
  simp only [hc2, ↓reduceIte] at h2
  obtain ⟨rfl, hm2⟩ := h2
  have hmm := moved_trans hm hm2
  rw [hcn] at hmm
  refine ⟨_, rfl, by rw [← hlen]; exact hmm, ?_⟩
  show octs (seg r.bytes.val r1.at.val r2.at.val) = x
  have hsv := seg_vector r r2 w.val x.length ⟨r1.at, r2.at⟩ hw hm.2.2 rfl hmm (by omega)
  simp only at hsv
  rw [hsv, hbody]

/-- The spec's `uint16` of a translated one. -/
def u16Is (_ : List U8) (v : U16) (x : UInt16) : Prop := x.toNat = v.val
/-- The spec's `uint32` of a translated one. -/
def u32Is (_ : List U8) (v : U32) (x : UInt32) : Prop := x.toNat = v.val
/-- The spec's `uint8` of a translated one. -/
def u8Is (_ : List U8) (v : U8) (x : UInt8) : Prop := x.toNat = v.val

/-- One `uint8`. -/
def u8G : Tls.Grammar UInt8 := Tls.certificateTypeG

theorem u16_spec (r : Rd) (hw : Wf r) :
    tls.wire.Reader.u16 r ⦃ out r' =>
      if (win r).length < 2 then out = .Err .Cut ∧ r' = r
      else (∃ v, out = .Ok v ∧ v.val = beOf 0 ((win r).take 2)) ∧ Moved r r' 2 ⦄ := by
  unfold tls.wire.Reader.u16
  step with number_spec r 2#usize hw (by simp) as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    simp [hc]
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, WP.spec_ok,
      WP.uncurry'_pair, hc, ↓reduceIte]
    exact ⟨⟨_, rfl, by rw [cast_u16_val v (by rw [hv]; simpa using hlt), hv]⟩, hm⟩

theorem u32_spec (r : Rd) (hw : Wf r) :
    tls.wire.Reader.u32 r ⦃ out r' =>
      if (win r).length < 4 then out = .Err .Cut ∧ r' = r
      else (∃ v, out = .Ok v ∧ v.val = beOf 0 ((win r).take 4)) ∧ Moved r r' 4 ⦄ := by
  unfold tls.wire.Reader.u32
  step with number_spec r 4#usize hw (by simp) as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    simp [hc]
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, WP.spec_ok,
      WP.uncurry'_pair, hc, ↓reduceIte]
    exact ⟨⟨_, rfl, by rw [cast_u32_val v (by rw [hv]; simpa using hlt), hv]⟩, hm⟩

theorem u16_sound : Sound tls.wire.Reader.u16 Tls.u16G (fun _ => True) u16Is := by
  intro r hw
  refine WP.spec_mono (u16_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm⟩ := h
    refine ⟨2, by omega, hm, fun v' hv' => ?_⟩
    cases hv'
    have hlt := beOf_lt ((win r).take 2)
    rw [take_len r 2 (by omega)] at hlt
    refine ⟨UInt16.ofNat v.val, ⟨trivial, ?_⟩, trivial, ?_⟩
    · show Tls.be 2 (UInt16.ofNat v.val).toNat = _
      have := be_beOf ((win r).take 2)
      rw [take_len r 2 (by omega)] at this
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hv]; simpa using hlt), hv, this]
    · show (UInt16.ofNat v.val).toNat = v.val
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hv]; simpa using hlt)]

theorem u16_complete : Complete tls.wire.Reader.u16 Tls.u16G (fun _ => True) u16Is := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, he⟩ := hx
  have hpre : octs pre = Tls.be 2 x.toNat := he.symm
  have hlen : pre.length = 2 := by
    have := congrArg List.length hpre; simpa [be_length] using this
  have hL : 2 ≤ (win r).length := by rw [hwin, List.length_append]; omega
  have htake : (win r).take 2 = pre := by rw [hwin, List.take_left' hlen]
  have hb : beOf 0 ((win r).take 2) = x.toNat := by
    rw [htake]; apply beOf_of_be pre x.toNat (by rw [hlen]; exact hpre)
    rw [hlen]; have := x.toNat_lt; simpa using this
  refine WP.spec_mono (u16_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have hc : ¬ (win r).length < 2 := by omega
  simp only [hc, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm⟩ := h
  exact ⟨v, rfl, by rw [hlen]; exact hm, by show x.toNat = v.val; rw [hv, hb]⟩

theorem u32_sound : Sound tls.wire.Reader.u32 Tls.u32G (fun _ => True) u32Is := by
  intro r hw
  refine WP.spec_mono (u32_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm⟩ := h
    refine ⟨4, by omega, hm, fun v' hv' => ?_⟩
    cases hv'
    have hlt := beOf_lt ((win r).take 4)
    rw [take_len r 4 (by omega)] at hlt
    refine ⟨UInt32.ofNat v.val, ⟨trivial, ?_⟩, trivial, ?_⟩
    · show Tls.be 4 (UInt32.ofNat v.val).toNat = _
      have := be_beOf ((win r).take 4)
      rw [take_len r 4 (by omega)] at this
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hv]; simpa using hlt), hv, this]
    · show (UInt32.ofNat v.val).toNat = v.val
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by rw [hv]; simpa using hlt)]

theorem u32_complete : Complete tls.wire.Reader.u32 Tls.u32G (fun _ => True) u32Is := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, he⟩ := hx
  have hpre : octs pre = Tls.be 4 x.toNat := he.symm
  have hlen : pre.length = 4 := by
    have := congrArg List.length hpre; simpa [be_length] using this
  have hL : 4 ≤ (win r).length := by rw [hwin, List.length_append]; omega
  have htake : (win r).take 4 = pre := by rw [hwin, List.take_left' hlen]
  have hb : beOf 0 ((win r).take 4) = x.toNat := by
    rw [htake]; apply beOf_of_be pre x.toNat (by rw [hlen]; exact hpre)
    rw [hlen]; have := x.toNat_lt; simpa using this
  refine WP.spec_mono (u32_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have hc : ¬ (win r).length < 4 := by omega
  simp only [hc, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm⟩ := h
  exact ⟨v, rfl, by rw [hlen]; exact hm, by show x.toNat = v.val; rw [hv, hb]⟩

theorem byte_sound : Sound tls.wire.Reader.byte u8G (fun _ => True) u8Is := by
  intro r hw
  refine WP.spec_mono (byte_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨rfl, hm⟩ := h
    refine ⟨1, by omega, hm, fun v' hv' => ?_⟩
    cases hv'
    refine ⟨oct (win r)[0]!, ⟨trivial, ?_⟩, trivial, rfl⟩
    show [oct (win r)[0]!] = octs ((win r).take 1)
    obtain ⟨b, l, hbl⟩ : ∃ b l, win r = b :: l := by
      cases h : win r with
      | nil => rw [h] at hc; simp at hc
      | cons b l => exact ⟨b, l, rfl⟩
    rw [hbl]; rfl

theorem byte_complete : Complete tls.wire.Reader.byte u8G (fun _ => True) u8Is := by
  intro r hw pre tail x hwin hx _
  obtain ⟨-, he⟩ := hx
  have hpre : octs pre = [x] := he.symm
  obtain ⟨b, hb⟩ : ∃ b, pre = [b] := by
    cases pre with
    | nil => simp [octs] at hpre
    | cons b l =>
      cases l with
      | nil => exact ⟨b, rfl⟩
      | cons c l => simp [octs] at hpre
  subst hb
  have hbx : oct b = x := by simpa [octs] using hpre
  refine WP.spec_mono (byte_spec r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  have hc : ¬ (win r).length < 1 := by rw [hwin]; simp
  simp only [hc, ↓reduceIte] at h
  obtain ⟨rfl, hm⟩ := h
  refine ⟨_, rfl, hm, ?_⟩
  show x.toNat = (win r)[0]!.val
  rw [hwin, ← hbx]; rfl


/-! ## Length-prefixed lists -/

theorem prefix_octs (r r1 : Rd) (w n : Nat) (hm : Moved r r1 w) (hw : w ≤ (win r).length)
    (hn : beOf 0 ((win r).take w) = n) (body : Tls.Bytes) (hb : body = octs ((win r1).take n))
    (hbl : body.length = n) :
    octs ((win r).take (w + n)) = Tls.be w body.length ++ body := by
  rw [take_moved hm hw, octs_append, hbl, ← hb]
  congr 1
  have := be_beOf ((win r).take w)
  rw [take_len r w hw, hn] at this
  exact this.symm

theorem listVec_parts {α : Type} (g : Tls.Grammar α) (lo hi w : Nat) (hwid : Tls.lenWidth hi = w)
    (pre : List U8) (xs : List α) (hx : (Tls.listVec ⟨lo, hi⟩ g).Parses (octs pre) xs) :
    octs pre = Tls.be w (xs.flatMap g.enc).length ++ xs.flatMap g.enc ∧ (∀ x ∈ xs, g.syn x) ∧
      lo ≤ (xs.flatMap g.enc).length ∧ (xs.flatMap g.enc).length ≤ hi := by
  obtain ⟨⟨hs, h1, h2⟩, he⟩ := hx
  refine ⟨?_, hs, h1, h2⟩
  rw [← he]; simp only [Tls.listVec, Tls.vec, hwid]

/-- The items of a list `list_of` read from `r1` after a length field of
`w` octets at `r`, as a valid `listVec` encoding. -/
theorem list_parse {α : Type} (g : Tls.Grammar α) (lo hi : Nat) (r r1 : Rd) (w n : Nat)
    (hwid : Tls.lenWidth hi = w) (hm : Moved r r1 w) (hw : w ≤ (win r).length)
    (hn : beOf 0 ((win r).take w) = n) (hlo : lo ≤ n) (hhi : n ≤ hi) (hw1 : Wf r1)
    (hk : n ≤ (win r1).length) (xs : List α) (hsyn : ∀ x ∈ xs, g.syn x)
    (hflat : xs.flatMap g.enc = octs ((win r1).take n)) :
    (Tls.listVec ⟨lo, hi⟩ g).Parses (octs ((win r).take (w + n))) xs := by
  have hbl : (xs.flatMap g.enc).length = n := by rw [hflat, octs_length, take_len r1 n hk]
  refine ⟨⟨hsyn, by rw [hbl]; exact hlo, by rw [hbl]; exact hhi⟩, ?_⟩
  rw [prefix_octs r r1 w n hm hw hn _ hflat hbl]
  simp only [Tls.listVec, Tls.vec, hwid]

/-- `read_list`: a length of `w` octets within `lo..hi`, then the items it covers. -/
theorem read_list_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (P : α → Prop)
    (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel) (w : Usize) (h3 : w.val ≤ 3)
    (lo hi : Usize) (l h : Nat) (hlv : lo.val = l) (hhv : hi.val = h) (hwid : Tls.lenWidth h = w.val) :
    Sound (fun r => tls.read_list inst r w lo hi) (Tls.listVec ⟨l, h⟩ g)
      (fun xs => ∀ x ∈ xs, P x) (listIs g) := by
  subst hlv; subst hhv
  intro r hw
  have hl := win_length r hw
  unfold tls.read_list
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have h24 := pow_le_24 w.val h3
    have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, within_eq]
    by_cases hw0 : (UScalar.cast .Usize v).val < lo.val ∨ hi.val < (UScalar.cast .Usize v).val
    · simp only [hw0, ↓reduceIte]
      err_simp
      exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
    · simp only [hw0, ↓reduceIte, bind_ok]
      have hwf1 : Wf r1 := wf_moved hw hm (by omega)
      have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
      refine WP.spec_mono (list_of_sound inst g P rel hs r1 _ hwf1) ?_
      rintro ⟨out2, r2⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      obtain ⟨k, hk, hm2, hl2⟩ := h2
      refine ⟨w.val + k, by omega, moved_trans hm hm2, fun l hl' => ?_⟩
      obtain ⟨hkn, xs, hxs, hlist, hflat⟩ := hl2 l hl'
      rw [hn] at hkn
      subst hkn
      rw [hn] at hw0
      refine ⟨xs, list_parse g lo.val hi.val r r1 w.val v.val hwid hm (by omega) hv.symm
        (by omega) (by omega) hwf1 hk xs (fun x hx => (hxs x hx).1) hflat,
        fun x hx => (hxs x hx).2, ?_⟩
      rw [hm.1] at hlist
      exact hlist

theorem read_list_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (Q : α → Prop)
    (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel)
    (hne : ∀ x, g.syn x → g.enc x ≠ []) (w : Usize) (h3 : w.val ≤ 3)
    (lo hi : Usize) (l h : Nat) (hlv : lo.val = l) (hhv : hi.val = h) (hwid : Tls.lenWidth h = w.val) (hhi : h < 256 ^ w.val) :
    Complete (fun r => tls.read_list inst r w lo hi) (Tls.listVec ⟨l, h⟩ g)
      (fun xs => ∀ x ∈ xs, Q x) (listIs g) := by
  subst hlv; subst hhv
  intro r hw pre tail xs hwin hx hq
  have hl := win_length r hw
  obtain ⟨hpre, hsyn, hlo, hle⟩ := listVec_parts g lo.val hi.val w.val hwid pre xs hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val _ hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  unfold tls.read_list
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  have hc1 : ¬ (win r).length < w.val := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  have h24 := pow_le_24 w.val h3
  rw [hn] at hv
  have hcn : (UScalar.cast .Usize v).val = (xs.flatMap g.enc).length := by
    rw [cast_usize_val v (by omega), hv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, within_eq]
  have hw0 : ¬ ((UScalar.cast .Usize v).val < lo.val ∨ hi.val < (UScalar.cast .Usize v).val) := by
    rw [hcn]; omega
  simp only [hw0, ↓reduceIte, bind_ok]
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
  refine WP.spec_mono (list_of_complete inst g Q rel hc r1 _ hwf1 xs
    (fun x hx => ⟨hsyn x hx, hq x hx, hne x (hsyn x hx)⟩) (by omega)
    (by rw [hcn, win_moved hm, hbody])) ?_
  rintro ⟨out2, r2⟩ h2
  simp only [WP.uncurry'_pair] at h2 ⊢
  obtain ⟨l, rfl, hm2, hlist⟩ := h2
  refine ⟨l, rfl, ?_, by rw [← hm.1]; exact hlist⟩
  have := moved_trans hm hm2
  rw [hcn, hlen] at this
  exact this

/-- `list`: a length of `w` octets, then the items it covers. -/
theorem list_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (P : α → Prop)
    (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel) (w : Usize) (h3 : w.val ≤ 3)
    (hi : Nat) (hwid : Tls.lenWidth hi = w.val) (hhi : hi + 1 = 256 ^ w.val) :
    Sound (fun r => tls.wire.Reader.list inst r w) (Tls.listVec ⟨0, hi⟩ g)
      (fun xs => ∀ x ∈ xs, P x) (listIs g) := by
  intro r hw
  have hl := win_length r hw
  unfold tls.wire.Reader.list
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have h24 := pow_le_24 w.val h3
    have hwf1 : Wf r1 := wf_moved hw hm (by omega)
    have hl1 := left_val r1 hwf1
    have hl1' : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
    have hcast : (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val =
        (win r).length - w.val := by rw [cast_u64_val, hl1, hl1']
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [TlsCiphertext13.left_eq]
    simp only [bind_ok, lift]
    by_cases hc2 : (win r).length - w.val < v.val
    · have hgt : v > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
        show (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val < v.val
        omega
      simp only [hgt, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
    · have hgt : ¬ v > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
        show ¬ (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val < v.val
        omega
      simp only [hgt, ↓reduceIte]
      have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
      refine WP.spec_mono (list_of_sound inst g P rel hs r1 _ hwf1) ?_
      rintro ⟨out2, r2⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      obtain ⟨k, hk, hm2, hl2⟩ := h2
      refine ⟨w.val + k, by omega, moved_trans hm hm2, fun l hl' => ?_⟩
      obtain ⟨hkn, xs, hxs, hlist, hflat⟩ := hl2 l hl'
      rw [hn] at hkn
      subst hkn
      refine ⟨xs, list_parse g 0 hi r r1 w.val v.val hwid hm (by omega) hv.symm
        (by omega) (by omega) hwf1 hk xs (fun x hx => (hxs x hx).1) hflat,
        fun x hx => (hxs x hx).2, ?_⟩
      rw [hm.1] at hlist
      exact hlist

theorem list_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α) (Q : α → Prop)
    (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel)
    (hne : ∀ x, g.syn x → g.enc x ≠ []) (w : Usize) (h3 : w.val ≤ 3)
    (hi : Nat) (hwid : Tls.lenWidth hi = w.val) (hhi : hi < 256 ^ w.val) :
    Complete (fun r => tls.wire.Reader.list inst r w) (Tls.listVec ⟨0, hi⟩ g)
      (fun xs => ∀ x ∈ xs, Q x) (listIs g) := by
  intro r hw pre tail xs hwin hx hq
  have hl := win_length r hw
  obtain ⟨hpre, hsyn, -, hle⟩ := listVec_parts g 0 hi w.val hwid pre xs hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val _ hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  unfold tls.wire.Reader.list
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  have hc1 : ¬ (win r).length < w.val := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  have h24 := pow_le_24 w.val h3
  rw [hn] at hv
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 := left_val r1 hwf1
  have hl1' : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
  have hcast : (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val =
      (win r).length - w.val := by rw [cast_u64_val, hl1, hl1']
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [TlsCiphertext13.left_eq]
  simp only [bind_ok, lift]
  have hgt : ¬ v > UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at) := by
    show ¬ (UScalar.cast .U64 (core.num.Usize.saturating_sub r1.end r1.at)).val < v.val
    omega
  simp only [hgt, ↓reduceIte]
  have hcn : (UScalar.cast .Usize v).val = (xs.flatMap g.enc).length := by
    rw [cast_usize_val v (by omega), hv]
  refine WP.spec_mono (list_of_complete inst g Q rel hc r1 _ hwf1 xs
    (fun x hx => ⟨hsyn x hx, hq x hx, hne x (hsyn x hx)⟩) (by omega)
    (by rw [hcn, win_moved hm, hbody])) ?_
  rintro ⟨out2, r2⟩ h2
  simp only [WP.uncurry'_pair] at h2 ⊢
  obtain ⟨l, rfl, hm2, hlist⟩ := h2
  refine ⟨l, rfl, ?_, by rw [← hm.1]; exact hlist⟩
  have := moved_trans hm hm2
  rw [hcn, hlen] at this
  exact this

theorem u16_item_sound :
    Sound U16.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.u16G (fun _ => True) u16Is := by
  intro r hw; unfold U16.Insts.Fictionet_proto_tlsTlsWireWire.read_from; exact u16_sound r hw

theorem u16_item_complete :
    Complete U16.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.u16G (fun _ => True) u16Is := by
  intro r hw pre tail x hwin hx hq
  unfold U16.Insts.Fictionet_proto_tlsTlsWireWire.read_from; exact u16_complete r hw pre tail x hwin hx hq

theorem u8_item_sound :
    Sound U8.Insts.Fictionet_proto_tlsTlsWireWire.read_from u8G (fun _ => True) u8Is := by
  intro r hw; unfold U8.Insts.Fictionet_proto_tlsTlsWireWire.read_from; exact byte_sound r hw

theorem u8_item_complete :
    Complete U8.Insts.Fictionet_proto_tlsTlsWireWire.read_from u8G (fun _ => True) u8Is := by
  intro r hw pre tail x hwin hx hq
  unfold U8.Insts.Fictionet_proto_tlsTlsWireWire.read_from; exact byte_complete r hw pre tail x hwin hx hq

theorem u16_ne (x : UInt16) : Tls.u16G.enc x ≠ [] := by
  intro h; have := congrArg List.length h; simp [Tls.u16G, Tls.u16, be_length] at this

theorem u8_ne (x : UInt8) : u8G.enc x ≠ [] := by
  simp [u8G, Tls.certificateTypeG, Tls.u8]

theorem flatMap_u8 (xs : List UInt8) : xs.flatMap u8G.enc = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, ih]; rfl

theorem flatMap_u16_length (xs : List UInt16) : (xs.flatMap Tls.u16).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, ih, Tls.u16, be_length,
      List.length_cons]; omega

/-- `read_pairs`: a length of `w` octets, even and within `lo..hi`, then the
`uint16` values it covers. -/
theorem read_pairs_sound (w : Usize) (h3 : w.val ≤ 3) (lo hi : Usize) (l h : Nat) (hlv : lo.val = l) (hhv : hi.val = h)
    (hwid : Tls.lenWidth h = w.val) :
    Sound (fun r => tls.read_pairs r w lo hi) (Tls.u16Vec ⟨l, h⟩) (fun _ => True)
      (listIs Tls.u16G) := by
  subst hlv; subst hhv
  intro r hw
  have hl := win_length r hw
  unfold tls.read_pairs
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  split_ifs at h with hc1
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
    have h24 := pow_le_24 w.val h3
    have hn : (UScalar.cast .Usize v).val = v.val := cast_usize_val v (by omega)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, pairs_eq]
    by_cases hw0 : (UScalar.cast .Usize v).val < lo.val ∨ hi.val < (UScalar.cast .Usize v).val ∨
        (UScalar.cast .Usize v).val % 2 ≠ 0
    · simp only [hw0, ↓reduceIte]
      err_simp
      exact ⟨w.val, by omega, hm, fun v hv => by cases hv⟩
    · simp only [hw0, ↓reduceIte, bind_ok]
      have hwf1 : Wf r1 := wf_moved hw hm (by omega)
      have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
      refine WP.spec_mono (list_of_sound _ Tls.u16G _ _ u16_item_sound r1 _ hwf1) ?_
      rintro ⟨out2, r2⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      obtain ⟨k, hk, hm2, hl2⟩ := h2
      refine ⟨w.val + k, by omega, moved_trans hm hm2, fun l hl' => ?_⟩
      obtain ⟨hkn, xs, hxs, hlist, hflat⟩ := hl2 l hl'
      rw [hn] at hkn
      subst hkn
      rw [hn] at hw0
      have hp := list_parse Tls.u16G lo.val hi.val r r1 w.val v.val hwid hm (by omega) hv.symm
        (by omega) (by omega) hwf1 hk xs (fun x hx => (hxs x hx).1) hflat
      obtain ⟨⟨-, h1, h2⟩, he⟩ := hp
      refine ⟨xs, ⟨⟨h1, h2⟩, ?_⟩, trivial, ?_⟩
      · rw [← he]; rfl
      · rw [hm.1] at hlist; exact hlist

theorem read_pairs_complete (w : Usize) (h3 : w.val ≤ 3) (lo hi : Usize) (l h : Nat) (hlv : lo.val = l) (hhv : hi.val = h)
    (hwid : Tls.lenWidth h = w.val) (hhi : h < 256 ^ w.val) :
    Complete (fun r => tls.read_pairs r w lo hi) (Tls.u16Vec ⟨l, h⟩) (fun _ => True)
      (listIs Tls.u16G) := by
  subst hlv; subst hhv
  intro r hw pre tail xs hwin hx _
  have hl := win_length r hw
  have hx' : (Tls.listVec ⟨lo.val, hi.val⟩ Tls.u16G).Parses (octs pre) xs := by
    obtain ⟨⟨h1, h2⟩, he⟩ := hx
    exact ⟨⟨fun _ _ => trivial, h1, h2⟩, he⟩
  obtain ⟨hpre, -, hlo, hle⟩ := listVec_parts Tls.u16G lo.val hi.val w.val hwid pre xs hx'
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail w.val _ hwin hpre (by omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  have heven : (xs.flatMap Tls.u16G.enc).length % 2 = 0 := by
    show (xs.flatMap Tls.u16).length % 2 = 0
    rw [flatMap_u16_length]; omega
  unfold tls.read_pairs
  step with number_spec r w hw (by omega) as ⟨out, r1, h⟩
  have hc1 : ¬ (win r).length < w.val := by omega
  simp only [hc1, ↓reduceIte] at h
  obtain ⟨⟨v, rfl, hv⟩, hm, hlt⟩ := h
  have h24 := pow_le_24 w.val h3
  rw [hn] at hv
  have hcn : (UScalar.cast .Usize v).val = (xs.flatMap Tls.u16G.enc).length := by
    rw [cast_usize_val v (by omega), hv]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift, pairs_eq]
  have hw0 : ¬ ((UScalar.cast .Usize v).val < lo.val ∨ hi.val < (UScalar.cast .Usize v).val ∨
      (UScalar.cast .Usize v).val % 2 ≠ 0) := by
    rw [hcn]; omega
  simp only [hw0, ↓reduceIte, bind_ok]
  have hwf1 : Wf r1 := wf_moved hw hm (by omega)
  have hl1 : (win r1).length = (win r).length - w.val := length_moved hw hm (by omega)
  refine WP.spec_mono (list_of_complete _ Tls.u16G _ _ u16_item_complete r1 _ hwf1 xs
    (fun x _ => ⟨trivial, trivial, u16_ne x⟩) (by omega)
    (by rw [hcn, win_moved hm, hbody])) ?_
  rintro ⟨out2, r2⟩ h2
  simp only [WP.uncurry'_pair] at h2 ⊢
  obtain ⟨l, rfl, hm2, hlist⟩ := h2
  refine ⟨l, rfl, ?_, by rw [← hm.1]; exact hlist⟩
  have := moved_trans hm hm2
  rw [hcn, hlen] at this
  exact this


/-! ## From the start of a slice -/

theorem wf_start (b : Slice U8) : Wf { bytes := b, «at» := 0#usize, «end» := Slice.len b } := by
  refine ⟨?_, ?_⟩
  · show (0#usize).val ≤ (Slice.len b).val; simp
  · show (Slice.len b).val ≤ b.val.length; rw [Slice.len_val]

theorem win_start (b : Slice U8) : win { bytes := b, «at» := 0#usize, «end» := Slice.len b } = b.val := by
  show seg b.val (0#usize).val (Slice.len b).val = b.val
  rw [Slice.len_val]
  simp [seg, Slice.length]

theorem octs_split (l : List U8) (A B : Tls.Bytes) (h : octs l = A ++ B) :
    ∃ l1 l2, l = l1 ++ l2 ∧ octs l1 = A ∧ octs l2 = B := by
  refine ⟨l.take A.length, l.drop A.length, (List.take_append_drop _ _).symm, ?_⟩
  have hs : octs l = octs (l.take A.length) ++ octs (l.drop A.length) := by
    rw [← octs_append, List.take_append_drop]
  rw [hs] at h
  have hlen : (octs (l.take A.length)).length = A.length := by
    have := congrArg List.length h
    simp only [List.length_append, octs_length, List.length_take, List.length_drop] at this ⊢
    omega
  exact List.append_inj h hlen

/-- Soundness from the start of a slice: what the reader reads is, at the
front of the slice, a valid encoding of a spec value related to it. -/
theorem top_sound {T α : Type} {f : Rd → Result (core.result.Result T tls.Error × Rd)}
    {g : Tls.Grammar α} {P : α → Prop} {rel : List U8 → T → α → Prop} (hs : Sound f g P rel)
    (b : Slice U8) :
    f { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r' => ∀ v, out = .Ok v →
      ∃ x, g.Parses (octs (b.val.take r'.at.val)) x ∧ P x ∧ rel b.val v x ⦄ := by
  refine WP.spec_mono (hs _ (wf_start b)) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨k, hk, hm, hv⟩ := h
  intro v hv'
  obtain ⟨x, hx, hp, hr⟩ := hv v hv'
  have hat : r'.at.val = k := by rw [hm.2.2]; simp
  refine ⟨x, ?_, hp, hr⟩
  rw [hat, ← win_start b]; exact hx

/-- Completeness from the start of a slice. -/
theorem top_complete {T α : Type} {f : Rd → Result (core.result.Result T tls.Error × Rd)}
    {g : Tls.Grammar α} {Q : α → Prop} {rel : List U8 → T → α → Prop} (hc : Complete f g Q rel)
    (b : Slice U8) (x : α) (tail : List U8) (hx : g.syn x) (hq : Q x)
    (hb : octs b.val = g.enc x ++ octs tail) :
    f { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r' =>
      ∃ v, out = .Ok v ∧ rel b.val v x ∧ r'.at.val = b.length - tail.length ⦄ := by
  obtain ⟨l1, l2, hl, h1, h2⟩ := octs_split b.val _ _ hb
  have : l2 = tail := octs_inj h2
  subst this
  refine WP.spec_mono (hc _ (wf_start b) l1 l2 x (by rw [win_start]; exact hl) ⟨hx, h1.symm⟩ hq) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, rfl, hm, hr⟩ := h
  refine ⟨v, rfl, hr, ?_⟩
  rw [hm.2.2]
  have := congrArg List.length hl
  simp only [List.length_append] at this
  simp [Slice.length]; omega

/-- Octets no front of which is a valid encoding are refused. -/
theorem top_unparsed {T α : Type} {f : Rd → Result (core.result.Result T tls.Error × Rd)}
    {g : Tls.Grammar α} {P : α → Prop} {rel : List U8 → T → α → Prop} (hs : Sound f g P rel)
    (b : Slice U8) (h : ∀ n x, ¬ g.Parses (octs (b.val.take n)) x) :
    f { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ := by
  refine WP.spec_mono (top_sound hs b) ?_
  rintro ⟨out, r'⟩ hs'
  simp only [WP.uncurry'_pair] at hs' ⊢
  cases out with
  | Ok v => obtain ⟨x, hx, -⟩ := hs' v rfl; exact absurd hx (h _ _)
  | Err e => exact ⟨e, rfl⟩


end TlsWireRead
