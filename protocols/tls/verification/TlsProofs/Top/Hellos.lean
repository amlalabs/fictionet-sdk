import TlsProofs.Lemmas.Messages

/-! # TLS 1.3 `ClientHello` and `ServerHello` (RFC 8446 section 4.1)

`ClientHello13::read_from` and `ServerHello13::read_from` in
`protocols/tls/src/tls.rs`, sound and complete against `clientHelloG` and
`serverHelloG` of `TlsProtoSpec` for the hellos a TLS 1.3 reader takes: legacy
version 0x0303 (section 4.1.2: "legacy_version field MUST be set to 0x0303";
section 4.1.3 for the server), the single null compression method (section
4.1.2: "this vector MUST contain exactly one byte, set to zero"; section 4.1.3
`legacy_compression_method`: "MUST have the value 0"), and an extension block
with no type twice that holds at least the mandatory extensions (8 octets for
a ClientHello, 6 for a ServerHello). Every theorem is about the Aeneas
translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord TlsWireRead TlsBodies TlsExtensions TlsMessages

namespace TlsHellos

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-- `array::<N>`: the next `N` octets. -/
theorem array_spec (r : Rd) (N : Usize) (hw : Wf r) :
    tls.wire.Reader.array N r ⦃ out r' =>
      if (win r).length < N.val then out = .Err .Cut ∧ r' = r
      else (∃ a : Std.Array U8 N, out = .Ok a ∧ a.val = (win r).take N.val) ∧ Moved r r' N.val ⦄ := by
  have hl := win_length r hw
  have hw1 := hw.1; have hw2 := hw.2
  unfold tls.wire.Reader.array
  step with span_spec r N hw as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    simp [hc]
  · obtain ⟨rfl, hm⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hc, ↓reduceIte]
    step as ⟨s, back, hs, hback⟩
    have hsl : (r.at.val ≤ r1.at.val) ∧ r1.at.val ≤ r1.bytes.length := by
      obtain ⟨hb, -, ha⟩ := hm
      refine ⟨by omega, ?_⟩
      rw [hb]; simp only [Slice.length]; omega
    step as ⟨s1, hs1, hs1l⟩
    have hlen : s.length = s1.length := by
      rw [hs1l]; simp only [Slice.length, hs, Std.Array.repeat_val, List.length_replicate]
      obtain ⟨-, -, ha⟩ := hm; omega
    step as ⟨s2, hs2⟩
    try simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨⟨_, rfl, ?_⟩, hm⟩
    rw [hback, hs2, Std.Array.from_slice_val _ _ (by
      have : s1.length = N.val := by rw [hs1l]; obtain ⟨-, -, ha⟩ := hm; omega
      simpa [Slice.length] using this)]
    rw [hs1, take_win r N.val (by omega), hm.1]
    simp only [List.slice, seg]
    obtain ⟨-, -, ha⟩ := hm
    rw [ha]

/-! ## `ClientHello` -/

/-- What a TLS 1.3 reader takes of a ClientHello: legacy version 0x0303,
the null compression method alone, and an extension block of at least 8
octets with no type twice. -/
def Hello13 (ch : Tls.ClientHello) : Prop :=
  ch.legacyVersion = Tls.Version.tls12 ∧ ch.legacyCompressionMethods = [0] ∧
    ∃ es, ch.extensions = some es ∧ Tls.NoDupExts es ∧ 8 ≤ (es.flatMap Tls.extensionG.enc).length

/-- A TLS 1.3 ClientHello as the spec's. -/
def helloIs (b : List U8) (v : tls.ClientHello13) (ch : Tls.ClientHello) : Prop :=
  ch.legacyVersion.toNat = v.legacy_version.val ∧ ch.random = octs v.random.val ∧
    spanIs b v.legacy_session_id ch.legacySessionId ∧
    listIs Tls.u16G b v.cipher_suites ch.cipherSuites ∧
    ∃ es, ch.extensions = some es ∧ listIs Tls.extensionG b v.extensions.entries es

theorem comp_vec : Tls.vec ⟨1, 2 ^ 8 - 1⟩ [0] = [1] ++ [0] := by decide

theorem hello_enc (v : UInt16) (rnd sid : Tls.Bytes) (cs : List UInt16) (es : List Tls.Extension) :
    Tls.clientHelloG.enc ⟨v, rnd, sid, cs, [0], some es⟩ =
      Tls.u16 v ++ (rnd ++ (Tls.vec ⟨0, 32⟩ sid ++ (Tls.vec ⟨2, 2 ^ 16 - 2⟩ (cs.flatMap Tls.u16) ++
        ([1] ++ ([0] ++ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc es))))) := by
  show Tls.u16 v ++ rnd ++ Tls.vec ⟨0, 32⟩ sid ++ Tls.vec ⟨2, 2 ^ 16 - 2⟩ (cs.flatMap Tls.u16) ++
    Tls.vec ⟨1, 2 ^ 8 - 1⟩ [0] ++ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc es = _
  rw [comp_vec]
  simp only [List.append_assoc]

theorem u8_one (x : UInt8) (c : U8) (h : x.toNat = c.val) (hc : c = 1#u8) : x = 1 := by
  subst hc; apply UInt8.toNat_inj.mp; rw [h]; rfl

theorem u8_zero (x : UInt8) (c : U8) (h : x.toNat = c.val) (hc : c = 0#u8) : x = 0 := by
  subst hc; apply UInt8.toNat_inj.mp; rw [h]; rfl

theorem bne_true {a b : U8} (h : ¬ a = b) : (a != b) = true := bne_iff_ne.mpr h
theorem bne_true16 {a b : U16} (h : ¬ a = b) : (a != b) = true := bne_iff_ne.mpr h

theorem clientHello_sound :
    Sound tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.clientHelloG
      Hello13 helloIs := by
  intro r hw
  have h8v : (8#usize).val = 8 := by simp
  have h32v : (32#usize).val = 32 := by simp
  unfold tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  -- legacy_version
  step with u16_sound r hw as ⟨o1, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  rcases o1 with a | e
  swap
  · err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw1 := wf_moved hw hm1 hk1
  have hl1 := length_moved hw hm1 hk1
  by_cases ha : a = 771#u16
  swap
  · simp only [bne_true16 ha, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- random
  step with array_spec r1 32#usize hw1 as ⟨o2, r2, h2⟩
  try rw [h32v] at h2
  split_ifs at h2 with hc2
  · obtain ⟨rfl, rfl⟩ := h2
    err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  obtain ⟨⟨arr, rfl, harr⟩, hm2⟩ := h2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw2 := wf_moved hw1 hm2 (by omega)
  have hl2 := length_moved hw1 hm2 (by omega)
  -- legacy_session_id
  have h3 := read_bounded_sound 1#usize (by rw [v1]; omega) 32#usize 32 h32v (by rw [v1]; decide)
    r2 hw2
  beta_reduce at h3
  step with h3 as ⟨o3, r3, hh3⟩
  obtain ⟨k3, hk3, hm3, hv3⟩ := hh3
  rcases o3 with sid | e
  swap
  · err_simp; exact ⟨k1 + (32 + k3), by omega, moved_trans hm1 (moved_trans hm2 hm3),
      fun v hv => by cases hv⟩
  obtain ⟨x3, hx3, -, hr3⟩ := hv3 sid rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw3 := wf_moved hw2 hm3 hk3
  have hl3 := length_moved hw2 hm3 hk3
  -- cipher_suites
  have h4 := read_pairs_sound 2#usize (by rw [v2]; omega) 2#usize 65534#usize 2 (2 ^ 16 - 2) v2
    (by simp) (by rw [v2]; decide) r3 hw3
  beta_reduce at h4
  step with h4 as ⟨o4, r4, hh4⟩
  obtain ⟨k4, hk4, hm4, hv4⟩ := hh4
  rcases o4 with cs | e
  swap
  · err_simp; exact ⟨k1 + (32 + (k3 + k4)), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 hm4)), fun v hv => by cases hv⟩
  obtain ⟨x4, hx4, -, hr4⟩ := hv4 cs rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw4 := wf_moved hw3 hm4 hk4
  have hl4 := length_moved hw3 hm4 hk4
  -- the compression vector's length
  step with byte_sound r4 hw4 as ⟨o5, r5, hh5⟩
  obtain ⟨k5, hk5, hm5, hv5⟩ := hh5
  rcases o5 with c1 | e
  swap
  · err_simp; exact ⟨k1 + (32 + (k3 + (k4 + k5))), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4 hm5))),
      fun v hv => by cases hv⟩
  obtain ⟨x5, hx5, -, hr5⟩ := hv5 c1 rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw5 := wf_moved hw4 hm5 hk5
  have hl5 := length_moved hw4 hm5 hk5
  by_cases hc1 : c1 = 1#u8
  swap
  · simp only [bne_true hc1, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨k1 + (32 + (k3 + (k4 + k5))), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4 hm5))),
      fun v hv => by cases hv⟩
  simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- the compression method
  step with byte_sound r5 hw5 as ⟨o6, r6, hh6⟩
  obtain ⟨k6, hk6, hm6, hv6⟩ := hh6
  rcases o6 with c2 | e
  swap
  · err_simp; exact ⟨k1 + (32 + (k3 + (k4 + (k5 + k6)))), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4 (moved_trans hm5 hm6)))),
      fun v hv => by cases hv⟩
  obtain ⟨x6, hx6, -, hr6⟩ := hv6 c2 rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw6 := wf_moved hw5 hm6 hk6
  have hl6 := length_moved hw5 hm6 hk6
  by_cases hc2' : c2 = 0#u8
  swap
  · simp only [bne_true hc2', ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨k1 + (32 + (k3 + (k4 + (k5 + k6)))), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4 (moved_trans hm5 hm6)))),
      fun v hv => by cases hv⟩
  simp only [hc2', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  -- the extensions
  step with extensions_sound2 r6 hw6 as ⟨o7, r7, hh7⟩
  obtain ⟨k7, hk7, hm7, hv7⟩ := hh7
  have hmall := moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4
    (moved_trans hm5 (moved_trans hm6 hm7)))))
  rcases o7 with ext | e
  swap
  · err_simp; exact ⟨_, by omega, hmall, fun v hv => by cases hv⟩
  obtain ⟨x7, hx7, hp7, hr7, hlen7⟩ := hv7 ext rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
  by_cases h8 : (x7.flatMap Tls.extensionG.enc).length < 8
  · have : core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start < 8#usize := by
      show (core.num.Usize.saturating_sub _ _).val < (8#usize).val
      rw [span_len_val, hlen7, h8v]; exact h8
    simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨_, by omega, hmall, fun v hv => by cases hv⟩
  have : ¬ core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start < 8#usize := by
    show ¬ (core.num.Usize.saturating_sub _ _).val < (8#usize).val
    rw [span_len_val, hlen7, h8v]; exact h8
  simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, by omega, hmall, fun v hv => ?_⟩
  cases hv
  have hx5' : x5 = 1 := u8_one x5 c1 hr5 hc1
  have hx6' : x6 = 0 := u8_zero x6 c2 hr6 hc2'
  have hrnd : (octs arr.val).length = 32 := by rw [octs_length, harr, take_len r1 32 (by omega)]
  refine ⟨⟨x1, octs arr.val, x3, x4, [0], some x7⟩, ⟨⟨hrnd, hx3.1, hx4.1, ⟨by simp, by simp⟩,
    hx7.1⟩, ?_⟩, ⟨?_, rfl, x7, rfl, hp7, by omega⟩, ⟨by subst ha; exact hr1, rfl, by rw [← hm1.1, ← hm2.1]; exact hr3,
    by rw [← hm1.1, ← hm2.1, ← hm3.1]; exact hr4,
    x7, rfl, by rw [← hm1.1, ← hm2.1, ← hm3.1, ← hm4.1, ← hm5.1, ← hm6.1]; exact hr7⟩⟩
  · rw [hello_enc, take_moved hm1 hk1, take_moved hm2 (by omega), take_moved hm3 hk3,
      take_moved hm4 hk4, take_moved hm5 hk5, take_moved hm6 hk6]
    simp only [octs_append]
    rw [← hx1.2, ← harr, ← hx3.2, ← hx4.2, ← hx5.2, ← hx6.2, ← hx7.2, hx5', hx6']
    rfl
  · apply UInt16.toNat_inj.mp
    rw [hr1, ha]; rfl

theorem split_win {r r1 : Rd} {p rest : List U8} (hwin : win r = p ++ rest) (hm : Moved r r1 p.length) :
    win r1 = rest := by
  rw [win_moved hm, hwin, List.drop_left]

theorem len_le {r : Rd} {p rest : List U8} (hwin : win r = p ++ rest) : p.length ≤ (win r).length := by
  rw [hwin, List.length_append]; omega

theorem clientHello_complete :
    Complete tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.clientHelloG
      Hello13 helloIs := by
  intro r hw pre tail x hwin hx hq
  have h8v : (8#usize).val = 8 := by simp
  have h32v : (32#usize).val = 32 := by simp
  obtain ⟨vv, rnd, sid, cs, comps, exts⟩ := x
  obtain ⟨hver, hcomp, es, hes, hnd, h8⟩ := hq
  simp only at hver hcomp hes
  subst hcomp; subst hes
  obtain ⟨⟨hrl, hsid, hcs, -, hexs⟩, henc⟩ := hx
  simp only at hrl hsid hcs hexs
  rw [hello_enc] at henc
  obtain ⟨p1, q1, hp1, h1, hq1⟩ := octs_split pre _ _ henc.symm
  obtain ⟨p2, q2, hp2, h2, hq2⟩ := octs_split q1 _ _ hq1
  obtain ⟨p3, q3, hp3, h3, hq3⟩ := octs_split q2 _ _ hq2
  obtain ⟨p4, q4, hp4, h4, hq4⟩ := octs_split q3 _ _ hq3
  obtain ⟨p5, q5, hp5, h5, hq5⟩ := octs_split q4 _ _ hq4
  obtain ⟨p6, p7, hp6, h6, h7⟩ := octs_split q5 _ _ hq5
  subst hp1; subst hp2; subst hp3; subst hp4; subst hp5; subst hp6
  simp only [List.append_assoc] at hwin
  have hp2l : p2.length = 32 := by
    have := congrArg List.length h2; simp only [octs_length] at this; omega
  have hp5l : p5 = [1#u8] := by
    cases p5 with
    | nil => simp [octs] at h5
    | cons a l => cases l with
      | nil => simp [octs] at h5; rw [show a = 1#u8 from oct_inj (by rw [h5]; rfl)]
      | cons b l => simp [octs] at h5
  have hp6l : p6 = [0#u8] := by
    cases p6 with
    | nil => simp [octs] at h6
    | cons a l => cases l with
      | nil => simp [octs] at h6; rw [show a = 0#u8 from oct_inj (by rw [h6]; rfl)]
      | cons b l => simp [octs] at h6
  subst hp5l; subst hp6l
  unfold tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  -- legacy_version
  step with u16_complete r hw p1 _ vv hwin ⟨trivial, h1.symm⟩ trivial as ⟨o1, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  have ha7 : a = 771#u16 := by
    apply UScalar.eq_of_val_eq
    have : vv.toNat = a.val := hr1
    rw [← this, hver]; rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ha7, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  have hw1 := wf_moved hw hm1 (len_le hwin)
  have hwin1 := split_win hwin hm1
  -- random
  step with array_spec r1 32#usize hw1 as ⟨o2, r2, h2'⟩
  try rw [h32v] at h2'
  have hc2 : ¬ (win r1).length < 32 := by rw [hwin1]; simp; omega
  simp only [hc2, ↓reduceIte] at h2'
  obtain ⟨⟨arr, ha2, harr⟩, hm2⟩ := h2'
  subst ha2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have harr' : arr.val = p2 := by rw [harr, hwin1, List.take_left' hp2l]
  rw [← hp2l] at hm2
  have hw2 := wf_moved hw1 hm2 (len_le hwin1)
  have hwin2 := split_win hwin1 hm2
  -- legacy_session_id
  have h3' := read_bounded_complete 1#usize (by rw [v1]; omega) 32#usize 32 h32v (by rw [v1]; decide)
    (by rw [v1]; decide) r2 hw2 p3 _ sid hwin2 ⟨hsid, h3.symm⟩ trivial
  beta_reduce at h3'
  step with h3' as ⟨o3, r3, hh3⟩
  obtain ⟨s3, hs3, hm3, hr3⟩ := hh3
  subst hs3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw3 := wf_moved hw2 hm3 (len_le hwin2)
  have hwin3 := split_win hwin2 hm3
  -- cipher_suites
  have h4' := read_pairs_complete 2#usize (by rw [v2]; omega) 2#usize 65534#usize 2 (2 ^ 16 - 2) v2
    (by simp) (by rw [v2]; decide) (by rw [v2]; decide) r3 hw3 p4 _ cs hwin3 ⟨hcs, h4.symm⟩ trivial
  beta_reduce at h4'
  step with h4' as ⟨o4, r4, hh4⟩
  obtain ⟨s4, hs4, hm4, hr4⟩ := hh4
  subst hs4
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw4 := wf_moved hw3 hm4 (len_le hwin3)
  have hwin4 := split_win hwin3 hm4
  -- compression
  step with byte_complete r4 hw4 [1#u8] _ 1 hwin4 ⟨trivial, rfl⟩ trivial as ⟨o5, r5, hh5⟩
  obtain ⟨c1, hc1, hm5, hr5⟩ := hh5
  subst hc1
  have hc1' : c1 = 1#u8 := by
    apply UScalar.eq_of_val_eq; have : (1 : UInt8).toNat = c1.val := hr5; rw [← this]; rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hc1', bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  have hw5 := wf_moved hw4 hm5 (len_le hwin4)
  have hwin5 := split_win hwin4 hm5
  step with byte_complete r5 hw5 [0#u8] _ 0 hwin5 ⟨trivial, rfl⟩ trivial as ⟨o6, r6, hh6⟩
  obtain ⟨c2, hc2', hm6, hr6⟩ := hh6
  subst hc2'
  have hc2'' : c2 = 0#u8 := by
    apply UScalar.eq_of_val_eq; have : (0 : UInt8).toNat = c2.val := hr6; rw [← this]; rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hc2'', bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  have hw6 := wf_moved hw5 hm6 (len_le hwin5)
  have hwin6 := split_win hwin5 hm6
  -- extensions
  step with extensions_complete2 r6 hw6 p7 tail es hwin6 ⟨hexs, h7.symm⟩ hnd as ⟨o7, r7, hh7⟩
  obtain ⟨ext, he7, hm7, hr7, hlen7⟩ := hh7
  subst he7
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
  have : ¬ core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start < 8#usize := by
    show ¬ (core.num.Usize.saturating_sub _ _).val < (8#usize).val
    rw [span_len_val, hlen7, h8v]; omega
  simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ⟨by rw [← ha7]; exact hr1, ?_, by rw [← hm1.1, ← hm2.1]; exact hr3,
    by rw [← hm1.1, ← hm2.1, ← hm3.1]; exact hr4,
    es, rfl, by rw [← hm1.1, ← hm2.1, ← hm3.1, ← hm4.1, ← hm5.1, ← hm6.1]; exact hr7⟩⟩
  · have := moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4
      (moved_trans hm5 (moved_trans hm6 hm7)))))
    simp only [List.length_append] at this ⊢
    exact this
  · show rnd = octs arr.val
    rw [harr', h2]

/-! ## `ServerHello` -/

/-- What a TLS 1.3 reader takes of a ServerHello: legacy version 0x0303,
the null compression method, and an extension block of at least 6 octets
with no type twice. -/
def ServerHello13 (sh : Tls.ServerHello) : Prop :=
  sh.legacyVersion = Tls.Version.tls12 ∧ sh.legacyCompressionMethod = 0 ∧
    ∃ es, sh.extensions = some es ∧ Tls.NoDupExts es ∧ 6 ≤ (es.flatMap Tls.extensionG.enc).length

/-- A TLS 1.3 ServerHello as the spec's. -/
def serverHelloIs (b : List U8) (v : tls.ServerHello13) (sh : Tls.ServerHello) : Prop :=
  sh.legacyVersion.toNat = v.legacy_version.val ∧ sh.random = octs v.random.val ∧
    spanIs b v.legacy_session_id_echo sh.legacySessionIdEcho ∧
    sh.cipherSuite.toNat = v.cipher_suite.val ∧
    ∃ es, sh.extensions = some es ∧ listIs Tls.extensionG b v.extensions.entries es

theorem serverHello_enc (v : UInt16) (rnd sid : Tls.Bytes) (cs : UInt16) (es : List Tls.Extension) :
    Tls.serverHelloG.enc ⟨v, rnd, sid, cs, 0, some es⟩ =
      Tls.u16 v ++ (rnd ++ (Tls.vec ⟨0, 32⟩ sid ++ (Tls.u16 cs ++
        ([0] ++ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc es)))) := by
  show Tls.u16 v ++ rnd ++ Tls.vec ⟨0, 32⟩ sid ++ Tls.u16 cs ++ Tls.u8 0 ++
    (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc es = _
  simp only [Tls.u8, List.append_assoc]

theorem serverHello_sound :
    Sound tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.serverHelloG
      ServerHello13 serverHelloIs := by
  intro r hw
  have h6v : (6#usize).val = 6 := by simp
  have h32v : (32#usize).val = 32 := by simp
  unfold tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u16_sound r hw as ⟨o1, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  rcases o1 with a | e
  swap
  · err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw1 := wf_moved hw hm1 hk1
  have hl1 := length_moved hw hm1 hk1
  by_cases ha : a = 771#u16
  swap
  · simp only [bne_true16 ha, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with array_spec r1 32#usize hw1 as ⟨o2, r2, h2⟩
  try rw [h32v] at h2
  split_ifs at h2 with hc2
  · obtain ⟨rfl, rfl⟩ := h2
    err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  obtain ⟨⟨arr, rfl, harr⟩, hm2⟩ := h2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw2 := wf_moved hw1 hm2 (by omega)
  have hl2 := length_moved hw1 hm2 (by omega)
  have h3 := read_bounded_sound 1#usize (by rw [v1]; omega) 32#usize 32 h32v (by rw [v1]; decide)
    r2 hw2
  beta_reduce at h3
  step with h3 as ⟨o3, r3, hh3⟩
  obtain ⟨k3, hk3, hm3, hv3⟩ := hh3
  rcases o3 with sid | e
  swap
  · err_simp; exact ⟨k1 + (32 + k3), by omega, moved_trans hm1 (moved_trans hm2 hm3),
      fun v hv => by cases hv⟩
  obtain ⟨x3, hx3, -, hr3⟩ := hv3 sid rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw3 := wf_moved hw2 hm3 hk3
  have hl3 := length_moved hw2 hm3 hk3
  step with u16_sound r3 hw3 as ⟨o4, r4, hh4⟩
  obtain ⟨k4, hk4, hm4, hv4⟩ := hh4
  rcases o4 with cs | e
  swap
  · err_simp; exact ⟨k1 + (32 + (k3 + k4)), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 hm4)), fun v hv => by cases hv⟩
  obtain ⟨x4, hx4, -, hr4⟩ := hv4 cs rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw4 := wf_moved hw3 hm4 hk4
  have hl4 := length_moved hw3 hm4 hk4
  step with byte_sound r4 hw4 as ⟨o5, r5, hh5⟩
  obtain ⟨k5, hk5, hm5, hv5⟩ := hh5
  rcases o5 with c1 | e
  swap
  · err_simp; exact ⟨k1 + (32 + (k3 + (k4 + k5))), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4 hm5))),
      fun v hv => by cases hv⟩
  obtain ⟨x5, hx5, -, hr5⟩ := hv5 c1 rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw5 := wf_moved hw4 hm5 hk5
  have hl5 := length_moved hw4 hm5 hk5
  by_cases hc1 : c1 = 0#u8
  swap
  · simp only [bne_true hc1, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨k1 + (32 + (k3 + (k4 + k5))), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4 hm5))),
      fun v hv => by cases hv⟩
  simp only [hc1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with extensions_sound2 r5 hw5 as ⟨o6, r6, hh6⟩
  obtain ⟨k6, hk6, hm6, hv6⟩ := hh6
  have hmall := moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4
    (moved_trans hm5 hm6))))
  rcases o6 with ext | e
  swap
  · err_simp; exact ⟨_, by omega, hmall, fun v hv => by cases hv⟩
  obtain ⟨x6, hx6, hp6, hr6, hlen6⟩ := hv6 ext rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
  by_cases h6 : (x6.flatMap Tls.extensionG.enc).length < 6
  · have : core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start < 6#usize := by
      show (core.num.Usize.saturating_sub _ _).val < (6#usize).val
      rw [span_len_val, hlen6, h6v]; exact h6
    simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨_, by omega, hmall, fun v hv => by cases hv⟩
  have : ¬ core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start < 6#usize := by
    show ¬ (core.num.Usize.saturating_sub _ _).val < (6#usize).val
    rw [span_len_val, hlen6, h6v]; exact h6
  simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, by omega, hmall, fun v hv => ?_⟩
  cases hv
  have hx5' : x5 = 0 := u8_zero x5 c1 hr5 hc1
  have hrnd : (octs arr.val).length = 32 := by rw [octs_length, harr, take_len r1 32 (by omega)]
  refine ⟨⟨x1, octs arr.val, x3, x4, 0, some x6⟩, ⟨⟨hrnd, hx3.1, hx6.1⟩, ?_⟩,
    ⟨?_, rfl, x6, rfl, hp6, by omega⟩, ⟨by subst ha; exact hr1, rfl,
    by rw [← hm1.1, ← hm2.1]; exact hr3, hr4,
    x6, rfl, by rw [← hm1.1, ← hm2.1, ← hm3.1, ← hm4.1, ← hm5.1]; exact hr6⟩⟩
  · rw [serverHello_enc, take_moved hm1 hk1, take_moved hm2 (by omega), take_moved hm3 hk3,
      take_moved hm4 hk4, take_moved hm5 hk5]
    simp only [octs_append]
    rw [← hx1.2, ← harr, ← hx3.2, ← hx4.2, ← hx5.2, ← hx6.2, hx5']
    rfl
  · apply UInt16.toNat_inj.mp
    rw [hr1, ha]; rfl

theorem serverHello_complete :
    Complete tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.serverHelloG
      ServerHello13 serverHelloIs := by
  intro r hw pre tail x hwin hx hq
  have h6v : (6#usize).val = 6 := by simp
  have h32v : (32#usize).val = 32 := by simp
  obtain ⟨vv, rnd, sid, cs, comp, exts⟩ := x
  obtain ⟨hver, hcomp, es, hes, hnd, h6⟩ := hq
  simp only at hver hcomp hes
  subst hcomp; subst hes
  obtain ⟨⟨hrl, hsid, hexs⟩, henc⟩ := hx
  simp only at hrl hsid hexs
  rw [serverHello_enc] at henc
  obtain ⟨p1, q1, hp1, h1, hq1⟩ := octs_split pre _ _ henc.symm
  obtain ⟨p2, q2, hp2, h2, hq2⟩ := octs_split q1 _ _ hq1
  obtain ⟨p3, q3, hp3, h3, hq3⟩ := octs_split q2 _ _ hq2
  obtain ⟨p4, q4, hp4, h4, hq4⟩ := octs_split q3 _ _ hq3
  obtain ⟨p5, p6, hp5, h5, h6'⟩ := octs_split q4 _ _ hq4
  subst hp1; subst hp2; subst hp3; subst hp4; subst hp5
  simp only [List.append_assoc] at hwin
  have hp2l : p2.length = 32 := by
    have := congrArg List.length h2; simp only [octs_length] at this; omega
  have hp5l : p5 = [0#u8] := by
    cases p5 with
    | nil => simp [octs] at h5
    | cons a l => cases l with
      | nil => simp [octs] at h5; rw [show a = 0#u8 from oct_inj (by rw [h5]; rfl)]
      | cons b l => simp [octs] at h5
  subst hp5l
  unfold tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u16_complete r hw p1 _ vv hwin ⟨trivial, h1.symm⟩ trivial as ⟨o1, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  have ha7 : a = 771#u16 := by
    apply UScalar.eq_of_val_eq
    have : vv.toNat = a.val := hr1
    rw [← this, hver]; rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ha7, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  have hw1 := wf_moved hw hm1 (len_le hwin)
  have hwin1 := split_win hwin hm1
  step with array_spec r1 32#usize hw1 as ⟨o2, r2, h2'⟩
  try rw [h32v] at h2'
  have hc2 : ¬ (win r1).length < 32 := by rw [hwin1]; simp; omega
  simp only [hc2, ↓reduceIte] at h2'
  obtain ⟨⟨arr, ha2, harr⟩, hm2⟩ := h2'
  subst ha2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have harr' : arr.val = p2 := by rw [harr, hwin1, List.take_left' hp2l]
  rw [← hp2l] at hm2
  have hw2 := wf_moved hw1 hm2 (len_le hwin1)
  have hwin2 := split_win hwin1 hm2
  have h3' := read_bounded_complete 1#usize (by rw [v1]; omega) 32#usize 32 h32v (by rw [v1]; decide)
    (by rw [v1]; decide) r2 hw2 p3 _ sid hwin2 ⟨hsid, h3.symm⟩ trivial
  beta_reduce at h3'
  step with h3' as ⟨o3, r3, hh3⟩
  obtain ⟨s3, hs3, hm3, hr3⟩ := hh3
  subst hs3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw3 := wf_moved hw2 hm3 (len_le hwin2)
  have hwin3 := split_win hwin2 hm3
  step with u16_complete r3 hw3 p4 _ cs hwin3 ⟨trivial, h4.symm⟩ trivial as ⟨o4, r4, hh4⟩
  obtain ⟨s4, hs4, hm4, hr4⟩ := hh4
  subst hs4
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw4 := wf_moved hw3 hm4 (len_le hwin3)
  have hwin4 := split_win hwin3 hm4
  step with byte_complete r4 hw4 [0#u8] _ 0 hwin4 ⟨trivial, rfl⟩ trivial as ⟨o5, r5, hh5⟩
  obtain ⟨c1, hc1, hm5, hr5⟩ := hh5
  subst hc1
  have hc1' : c1 = 0#u8 := by
    apply UScalar.eq_of_val_eq; have : (0 : UInt8).toNat = c1.val := hr5; rw [← this]; rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hc1', bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  have hw5 := wf_moved hw4 hm5 (len_le hwin4)
  have hwin5 := split_win hwin4 hm5
  step with extensions_complete2 r5 hw5 p6 tail es hwin5 ⟨hexs, h6'.symm⟩ hnd as ⟨o6, r6, hh6⟩
  obtain ⟨ext, he6, hm6, hr6, hlen6⟩ := hh6
  subst he6
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
  have : ¬ core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start < 6#usize := by
    show ¬ (core.num.Usize.saturating_sub _ _).val < (6#usize).val
    rw [span_len_val, hlen6, h6v]; omega
  simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ⟨by rw [← ha7]; exact hr1, ?_, by rw [← hm1.1, ← hm2.1]; exact hr3, hr4,
    es, rfl, by rw [← hm1.1, ← hm2.1, ← hm3.1, ← hm4.1, ← hm5.1]; exact hr6⟩⟩
  · have := moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4
      (moved_trans hm5 hm6))))
    simp only [List.length_append] at this ⊢
    exact this
  · show rnd = octs arr.val
    rw [harr', h2]


/-! ## `NewSessionTicket` (section 4.6.1) -/

/-- What a reader takes of a NewSessionTicket: a lifetime of at most
604800 seconds (section 4.6.1: "Servers MUST NOT use any value greater than
604800 seconds"), and an extension block with no type twice. -/
def Ticket13 (t : Tls.NewSessionTicket) : Prop :=
  t.ticketLifetime.toNat ≤ 604800 ∧ Tls.NoDupExts t.extensions

/-- A NewSessionTicket as the spec's. -/
def ticketIs (b : List U8) (v : tls.NewSessionTicket13) (t : Tls.NewSessionTicket) : Prop :=
  t.ticketLifetime.toNat = v.lifetime.val ∧ t.ticketAgeAdd.toNat = v.age_add.val ∧
    spanIs b v.nonce t.ticketNonce ∧ spanIs b v.ticket t.ticket ∧
    listIs Tls.extensionG b v.extensions.entries t.extensions

theorem exts_enc_eq (es : List Tls.Extension) :
    (Tls.extsG ⟨0, 2 ^ 16 - 2⟩).enc es = (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc es := by
  show Tls.be (Tls.lenWidth (2 ^ 16 - 2)) _ ++ _ = Tls.be (Tls.lenWidth (2 ^ 16 - 1)) _ ++ _
  rw [lenWidth_16m2, lenWidth_16]

theorem ticket_enc (a b : UInt32) (n tk : Tls.Bytes) (es : List Tls.Extension) :
    Tls.newSessionTicketG.enc ⟨a, b, n, tk, es⟩ =
      Tls.u32 a ++ (Tls.u32 b ++ (Tls.vec ⟨0, 255⟩ n ++ (Tls.vec ⟨1, 2 ^ 16 - 1⟩ tk ++
        (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc es))) := by
  show Tls.u32 a ++ Tls.u32 b ++ Tls.vec ⟨0, 255⟩ n ++ Tls.vec ⟨1, 2 ^ 16 - 1⟩ tk ++
    (Tls.extsG ⟨0, 2 ^ 16 - 2⟩).enc es = _
  rw [exts_enc_eq]
  simp only [List.append_assoc]

theorem ticket_sound :
    Sound tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.newSessionTicketG Ticket13 ticketIs := by
  intro r hw
  have hmaxv : (65534#usize).val = 65534 := by simp
  have hlifev : (604800#u32).val = 604800 := by simp
  unfold tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u32_sound r hw as ⟨o1, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  rcases o1 with a | e
  swap
  · err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw1 := wf_moved hw hm1 hk1
  have hl1 := length_moved hw hm1 hk1
  by_cases hlife : 604800 < a.val
  · have : a > 604800#u32 := by show (604800#u32).val < a.val; omega
    simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  have : ¬ a > 604800#u32 := by show ¬ (604800#u32).val < a.val; omega
  simp only [this, ↓reduceIte]
  step with u32_sound r1 hw1 as ⟨o2, r2, h2⟩
  obtain ⟨k2, hk2, hm2, hv2⟩ := h2
  rcases o2 with b' | e
  swap
  · err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
  obtain ⟨x2, hx2, -, hr2⟩ := hv2 b' rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw2 := wf_moved hw1 hm2 hk2
  have hl2 := length_moved hw1 hm2 hk2
  have h3 := vector1_sound r2 hw2
  beta_reduce at h3
  step with h3 as ⟨o3, r3, hh3⟩
  obtain ⟨k3, hk3, hm3, hv3⟩ := hh3
  rcases o3 with nn | e
  swap
  · err_simp; exact ⟨k1 + (k2 + k3), by omega, moved_trans hm1 (moved_trans hm2 hm3),
      fun v hv => by cases hv⟩
  obtain ⟨x3, hx3, -, hr3⟩ := hv3 nn rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw3 := wf_moved hw2 hm3 hk3
  have hl3 := length_moved hw2 hm3 hk3
  have h4 := nonempty2_sound r3 hw3
  beta_reduce at h4
  step with h4 as ⟨o4, r4, hh4⟩
  obtain ⟨k4, hk4, hm4, hv4⟩ := hh4
  rcases o4 with tk | e
  swap
  · err_simp; exact ⟨k1 + (k2 + (k3 + k4)), by omega,
      moved_trans hm1 (moved_trans hm2 (moved_trans hm3 hm4)), fun v hv => by cases hv⟩
  obtain ⟨x4, hx4, -, hr4⟩ := hv4 tk rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw4 := wf_moved hw3 hm4 hk4
  have hl4 := length_moved hw3 hm4 hk4
  step with extensions_sound2 r4 hw4 as ⟨o5, r5, hh5⟩
  obtain ⟨k5, hk5, hm5, hv5⟩ := hh5
  have hmall := moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4 hm5)))
  rcases o5 with ext | e
  swap
  · err_simp; exact ⟨_, by omega, hmall, fun v hv => by cases hv⟩
  obtain ⟨x5, hx5, hp5, hr5, hlen5⟩ := hv5 ext rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
  by_cases hbig : 65534 < (x5.flatMap Tls.extensionG.enc).length
  · have : core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start > 65534#usize := by
      show (65534#usize).val < (core.num.Usize.saturating_sub _ _).val
      rw [span_len_val, hlen5, hmaxv]; exact hbig
    simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨_, by omega, hmall, fun v hv => by cases hv⟩
  have : ¬ core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start > 65534#usize := by
    show ¬ (65534#usize).val < (core.num.Usize.saturating_sub _ _).val
    rw [span_len_val, hlen5, hmaxv]; exact hbig
  simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, by omega, hmall, fun v hv => ?_⟩
  cases hv
  have hx5' := (exts_iff 0 (2 ^ 16 - 2) (by decide) (by decide) _ x5).mpr
    ⟨hx5, Nat.zero_le _, by omega⟩
  refine ⟨⟨x1, x2, x3, x4, x5⟩, ⟨⟨hx3.1, hx4.1, hx5'.1⟩, ?_⟩, ⟨by rw [hr1]; omega, hp5⟩,
    ⟨hr1, hr2, by rw [← hm1.1, ← hm2.1]; exact hr3,
    by rw [← hm1.1, ← hm2.1, ← hm3.1]; exact hr4,
    by rw [← hm1.1, ← hm2.1, ← hm3.1, ← hm4.1]; exact hr5⟩⟩
  rw [ticket_enc, take_moved hm1 hk1, take_moved hm2 hk2, take_moved hm3 hk3, take_moved hm4 hk4]
  simp only [octs_append]
  rw [← hx1.2, ← hx2.2, ← hx3.2, ← hx4.2, ← hx5.2]
  rfl

theorem ticket_complete :
    Complete tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.newSessionTicketG Ticket13 ticketIs := by
  intro r hw pre tail x hwin hx hq
  have hmaxv : (65534#usize).val = 65534 := by simp
  have hlifev : (604800#u32).val = 604800 := by simp
  obtain ⟨lt, aa, nn, tk, es⟩ := x
  obtain ⟨hlt, hnd⟩ := hq
  simp only at hlt hnd
  obtain ⟨⟨hsyn3, hsyn4, hsyn5⟩, henc⟩ := hx
  simp only at hsyn3 hsyn4 hsyn5
  obtain ⟨hx5, -, hbig⟩ := (exts_iff 0 (2 ^ 16 - 2) (by decide) (by decide) _ es).mp
    ⟨hsyn5, rfl⟩
  rw [ticket_enc] at henc
  obtain ⟨p1, q1, hp1, h1, hq1⟩ := octs_split pre _ _ henc.symm
  obtain ⟨p2, q2, hp2, h2, hq2⟩ := octs_split q1 _ _ hq1
  obtain ⟨p3, q3, hp3, h3, hq3⟩ := octs_split q2 _ _ hq2
  obtain ⟨p4, p5, hp4, h4, h5⟩ := octs_split q3 _ _ hq3
  subst hp1; subst hp2; subst hp3; subst hp4
  simp only [List.append_assoc] at hwin
  unfold tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u32_complete r hw p1 _ lt hwin ⟨trivial, h1.symm⟩ trivial as ⟨o1, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  have : ¬ a > 604800#u32 := by
    show ¬ (604800#u32).val < a.val
    have : lt.toNat = a.val := hr1
    omega
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, this, ↓reduceIte]
  have hw1 := wf_moved hw hm1 (len_le hwin)
  have hwin1 := split_win hwin hm1
  step with u32_complete r1 hw1 p2 _ aa hwin1 ⟨trivial, h2.symm⟩ trivial as ⟨o2, r2, hh2⟩
  obtain ⟨b', hb, hm2, hr2⟩ := hh2
  subst hb
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw2 := wf_moved hw1 hm2 (len_le hwin1)
  have hwin2 := split_win hwin1 hm2
  have h3' := vector1_complete r2 hw2 p3 _ nn hwin2 ⟨hsyn3, h3.symm⟩ trivial
  beta_reduce at h3'
  step with h3' as ⟨o3, r3, hh3⟩
  obtain ⟨s3, hs3, hm3, hr3⟩ := hh3
  subst hs3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw3 := wf_moved hw2 hm3 (len_le hwin2)
  have hwin3 := split_win hwin2 hm3
  have h4' := nonempty2_complete r3 hw3 p4 _ tk hwin3 ⟨hsyn4, h4.symm⟩ trivial
  beta_reduce at h4'
  step with h4' as ⟨o4, r4, hh4⟩
  obtain ⟨s4, hs4, hm4, hr4⟩ := hh4
  subst hs4
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hw4 := wf_moved hw3 hm4 (len_le hwin3)
  have hwin4 := split_win hwin3 hm4
  step with extensions_complete2 r4 hw4 p5 tail es hwin4 ⟨hx5.1, h5.symm⟩ hnd as ⟨o5, r5, hh5⟩
  obtain ⟨ext, he5, hm5, hr5, hlen5⟩ := hh5
  subst he5
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
  have : ¬ core.num.Usize.saturating_sub ext.entries.span.end ext.entries.span.start > 65534#usize := by
    show ¬ (65534#usize).val < (core.num.Usize.saturating_sub _ _).val
    rw [span_len_val, hlen5, hmaxv]
    have : (es.flatMap Tls.extensionG.enc).length ≤ 2 ^ 16 - 2 := hbig
    omega
  simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, ?_, ⟨hr1, hr2, by rw [← hm1.1, ← hm2.1]; exact hr3,
    by rw [← hm1.1, ← hm2.1, ← hm3.1]; exact hr4,
    by rw [← hm1.1, ← hm2.1, ← hm3.1, ← hm4.1]; exact hr5⟩⟩
  have := moved_trans hm1 (moved_trans hm2 (moved_trans hm3 (moved_trans hm4 hm5)))
  simp only [List.length_append] at this ⊢
  exact this


/-! ## `padding` (RFC 7685 section 3) -/

theorem paddingByte_sound :
    Sound tls.PaddingByte.Insts.Fictionet_proto_tlsTlsWireWire.read_from u8G (fun x => x = 0)
      (fun _ v x => x.toNat = v.zero.val) := by
  intro r hw
  unfold tls.PaddingByte.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_code_spec r hw 0#u8 0#u8 as ⟨out, r1, h⟩
  split_ifs at h with hc hc2
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨hm, rfl⟩ := h
    err_simp
    exact ⟨1, by omega, hm, fun v hv => by cases hv⟩
  · obtain ⟨hm, rfl⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨1, by omega, hm, fun v hv => ?_⟩
    cases hv
    obtain ⟨b, l, hbl⟩ : ∃ b l, win r = b :: l := by
      cases h : win r with
      | nil => rw [h] at hc; simp at hc
      | cons b l => exact ⟨b, l, rfl⟩
    have hb : (win r)[0]! = b := by rw [hbl]; rfl
    rw [hb] at hc2 ⊢
    refine ⟨oct b, ⟨trivial, by rw [hbl]; rfl⟩, ?_, rfl⟩
    have : b.val = 0 := by simp at hc2; omega
    apply UInt8.toNat_inj.mp; simp [this]

theorem paddingByte_complete :
    Complete tls.PaddingByte.Insts.Fictionet_proto_tlsTlsWireWire.read_from u8G (fun x => x = 0)
      (fun _ v x => x.toNat = v.zero.val) := by
  intro r hw pre tail x hwin hx hq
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
  have hb0 : b.val = 0 := by rw [← oct_toNat, hbx, hq]; rfl
  unfold tls.PaddingByte.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_code_spec r hw 0#u8 0#u8 as ⟨out, r1, h⟩
  have hw0 : (win r)[0]! = b := by rw [hwin]; rfl
  have hc : ¬ (win r).length < 1 := by rw [hwin]; simp
  rw [hw0] at h
  simp only [hc, ↓reduceIte] at h
  obtain ⟨hm, h'⟩ := h
  split_ifs at h' with hcond
  · exfalso; simp at hcond; omega
  subst h'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, hm, by show x.toNat = b.val; rw [← hbx]; rfl⟩

/-- What `list_rest` gives: every octet left as items. -/
def RestPost {T α : Type} (g : Tls.Grammar α) (P : α → Prop) (r : Rd)
    (out : core.result.Result (tls.wire.List T) tls.Error) (r' : Rd) : Prop :=
  Moved r r' (win r).length ∧ ∀ l, out = .Ok l → ∃ xs : List α, (∀ x ∈ xs, g.syn x ∧ P x) ∧
    listIs g r.bytes.val l xs ∧ xs.flatMap g.enc = octs (win r)

theorem list_rest_sound {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (P : α → Prop) (rel : List U8 → T → α → Prop) (hs : Sound inst.read_from g P rel)
    (r : Rd) (hw : Wf r) :
    tls.wire.Reader.list_rest inst r ⦃ out r' => RestPost g P r out r' ⦄ := by
  have hw1 := hw.1; have hw2 := hw.2
  unfold tls.wire.Reader.list_rest
  step with rest_spec r hw as ⟨sp, r1, hsp, hm⟩
  subst hsp
  rw [over_eq _ _ (by simp only; omega) (by simp only; rw [hm.1]; omega)]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hwq : Wf { bytes := r1.bytes, «at» := r.at, «end» := r.end } := by
    refine ⟨?_, ?_⟩
    · show r.at.val ≤ r.end.val; omega
    · show r.end.val ≤ r1.bytes.val.length; rw [hm.1]; omega
  have hwinq : win { bytes := r1.bytes, «at» := r.at, «end» := r.end } = win r := by
    simp only [win, hm.1]
  step with count_items_sound inst g P rel hs _ hwq as ⟨out2, r2, h2⟩
  cases out2 with
  | Ok c =>
    obtain ⟨xs, hxs, hflat, hcount⟩ := h2 c rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.wire.List.new,
      WP.spec_ok, WP.uncurry'_pair]
    refine ⟨hm, fun l hl => ?_⟩
    cases hl
    refine ⟨xs, hxs, ⟨?_, hcount⟩, by rw [hflat, hwinq]⟩
    show octs (seg r.bytes.val r.at.val r.end.val) = _
    rw [hflat, hwinq]; rfl
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, WP.spec_ok,
      WP.uncurry'_pair]
    exact ⟨hm, fun l h => by cases h⟩

/-- `list_rest` on valid items. -/
def RestDone {T α : Type} (g : Tls.Grammar α) (r : Rd) (xs : List α)
    (out : core.result.Result (tls.wire.List T) tls.Error) (r' : Rd) : Prop :=
  ∃ l, out = .Ok l ∧ Moved r r' (win r).length ∧ listIs g r.bytes.val l xs

theorem list_rest_complete {T α : Type} (inst : tls.wire.Wire T) (g : Tls.Grammar α)
    (Q : α → Prop) (rel : List U8 → T → α → Prop) (hc : Complete inst.read_from g Q rel)
    (r : Rd) (hw : Wf r) (xs : List α) (hxs : ∀ x ∈ xs, g.syn x ∧ Q x ∧ g.enc x ≠ [])
    (hflat : octs (win r) = xs.flatMap g.enc) :
    tls.wire.Reader.list_rest inst r ⦃ out r' => RestDone g r xs out r' ⦄ := by
  have hw1 := hw.1; have hw2 := hw.2
  unfold tls.wire.Reader.list_rest
  step with rest_spec r hw as ⟨sp, r1, hsp, hm⟩
  subst hsp
  rw [over_eq _ _ (by simp only; omega) (by simp only; rw [hm.1]; omega)]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hwq : Wf { bytes := r1.bytes, «at» := r.at, «end» := r.end } := by
    refine ⟨?_, ?_⟩
    · show r.at.val ≤ r.end.val; omega
    · show r.end.val ≤ r1.bytes.val.length; rw [hm.1]; omega
  have hwinq : win { bytes := r1.bytes, «at» := r.at, «end» := r.end } = win r := by
    simp only [win, hm.1]
  step with count_items_complete inst g Q rel hc _ hwq xs hxs (by rw [hwinq]; exact hflat)
    as ⟨out2, r2, h2⟩
  obtain ⟨c, rfl, hcount⟩ := h2
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, tls.wire.List.new,
    WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, hm, ?_, hcount⟩
  show octs (seg r.bytes.val r.at.val r.end.val) = _
  rw [← hflat]; rfl

theorem padding_sound (r : Rd) (hw : Wf r) :
    tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from r ⦃ out r' =>
      Moved r r' (win r).length ∧ ∀ v, out = .Ok v → Tls.PaddingBody (octs (win r)) ∧
        spanIs r.bytes.val v.zeros.span (octs (win r)) ⦄ := by
  unfold tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with list_rest_sound tls.PaddingByte.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    paddingByte_sound r hw as ⟨out, r1, h⟩
  obtain ⟨hm, hv⟩ := h
  cases out with
  | Err e =>
    err_simp
    exact ⟨hm, fun v hv => by cases hv⟩
  | Ok l =>
    obtain ⟨xs, hxs, hlist, hflat⟩ := hv l rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    refine ⟨hm, fun v hv => ?_⟩
    cases hv
    rw [← hflat, flatMap_u8]
    refine ⟨fun x hx => (hxs x hx).2, ?_⟩
    show octs (seg r.bytes.val l.span.start.val l.span.end.val) = xs
    rw [hlist.1, flatMap_u8]

theorem padding_complete (r : Rd) (hw : Wf r) (h : Tls.PaddingBody (octs (win r))) :
    tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from r ⦃ out r' =>
      ∃ v, out = .Ok v ∧ Moved r r' (win r).length ∧ spanIs r.bytes.val v.zeros.span (octs (win r)) ⦄ := by
  unfold tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with list_rest_complete tls.PaddingByte.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    paddingByte_complete r hw (octs (win r)) (fun x hx => ⟨trivial, h x hx, u8_ne x⟩)
    (by rw [flatMap_u8]) as ⟨out, r1, hh⟩
  obtain ⟨l, rfl, hm, hlist⟩ := hh
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, hm, ?_⟩
  show octs (seg r.bytes.val l.span.start.val l.span.end.val) = _
  rw [hlist.1, flatMap_u8]


end TlsHellos
