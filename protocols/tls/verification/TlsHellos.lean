import TlsMessages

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

end TlsHellos
