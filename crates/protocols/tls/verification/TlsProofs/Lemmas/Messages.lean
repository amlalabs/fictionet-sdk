import TlsProofs.Lemmas.Extensions

/-! # TLS 1.3 handshake message bodies (RFC 8446 section 4)

The readers of `crates/protocols/tls/src/tls.rs` for the handshake message bodies
that carry an extension block, each sound and complete
(`TlsWireRead.Sound`, `TlsWireRead.Complete`) against its grammar in
`TlsProtoSpec`: `EncryptedExtensions`, `CertificateRequest13`,
`CertificateEntry13`, `Certificate13`, `NewSessionTicket13`; and `Finished`,
which takes every octet of its body. Every theorem is about the Aeneas
translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord TlsWireRead TlsBodies TlsExtensions

namespace TlsMessages

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-- An extension block within other bounds is the same octets, with its
length in those bounds. -/
theorem exts_iff (lo hi : Nat) (hwid : Tls.lenWidth hi = 2) (hhi : hi ≤ 2 ^ 16 - 1) (b : Tls.Bytes)
    (es : List Tls.Extension) :
    (Tls.extsG ⟨lo, hi⟩).Parses b es ↔ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).Parses b es ∧
      lo ≤ (es.flatMap Tls.extensionG.enc).length ∧ (es.flatMap Tls.extensionG.enc).length ≤ hi := by
  have hw16 : Tls.lenWidth (2 ^ 16 - 1) = 2 := by decide
  constructor
  · rintro ⟨⟨hs, h1, h2⟩, he⟩
    refine ⟨⟨⟨hs, Nat.zero_le _, ?_⟩, ?_⟩, h1, h2⟩
    · have h2' : (es.flatMap Tls.extensionG.enc).length ≤ hi := h2
      show _ ≤ 2 ^ 16 - 1; omega
    · rw [← he]; show Tls.vec _ _ = Tls.vec _ _; simp only [Tls.vec, hwid, hw16]
  · rintro ⟨⟨⟨hs, -, -⟩, he⟩, h1, h2⟩
    refine ⟨⟨hs, h1, h2⟩, ?_⟩
    rw [← he]; show Tls.vec _ _ = Tls.vec _ _; simp only [Tls.vec, hwid, hw16]

theorem span_len_val (s : fictionet_codec.parse.Span) :
    (core.num.Usize.saturating_sub s.end s.start).val = s.end.val - s.start.val :=
  TlsCiphertext13.usize_saturating_sub_val _ _

/-! ## `EncryptedExtensions` (section 4.3.1) -/

theorem encryptedExtensions_sound :
    Sound tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.encryptedExtensionsG Tls.NoDupExts
      (fun b v es => listIs Tls.extensionG b v.extensions.entries es) := by
  intro r hw
  unfold tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound extensions_sound r hw

theorem encryptedExtensions_complete :
    Complete tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.encryptedExtensionsG Tls.NoDupExts
      (fun b v es => listIs Tls.extensionG b v.extensions.entries es) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete extensions_complete r hw pre tail x hwin hx hq

/-! ## `CertificateEntry` (section 4.4.2) -/

/-- A certificate entry as the spec's. -/
def entryIs (b : List U8) (v : tls.CertificateEntry13) (e : Tls.CertificateEntry) : Prop :=
  spanIs b v.certificate e.certData ∧ listIs Tls.extensionG b v.extensions.entries e.extensions

theorem certificateEntry_sound :
    Sound tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateEntryG (fun e => Tls.NoDupExts e.extensions) entryIs := by
  intro r hw
  unfold tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := nonempty3_sound r hw
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    step with extensions_sound r1 hw1 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, hp2, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨x1, x2⟩, ⟨⟨hx1.1, hx2.1⟩, ?_⟩, hp2, hr1, by rw [← hm1.1]; exact hr2⟩
      rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl

theorem certificateEntry_complete :
    Complete tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateEntryG (fun e => Tls.NoDupExts e.extensions) entryIs := by
  intro r hw pre tail x hwin hx hq
  obtain ⟨⟨hsyn1, hsyn2⟩, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.vec ⟨1, 2 ^ 24 - 1⟩ x.certData)
    ((Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc x.extensions) henc.symm
  subst hp
  unfold tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := nonempty3_complete r hw p1 (p2 ++ tail) x.certData (by rw [hwin, List.append_assoc])
    ⟨hsyn1, h1.symm⟩ trivial
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  step with extensions_complete r1 hw1 p2 tail x.extensions hwin1 ⟨hsyn2, h2.symm⟩ hq
    as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

theorem certificateEntry_ne (x : Tls.CertificateEntry) (_ : Tls.certificateEntryG.syn x) :
    Tls.certificateEntryG.enc x ≠ [] := by
  intro e
  have e' : Tls.vec ⟨1, 2 ^ 24 - 1⟩ x.certData ++ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc x.extensions = [] := e
  exact vec_ne _ _ (lenWidth_pos _) (List.append_eq_nil_iff.mp e').1

/-! ## `Certificate` (section 4.4.2) -/

/-- A certificate message as the spec's. -/
def certificateIs (b : List U8) (v : tls.Certificate13) (c : Tls.Certificate) : Prop :=
  spanIs b v.request_context c.context ∧ listIs Tls.certificateEntryG b v.certificates c.certificateList

theorem certificate_sound :
    Sound tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.certificateG
      (fun c => ∀ e ∈ c.certificateList, Tls.NoDupExts e.extensions) certificateIs := by
  intro r hw
  unfold tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := vector1_sound r hw
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    have h0 := list_sound tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
      certificateEntry_sound 3#usize (by rw [v3]) (2 ^ 24 - 1) (by rw [v3]; decide)
      (by rw [v3]; decide) r1 hw1
    beta_reduce at h0
    step with h0 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, hp2, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨x1, x2⟩, ⟨⟨hx1.1, hx2.1⟩, ?_⟩, hp2, hr1, by rw [← hm1.1]; exact hr2⟩
      rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl

theorem certificate_complete :
    Complete tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.certificateG
      (fun c => ∀ e ∈ c.certificateList, Tls.NoDupExts e.extensions) certificateIs := by
  intro r hw pre tail x hwin hx hq
  obtain ⟨⟨hsyn1, hsyn2⟩, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.vec ⟨0, 2 ^ 8 - 1⟩ x.context)
    ((Tls.listVec ⟨0, 2 ^ 24 - 1⟩ Tls.certificateEntryG).enc x.certificateList) henc.symm
  subst hp
  unfold tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := vector1_complete8 r hw p1 (p2 ++ tail) x.context (by rw [hwin, List.append_assoc])
    ⟨hsyn1, h1.symm⟩ trivial
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  have h0 := list_complete tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    certificateEntry_complete certificateEntry_ne 3#usize (by rw [v3]) (2 ^ 24 - 1)
    (by rw [v3]; decide) (by rw [v3]; decide) r1 hw1 p2 tail x.certificateList hwin1
    ⟨hsyn2, h2.symm⟩ hq
  beta_reduce at h0
  step with h0 as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

/-! ## `CertificateRequest` (section 4.3.2) -/

/-- A certificate request as the spec's. -/
def requestIs (b : List U8) (v : tls.CertificateRequest13) (c : Tls.CertificateRequest) : Prop :=
  spanIs b v.request_context c.context ∧ listIs Tls.extensionG b v.extensions.entries c.extensions

theorem certificateRequest_sound :
    Sound tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateRequestG (fun c => Tls.NoDupExts c.extensions) requestIs := by
  intro r hw
  have h2v : (2#usize).val = 2 := v2
  unfold tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := vector1_sound r hw
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    step with extensions_sound2 r1 hw1 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, hp2, hr2, hlen2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
      by_cases hc : (x2.flatMap Tls.extensionG.enc).length < 2
      · have : core.num.Usize.saturating_sub s.entries.span.end s.entries.span.start < 2#usize := by
          show (core.num.Usize.saturating_sub _ _).val < (2#usize).val
          rw [span_len_val, hlen2, h2v]; exact hc
        simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
        exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
      · have : ¬ core.num.Usize.saturating_sub s.entries.span.end s.entries.span.start < 2#usize := by
          show ¬ (core.num.Usize.saturating_sub _ _).val < (2#usize).val
          rw [span_len_val, hlen2, h2v]; exact hc
        simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
        refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
        cases hv
        have hx2' := (exts_iff 2 (2 ^ 16 - 1) (by decide) (le_refl _) _ x2).mpr
          ⟨hx2, by omega, by obtain ⟨⟨-, -, h⟩, -⟩ := hx2; exact h⟩
        refine ⟨⟨x1, x2⟩, ⟨⟨hx1.1, hx2'.1⟩, ?_⟩, hp2, hr1, by rw [← hm1.1]; exact hr2⟩
        rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2'.2]; rfl

theorem certificateRequest_complete :
    Complete tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateRequestG (fun c => Tls.NoDupExts c.extensions) requestIs := by
  intro r hw pre tail x hwin hx hq
  have h2v : (2#usize).val = 2 := v2
  obtain ⟨⟨hsyn1, hsyn2⟩, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.vec ⟨0, 2 ^ 8 - 1⟩ x.context)
    ((Tls.extsG ⟨2, 2 ^ 16 - 1⟩).enc x.extensions) henc.symm
  subst hp
  obtain ⟨hx0, hlo, -⟩ := (exts_iff 2 (2 ^ 16 - 1) (by decide) (le_refl _) _ x.extensions).mp ⟨hsyn2, h2.symm⟩
  unfold tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := vector1_complete8 r hw p1 (p2 ++ tail) x.context (by rw [hwin, List.append_assoc])
    ⟨hsyn1, h1.symm⟩ trivial
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  step with extensions_complete2 r1 hw1 p2 tail x.extensions hwin1 hx0 hq as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2, hlen2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
  have : ¬ core.num.Usize.saturating_sub s.entries.span.end s.entries.span.start < 2#usize := by
    show ¬ (core.num.Usize.saturating_sub _ _).val < (2#usize).val
    rw [span_len_val, hlen2, h2v]; omega
  simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

/-! ## `Finished` (section 4.4.4) -/

theorem finished_spec (r : Rd) (hw : Wf r) :
    tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from r ⦃ out r' =>
      ∃ v, out = .Ok v ∧ v.verify_data = { start := r.at, «end» := r.end } ∧
        Moved r r' (win r).length ⦄ := by
  unfold tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with rest_spec r hw as ⟨s, r1, hs, hm⟩
  try simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, hs, hm⟩

end TlsMessages
