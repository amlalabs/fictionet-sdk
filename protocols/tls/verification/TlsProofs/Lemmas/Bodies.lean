import TlsProofs.Lemmas.Bodies.Basic

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord TlsWireRead

namespace TlsBodies

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! ## Lists of structures -/

theorem vec_ne (r : Tls.Bound) (b : Tls.Bytes) (h : 0 < Tls.lenWidth r.ceiling) : Tls.vec r b ≠ [] := by
  intro e; have := congrArg List.length e
  simp [Tls.vec, be_length] at this; omega

theorem lenWidth_pos (c : Nat) : 0 < Tls.lenWidth c := by
  unfold Tls.lenWidth; split_ifs <;> omega

theorem keyShareEntry_ne (x : Tls.KeyShareEntry) (_ : Tls.keyShareEntryG.syn x) :
    Tls.keyShareEntryG.enc x ≠ [] := by
  intro e; have := congrArg List.length e
  simp [Tls.keyShareEntryG, Tls.u16, be_length] at this

theorem oidFilter_ne (x : Tls.OidFilter) (_ : Tls.oidFilterG.syn x) : Tls.oidFilterG.enc x ≠ [] := by
  intro e
  have e' : Tls.vec ⟨1, 2 ^ 8 - 1⟩ x.oid ++ Tls.vec ⟨0, 2 ^ 16 - 1⟩ x.values = [] := e
  exact vec_ne _ _ (lenWidth_pos _) (List.append_eq_nil_iff.mp e').1

theorem opaque_ne (lo hi : Nat) (x : Tls.Bytes) (_ : (Tls.opaqueVec ⟨lo, hi⟩).syn x) :
    (Tls.opaqueVec ⟨lo, hi⟩).enc x ≠ [] :=
  vec_ne _ _ (lenWidth_pos _)

theorem keyShares_sound :
    Sound tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.keyShareCH
      (fun _ => True) (fun b v xs => listIs Tls.keyShareEntryG b v.shares xs) := by
  intro r hw
  unfold tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h0 := list_sound tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire _ _ _ keyShare_sound
    2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide) (by rw [v2]; decide) r hw
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm, hv⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k, hk, hm, fun v hv => by cases hv⟩
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    obtain ⟨x, hx, -, hr⟩ := hv s rfl
    exact ⟨k, hk, hm, fun v hv => by cases hv; exact ⟨x, hx, trivial, hr⟩⟩

theorem keyShares_complete :
    Complete tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.keyShareCH
      (fun _ => True) (fun b v xs => listIs Tls.keyShareEntryG b v.shares xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete list_complete tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    keyShare_complete keyShareEntry_ne 2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide)
    (by rw [v2]; decide) r hw pre tail x hwin hx (fun _ _ => trivial)

theorem oidFilters_sound :
    Sound tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.oidFiltersG
      (fun _ => True) (fun b v xs => listIs Tls.oidFilterG b v.filters xs) := by
  intro r hw
  unfold tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h0 := list_sound tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire _ _ _ oidFilter_sound
    2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide) (by rw [v2]; decide) r hw
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm, hv⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k, hk, hm, fun v hv => by cases hv⟩
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    obtain ⟨x, hx, -, hr⟩ := hv s rfl
    exact ⟨k, hk, hm, fun v hv => by cases hv; exact ⟨x, hx, trivial, hr⟩⟩

theorem oidFilters_complete :
    Complete tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.oidFiltersG
      (fun _ => True) (fun b v xs => listIs Tls.oidFilterG b v.filters xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete list_complete tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    oidFilter_complete oidFilter_ne 2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide)
    (by rw [v2]; decide) r hw pre tail x hwin hx (fun _ _ => trivial)

theorem certificateAuthorities_sound :
    Sound tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateAuthoritiesG (fun _ => True)
      (fun b v xs => listIs (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) b v.authorities xs) := by
  intro r hw
  unfold tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h0 := read_list_sound tls.DistinguishedName.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    dn_sound 2#usize (by rw [v2]; omega) 3#usize 65535#usize 3 (2 ^ 16 - 1) v3 (by simp)
    (by rw [v2]; decide) r hw
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm, hv⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k, hk, hm, fun v hv => by cases hv⟩
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    obtain ⟨x, hx, -, hr⟩ := hv s rfl
    exact ⟨k, hk, hm, fun v hv => by cases hv; exact ⟨x, hx, trivial, hr⟩⟩

theorem certificateAuthorities_complete :
    Complete tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateAuthoritiesG (fun _ => True)
      (fun b v xs => listIs (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) b v.authorities xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete read_list_complete tls.DistinguishedName.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    dn_complete (opaque_ne 1 (2 ^ 16 - 1)) 2#usize (by rw [v2]; omega) 3#usize 65535#usize 3
    (2 ^ 16 - 1) v3 (by simp) (by rw [v2]; decide) (by rw [v2]; decide) r hw pre tail x hwin hx
    (fun _ _ => trivial)

theorem protocolNames_sound :
    Sound tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.protocolNameListG (fun _ => True)
      (fun b v xs => listIs (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩) b v.protocols xs) := by
  intro r hw
  unfold tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h0 := read_list_sound tls.ProtocolName.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    pn_sound 2#usize (by rw [v2]; omega) 2#usize 65535#usize 2 (2 ^ 16 - 1) v2 (by simp)
    (by rw [v2]; decide) r hw
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm, hv⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k, hk, hm, fun v hv => by cases hv⟩
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    obtain ⟨x, hx, -, hr⟩ := hv s rfl
    exact ⟨k, hk, hm, fun v hv => by cases hv; exact ⟨x, hx, trivial, hr⟩⟩

theorem protocolNames_complete :
    Complete tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.protocolNameListG (fun _ => True)
      (fun b v xs => listIs (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩) b v.protocols xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete read_list_complete tls.ProtocolName.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    pn_complete (opaque_ne 1 (2 ^ 8 - 1)) 2#usize (by rw [v2]; omega) 2#usize 65535#usize 2
    (2 ^ 16 - 1) v2 (by simp) (by rw [v2]; decide) (by rw [v2]; decide) r hw pre tail x hwin hx
    (fun _ _ => trivial)

theorem scts_sound :
    Sound tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.sctListG (fun _ => True)
      (fun b v xs => listIs (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) b v.timestamps xs) := by
  intro r hw
  unfold tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h0 := read_list_sound tls.EncodedTimestamp.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    et_sound 2#usize (by rw [v2]; omega) 1#usize 65535#usize 1 (2 ^ 16 - 1) v1 (by simp)
    (by rw [v2]; decide) r hw
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm, hv⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k, hk, hm, fun v hv => by cases hv⟩
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    obtain ⟨x, hx, -, hr⟩ := hv s rfl
    exact ⟨k, hk, hm, fun v hv => by cases hv; exact ⟨x, hx, trivial, hr⟩⟩

theorem scts_complete :
    Complete tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.sctListG (fun _ => True)
      (fun b v xs => listIs (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) b v.timestamps xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete read_list_complete tls.EncodedTimestamp.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    et_complete (opaque_ne 1 (2 ^ 16 - 1)) 2#usize (by rw [v2]; omega) 1#usize 65535#usize 1
    (2 ^ 16 - 1) v1 (by simp) (by rw [v2]; decide) (by rw [v2]; decide) r hw pre tail x hwin hx
    (fun _ _ => trivial)


/-! ## `pre_shared_key` (section 4.2.11) -/

theorem pskBinder_sound :
    Sound tls.PskBinder.Insts.Fictionet_proto_tlsTlsWireWire.read_from (Tls.opaqueVec ⟨32, 255⟩)
      (fun _ => True) (fun b v x => spanIs b v.binder x) := by
  intro r hw
  have hl := win_length r hw
  have hw1 := hw.1
  have h32v : (32#usize).val = 32 := by simp
  unfold tls.PskBinder.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with vector_spec r 1#usize hw (by rw [v1]; omega) as ⟨out, r1, h⟩
  try simp only [v1] at h
  split_ifs at h with hc1 hc2
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    exact ⟨0, by omega, moved_refl _, fun v hv => by cases hv⟩
  · obtain ⟨rfl, hm⟩ := h
    err_simp
    exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
  · obtain ⟨s, rfl, hs, he, hm⟩ := h
    have hlt := beOf_lt ((win r).take 1)
    rw [take_len r _ (by omega)] at hlt
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
    have hlen : (core.num.Usize.saturating_sub s.end s.start).val = beOf 0 ((win r).take 1) := by
      rw [TlsCiphertext13.usize_saturating_sub_val, he, hm.2.2, hs]; omega
    by_cases h32 : beOf 0 ((win r).take 1) < 32
    · have : core.num.Usize.saturating_sub s.end s.start < 32#usize := by
        show (core.num.Usize.saturating_sub s.end s.start).val < (32#usize).val
        omega
      simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨_, by omega, hm, fun v hv => by cases hv⟩
    · have : ¬ core.num.Usize.saturating_sub s.end s.start < 32#usize := by
        show ¬ (core.num.Usize.saturating_sub s.end s.start).val < (32#usize).val
        omega
      simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨_, by omega, hm, fun v hv => ?_⟩
      cases hv
      have hcore := vector_sound_core r 1#usize hw (by rw [v1]; omega) 32 255 (by rw [v1]; decide)
        s r1 (by rw [v1]; exact hs) he (by rw [v1]; exact hm) (by rw [v1]; exact hc2)
        (by rw [v1]; exact hc1) (by rw [v1]; omega) (by rw [v1]; simp at hlt; omega)
      rw [v1] at hcore
      exact ⟨_, hcore, trivial, rfl⟩

theorem pskBinder_complete :
    Complete tls.PskBinder.Insts.Fictionet_proto_tlsTlsWireWire.read_from (Tls.opaqueVec ⟨32, 255⟩)
      (fun _ => True) (fun b v x => spanIs b v.binder x) := by
  intro r hw pre tail x hwin hx _
  have hl := win_length r hw
  have h32v : (32#usize).val = 32 := by simp
  obtain ⟨hpre, hlo, hle⟩ := opaque_parts 32 255 1 (by decide) pre x hx
  obtain ⟨hn, hlen, hbody⟩ := vec_back (win r) pre tail 1 x hwin hpre (by simp; omega)
  have hL : pre.length ≤ (win r).length := by rw [hwin, List.length_append]; omega
  unfold tls.PskBinder.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with vector_spec r 1#usize hw (by rw [v1]; omega) as ⟨out, r1, h⟩
  try simp only [v1] at h
  rw [hn] at h
  have c1 : ¬ (win r).length < 1 := by omega
  have c2 : ¬ (win r).length - 1 < x.length := by omega
  simp only [c1, c2, ↓reduceIte] at h
  obtain ⟨s, rfl, hs, he, hm⟩ := h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, fictionet_codec.parse.Span.len]
  have hlen' : (core.num.Usize.saturating_sub s.end s.start).val = x.length := by
    rw [TlsCiphertext13.usize_saturating_sub_val, he, hm.2.2, hs]; omega
  have : ¬ core.num.Usize.saturating_sub s.end s.start < 32#usize := by
    show ¬ (core.num.Usize.saturating_sub s.end s.start).val < (32#usize).val
    omega
  simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨_, rfl, by rw [← hlen]; exact hm, ?_⟩
  show octs (seg r.bytes.val s.start.val s.end.val) = x
  rw [seg_vector r r1 1 x.length s hw hs he hm (by omega), hbody]

theorem pskIdentity_ne (x : Tls.PskIdentity) (_ : Tls.pskIdentityG.syn x) :
    Tls.pskIdentityG.enc x ≠ [] := by
  intro e
  have e' : Tls.vec ⟨1, 2 ^ 16 - 1⟩ x.identity ++ Tls.u32 x.obfuscatedTicketAge = [] := e
  exact vec_ne _ _ (lenWidth_pos _) (List.append_eq_nil_iff.mp e').1

/-- The identities and binders of an offer as the spec's. -/
def offeredIs (b : List U8) (v : tls.OfferedPsks) (o : Tls.OfferedPsks) : Prop :=
  listIs Tls.pskIdentityG b v.identities o.identities ∧
    listIs (Tls.opaqueVec ⟨32, 255⟩) b v.binders o.binders

theorem offeredPsks_sound :
    Sound tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.offeredPsksG
      (fun o => o.identities.length = o.binders.length) offeredIs := by
  intro r hw
  unfold tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := read_list_sound tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    pskIdentity_sound 2#usize (by rw [v2]; omega) 7#usize 65535#usize 7 (2 ^ 16 - 1) (by simp)
    (by simp) (by rw [v2]; decide) r hw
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
    have h0 := read_list_sound tls.PskBinder.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
      pskBinder_sound 2#usize (by rw [v2]; omega) 33#usize 65535#usize 33 (2 ^ 16 - 1) (by simp)
      (by simp) (by rw [v2]; decide) r1 hw1
    beta_reduce at h0
    step with h0 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      by_cases hc : s.count = a.count
      · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok,
          WP.uncurry'_pair]
        refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
        cases hv
        refine ⟨⟨x1, x2⟩, ⟨⟨hx1.1, hx2.1⟩, ?_⟩, ?_, hr1, by rw [← hm1.1]; exact hr2⟩
        · rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl
        · show x1.length = x2.length
          rw [← hr1.2, ← hr2.2, hc]
      · have : (s.count != a.count) = true := bne_iff_ne.mpr hc
        simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
        exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩

theorem offeredPsks_complete :
    Complete tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.offeredPsksG
      (fun o => o.identities.length = o.binders.length) offeredIs := by
  intro r hw pre tail x hwin hx hq
  obtain ⟨⟨hsyn1, hsyn2⟩, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.identitiesG.enc x.identities)
    (Tls.bindersG.enc x.binders) henc.symm
  subst hp
  unfold tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := read_list_complete tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    pskIdentity_complete pskIdentity_ne 2#usize (by rw [v2]; omega) 7#usize 65535#usize 7
    (2 ^ 16 - 1) (by simp) (by simp) (by rw [v2]; decide) (by rw [v2]; decide) r hw p1 (p2 ++ tail)
    x.identities (by rw [hwin, List.append_assoc]) ⟨hsyn1, h1.symm⟩ (fun _ _ => trivial)
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  have h0 := read_list_complete tls.PskBinder.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    pskBinder_complete (opaque_ne 32 255) 2#usize (by rw [v2]; omega) 33#usize 65535#usize 33
    (2 ^ 16 - 1) (by simp) (by simp) (by rw [v2]; decide) (by rw [v2]; decide) r1 hw1 p2 tail
    x.binders hwin1 ⟨hsyn2, h2.symm⟩ (fun _ _ => trivial)
  beta_reduce at h0
  step with h0 as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hc : s.count = a.count := by
    apply UScalar.eq_of_val_eq; rw [hr1.2, hr2.2, hq]
  simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

/-! ## `server_name` (RFC 6066 section 3) -/

/-- The name a translated server name carries. -/
def snName : tls.ServerName → fictionet_codec.parse.Span
  | .HostName h => h.name

theorem serverName_sound :
    Sound tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.serverNameG
      (fun n => n.nameType = Tls.hostNameType) (fun b v x => spanIs b (snName v) x.name) := by
  intro r hw
  unfold tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with byte_sound r hw as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    split
    · step with hostName_sound r1 hw1 as ⟨out2, r2, h2⟩
      obtain ⟨k2, hk2, hm2, hv2⟩ := h2
      cases out2 with
      | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
      | Ok s =>
        obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok,
          WP.uncurry'_pair]
        refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
        cases hv
        have hx10 : x1 = Tls.hostNameType := by
          apply UInt8.toNat_inj.mp; rw [hr1]; rfl
        refine ⟨⟨x1, x2⟩, ⟨⟨?_, fun _ => ?_⟩, ?_⟩, hx10, by rw [← hm1.1]; exact hr2⟩
        · obtain ⟨⟨-, h2⟩, -⟩ := hx2; exact ⟨Nat.zero_le _, h2⟩
        · obtain ⟨⟨h1, -⟩, -⟩ := hx2; exact h1
        · rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl
    · simp only [WP.spec_ok, WP.uncurry'_pair]
      exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩

theorem serverName_complete :
    Complete tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.serverNameG
      (fun n => n.nameType = Tls.hostNameType) (fun b v x => spanIs b (snName v) x.name) := by
  intro r hw pre tail x hwin hx hq
  obtain ⟨⟨hsyn1, hsyn2⟩, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.u8 x.nameType)
    (Tls.vec ⟨0, 2 ^ 16 - 1⟩ x.name) henc.symm
  subst hp
  unfold tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with byte_complete r hw p1 (p2 ++ tail) x.nameType (by rw [hwin, List.append_assoc])
    ⟨trivial, h1.symm⟩ trivial as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  have ha0 : a = 0#u8 := by
    apply UScalar.eq_of_val_eq
    have : x.nameType.toNat = a.val := hr1
    rw [← this, hq]; rfl
  subst ha0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  split
  case h_2 hne => exact absurd rfl hne
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  step with hostName_complete r1 hw1 p2 tail x.name hwin1 ⟨⟨hsyn2 hq, hsyn1.2⟩, h2.symm⟩ trivial
    as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append],
    by rw [← hm1.1]; exact hr2⟩

theorem serverName_ne (x : Tls.ServerName) (_ : Tls.serverNameG.syn x) :
    Tls.serverNameG.enc x ≠ [] := by
  intro e
  have e' : Tls.u8 x.nameType ++ Tls.vec ⟨0, 2 ^ 16 - 1⟩ x.name = [] := e
  simp [Tls.u8] at e'

theorem serverNames_sound :
    Sound tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.serverNameListG
      (fun ns => ns.length = 1 ∧ ∀ n ∈ ns, n.nameType = Tls.hostNameType)
      (fun b v xs => listIs Tls.serverNameG b v.names xs) := by
  intro r hw
  unfold tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h0 := read_list_sound tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    serverName_sound 2#usize (by rw [v2]; omega) 1#usize 65535#usize 1 (2 ^ 16 - 1) v1 (by simp)
    (by rw [v2]; decide) r hw
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm, hv⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k, hk, hm, fun v hv => by cases hv⟩
  | Ok s =>
    obtain ⟨x, hx, hp, hr⟩ := hv s rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    by_cases hc : s.count = 1#usize
    · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok,
        WP.uncurry'_pair]
      refine ⟨k, hk, hm, fun v hv => ?_⟩
      cases hv
      refine ⟨x, hx, ⟨?_, hp⟩, hr⟩
      rw [← hr.2, hc]; simp
    · have : (s.count != 1#usize) = true := bne_iff_ne.mpr hc
      simp only [this, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
      exact ⟨k, hk, hm, fun v hv => by cases hv⟩

theorem serverNames_complete :
    Complete tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.serverNameListG
      (fun ns => ns.length = 1 ∧ ∀ n ∈ ns, n.nameType = Tls.hostNameType)
      (fun b v xs => listIs Tls.serverNameG b v.names xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h0 := read_list_complete tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire _ _ _
    serverName_complete serverName_ne 2#usize (by rw [v2]; omega) 1#usize 65535#usize 1
    (2 ^ 16 - 1) v1 (by simp) (by rw [v2]; decide) (by rw [v2]; decide) r hw pre tail x hwin hx
    hq.2
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨s, hs, hm, hr⟩ := h
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hc : s.count = 1#usize := by
    apply UScalar.eq_of_val_eq; rw [hr.2, hq.1]; simp
  simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, hm, hr⟩


end TlsBodies
