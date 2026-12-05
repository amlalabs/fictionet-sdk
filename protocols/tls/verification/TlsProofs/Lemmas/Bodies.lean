import TlsProofs.Lemmas.WireRead

/-! # TLS extension data and handshake bodies

The readers of `protocols/tls/src/tls.rs` that `wire::Reader` builds the
extension data and handshake bodies of RFC 8446 section 4 from, each sound
and complete (`TlsWireRead.Sound`, `TlsWireRead.Complete`) against its
grammar in `TlsProtoSpec`. Every theorem is about the Aeneas translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_tls
open TlsRecord TlsWireRead

namespace TlsBodies

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

theorem v1 : (1#usize).val = 1 := by simp
theorem v2 : (2#usize).val = 2 := by simp
theorem v3 : (3#usize).val = 3 := by simp

/-- A reader that gives one sound reader's value, wrapped. -/
macro "wrap_sound " t:term : tactic => `(tactic| (
  have h0 := $t
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨k, hk, hm, hv⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k, hk, hm, fun v hv => by cases hv⟩
  | Ok s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
    obtain ⟨x, hx, hp, hr⟩ := hv s rfl
    exact ⟨k, hk, hm, fun v hv => by cases hv; exact ⟨x, hx, hp, hr⟩⟩))

/-- A reader that gives one complete reader's value, wrapped. -/
macro "wrap_complete " t:term : tactic => `(tactic| (
  have h0 := $t
  beta_reduce at h0
  step with h0 as ⟨out, r1, h⟩
  obtain ⟨s, hs, hm, hr⟩ := h
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, hm, hr⟩))

/-! ## Opaque vectors -/

theorem nonempty2_sound :
    Sound (fun r => tls.read_nonempty r 2#usize) (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True)
      spanIs :=
  read_nonempty_sound 2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide)
    (by rw [v2]; decide)

theorem nonempty2_complete :
    Complete (fun r => tls.read_nonempty r 2#usize) (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True)
      spanIs :=
  read_nonempty_complete 2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide)
    (by rw [v2]; decide)

theorem nonempty1_sound :
    Sound (fun r => tls.read_nonempty r 1#usize) (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩) (fun _ => True)
      spanIs :=
  read_nonempty_sound 1#usize (by rw [v1]; omega) (2 ^ 8 - 1) (by rw [v1]; decide)
    (by rw [v1]; decide)

theorem nonempty1_complete :
    Complete (fun r => tls.read_nonempty r 1#usize) (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩) (fun _ => True)
      spanIs :=
  read_nonempty_complete 1#usize (by rw [v1]; omega) (2 ^ 8 - 1) (by rw [v1]; decide)
    (by rw [v1]; decide)

theorem nonempty3_sound :
    Sound (fun r => tls.read_nonempty r 3#usize) (Tls.opaqueVec ⟨1, 2 ^ 24 - 1⟩) (fun _ => True)
      spanIs :=
  read_nonempty_sound 3#usize (by rw [v3]) (2 ^ 24 - 1) (by rw [v3]; decide) (by rw [v3]; decide)

theorem nonempty3_complete :
    Complete (fun r => tls.read_nonempty r 3#usize) (Tls.opaqueVec ⟨1, 2 ^ 24 - 1⟩) (fun _ => True)
      spanIs :=
  read_nonempty_complete 3#usize (by rw [v3]) (2 ^ 24 - 1) (by rw [v3]; decide)
    (by rw [v3]; decide)

theorem vector2_sound :
    Sound (fun r => tls.wire.Reader.vector r 2#usize) (Tls.opaqueVec ⟨0, 2 ^ 16 - 1⟩)
      (fun _ => True) spanIs :=
  vector_sound 2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide) (by rw [v2]; decide)

theorem vector2_complete :
    Complete (fun r => tls.wire.Reader.vector r 2#usize) (Tls.opaqueVec ⟨0, 2 ^ 16 - 1⟩)
      (fun _ => True) spanIs :=
  vector_complete 2#usize (by rw [v2]; omega) (2 ^ 16 - 1) (by rw [v2]; decide) (by rw [v2]; decide) 0

theorem vector1_sound :
    Sound (fun r => tls.wire.Reader.vector r 1#usize) (Tls.opaqueVec ⟨0, 255⟩)
      (fun _ => True) spanIs :=
  vector_sound 1#usize (by rw [v1]; omega) 255 (by rw [v1]; decide) (by rw [v1]; decide)

theorem vector1_complete :
    Complete (fun r => tls.wire.Reader.vector r 1#usize) (Tls.opaqueVec ⟨0, 255⟩)
      (fun _ => True) spanIs :=
  vector_complete 1#usize (by rw [v1]; omega) 255 (by rw [v1]; decide) (by rw [v1]; decide) 0

theorem vector1_complete8 :
    Complete (fun r => tls.wire.Reader.vector r 1#usize) (Tls.opaqueVec ⟨0, 2 ^ 8 - 1⟩)
      (fun _ => True) spanIs :=
  vector_complete 1#usize (by rw [v1]; omega) (2 ^ 8 - 1) (by rw [v1]; decide) (by rw [v1]; decide) 0

/-! ## One-field wrappers -/

theorem cookie_sound :
    Sound tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.cookieG (fun _ => True)
      (fun b v x => spanIs b v.cookie x) := by
  intro r hw
  unfold tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound nonempty2_sound r hw

theorem cookie_complete :
    Complete tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.cookieG (fun _ => True)
      (fun b v x => spanIs b v.cookie x) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete nonempty2_complete r hw pre tail x hwin hx trivial

theorem dn_sound :
    Sound tls.DistinguishedName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.name x) := by
  intro r hw
  unfold tls.DistinguishedName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound nonempty2_sound r hw

theorem dn_complete :
    Complete tls.DistinguishedName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.name x) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.DistinguishedName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete nonempty2_complete r hw pre tail x hwin hx trivial

theorem pn_sound :
    Sound tls.ProtocolName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.name x) := by
  intro r hw
  unfold tls.ProtocolName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound nonempty1_sound r hw

theorem pn_complete :
    Complete tls.ProtocolName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.name x) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.ProtocolName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete nonempty1_complete r hw pre tail x hwin hx trivial

theorem et_sound :
    Sound tls.EncodedTimestamp.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.timestamp x) := by
  intro r hw
  unfold tls.EncodedTimestamp.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound nonempty2_sound r hw

theorem et_complete :
    Complete tls.EncodedTimestamp.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.timestamp x) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.EncodedTimestamp.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete nonempty2_complete r hw pre tail x hwin hx trivial

theorem hostName_sound :
    Sound tls.HostName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.name x) := by
  intro r hw
  unfold tls.HostName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound nonempty2_sound r hw

theorem hostName_complete :
    Complete tls.HostName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩) (fun _ => True) (fun b v x => spanIs b v.name x) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.HostName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete nonempty2_complete r hw pre tail x hwin hx trivial

theorem supportedVersions_sound :
    Sound tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.supportedVersionsCH (fun _ => True) (fun b v xs => listIs Tls.u16G b v.versions xs) := by
  intro r hw
  unfold tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound read_pairs_sound 1#usize (by rw [v1]; omega) 2#usize 254#usize 2 254 v2 (by simp)
    (by rw [v1]; decide) r hw

theorem supportedVersions_complete :
    Complete tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.supportedVersionsCH (fun _ => True) (fun b v xs => listIs Tls.u16G b v.versions xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete read_pairs_complete 1#usize (by rw [v1]; omega) 2#usize 254#usize 2 254 v2
    (by simp) (by rw [v1]; decide) (by rw [v1]; decide) r hw pre tail x hwin hx trivial

theorem algorithms_sound :
    Sound tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.signatureSchemeListG (fun _ => True) (fun b v xs => listIs Tls.u16G b v.algorithms xs) := by
  intro r hw
  unfold tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound read_pairs_sound 2#usize (by rw [v2]; omega) 2#usize 65534#usize 2 (2 ^ 16 - 2) v2
    (by simp) (by rw [v2]; decide) r hw

theorem algorithms_complete :
    Complete tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.signatureSchemeListG (fun _ => True) (fun b v xs => listIs Tls.u16G b v.algorithms xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete read_pairs_complete 2#usize (by rw [v2]; omega) 2#usize 65534#usize 2 (2 ^ 16 - 2)
    v2 (by simp) (by rw [v2]; decide) (by rw [v2]; decide) r hw pre tail x hwin hx trivial

/-- `namedGroupListG` (`<2..2^16-1>`) and the `<2..2^16-2>` of the reader
take the same values: a list of `uint16` is an even number of octets. -/
theorem namedGroup_iff (b : Tls.Bytes) (xs : List UInt16) :
    Tls.namedGroupListG.Parses b xs ↔ Tls.signatureSchemeListG.Parses b xs := by
  have he := flatMap_u16_length xs
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · show (xs.flatMap Tls.u16).length ≤ 2 ^ 16 - 2
      have : (xs.flatMap Tls.u16).length ≤ 2 ^ 16 - 1 := h2
      omega
    · rw [← h3]; rfl
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · show (xs.flatMap Tls.u16).length ≤ 2 ^ 16 - 1
      have : (xs.flatMap Tls.u16).length ≤ 2 ^ 16 - 2 := h2
      omega
    · rw [← h3]; rfl

theorem namedGroups_sound :
    Sound tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.namedGroupListG (fun _ => True) (fun b v xs => listIs Tls.u16G b v.algorithms xs) := by
  intro r hw
  refine WP.spec_mono (algorithms_sound r hw) ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨k, hk, hm, hv⟩ := h
  refine ⟨k, hk, hm, fun v hv' => ?_⟩
  obtain ⟨x, hx, hp, hr⟩ := hv v hv'
  exact ⟨x, (namedGroup_iff _ _).mpr hx, hp, hr⟩

theorem namedGroups_complete :
    Complete tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.namedGroupListG (fun _ => True) (fun b v xs => listIs Tls.u16G b v.algorithms xs) := by
  intro r hw pre tail x hwin hx hq
  exact algorithms_complete r hw pre tail x hwin ((namedGroup_iff _ _).mp hx) hq

/-- A list of `uint8` as `u8Vec`. -/
theorem u8Vec_iff (lo hi : Nat) (b : Tls.Bytes) (xs : List UInt8) :
    (Tls.u8Vec ⟨lo, hi⟩).Parses b xs ↔ (Tls.listVec ⟨lo, hi⟩ u8G).Parses b xs := by
  have hf := flatMap_u8 xs
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨fun _ _ => trivial, by rw [hf]; exact h1, by rw [hf]; exact h2⟩, ?_⟩
    rw [← h3]; show Tls.vec _ (xs.flatMap u8G.enc) = Tls.vec _ xs; rw [hf]
  · rintro ⟨⟨-, h1, h2⟩, h3⟩
    refine ⟨⟨by rw [← hf]; exact h1, by rw [← hf]; exact h2⟩, ?_⟩
    rw [← h3]; show Tls.vec _ xs = Tls.vec _ (xs.flatMap u8G.enc); rw [hf]

/-- The items of a `uint8` list as the spec's. -/
def u8ListIs (b : List U8) (l : tls.wire.List U8) (xs : List UInt8) : Prop :=
  listIs u8G b l xs

theorem u8list_sound :
    Sound (fun r => tls.read_list U8.Insts.Fictionet_proto_tlsTlsWireWire r 1#usize 1#usize 255#usize)
      (Tls.u8Vec ⟨1, 255⟩) (fun _ => True) u8ListIs := by
  intro r hw
  have h0 := read_list_sound U8.Insts.Fictionet_proto_tlsTlsWireWire u8G _ _ u8_item_sound 1#usize (by rw [v1]; omega) 1#usize 255#usize
    1 255 v1 (by simp) (by rw [v1]; decide) r hw
  beta_reduce at h0
  refine WP.spec_mono h0 ?_
  rintro ⟨out, r'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  obtain ⟨k, hk, hm, hv⟩ := h
  refine ⟨k, hk, hm, fun v hv' => ?_⟩
  obtain ⟨x, hx, -, hr⟩ := hv v hv'
  exact ⟨x, (u8Vec_iff _ _ _ _).mpr hx, trivial, hr⟩

theorem u8list_complete :
    Complete (fun r => tls.read_list U8.Insts.Fictionet_proto_tlsTlsWireWire r 1#usize 1#usize 255#usize)
      (Tls.u8Vec ⟨1, 255⟩) (fun _ => True) u8ListIs := by
  intro r hw pre tail x hwin hx hq
  have h0 := read_list_complete U8.Insts.Fictionet_proto_tlsTlsWireWire u8G _ _ u8_item_complete (fun x _ => u8_ne x) 1#usize
    (by rw [v1]; omega) 1#usize 255#usize 1 255 v1 (by simp) (by rw [v1]; decide)
    (by rw [v1]; decide) r hw pre tail x hwin ((u8Vec_iff _ _ _ _).mp hx) (fun _ _ => trivial)
  beta_reduce at h0
  exact h0

theorem certificateTypes_sound :
    Sound tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.certificateTypesG
      (fun _ => True) (fun b v xs => u8ListIs b v.types xs) := by
  intro r hw
  unfold tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound u8list_sound r hw

theorem certificateTypes_complete :
    Complete tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.certificateTypesG
      (fun _ => True) (fun b v xs => u8ListIs b v.types xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete u8list_complete r hw pre tail x hwin hx trivial

theorem pskModes_sound :
    Sound tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.pskModesG
      (fun _ => True) (fun b v xs => u8ListIs b v.modes xs) := by
  intro r hw
  unfold tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound u8list_sound r hw

theorem pskModes_complete :
    Complete tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.pskModesG
      (fun _ => True) (fun b v xs => u8ListIs b v.modes xs) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete u8list_complete r hw pre tail x hwin hx trivial

theorem selectedCertificateType_sound :
    Sound tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateTypeG (fun _ => True) (fun b v x => x.toNat = v.certificate_type.val) := by
  intro r hw
  unfold tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_sound byte_sound r hw

theorem selectedCertificateType_complete :
    Complete tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateTypeG (fun _ => True) (fun b v x => x.toNat = v.certificate_type.val) := by
  intro r hw pre tail x hwin hx hq
  unfold tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  wrap_complete byte_complete r hw pre tail x hwin hx trivial

theorem empty_sound :
    Sound tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.emptyG
      (fun _ => True) (fun _ _ _ => True) := by
  intro r hw
  unfold tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨0, by omega, moved_refl _, fun v _ => ⟨(), ⟨trivial, ?_⟩, trivial, trivial⟩⟩
  simp [Tls.emptyG, octs]

theorem empty_complete :
    Complete tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.emptyG
      (fun _ => True) (fun _ _ _ => True) := by
  intro r hw pre tail x hwin hx hq
  obtain ⟨-, he⟩ := hx
  have : pre = [] := by
    have := congrArg List.length he; simp [Tls.emptyG] at this
    exact this
  subst this
  unfold tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨(), rfl, moved_refl _, trivial⟩

/-! ## `KeyUpdate` (section 4.6.3) -/

theorem read_code_spec (r : Rd) (hw : Wf r) (lo hi : U8) :
    tls.read_code r lo hi ⦃ out r' =>
      if (win r).length < 1 then out = .Err .Cut ∧ r' = r
      else Moved r r' 1 ∧
        (if (win r)[0]!.val < lo.val ∨ hi.val < (win r)[0]!.val then out = .Err .Value
         else out = .Ok (win r)[0]!) ⦄ := by
  unfold tls.read_code
  step with byte_spec r hw as ⟨out, r1, h⟩
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := h
    err_simp
    simp [hc]
  · obtain ⟨rfl, hm⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, hc, ↓reduceIte]
    generalize (win r)[0]! = c
    by_cases h1 : c.val < lo.val
    · have : c < lo := h1
      simp [this, h1, hm]
    · have : ¬ c < lo := h1
      by_cases h2 : hi.val < c.val
      · have : c > hi := h2
        simp [*]
      · have : ¬ c > hi := h2
        simp [*]

theorem keyUpdate_sound :
    Sound tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.keyUpdateG
      (fun x => x = Tls.KeyUpdateRequest.updateNotRequested ∨ x = Tls.KeyUpdateRequest.updateRequested)
      (fun b v x => x.toNat = v.request_update.val) := by
  intro r hw
  unfold tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_code_spec r hw 0#u8 1#u8 as ⟨out, r1, h⟩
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
    have : b.val ≤ 1 := by simp at hc2; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h0
    · left; apply UInt8.toNat_inj.mp; simp [h0, Tls.KeyUpdateRequest.updateNotRequested]
    · right; apply UInt8.toNat_inj.mp; simp [h0, Tls.KeyUpdateRequest.updateRequested]

theorem keyUpdate_complete :
    Complete tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.keyUpdateG
      (fun x => x = Tls.KeyUpdateRequest.updateNotRequested ∨ x = Tls.KeyUpdateRequest.updateRequested)
      (fun b v x => x.toNat = v.request_update.val) := by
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
  have hb1 : b.val ≤ 1 := by
    have : x.toNat ≤ 1 := by
      rcases hq with rfl | rfl <;> decide
    rw [← hbx] at this; simpa using this
  unfold tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with read_code_spec r hw 0#u8 1#u8 as ⟨out, r1, h⟩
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

/-! ## Two-field structures -/

theorem certificateVerify_sound :
    Sound tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.certificateVerifyG
      (fun _ => True)
      (fun b v x => x.algorithm.toNat = v.algorithm.val ∧ spanIs b v.signature x.signature) := by
  intro r hw
  unfold tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u16_sound r hw as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    have h0 := vector2_sound r1 hw1
    beta_reduce at h0
    step with h0 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨x1, x2⟩, ⟨hx2.1, ?_⟩, trivial, hr1, by rw [← hm1.1]; exact hr2⟩
      rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl

theorem certificateVerify_complete :
    Complete tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
      Tls.certificateVerifyG (fun _ => True)
      (fun b v x => x.algorithm.toNat = v.algorithm.val ∧ spanIs b v.signature x.signature) := by
  intro r hw pre tail x hwin hx _
  obtain ⟨hsyn, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.u16 x.algorithm)
    (Tls.vec ⟨0, 2 ^ 16 - 1⟩ x.signature) henc.symm
  subst hp
  unfold tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u16_complete r hw p1 (p2 ++ tail) x.algorithm (by rw [hwin, List.append_assoc])
    ⟨trivial, h1.symm⟩ trivial as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  have h0 := vector2_complete r1 hw1 p2 tail x.signature hwin1 ⟨hsyn, h2.symm⟩ trivial
  beta_reduce at h0
  step with h0 as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

theorem extension_sound :
    Sound tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.extensionG
      (fun _ => True) (fun b v x => x.etype.toNat = v.kind.val ∧ spanIs b v.data x.data) := by
  intro r hw
  unfold tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u16_sound r hw as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    have h0 := vector2_sound r1 hw1
    beta_reduce at h0
    step with h0 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨x1, x2⟩, ⟨hx2.1, ?_⟩, trivial, hr1, by rw [← hm1.1]; exact hr2⟩
      rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl

theorem extension_complete :
    Complete tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.extensionG
      (fun _ => True) (fun b v x => x.etype.toNat = v.kind.val ∧ spanIs b v.data x.data) := by
  intro r hw pre tail x hwin hx _
  obtain ⟨hsyn, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.u16 x.etype)
    (Tls.vec ⟨0, 2 ^ 16 - 1⟩ x.data) henc.symm
  subst hp
  unfold tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u16_complete r hw p1 (p2 ++ tail) x.etype (by rw [hwin, List.append_assoc])
    ⟨trivial, h1.symm⟩ trivial as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  have h0 := vector2_complete r1 hw1 p2 tail x.data hwin1 ⟨hsyn, h2.symm⟩ trivial
  beta_reduce at h0
  step with h0 as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

theorem keyShare_sound :
    Sound tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.keyShareEntryG
      (fun _ => True)
      (fun b v x => x.group.toNat = v.group.val ∧ spanIs b v.key_exchange x.keyExchange) := by
  intro r hw
  unfold tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u16_sound r hw as ⟨out, r1, h⟩
  obtain ⟨k1, hk1, hm1, hv1⟩ := h
  cases out with
  | Err e => err_simp; exact ⟨k1, hk1, hm1, fun v hv => by cases hv⟩
  | Ok a =>
    obtain ⟨x1, hx1, -, hr1⟩ := hv1 a rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hw1 := wf_moved hw hm1 hk1
    have hl1 := length_moved hw hm1 hk1
    have h0 := nonempty2_sound r1 hw1
    beta_reduce at h0
    step with h0 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨x1, x2⟩, ⟨hx2.1, ?_⟩, trivial, hr1, by rw [← hm1.1]; exact hr2⟩
      rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl

theorem keyShare_complete :
    Complete tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.keyShareEntryG
      (fun _ => True)
      (fun b v x => x.group.toNat = v.group.val ∧ spanIs b v.key_exchange x.keyExchange) := by
  intro r hw pre tail x hwin hx _
  obtain ⟨hsyn, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.u16 x.group)
    (Tls.vec ⟨1, 2 ^ 16 - 1⟩ x.keyExchange) henc.symm
  subst hp
  unfold tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  step with u16_complete r hw p1 (p2 ++ tail) x.group (by rw [hwin, List.append_assoc])
    ⟨trivial, h1.symm⟩ trivial as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  have h0 := nonempty2_complete r1 hw1 p2 tail x.keyExchange hwin1 ⟨hsyn, h2.symm⟩ trivial
  beta_reduce at h0
  step with h0 as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

theorem oidFilter_sound :
    Sound tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.oidFilterG
      (fun _ => True) (fun b v x => spanIs b v.oid x.oid ∧ spanIs b v.values x.values) := by
  intro r hw
  unfold tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := nonempty1_sound r hw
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
    have h0 := vector2_sound r1 hw1
    beta_reduce at h0
    step with h0 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨x1, x2⟩, ⟨⟨hx1.1, hx2.1⟩, ?_⟩, trivial, hr1, by rw [← hm1.1]; exact hr2⟩
      rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl

theorem oidFilter_complete :
    Complete tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.oidFilterG
      (fun _ => True) (fun b v x => spanIs b v.oid x.oid ∧ spanIs b v.values x.values) := by
  intro r hw pre tail x hwin hx _
  obtain ⟨⟨hsyn1, hsyn2⟩, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.vec ⟨1, 2 ^ 8 - 1⟩ x.oid)
    (Tls.vec ⟨0, 2 ^ 16 - 1⟩ x.values) henc.symm
  subst hp
  unfold tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := nonempty1_complete r hw p1 (p2 ++ tail) x.oid (by rw [hwin, List.append_assoc])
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
  have h0 := vector2_complete r1 hw1 p2 tail x.values hwin1 ⟨hsyn2, h2.symm⟩ trivial
  beta_reduce at h0
  step with h0 as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1,
    by rw [← hm1.1]; exact hr2⟩

theorem pskIdentity_sound :
    Sound tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.pskIdentityG
      (fun _ => True)
      (fun b v x => spanIs b v.identity x.identity ∧
        x.obfuscatedTicketAge.toNat = v.obfuscated_ticket_age.val) := by
  intro r hw
  unfold tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := nonempty2_sound r hw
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
    step with u32_sound r1 hw1 as ⟨out2, r2, h2⟩
    obtain ⟨k2, hk2, hm2, hv2⟩ := h2
    cases out2 with
    | Err e => err_simp; exact ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => by cases hv⟩
    | Ok s =>
      obtain ⟨x2, hx2, -, hr2⟩ := hv2 s rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
      refine ⟨k1 + k2, by omega, moved_trans hm1 hm2, fun v hv => ?_⟩
      cases hv
      refine ⟨⟨x1, x2⟩, ⟨hx1.1, ?_⟩, trivial, hr1, hr2⟩
      rw [take_moved hm1 hk1, octs_append, ← hx1.2, ← hx2.2]; rfl

theorem pskIdentity_complete :
    Complete tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from Tls.pskIdentityG
      (fun _ => True)
      (fun b v x => spanIs b v.identity x.identity ∧
        x.obfuscatedTicketAge.toNat = v.obfuscated_ticket_age.val) := by
  intro r hw pre tail x hwin hx _
  obtain ⟨hsyn, henc⟩ := hx
  obtain ⟨p1, p2, hp, h1, h2⟩ := octs_split pre (Tls.vec ⟨1, 2 ^ 16 - 1⟩ x.identity)
    (Tls.u32 x.obfuscatedTicketAge) henc.symm
  subst hp
  unfold tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from
  have h00 := nonempty2_complete r hw p1 (p2 ++ tail) x.identity (by rw [hwin, List.append_assoc])
    ⟨hsyn, h1.symm⟩ trivial
  beta_reduce at h00
  step with h00 as ⟨out, r1, h⟩
  obtain ⟨a, ha, hm1, hr1⟩ := h
  subst ha
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : p1.length ≤ (win r).length := by rw [hwin]; simp
  have hw1 := wf_moved hw hm1 hk1
  have hwin1 : win r1 = p2 ++ tail := by
    rw [win_moved hm1, hwin, List.append_assoc, List.drop_left]
  step with u32_complete r1 hw1 p2 tail x.obfuscatedTicketAge hwin1 ⟨trivial, h2.symm⟩ trivial
    as ⟨out2, r2, h2'⟩
  obtain ⟨s, hs, hm2, hr2⟩ := h2'
  subst hs
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  exact ⟨_, rfl, by have := moved_trans hm1 hm2; rwa [List.length_append], hr1, hr2⟩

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
