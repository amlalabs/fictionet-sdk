import ProtoTlsAcceptanceRecords

open Aeneas Aeneas.Std Result fictionet_proto_tls

namespace TlsAcceptance

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => (UInt8.ofBitVec b.bv)) $l)


/-- The spec's octets at a translated span of `b`. -/
local macro "spanOf(" b:term ", " s:term ")" : term =>
  `(wire((($b).val.drop ($s).start.val).take (($s).end.val - ($s).start.val)))

/-- Soundness from the start of a slice, with the relation spelled out. -/
local macro "decode_from " t:term : tactic => `(tactic| (
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound $t b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, hp, hr⟩ := h v hv
  first | exact ⟨x, hx, hr⟩ | exact ⟨x, hx, hp, hr⟩))


/-! ### RFC 8446 section 4.2.2, `Cookie`: `opaque cookie<1..2^16-1>`. -/

def cookieS : Slice U8 := sl [0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem cookie_syn : Tls.cookieG.syn ([1] : Tls.Bytes) := by simp [Tls.cookieG, Tls.opaqueVec, Tls.Bound.Holds]

theorem cookie_enc : wire(cookieS.val) = Tls.cookieG.enc ([1] : Tls.Bytes) ++ wire(([] : List U8)) := by
  simp only [cookieS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem cookie_decode : ∀ (b : Slice U8),
    tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.cookieG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.cookie) = x ⦄ := by
  decode_from TlsBodies.cookie_sound

#rfc_acceptance cookie_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ cookie := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 2581652156943404451)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem cookie_complete : ∀ (x : Tls.Bytes), Tls.cookieG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.cookieG.enc x ++ wire(tail) →
    tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.cookie) = x) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.cookie_complete b x tail hx trivial hb

#rfc_acceptance cookie_complete
  (witness := ⟨([1] : Tls.Bytes), cookie_syn, cookieS, [], cookie_enc, trivial⟩)
  (mutant tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([1] : Tls.Bytes) cookie_syn cookieS [] cookie_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 13451120823793700853)

/-! ### RFC 8446 section 4.2.1, a ClientHello's `supported_versions`: `ProtocolVersion versions<2..254>`. -/

def supportedVersionsS : Slice U8 := sl [2#u8, 3#u8, 4#u8] (by simp; scalar_tac)

theorem supportedVersions_syn : Tls.supportedVersionsCH.syn ([0x0304] : List UInt16) := by simp [Tls.supportedVersionsCH, Tls.u16Vec, Tls.Bound.Holds, Tls.u16, Tls.be]

theorem supportedVersions_enc : wire(supportedVersionsS.val) = Tls.supportedVersionsCH.enc ([0x0304] : List UInt16) ++ wire(([] : List U8)) := by
  simp only [supportedVersionsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem supportedVersions_decode : ∀ (b : Slice U8),
    tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.supportedVersionsCH.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.versions.span) = x.flatMap Tls.u16 ∧ v.versions.count.val = x.length ⦄ := by
  decode_from TlsBodies.supportedVersions_sound

#rfc_acceptance supportedVersions_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ versions := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 13677910651299097090)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem supportedVersions_complete : ∀ (x : List UInt16), Tls.supportedVersionsCH.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.supportedVersionsCH.enc x ++ wire(tail) →
    tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.versions.span) = x.flatMap Tls.u16 ∧ v.versions.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.supportedVersions_complete b x tail hx trivial hb

#rfc_acceptance supportedVersions_complete
  (witness := ⟨([0x0304] : List UInt16), supportedVersions_syn, supportedVersionsS, [], supportedVersions_enc, trivial⟩)
  (mutant tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([0x0304] : List UInt16) supportedVersions_syn supportedVersionsS [] supportedVersions_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 13781608714556785861)

/-! ### RFC 8446 section 4.2.3, `SignatureSchemeList`: `SignatureScheme supported_signature_algorithms<2..2^16-2>`. -/

def signatureSchemesS : Slice U8 := sl [0#u8, 2#u8, 4#u8, 3#u8] (by simp; scalar_tac)

theorem signatureSchemes_syn : Tls.signatureSchemeListG.syn ([0x0403] : List UInt16) := by simp [Tls.signatureSchemeListG, Tls.u16Vec, Tls.Bound.Holds, Tls.u16, Tls.be]

theorem signatureSchemes_enc : wire(signatureSchemesS.val) = Tls.signatureSchemeListG.enc ([0x0403] : List UInt16) ++ wire(([] : List U8)) := by
  simp only [signatureSchemesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem signatureSchemes_decode : ∀ (b : Slice U8),
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.signatureSchemeListG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.algorithms.span) = x.flatMap Tls.u16 ∧ v.algorithms.count.val = x.length ⦄ := by
  decode_from TlsBodies.algorithms_sound

#rfc_acceptance signatureSchemes_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithms := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 13488482356677883929)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem signatureSchemes_complete : ∀ (x : List UInt16), Tls.signatureSchemeListG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.signatureSchemeListG.enc x ++ wire(tail) →
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.algorithms.span) = x.flatMap Tls.u16 ∧ v.algorithms.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.algorithms_complete b x tail hx trivial hb

#rfc_acceptance signatureSchemes_complete
  (witness := ⟨([0x0403] : List UInt16), signatureSchemes_syn, signatureSchemesS, [], signatureSchemes_enc, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([0x0403] : List UInt16) signatureSchemes_syn signatureSchemesS [] signatureSchemes_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 13688592713003364814)

/-! ### RFC 8446 section 4.2.7, `NamedGroupList`: `NamedGroup named_group_list<2..2^16-1>`. -/

def namedGroupsS : Slice U8 := sl [0#u8, 2#u8, 0#u8, 29#u8] (by simp; scalar_tac)

theorem namedGroups_syn : Tls.namedGroupListG.syn ([0x001d] : List UInt16) := by simp [Tls.namedGroupListG, Tls.u16Vec, Tls.Bound.Holds, Tls.u16, Tls.be]

theorem namedGroups_enc : wire(namedGroupsS.val) = Tls.namedGroupListG.enc ([0x001d] : List UInt16) ++ wire(([] : List U8)) := by
  simp only [namedGroupsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem namedGroups_decode : ∀ (b : Slice U8),
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.namedGroupListG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.algorithms.span) = x.flatMap Tls.u16 ∧ v.algorithms.count.val = x.length ⦄ := by
  decode_from TlsBodies.namedGroups_sound

#rfc_acceptance namedGroups_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithms := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 15074621350005312685)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem namedGroups_complete : ∀ (x : List UInt16), Tls.namedGroupListG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.namedGroupListG.enc x ++ wire(tail) →
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.algorithms.span) = x.flatMap Tls.u16 ∧ v.algorithms.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.namedGroups_complete b x tail hx trivial hb

#rfc_acceptance namedGroups_complete
  (witness := ⟨([0x001d] : List UInt16), namedGroups_syn, namedGroupsS, [], namedGroups_enc, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([0x001d] : List UInt16) namedGroups_syn namedGroupsS [] namedGroups_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 7739609906718393585)

/-! ### RFC 7250 section 3, a client's certificate types: `CertificateType client_certificate_types<1..2^8-1>`. -/

def certificateTypesS : Slice U8 := sl [1#u8, 0#u8] (by simp; scalar_tac)

theorem certificateTypes_syn : Tls.certificateTypesG.syn ([0] : List UInt8) := by simp [Tls.certificateTypesG, Tls.u8Vec, Tls.Bound.Holds]

theorem certificateTypes_enc : wire(certificateTypesS.val) = Tls.certificateTypesG.enc ([0] : List UInt8) ++ wire(([] : List U8)) := by
  simp only [certificateTypesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateTypes_decode : ∀ (b : Slice U8),
    tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateTypesG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.types.span) = x.flatMap Tls.u8 ∧ v.types.count.val = x.length ⦄ := by
  decode_from TlsBodies.certificateTypes_sound

#rfc_acceptance certificateTypes_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ types := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 2042054046879649121)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateTypes_complete : ∀ (x : List UInt8), Tls.certificateTypesG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateTypesG.enc x ++ wire(tail) →
    tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.types.span) = x.flatMap Tls.u8 ∧ v.types.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.certificateTypes_complete b x tail hx trivial hb

#rfc_acceptance certificateTypes_complete
  (witness := ⟨([0] : List UInt8), certificateTypes_syn, certificateTypesS, [], certificateTypes_enc, trivial⟩)
  (mutant tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([0] : List UInt8) certificateTypes_syn certificateTypesS [] certificateTypes_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 11028400768144419053)

/-! ### RFC 8446 section 4.2.9, `PskKeyExchangeModes`: `PskKeyExchangeMode ke_modes<1..255>`. -/

def pskModesS : Slice U8 := sl [1#u8, 1#u8] (by simp; scalar_tac)

theorem pskModes_syn : Tls.pskModesG.syn ([1] : List UInt8) := by simp [Tls.pskModesG, Tls.u8Vec, Tls.Bound.Holds]

theorem pskModes_enc : wire(pskModesS.val) = Tls.pskModesG.enc ([1] : List UInt8) ++ wire(([] : List U8)) := by
  simp only [pskModesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem pskModes_decode : ∀ (b : Slice U8),
    tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.pskModesG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.modes.span) = x.flatMap Tls.u8 ∧ v.modes.count.val = x.length ⦄ := by
  decode_from TlsBodies.pskModes_sound

#rfc_acceptance pskModes_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ modes := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 9239192342800023250)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem pskModes_complete : ∀ (x : List UInt8), Tls.pskModesG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.pskModesG.enc x ++ wire(tail) →
    tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.modes.span) = x.flatMap Tls.u8 ∧ v.modes.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.pskModes_complete b x tail hx trivial hb

#rfc_acceptance pskModes_complete
  (witness := ⟨([1] : List UInt8), pskModes_syn, pskModesS, [], pskModes_enc, trivial⟩)
  (mutant tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([1] : List UInt8) pskModes_syn pskModesS [] pskModes_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 12552886254364897907)

/-! ### RFC 7250 section 3, a server's certificate type: one `CertificateType`. -/

def certificateTypeS : Slice U8 := sl [2#u8] (by simp; scalar_tac)

theorem certificateType_syn : Tls.certificateTypeG.syn (2 : UInt8) := trivial

theorem certificateType_enc : wire(certificateTypeS.val) = Tls.certificateTypeG.enc (2 : UInt8) ++ wire(([] : List U8)) := by
  simp only [certificateTypeS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateType_decode : ∀ (b : Slice U8),
    tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateTypeG.Parses (wire(b.val.take r.at.val)) x ∧
        x.toNat = v.certificate_type.val ⦄ := by
  decode_from TlsBodies.selectedCertificateType_sound

#rfc_acceptance certificateType_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { certificate_type := 9#u8 }, { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim certificateTypeS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, hr⟩ := h _ rfl
    simp [certificateTypeS, sl_val, Tls.certificateTypeG, Tls.u8] at he
    subst he
    revert hr; decide)
  (pin := 14881458418207088433)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateType_complete : ∀ (x : UInt8), Tls.certificateTypeG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateTypeG.enc x ++ wire(tail) →
    tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.toNat = v.certificate_type.val) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.selectedCertificateType_complete b x tail hx trivial hb

#rfc_acceptance certificateType_complete
  (witness := ⟨(2 : UInt8), certificateType_syn, certificateTypeS, [], certificateType_enc, trivial⟩)
  (mutant tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (2 : UInt8) certificateType_syn certificateTypeS [] certificateType_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 15286110460773511040)

/-! ### RFC 8446 section 4.6.3, `KeyUpdate`: `KeyUpdateRequest request_update`, update_not_requested(0) or update_requested(1); any other value is refused (illegal_parameter). -/

def keyUpdateS : Slice U8 := sl [0#u8] (by simp; scalar_tac)

theorem keyUpdate_syn : Tls.keyUpdateG.syn (0 : UInt8) := trivial

theorem keyUpdate_enc : wire(keyUpdateS.val) = Tls.keyUpdateG.enc (0 : UInt8) ++ wire(([] : List U8)) := by
  simp only [keyUpdateS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyUpdate_decode : ∀ (b : Slice U8),
    tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyUpdateG.Parses (wire(b.val.take r.at.val)) x ∧
        (x = Tls.KeyUpdateRequest.updateNotRequested ∨ x = Tls.KeyUpdateRequest.updateRequested) ∧ x.toNat = v.request_update.val ⦄ := by
  decode_from TlsBodies.keyUpdate_sound

#rfc_acceptance keyUpdate_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { request_update := 9#u8 }, { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim keyUpdateS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -, hr⟩ := h _ rfl
    simp [keyUpdateS, sl_val, Tls.keyUpdateG, Tls.u8] at he
    subst he
    revert hr; decide)
  (pin := 10912804257855454073)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyUpdate_complete : ∀ (x : UInt8), Tls.keyUpdateG.syn x → (x = Tls.KeyUpdateRequest.updateNotRequested ∨ x = Tls.KeyUpdateRequest.updateRequested) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyUpdateG.enc x ++ wire(tail) →
    tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.toNat = v.request_update.val) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsBodies.keyUpdate_complete b x tail hx hq hb

#rfc_acceptance keyUpdate_complete
  (witness := ⟨(0 : UInt8), keyUpdate_syn, (Or.inl rfl), keyUpdateS, [], keyUpdate_enc, trivial⟩)
  (mutant tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (0 : UInt8) keyUpdate_syn (Or.inl rfl) keyUpdateS [] keyUpdate_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 931162034726454119)

/-! ### RFC 8446 section 4.4.3, `CertificateVerify`: `SignatureScheme algorithm; opaque signature<0..2^16-1>`. -/

def certificateVerifyS : Slice U8 := sl [4#u8, 3#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem certificateVerify_syn : Tls.certificateVerifyG.syn ({ algorithm := 0x0403, signature := [] } : Tls.CertificateVerify) := by simp [Tls.certificateVerifyG, Tls.Bound.Holds]

theorem certificateVerify_enc : wire(certificateVerifyS.val) = Tls.certificateVerifyG.enc ({ algorithm := 0x0403, signature := [] } : Tls.CertificateVerify) ++ wire(([] : List U8)) := by
  simp only [certificateVerifyS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateVerify_decode : ∀ (b : Slice U8),
    tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateVerifyG.Parses (wire(b.val.take r.at.val)) x ∧
        x.algorithm.toNat = v.algorithm.val ∧ spanOf(b, v.signature) = x.signature ⦄ := by
  decode_from TlsBodies.certificateVerify_sound

#rfc_acceptance certificateVerify_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithm := 0#u16, signature := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 16442964180861736696)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateVerify_complete : ∀ (x : Tls.CertificateVerify), Tls.certificateVerifyG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateVerifyG.enc x ++ wire(tail) →
    tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.algorithm.toNat = v.algorithm.val ∧ spanOf(b, v.signature) = x.signature) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.certificateVerify_complete b x tail hx trivial hb

#rfc_acceptance certificateVerify_complete
  (witness := ⟨({ algorithm := 0x0403, signature := [] } : Tls.CertificateVerify), certificateVerify_syn, certificateVerifyS, [], certificateVerify_enc, trivial⟩)
  (mutant tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ algorithm := 0x0403, signature := [] } : Tls.CertificateVerify) certificateVerify_syn certificateVerifyS [] certificateVerify_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 6929301722412529925)

/-! ### RFC 8446 section 4.2, `Extension`: `ExtensionType extension_type; opaque extension_data<0..2^16-1>`. -/

def extensionS : Slice U8 := sl [0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem extension_syn : Tls.extensionG.syn ({ etype := 0, data := [] } : Tls.Extension) := by simp [Tls.extensionG, Tls.Bound.Holds]

theorem extension_enc : wire(extensionS.val) = Tls.extensionG.enc ({ etype := 0, data := [] } : Tls.Extension) ++ wire(([] : List U8)) := by
  simp only [extensionS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem extension_decode : ∀ (b : Slice U8),
    tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.extensionG.Parses (wire(b.val.take r.at.val)) x ∧
        x.etype.toNat = v.kind.val ∧ spanOf(b, v.data) = x.data ⦄ := by
  decode_from TlsBodies.extension_sound

#rfc_acceptance extension_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ kind := 0#u16, data := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 3040059375915195031)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem extension_complete : ∀ (x : Tls.Extension), Tls.extensionG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.extensionG.enc x ++ wire(tail) →
    tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.etype.toNat = v.kind.val ∧ spanOf(b, v.data) = x.data) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.extension_complete b x tail hx trivial hb

#rfc_acceptance extension_complete
  (witness := ⟨({ etype := 0, data := [] } : Tls.Extension), extension_syn, extensionS, [], extension_enc, trivial⟩)
  (mutant tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ etype := 0, data := [] } : Tls.Extension) extension_syn extensionS [] extension_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 7238167758116512265)

/-! ### RFC 8446 section 4.2.8, `KeyShareEntry`: `NamedGroup group; opaque key_exchange<1..2^16-1>`. -/

def keyShareEntryS : Slice U8 := sl [0#u8, 29#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem keyShareEntry_syn : Tls.keyShareEntryG.syn ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) := by simp [Tls.keyShareEntryG, Tls.Bound.Holds]

theorem keyShareEntry_enc : wire(keyShareEntryS.val) = Tls.keyShareEntryG.enc ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) ++ wire(([] : List U8)) := by
  simp only [keyShareEntryS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyShareEntry_decode : ∀ (b : Slice U8),
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyShareEntryG.Parses (wire(b.val.take r.at.val)) x ∧
        x.group.toNat = v.group.val ∧ spanOf(b, v.key_exchange) = x.keyExchange ⦄ := by
  decode_from TlsBodies.keyShare_sound

#rfc_acceptance keyShareEntry_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ group := 0#u16, key_exchange := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 13931638241000393348)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyShareEntry_complete : ∀ (x : Tls.KeyShareEntry), Tls.keyShareEntryG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyShareEntryG.enc x ++ wire(tail) →
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.group.toNat = v.group.val ∧ spanOf(b, v.key_exchange) = x.keyExchange) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.keyShare_complete b x tail hx trivial hb

#rfc_acceptance keyShareEntry_complete
  (witness := ⟨({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry), keyShareEntry_syn, keyShareEntryS, [], keyShareEntry_enc, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) keyShareEntry_syn keyShareEntryS [] keyShareEntry_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 628383251119145068)

/-! ### RFC 8446 section 4.2.8, a ServerHello's `key_share`: `KeyShareEntry server_share`. -/

def keyShareServerS : Slice U8 := sl [0#u8, 29#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem keyShareServer_syn : Tls.keyShareSH.syn ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) := by simp [Tls.keyShareSH, Tls.keyShareEntryG, Tls.Bound.Holds]

theorem keyShareServer_enc : wire(keyShareServerS.val) = Tls.keyShareSH.enc ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) ++ wire(([] : List U8)) := by
  simp only [keyShareServerS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyShareServer_decode : ∀ (b : Slice U8),
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyShareSH.Parses (wire(b.val.take r.at.val)) x ∧
        x.group.toNat = v.group.val ∧ spanOf(b, v.key_exchange) = x.keyExchange ⦄ := by
  decode_from TlsBodies.keyShare_sound

#rfc_acceptance keyShareServer_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ group := 0#u16, key_exchange := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 386922896686406804)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyShareServer_complete : ∀ (x : Tls.KeyShareEntry), Tls.keyShareSH.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyShareSH.enc x ++ wire(tail) →
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.group.toNat = v.group.val ∧ spanOf(b, v.key_exchange) = x.keyExchange) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.keyShare_complete b x tail hx trivial hb

#rfc_acceptance keyShareServer_complete
  (witness := ⟨({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry), keyShareServer_syn, keyShareServerS, [], keyShareServer_enc, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) keyShareServer_syn keyShareServerS [] keyShareServer_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 6716356635419035840)

/-! ### RFC 8446 section 4.2.8, a ClientHello's `key_share`: `KeyShareEntry client_shares<0..2^16-1>`. -/

def keyShareClientS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem keyShareClient_syn : Tls.keyShareCH.syn ([] : List Tls.KeyShareEntry) := by simp [Tls.keyShareCH, Tls.listVec, Tls.Bound.Holds]

theorem keyShareClient_enc : wire(keyShareClientS.val) = Tls.keyShareCH.enc ([] : List Tls.KeyShareEntry) ++ wire(([] : List U8)) := by
  simp only [keyShareClientS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyShareClient_decode : ∀ (b : Slice U8),
    tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyShareCH.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.shares.span) = x.flatMap Tls.keyShareEntryG.enc ∧ v.shares.count.val = x.length ⦄ := by
  decode_from TlsBodies.keyShares_sound

#rfc_acceptance keyShareClient_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ shares := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 7971314450232670069)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyShareClient_complete : ∀ (x : List Tls.KeyShareEntry), Tls.keyShareCH.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyShareCH.enc x ++ wire(tail) →
    tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.shares.span) = x.flatMap Tls.keyShareEntryG.enc ∧ v.shares.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.keyShares_complete b x tail hx trivial hb

#rfc_acceptance keyShareClient_complete
  (witness := ⟨([] : List Tls.KeyShareEntry), keyShareClient_syn, keyShareClientS, [], keyShareClient_enc, trivial⟩)
  (mutant tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([] : List Tls.KeyShareEntry) keyShareClient_syn keyShareClientS [] keyShareClient_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 7720911557628984680)

/-! ### RFC 8446 section 4.2.5, `OIDFilter`: `opaque certificate_extension_oid<1..2^8-1>; opaque certificate_extension_values<0..2^16-1>`. -/

def oidFilterS : Slice U8 := sl [1#u8, 1#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem oidFilter_syn : Tls.oidFilterG.syn ({ oid := [1], values := [] } : Tls.OidFilter) := by simp [Tls.oidFilterG, Tls.Bound.Holds]

theorem oidFilter_enc : wire(oidFilterS.val) = Tls.oidFilterG.enc ({ oid := [1], values := [] } : Tls.OidFilter) ++ wire(([] : List U8)) := by
  simp only [oidFilterS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem oidFilter_decode : ∀ (b : Slice U8),
    tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.oidFilterG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.oid) = x.oid ∧ spanOf(b, v.values) = x.values ⦄ := by
  decode_from TlsBodies.oidFilter_sound

#rfc_acceptance oidFilter_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ oid := { start := 0#usize, «end» := 0#usize }, values := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 2152145717166800744)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem oidFilter_complete : ∀ (x : Tls.OidFilter), Tls.oidFilterG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.oidFilterG.enc x ++ wire(tail) →
    tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.oid) = x.oid ∧ spanOf(b, v.values) = x.values) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.oidFilter_complete b x tail hx trivial hb

#rfc_acceptance oidFilter_complete
  (witness := ⟨({ oid := [1], values := [] } : Tls.OidFilter), oidFilter_syn, oidFilterS, [], oidFilter_enc, trivial⟩)
  (mutant tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ oid := [1], values := [] } : Tls.OidFilter) oidFilter_syn oidFilterS [] oidFilter_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 17525445638872150899)

/-! ### RFC 8446 section 4.2.5, `OIDFilterExtension`: `OIDFilter filters<0..2^16-1>`. -/

def oidFiltersS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem oidFilters_syn : Tls.oidFiltersG.syn ([] : List Tls.OidFilter) := by simp [Tls.oidFiltersG, Tls.listVec, Tls.Bound.Holds]

theorem oidFilters_enc : wire(oidFiltersS.val) = Tls.oidFiltersG.enc ([] : List Tls.OidFilter) ++ wire(([] : List U8)) := by
  simp only [oidFiltersS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem oidFilters_decode : ∀ (b : Slice U8),
    tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.oidFiltersG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.filters.span) = x.flatMap Tls.oidFilterG.enc ∧ v.filters.count.val = x.length ⦄ := by
  decode_from TlsBodies.oidFilters_sound

#rfc_acceptance oidFilters_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ filters := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 14380503790989227678)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem oidFilters_complete : ∀ (x : List Tls.OidFilter), Tls.oidFiltersG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.oidFiltersG.enc x ++ wire(tail) →
    tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.filters.span) = x.flatMap Tls.oidFilterG.enc ∧ v.filters.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.oidFilters_complete b x tail hx trivial hb

#rfc_acceptance oidFilters_complete
  (witness := ⟨([] : List Tls.OidFilter), oidFilters_syn, oidFiltersS, [], oidFilters_enc, trivial⟩)
  (mutant tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([] : List Tls.OidFilter) oidFilters_syn oidFiltersS [] oidFilters_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 13023462048414813357)

/-! ### RFC 8446 section 4.2.4, `CertificateAuthoritiesExtension`: `DistinguishedName authorities<3..2^16-1>`, each `opaque DistinguishedName<1..2^16-1>`. -/

def certificateAuthoritiesS : Slice U8 := sl [0#u8, 3#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem certificateAuthorities_syn : Tls.certificateAuthoritiesG.syn ([[1]] : List Tls.Bytes) := by simp [Tls.certificateAuthoritiesG, Tls.listVec, Tls.opaqueVec, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth]

theorem certificateAuthorities_enc : wire(certificateAuthoritiesS.val) = Tls.certificateAuthoritiesG.enc ([[1]] : List Tls.Bytes) ++ wire(([] : List U8)) := by
  simp only [certificateAuthoritiesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateAuthorities_decode : ∀ (b : Slice U8),
    tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateAuthoritiesG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.authorities.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧ v.authorities.count.val = x.length ⦄ := by
  decode_from TlsBodies.certificateAuthorities_sound

#rfc_acceptance certificateAuthorities_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ authorities := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 3296316763210992122)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateAuthorities_complete : ∀ (x : List Tls.Bytes), Tls.certificateAuthoritiesG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateAuthoritiesG.enc x ++ wire(tail) →
    tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.authorities.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧ v.authorities.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.certificateAuthorities_complete b x tail hx trivial hb

#rfc_acceptance certificateAuthorities_complete
  (witness := ⟨([[1]] : List Tls.Bytes), certificateAuthorities_syn, certificateAuthoritiesS, [], certificateAuthorities_enc, trivial⟩)
  (mutant tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([[1]] : List Tls.Bytes) certificateAuthorities_syn certificateAuthoritiesS [] certificateAuthorities_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 7225856692092440254)

/-! ### RFC 7301 section 3.1, `ProtocolNameList`: `ProtocolName protocol_name_list<2..2^16-1>`, each `opaque ProtocolName<1..2^8-1>`. -/

def protocolNamesS : Slice U8 := sl [0#u8, 2#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem protocolNames_syn : Tls.protocolNameListG.syn ([[1]] : List Tls.Bytes) := by simp [Tls.protocolNameListG, Tls.listVec, Tls.opaqueVec, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth]

theorem protocolNames_enc : wire(protocolNamesS.val) = Tls.protocolNameListG.enc ([[1]] : List Tls.Bytes) ++ wire(([] : List U8)) := by
  simp only [protocolNamesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem protocolNames_decode : ∀ (b : Slice U8),
    tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.protocolNameListG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.protocols.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩).enc ∧ v.protocols.count.val = x.length ⦄ := by
  decode_from TlsBodies.protocolNames_sound

#rfc_acceptance protocolNames_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ protocols := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 770744429656353786)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem protocolNames_complete : ∀ (x : List Tls.Bytes), Tls.protocolNameListG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.protocolNameListG.enc x ++ wire(tail) →
    tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.protocols.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩).enc ∧ v.protocols.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.protocolNames_complete b x tail hx trivial hb

#rfc_acceptance protocolNames_complete
  (witness := ⟨([[1]] : List Tls.Bytes), protocolNames_syn, protocolNamesS, [], protocolNames_enc, trivial⟩)
  (mutant tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([[1]] : List Tls.Bytes) protocolNames_syn protocolNamesS [] protocolNames_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 8026999652263029305)


end TlsAcceptance
