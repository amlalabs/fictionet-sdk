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


/-! ### RFC 6962 section 3.3, `SignedCertificateTimestampList`: `SerializedSCT sct_list<1..2^16-1>`, each `opaque SerializedSCT<1..2^16-1>`. -/

def sctsS : Slice U8 := sl [0#u8, 3#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem scts_syn : Tls.sctListG.syn ([[1]] : List Tls.Bytes) := by simp [Tls.sctListG, Tls.listVec, Tls.opaqueVec, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth]

theorem scts_enc : wire(sctsS.val) = Tls.sctListG.enc ([[1]] : List Tls.Bytes) ++ wire(([] : List U8)) := by
  simp only [sctsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem scts_decode : ∀ (b : Slice U8),
    tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.sctListG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.timestamps.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧ v.timestamps.count.val = x.length ⦄ := by
  decode_from TlsBodies.scts_sound

#rfc_acceptance scts_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ timestamps := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 5240462251255820828)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem scts_complete : ∀ (x : List Tls.Bytes), Tls.sctListG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.sctListG.enc x ++ wire(tail) →
    tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.timestamps.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧ v.timestamps.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.scts_complete b x tail hx trivial hb

#rfc_acceptance scts_complete
  (witness := ⟨([[1]] : List Tls.Bytes), scts_syn, sctsS, [], scts_enc, trivial⟩)
  (mutant tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([[1]] : List Tls.Bytes) scts_syn sctsS [] scts_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 1584550722202203786)

/-! ### RFC 8446 section 4.2.11, `PskIdentity`: `opaque identity<1..2^16-1>; uint32 obfuscated_ticket_age`. -/

def pskIdentityS : Slice U8 := sl [0#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem pskIdentity_syn : Tls.pskIdentityG.syn ({ identity := [1], obfuscatedTicketAge := 0 } : Tls.PskIdentity) := by simp [Tls.pskIdentityG, Tls.Bound.Holds]

theorem pskIdentity_enc : wire(pskIdentityS.val) = Tls.pskIdentityG.enc ({ identity := [1], obfuscatedTicketAge := 0 } : Tls.PskIdentity) ++ wire(([] : List U8)) := by
  simp only [pskIdentityS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem pskIdentity_decode : ∀ (b : Slice U8),
    tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.pskIdentityG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.identity) = x.identity ∧ x.obfuscatedTicketAge.toNat = v.obfuscated_ticket_age.val ⦄ := by
  decode_from TlsBodies.pskIdentity_sound

#rfc_acceptance pskIdentity_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identity := { start := 0#usize, «end» := 0#usize }, obfuscated_ticket_age := 0#u32 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 578362207974891724)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem pskIdentity_complete : ∀ (x : Tls.PskIdentity), Tls.pskIdentityG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.pskIdentityG.enc x ++ wire(tail) →
    tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.identity) = x.identity ∧ x.obfuscatedTicketAge.toNat = v.obfuscated_ticket_age.val) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.pskIdentity_complete b x tail hx trivial hb

#rfc_acceptance pskIdentity_complete
  (witness := ⟨({ identity := [1], obfuscatedTicketAge := 0 } : Tls.PskIdentity), pskIdentity_syn, pskIdentityS, [], pskIdentity_enc, trivial⟩)
  (mutant tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ identity := [1], obfuscatedTicketAge := 0 } : Tls.PskIdentity) pskIdentity_syn pskIdentityS [] pskIdentity_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 12053018857825038072)

/-! ### RFC 8446 section 4.2.11, `OfferedPsks`: `PskIdentity identities<7..2^16-1>; PskBinderEntry binders<33..2^16-1>`, a binder for each identity. -/

def offeredPsksS : Slice U8 := sl [0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 33#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem offeredPsks_syn : Tls.offeredPsksG.syn ({ identities := [{ identity := [1], obfuscatedTicketAge := 0 }], binders := [List.replicate 32 0] } : Tls.OfferedPsks) := by simp [Tls.offeredPsksG, Tls.identitiesG, Tls.bindersG, Tls.listVec, Tls.pskIdentityG, Tls.opaqueVec, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth, Tls.u32]

theorem offeredPsks_enc : wire(offeredPsksS.val) = Tls.offeredPsksG.enc ({ identities := [{ identity := [1], obfuscatedTicketAge := 0 }], binders := [List.replicate 32 0] } : Tls.OfferedPsks) ++ wire(([] : List U8)) := by
  simp only [offeredPsksS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem offeredPsks_decode : ∀ (b : Slice U8),
    tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.offeredPsksG.Parses (wire(b.val.take r.at.val)) x ∧
        x.identities.length = x.binders.length ∧ (spanOf(b, v.identities.span) = x.identities.flatMap Tls.pskIdentityG.enc ∧ v.identities.count.val = x.identities.length) ∧ (spanOf(b, v.binders.span) = x.binders.flatMap (Tls.opaqueVec ⟨32, 255⟩).enc ∧ v.binders.count.val = x.binders.length) ⦄ := by
  decode_from TlsBodies.offeredPsks_sound

#rfc_acceptance offeredPsks_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identities := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () }, binders := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 849025022148113940)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem offeredPsks_complete : ∀ (x : Tls.OfferedPsks), Tls.offeredPsksG.syn x → x.identities.length = x.binders.length → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.offeredPsksG.enc x ++ wire(tail) →
    tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ ((spanOf(b, v.identities.span) = x.identities.flatMap Tls.pskIdentityG.enc ∧ v.identities.count.val = x.identities.length) ∧ (spanOf(b, v.binders.span) = x.binders.flatMap (Tls.opaqueVec ⟨32, 255⟩).enc ∧ v.binders.count.val = x.binders.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsBodies.offeredPsks_complete b x tail hx hq hb

#rfc_acceptance offeredPsks_complete
  (witness := ⟨({ identities := [{ identity := [1], obfuscatedTicketAge := 0 }], binders := [List.replicate 32 0] } : Tls.OfferedPsks), offeredPsks_syn, (rfl), offeredPsksS, [], offeredPsks_enc, trivial⟩)
  (mutant tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ identities := [{ identity := [1], obfuscatedTicketAge := 0 }], binders := [List.replicate 32 0] } : Tls.OfferedPsks) offeredPsks_syn (rfl) offeredPsksS [] offeredPsks_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 4474728497077143283)


/-! ### RFC 6066 section 3, `ServerNameList`: `ServerName server_name_list<1..2^16-1>`; RFC 6066 forbids two names of one type and defines one type, so the reader takes exactly one host_name. -/

def serverNameListS : Slice U8 := sl [0#u8, 4#u8, 0#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem serverNameList_syn : Tls.serverNameListG.syn ([{ nameType := 0, «name» := [1] }] : List Tls.ServerName) := by simp [Tls.serverNameListG, Tls.listVec, Tls.serverNameG, Tls.Bound.Holds, Tls.hostNameType, Tls.u8, Tls.vec, Tls.be, Tls.lenWidth]

theorem serverNameList_enc : wire(serverNameListS.val) = Tls.serverNameListG.enc ([{ nameType := 0, «name» := [1] }] : List Tls.ServerName) ++ wire(([] : List U8)) := by
  simp only [serverNameListS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem serverNameList_decode : ∀ (b : Slice U8),
    tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.serverNameListG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.length = 1 ∧ ∀ n ∈ x, n.nameType = Tls.hostNameType) ∧ spanOf(b, v.names.span) = x.flatMap Tls.serverNameG.enc ∧ v.names.count.val = x.length ⦄ := by
  decode_from TlsBodies.serverNames_sound

#rfc_acceptance serverNameList_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ names := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 12500349788865648145)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem serverNameList_complete : ∀ (x : List Tls.ServerName), Tls.serverNameListG.syn x → (x.length = 1 ∧ ∀ n ∈ x, n.nameType = Tls.hostNameType) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.serverNameListG.enc x ++ wire(tail) →
    tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.names.span) = x.flatMap Tls.serverNameG.enc ∧ v.names.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsBodies.serverNames_complete b x tail hx hq hb

#rfc_acceptance serverNameList_complete
  (witness := ⟨([{ nameType := 0, «name» := [1] }] : List Tls.ServerName), serverNameList_syn, (⟨rfl, by simp [Tls.hostNameType]⟩), serverNameListS, [], serverNameList_enc, trivial⟩)
  (mutant tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([{ nameType := 0, «name» := [1] }] : List Tls.ServerName) serverNameList_syn (⟨rfl, by simp [Tls.hostNameType]⟩) serverNameListS [] serverNameList_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 5910983868507342824)

/-! ### RFC 8446 section 4.2, an extension block `Extension extensions<0..2^16-1>`, with no extension type twice (`Tls.NoDupExts`). -/

def extensionsS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem extensions_syn : (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).syn ([] : List Tls.Extension) := by simp [Tls.extsG, Tls.listVec, Tls.Bound.Holds]

theorem extensions_enc : wire(extensionsS.val) = (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc ([] : List Tls.Extension) ++ wire(([] : List U8)) := by
  simp only [extensionsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem extensions_decode : ∀ (b : Slice U8),
    tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).Parses (wire(b.val.take r.at.val)) x ∧
        Tls.NoDupExts x ∧ spanOf(b, v.entries.span) = x.flatMap Tls.extensionG.enc ∧ v.entries.count.val = x.length ⦄ := by
  decode_from TlsExtensions.extensions_sound

#rfc_acceptance extensions_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 13622623646480597143)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem extensions_complete : ∀ (x : List Tls.Extension), (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).syn x → Tls.NoDupExts x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc x ++ wire(tail) →
    tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.entries.span) = x.flatMap Tls.extensionG.enc ∧ v.entries.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsExtensions.extensions_complete b x tail hx hq hb

#rfc_acceptance extensions_complete
  (witness := ⟨([] : List Tls.Extension), extensions_syn, (by simp [Tls.NoDupExts]), extensionsS, [], extensions_enc, trivial⟩)
  (mutant tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([] : List Tls.Extension) extensions_syn (by simp [Tls.NoDupExts]) extensionsS [] extensions_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 6728620095451183035)

/-! ### RFC 8446 section 4.2.6, `PostHandshakeAuth`: `struct {}`. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem postHandshakeAuth_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.postHandshakeAuthG.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance postHandshakeAuth_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.postHandshakeAuthG] at he)
  (pin := 2443416482321552554)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem postHandshakeAuth_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.postHandshakeAuthG.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance postHandshakeAuth_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.postHandshakeAuthG], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.postHandshakeAuthG])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16541658032624364247)

/-! ### RFC 8446 section 4.5, `EndOfEarlyData`: `struct {}`. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem endOfEarlyData_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.endOfEarlyDataG.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance endOfEarlyData_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.endOfEarlyDataG] at he)
  (pin := 5399379062519720897)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem endOfEarlyData_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.endOfEarlyDataG.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance endOfEarlyData_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.endOfEarlyDataG], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.endOfEarlyDataG])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 4622368514303390742)

/-! ### RFC 8446 section 4.2.10, `early_data` in a ClientHello or EncryptedExtensions: `struct {} Empty`. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem earlyDataEmpty_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.earlyDataEmpty.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance earlyDataEmpty_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.earlyDataEmpty] at he)
  (pin := 10170733176748708115)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem earlyDataEmpty_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.earlyDataEmpty.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance earlyDataEmpty_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.earlyDataEmpty], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.earlyDataEmpty])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 3259136240015395333)

/-! ### RFC 6066 section 3, a server's `server_name`: empty extension data. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem serverNameEE_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.serverNameEE.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance serverNameEE_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.serverNameEE] at he)
  (pin := 14760595476979286408)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem serverNameEE_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.serverNameEE.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance serverNameEE_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.serverNameEE], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.serverNameEE])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 11989700438534022239)

/-! ### RFC 8446 section 4.4.2.1, `status_request` in a CertificateRequest: empty extension data. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem statusRequestCR_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.statusRequestCR.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance statusRequestCR_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.statusRequestCR] at he)
  (pin := 1574920600443150407)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem statusRequestCR_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.statusRequestCR.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance statusRequestCR_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.statusRequestCR], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.statusRequestCR])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 4878520569730502939)

/-! ### RFC 8446 section 4.3.1, `EncryptedExtensions`: `Extension extensions<0..2^16-1>`, no type twice. -/

def encryptedExtensionsS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem encryptedExtensions_syn : Tls.encryptedExtensionsG.syn ([] : List Tls.Extension) := by simp [Tls.encryptedExtensionsG, Tls.extsG, Tls.listVec, Tls.Bound.Holds]

theorem encryptedExtensions_enc : wire(encryptedExtensionsS.val) = Tls.encryptedExtensionsG.enc ([] : List Tls.Extension) ++ wire(([] : List U8)) := by
  simp only [encryptedExtensionsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem encryptedExtensions_decode : ∀ (b : Slice U8),
    tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.encryptedExtensionsG.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.NoDupExts x ∧ spanOf(b, v.extensions.entries.span) = x.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.length ⦄ := by
  decode_from TlsMessages.encryptedExtensions_sound

#rfc_acceptance encryptedExtensions_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 13482696360677832109)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem encryptedExtensions_complete : ∀ (x : List Tls.Extension), Tls.encryptedExtensionsG.syn x → Tls.NoDupExts x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.encryptedExtensionsG.enc x ++ wire(tail) →
    tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.extensions.entries.span) = x.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsMessages.encryptedExtensions_complete b x tail hx hq hb

#rfc_acceptance encryptedExtensions_complete
  (witness := ⟨([] : List Tls.Extension), encryptedExtensions_syn, (by simp [Tls.NoDupExts]), encryptedExtensionsS, [], encryptedExtensions_enc, trivial⟩)
  (mutant tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([] : List Tls.Extension) encryptedExtensions_syn (by simp [Tls.NoDupExts]) encryptedExtensionsS [] encryptedExtensions_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 2515086243831081335)

/-! ### RFC 8446 section 4.4.2, `CertificateEntry`: `opaque cert_data<1..2^24-1>; Extension extensions<0..2^16-1>`. -/

def certificateEntryS : Slice U8 := sl [0#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem certificateEntry_syn : Tls.certificateEntryG.syn ({ certData := [1], extensions := [] } : Tls.CertificateEntry) := by simp [Tls.certificateEntryG, Tls.extsG, Tls.listVec, Tls.Bound.Holds]

theorem certificateEntry_enc : wire(certificateEntryS.val) = Tls.certificateEntryG.enc ({ certData := [1], extensions := [] } : Tls.CertificateEntry) ++ wire(([] : List U8)) := by
  simp only [certificateEntryS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateEntry_decode : ∀ (b : Slice U8),
    tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateEntryG.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.NoDupExts x.extensions ∧ spanOf(b, v.certificate) = x.certData ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length) ⦄ := by
  decode_from TlsMessages.certificateEntry_sound

#rfc_acceptance certificateEntry_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ certificate := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 17059999765583040828)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateEntry_complete : ∀ (x : Tls.CertificateEntry), Tls.certificateEntryG.syn x → Tls.NoDupExts x.extensions → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateEntryG.enc x ++ wire(tail) →
    tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.certificate) = x.certData ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsMessages.certificateEntry_complete b x tail hx hq hb

#rfc_acceptance certificateEntry_complete
  (witness := ⟨({ certData := [1], extensions := [] } : Tls.CertificateEntry), certificateEntry_syn, (by simp [Tls.NoDupExts]), certificateEntryS, [], certificateEntry_enc, trivial⟩)
  (mutant tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ certData := [1], extensions := [] } : Tls.CertificateEntry) certificateEntry_syn (by simp [Tls.NoDupExts]) certificateEntryS [] certificateEntry_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 2877466839001203786)

/-! ### RFC 8446 section 4.4.2, `Certificate`: `opaque certificate_request_context<0..2^8-1>; CertificateEntry certificate_list<0..2^24-1>`. -/

def certificateS : Slice U8 := sl [0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem certificate_syn : Tls.certificateG.syn ({ context := [], certificateList := [] } : Tls.Certificate) := by simp [Tls.certificateG, Tls.listVec, Tls.Bound.Holds]

theorem certificate_enc : wire(certificateS.val) = Tls.certificateG.enc ({ context := [], certificateList := [] } : Tls.Certificate) ++ wire(([] : List U8)) := by
  simp only [certificateS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificate_decode : ∀ (b : Slice U8),
    tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateG.Parses (wire(b.val.take r.at.val)) x ∧
        (∀ e ∈ x.certificateList, Tls.NoDupExts e.extensions) ∧ spanOf(b, v.request_context) = x.context ∧ (spanOf(b, v.certificates.span) = x.certificateList.flatMap Tls.certificateEntryG.enc ∧ v.certificates.count.val = x.certificateList.length) ⦄ := by
  decode_from TlsMessages.certificate_sound

#rfc_acceptance certificate_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_context := { start := 0#usize, «end» := 0#usize }, certificates := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 15215814343333579927)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificate_complete : ∀ (x : Tls.Certificate), Tls.certificateG.syn x → (∀ e ∈ x.certificateList, Tls.NoDupExts e.extensions) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateG.enc x ++ wire(tail) →
    tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.request_context) = x.context ∧ (spanOf(b, v.certificates.span) = x.certificateList.flatMap Tls.certificateEntryG.enc ∧ v.certificates.count.val = x.certificateList.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsMessages.certificate_complete b x tail hx hq hb

#rfc_acceptance certificate_complete
  (witness := ⟨({ context := [], certificateList := [] } : Tls.Certificate), certificate_syn, (by simp), certificateS, [], certificate_enc, trivial⟩)
  (mutant tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ context := [], certificateList := [] } : Tls.Certificate) certificate_syn (by simp) certificateS [] certificate_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 13814050744777179707)

/-! ### RFC 8446 section 4.3.2, `CertificateRequest`: `opaque certificate_request_context<0..2^8-1>; Extension extensions<2..2^16-1>`. -/

def certificateRequestS : Slice U8 := sl [0#u8, 0#u8, 8#u8, 0#u8, 13#u8, 0#u8, 4#u8, 0#u8, 2#u8, 4#u8, 3#u8] (by simp; scalar_tac)

theorem certificateRequest_syn : Tls.certificateRequestG.syn ({ context := [], extensions := [{ etype := 13, data := [0, 2, 4, 3] }] } : Tls.CertificateRequest) := by simp [Tls.certificateRequestG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]

theorem certificateRequest_enc : wire(certificateRequestS.val) = Tls.certificateRequestG.enc ({ context := [], extensions := [{ etype := 13, data := [0, 2, 4, 3] }] } : Tls.CertificateRequest) ++ wire(([] : List U8)) := by
  simp only [certificateRequestS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateRequest_decode : ∀ (b : Slice U8),
    tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateRequestG.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.NoDupExts x.extensions ∧ spanOf(b, v.request_context) = x.context ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length) ⦄ := by
  decode_from TlsMessages.certificateRequest_sound

#rfc_acceptance certificateRequest_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_context := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 17700599584278766148)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateRequest_complete : ∀ (x : Tls.CertificateRequest), Tls.certificateRequestG.syn x → Tls.NoDupExts x.extensions → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateRequestG.enc x ++ wire(tail) →
    tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.request_context) = x.context ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsMessages.certificateRequest_complete b x tail hx hq hb

#rfc_acceptance certificateRequest_complete
  (witness := ⟨({ context := [], extensions := [{ etype := 13, data := [0, 2, 4, 3] }] } : Tls.CertificateRequest), certificateRequest_syn, (by simp [Tls.NoDupExts]), certificateRequestS, [], certificateRequest_enc, trivial⟩)
  (mutant tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ context := [], extensions := [{ etype := 13, data := [0, 2, 4, 3] }] } : Tls.CertificateRequest) certificateRequest_syn (by simp [Tls.NoDupExts]) certificateRequestS [] certificateRequest_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 14892178629670618224)

/-! ### RFC 8446 section 4.1.2, `ClientHello`, as a TLS 1.3 reader takes it: legacy_version 0x0303, the null compression method alone, and an extension block of at least 8 octets with no type twice. -/

def clientHelloS : Slice U8 := sl [3#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 19#u8, 1#u8, 1#u8, 0#u8, 0#u8, 11#u8, 0#u8, 43#u8, 0#u8, 3#u8, 2#u8, 3#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem clientHello_syn : Tls.clientHelloG.syn ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := [], cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some [{ etype := 43, data := [2, 3, 4] }, { etype := 0, data := [] }] } : Tls.ClientHello) := by simp [Tls.clientHelloG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]

theorem clientHello_enc : wire(clientHelloS.val) = Tls.clientHelloG.enc ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := [], cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some [{ etype := 43, data := [2, 3, 4] }, { etype := 0, data := [] }] } : Tls.ClientHello) ++ wire(([] : List U8)) := by
  simp only [clientHelloS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem clientHello_decode : ∀ (b : Slice U8),
    tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.clientHelloG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.legacyVersion = Tls.Version.tls12 ∧ x.legacyCompressionMethods = [0] ∧ ∃ es, x.extensions = some es ∧ Tls.NoDupExts es ∧ 8 ≤ (es.flatMap Tls.extensionG.enc).length) ∧ x.legacyVersion.toNat = v.legacy_version.val ∧ x.random = wire(v.random.val) ∧ spanOf(b, v.legacy_session_id) = x.legacySessionId ∧ (spanOf(b, v.cipher_suites.span) = x.cipherSuites.flatMap Tls.u16 ∧ v.cipher_suites.count.val = x.cipherSuites.length) ∧ ∃ es, x.extensions = some es ∧ (spanOf(b, v.extensions.entries.span) = es.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = es.length) ⦄ := by
  decode_from TlsHellos.clientHello_sound

#rfc_acceptance clientHello_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ legacy_version := 0#u16, random := Std.Array.repeat 32#usize 0#u8, legacy_session_id := { start := 0#usize, «end» := 0#usize }, cipher_suites := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () }, compression_length := 0#u8, compression_method := 0#u8, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2)
  (pin := 976281477105170214)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem clientHello_complete : ∀ (x : Tls.ClientHello), Tls.clientHelloG.syn x → (x.legacyVersion = Tls.Version.tls12 ∧ x.legacyCompressionMethods = [0] ∧ ∃ es, x.extensions = some es ∧ Tls.NoDupExts es ∧ 8 ≤ (es.flatMap Tls.extensionG.enc).length) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.clientHelloG.enc x ++ wire(tail) →
    tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.legacyVersion.toNat = v.legacy_version.val ∧ x.random = wire(v.random.val) ∧ spanOf(b, v.legacy_session_id) = x.legacySessionId ∧ (spanOf(b, v.cipher_suites.span) = x.cipherSuites.flatMap Tls.u16 ∧ v.cipher_suites.count.val = x.cipherSuites.length) ∧ ∃ es, x.extensions = some es ∧ (spanOf(b, v.extensions.entries.span) = es.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = es.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsHellos.clientHello_complete b x tail hx hq hb

#rfc_acceptance clientHello_complete
  (witness := ⟨({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := [], cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some [{ etype := 43, data := [2, 3, 4] }, { etype := 0, data := [] }] } : Tls.ClientHello), clientHello_syn, (⟨rfl, rfl, _, rfl, by simp [Tls.NoDupExts], by decide⟩), clientHelloS, [], clientHello_enc, trivial⟩)
  (mutant tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := [], cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some [{ etype := 43, data := [2, 3, 4] }, { etype := 0, data := [] }] } : Tls.ClientHello) clientHello_syn (⟨rfl, rfl, _, rfl, by simp [Tls.NoDupExts], by decide⟩) clientHelloS [] clientHello_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 3590147196906327718)

/-! ### RFC 8446 section 4.1.3, `ServerHello`, as a TLS 1.3 reader takes it: legacy_version 0x0303, legacy_compression_method 0, and an extension block of at least 6 octets with no type twice. -/

def serverHelloS : Slice U8 := sl [3#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 19#u8, 1#u8, 0#u8, 0#u8, 10#u8, 0#u8, 43#u8, 0#u8, 2#u8, 3#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem serverHello_syn : Tls.serverHelloG.syn ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [], cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [{ etype := 43, data := [3, 4] }, { etype := 0, data := [] }] } : Tls.ServerHello) := by simp [Tls.serverHelloG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]

theorem serverHello_enc : wire(serverHelloS.val) = Tls.serverHelloG.enc ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [], cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [{ etype := 43, data := [3, 4] }, { etype := 0, data := [] }] } : Tls.ServerHello) ++ wire(([] : List U8)) := by
  simp only [serverHelloS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem serverHello_decode : ∀ (b : Slice U8),
    tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.serverHelloG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.legacyVersion = Tls.Version.tls12 ∧ x.legacyCompressionMethod = 0 ∧ ∃ es, x.extensions = some es ∧ Tls.NoDupExts es ∧ 6 ≤ (es.flatMap Tls.extensionG.enc).length) ∧ x.legacyVersion.toNat = v.legacy_version.val ∧ x.random = wire(v.random.val) ∧ spanOf(b, v.legacy_session_id_echo) = x.legacySessionIdEcho ∧ x.cipherSuite.toNat = v.cipher_suite.val ∧ ∃ es, x.extensions = some es ∧ (spanOf(b, v.extensions.entries.span) = es.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = es.length) ⦄ := by
  decode_from TlsHellos.serverHello_sound

#rfc_acceptance serverHello_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ legacy_version := 0#u16, random := Std.Array.repeat 32#usize 0#u8, legacy_session_id_echo := { start := 0#usize, «end» := 0#usize }, cipher_suite := 0#u16, legacy_compression_method := 0#u8, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2)
  (pin := 6685063057366053381)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem serverHello_complete : ∀ (x : Tls.ServerHello), Tls.serverHelloG.syn x → (x.legacyVersion = Tls.Version.tls12 ∧ x.legacyCompressionMethod = 0 ∧ ∃ es, x.extensions = some es ∧ Tls.NoDupExts es ∧ 6 ≤ (es.flatMap Tls.extensionG.enc).length) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.serverHelloG.enc x ++ wire(tail) →
    tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.legacyVersion.toNat = v.legacy_version.val ∧ x.random = wire(v.random.val) ∧ spanOf(b, v.legacy_session_id_echo) = x.legacySessionIdEcho ∧ x.cipherSuite.toNat = v.cipher_suite.val ∧ ∃ es, x.extensions = some es ∧ (spanOf(b, v.extensions.entries.span) = es.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = es.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsHellos.serverHello_complete b x tail hx hq hb

#rfc_acceptance serverHello_complete
  (witness := ⟨({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [], cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [{ etype := 43, data := [3, 4] }, { etype := 0, data := [] }] } : Tls.ServerHello), serverHello_syn, (⟨rfl, rfl, _, rfl, by simp [Tls.NoDupExts], by decide⟩), serverHelloS, [], serverHello_enc, trivial⟩)
  (mutant tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [], cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [{ etype := 43, data := [3, 4] }, { etype := 0, data := [] }] } : Tls.ServerHello) serverHello_syn (⟨rfl, rfl, _, rfl, by simp [Tls.NoDupExts], by decide⟩) serverHelloS [] serverHello_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 3885226347989357046)

/-! ### RFC 8446 section 4.6.1, `NewSessionTicket`: `uint32 ticket_lifetime; uint32 ticket_age_add; opaque ticket_nonce<0..255>; opaque ticket<1..2^16-1>; Extension extensions<0..2^16-2>`, a lifetime of at most 604800 seconds ("Servers MUST NOT use any value greater than 604800 seconds"). -/

def newSessionTicketS : Slice U8 := sl [0#u8, 0#u8, 14#u8, 16#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem newSessionTicket_syn : Tls.newSessionTicketG.syn ({ ticketLifetime := 3600, ticketAgeAdd := 0, ticketNonce := [], ticket := [1], extensions := [] } : Tls.NewSessionTicket) := by simp [Tls.newSessionTicketG, Tls.extsG, Tls.listVec, Tls.Bound.Holds]

theorem newSessionTicket_enc : wire(newSessionTicketS.val) = Tls.newSessionTicketG.enc ({ ticketLifetime := 3600, ticketAgeAdd := 0, ticketNonce := [], ticket := [1], extensions := [] } : Tls.NewSessionTicket) ++ wire(([] : List U8)) := by
  simp only [newSessionTicketS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem newSessionTicket_decode : ∀ (b : Slice U8),
    tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.newSessionTicketG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.ticketLifetime.toNat ≤ 604800 ∧ Tls.NoDupExts x.extensions) ∧ x.ticketLifetime.toNat = v.lifetime.val ∧ x.ticketAgeAdd.toNat = v.age_add.val ∧ spanOf(b, v.nonce) = x.ticketNonce ∧ spanOf(b, v.ticket) = x.ticket ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length) ⦄ := by
  decode_from TlsHellos.ticket_sound

#rfc_acceptance newSessionTicket_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ lifetime := 0#u32, age_add := 0#u32, nonce := { start := 0#usize, «end» := 0#usize }, ticket := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).2)
  (pin := 13147815861860337231)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem newSessionTicket_complete : ∀ (x : Tls.NewSessionTicket), Tls.newSessionTicketG.syn x → (x.ticketLifetime.toNat ≤ 604800 ∧ Tls.NoDupExts x.extensions) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.newSessionTicketG.enc x ++ wire(tail) →
    tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.ticketLifetime.toNat = v.lifetime.val ∧ x.ticketAgeAdd.toNat = v.age_add.val ∧ spanOf(b, v.nonce) = x.ticketNonce ∧ spanOf(b, v.ticket) = x.ticket ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsHellos.ticket_complete b x tail hx hq hb

#rfc_acceptance newSessionTicket_complete
  (witness := ⟨({ ticketLifetime := 3600, ticketAgeAdd := 0, ticketNonce := [], ticket := [1], extensions := [] } : Tls.NewSessionTicket), newSessionTicket_syn, (⟨by decide, by simp [Tls.NoDupExts]⟩), newSessionTicketS, [], newSessionTicket_enc, trivial⟩)
  (mutant tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ ticketLifetime := 3600, ticketAgeAdd := 0, ticketNonce := [], ticket := [1], extensions := [] } : Tls.NewSessionTicket) newSessionTicket_syn (⟨by decide, by simp [Tls.NoDupExts]⟩) newSessionTicketS [] newSessionTicket_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 9075756255116389981)


end TlsAcceptance
