import ProtoTlsAcceptanceRecords
import ProtoTlsAcceptanceExtensions
import ProtoTlsAcceptanceBodies
import ProtoTlsAcceptanceUnparsed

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


/-! ### RFC 6066 section 3, `ServerName`: `NameType name_type; select (name_type) { case host_name: HostName; }`, `opaque HostName<1..2^16-1>`; the reader takes host_name (0), the one type RFC 6066 defines. -/

def serverNameS : Slice U8 := sl [0#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem serverName_syn : Tls.serverNameG.syn ({ nameType := 0, «name» := [1] } : Tls.ServerName) := by simp [Tls.serverNameG, Tls.Bound.Holds, Tls.hostNameType]

theorem serverName_enc : wire(serverNameS.val) = Tls.serverNameG.enc ({ nameType := 0, «name» := [1] } : Tls.ServerName) ++ wire(([] : List U8)) := by
  simp only [serverNameS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem serverName_decode : ∀ (b : Slice U8),
    tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.serverNameG.Parses (wire(b.val.take r.at.val)) x ∧
        x.nameType = Tls.hostNameType ∧ spanOf(b, (match v with | .HostName h => h.name)) = x.name ⦄ := by
  decode_from TlsBodies.serverName_sound

#rfc_acceptance serverName_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (.HostName { «name» := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 17161978573937233842)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem serverName_complete : ∀ (x : Tls.ServerName), Tls.serverNameG.syn x → x.nameType = Tls.hostNameType → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.serverNameG.enc x ++ wire(tail) →
    tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, (match v with | .HostName h => h.name)) = x.name) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsBodies.serverName_complete b x tail hx hq hb

#rfc_acceptance serverName_complete
  (witness := ⟨({ nameType := 0, «name» := [1] } : Tls.ServerName), serverName_syn, (rfl), serverNameS, [], serverName_enc, trivial⟩)
  (mutant tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ nameType := 0, «name» := [1] } : Tls.ServerName) serverName_syn (rfl) serverNameS [] serverName_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 8846465990463095432)


/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem scts_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.sctListG.Parses (wire(b.val.take n)) x) →
    tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.scts_sound b h

theorem scts_none0 : ∀ n x, ¬ Tls.sctListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance scts_unparsed
  (witness := ⟨none0, scts_none0, trivial⟩)
  (mutant tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ timestamps := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 scts_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 8144609912588948205)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem pskIdentity_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.pskIdentityG.Parses (wire(b.val.take n)) x) →
    tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.pskIdentity_sound b h

theorem pskIdentity_none0 : ∀ n x, ¬ Tls.pskIdentityG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance pskIdentity_unparsed
  (witness := ⟨none0, pskIdentity_none0, trivial⟩)
  (mutant tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identity := { start := 0#usize, «end» := 0#usize }, obfuscated_ticket_age := 0#u32 }), rd))
  (refutes := fun claim => by
    have h := claim none0 pskIdentity_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 3317137991357215703)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem offeredPsks_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.offeredPsksG.Parses (wire(b.val.take n)) x) →
    tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.offeredPsks_sound b h

theorem offeredPsks_none0 : ∀ n x, ¬ Tls.offeredPsksG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance offeredPsks_unparsed
  (witness := ⟨none0, offeredPsks_none0, trivial⟩)
  (mutant tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identities := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () }, binders := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 offeredPsks_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 17805356901087370832)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem serverName_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.serverNameG.Parses (wire(b.val.take n)) x) →
    tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.serverName_sound b h

theorem serverName_none0 : ∀ n x, ¬ Tls.serverNameG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance serverName_unparsed
  (witness := ⟨none0, serverName_none0, trivial⟩)
  (mutant tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (.HostName { «name» := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 serverName_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 3503483252278154035)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem serverNameList_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.serverNameListG.Parses (wire(b.val.take n)) x) →
    tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.serverNames_sound b h

theorem serverNameList_none0 : ∀ n x, ¬ Tls.serverNameListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance serverNameList_unparsed
  (witness := ⟨none0, serverNameList_none0, trivial⟩)
  (mutant tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ names := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 serverNameList_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 4969018427700317531)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem extensions_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).Parses (wire(b.val.take n)) x) →
    tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsExtensions.extensions_sound b h

theorem extensions_none0 : ∀ n x, ¬ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance extensions_unparsed
  (witness := ⟨none0, extensions_none0, trivial⟩)
  (mutant tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 extensions_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 329652514377709439)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem encryptedExtensions_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.encryptedExtensionsG.Parses (wire(b.val.take n)) x) →
    tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsMessages.encryptedExtensions_sound b h

theorem encryptedExtensions_none0 : ∀ n x, ¬ Tls.encryptedExtensionsG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance encryptedExtensions_unparsed
  (witness := ⟨none0, encryptedExtensions_none0, trivial⟩)
  (mutant tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 encryptedExtensions_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 7266982526691545952)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateEntry_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateEntryG.Parses (wire(b.val.take n)) x) →
    tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsMessages.certificateEntry_sound b h

theorem certificateEntry_none0 : ∀ n x, ¬ Tls.certificateEntryG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance certificateEntry_unparsed
  (witness := ⟨none0, certificateEntry_none0, trivial⟩)
  (mutant tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ certificate := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateEntry_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 5355888359820450891)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificate_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateG.Parses (wire(b.val.take n)) x) →
    tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsMessages.certificate_sound b h

theorem certificate_none0 : ∀ n x, ¬ Tls.certificateG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance certificate_unparsed
  (witness := ⟨none0, certificate_none0, trivial⟩)
  (mutant tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_context := { start := 0#usize, «end» := 0#usize }, certificates := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificate_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 11079159798315191859)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateRequest_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateRequestG.Parses (wire(b.val.take n)) x) →
    tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsMessages.certificateRequest_sound b h

theorem certificateRequest_none0 : ∀ n x, ¬ Tls.certificateRequestG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance certificateRequest_unparsed
  (witness := ⟨none0, certificateRequest_none0, trivial⟩)
  (mutant tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_context := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateRequest_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 9743484231624956134)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem clientHello_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.clientHelloG.Parses (wire(b.val.take n)) x) →
    tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsHellos.clientHello_sound b h

theorem clientHello_none0 : ∀ n x, ¬ Tls.clientHelloG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2

#rfc_acceptance clientHello_unparsed
  (witness := ⟨none0, clientHello_none0, trivial⟩)
  (mutant tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ legacy_version := 0#u16, random := Std.Array.repeat 32#usize 0#u8, legacy_session_id := { start := 0#usize, «end» := 0#usize }, cipher_suites := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () }, compression_length := 0#u8, compression_method := 0#u8, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 clientHello_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 420773165580441831)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem serverHello_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.serverHelloG.Parses (wire(b.val.take n)) x) →
    tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsHellos.serverHello_sound b h

theorem serverHello_none0 : ∀ n x, ¬ Tls.serverHelloG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2

#rfc_acceptance serverHello_unparsed
  (witness := ⟨none0, serverHello_none0, trivial⟩)
  (mutant tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ legacy_version := 0#u16, random := Std.Array.repeat 32#usize 0#u8, legacy_session_id_echo := { start := 0#usize, «end» := 0#usize }, cipher_suite := 0#u16, legacy_compression_method := 0#u8, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 serverHello_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 18062939202645131287)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem newSessionTicket_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.newSessionTicketG.Parses (wire(b.val.take n)) x) →
    tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsHellos.ticket_sound b h

theorem newSessionTicket_none0 : ∀ n x, ¬ Tls.newSessionTicketG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).2

#rfc_acceptance newSessionTicket_unparsed
  (witness := ⟨none0, newSessionTicket_none0, trivial⟩)
  (mutant tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ lifetime := 0#u32, age_add := 0#u32, nonce := { start := 0#usize, «end» := 0#usize }, ticket := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 newSessionTicket_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 14307229101014557459)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyShareRetry_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyShareHRR.Parses (wire(b.val.take n)) x) →
    tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.retryKeyShare_sound b h

theorem keyShareRetry_none0 : ∀ n x, ¬ Tls.keyShareHRR.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact absurd (congrArg List.length he) (by simp [Tls.keyShareHRR, Tls.u16G, Tls.u16, TlsWireRead.be_length])

#rfc_acceptance keyShareRetry_unparsed
  (witness := ⟨none0, keyShareRetry_none0, trivial⟩)
  (mutant tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ selected_group := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyShareRetry_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 492190910598750342)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem preSharedKeyServer_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.preSharedKeySH.Parses (wire(b.val.take n)) x) →
    tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.selectedPsk_sound b h

theorem preSharedKeyServer_none0 : ∀ n x, ¬ Tls.preSharedKeySH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact absurd (congrArg List.length he) (by simp [Tls.preSharedKeySH, Tls.u16G, Tls.u16, TlsWireRead.be_length])

#rfc_acceptance preSharedKeyServer_unparsed
  (witness := ⟨none0, preSharedKeyServer_none0, trivial⟩)
  (mutant tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identity := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 preSharedKeyServer_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 9683660032931728062)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem earlyDataTicket_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.earlyDataNST.Parses (wire(b.val.take n)) x) →
    tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.earlyDataLimit_sound b h

theorem earlyDataTicket_none0 : ∀ n x, ¬ Tls.earlyDataNST.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact absurd (congrArg List.length he) (by simp [Tls.earlyDataNST, Tls.u32G, Tls.u32, TlsWireRead.be_length])

#rfc_acceptance earlyDataTicket_unparsed
  (witness := ⟨none0, earlyDataTicket_none0, trivial⟩)
  (mutant tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ max_early_data_size := Std.Array.repeat 4#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 earlyDataTicket_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 11418838875145980102)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem supportedVersionServer_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.supportedVersionsSH.Parses (wire(b.val.take n)) x) →
    tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.selectedVersion_sound b h

theorem supportedVersionServer_none0 : ∀ n x, ¬ Tls.supportedVersionsSH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact absurd (congrArg List.length he) (by simp [Tls.supportedVersionsSH, Tls.u16G, Tls.u16, TlsWireRead.be_length])

#rfc_acceptance supportedVersionServer_unparsed
  (witness := ⟨none0, supportedVersionServer_none0, trivial⟩)
  (mutant tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ version := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 supportedVersionServer_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 13336339641179971890)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem alert_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.alertG.Parses (wire(b.val.take n)) x) →
    tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.alert_sound b h

theorem alert_none0 : ∀ n x, ¬ Tls.alertG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact List.cons_ne_nil _ _ he

#rfc_acceptance alert_unparsed
  (witness := ⟨none0, alert_none0, trivial⟩)
  (mutant tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ level := 1#u8, description := 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 alert_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 16374408693462765416)

/-! ## Coverage of the RFC spec's codec rules -/

/-! ### RFC 6066 section 8, `CertificateStatusRequest` in a ClientHello (`Tls.statusRequestCH`):
the status type, then for OCSP `ResponderID responder_id_list<0..2^16-1>` (each `opaque
ResponderID<1..2^16-1>`) and `opaque Extensions<0..2^16-1>`, and for another type the rest
of the data. The reader keeps the responder IDs and the extensions as spans: the DER content
RFC 6066 asks of them (`Tls.OcspResponderId`, `Tls.OcspRequestExtensions`) is not read. -/

/-- Decode: a status request `read_from` gives is, at the front of the octets, the encoding
of a status request with the framing of `Tls.statusRequestCH`, carrying what the reader gives.
It does not state the DER conditions of `Tls.statusRequestCH.syn`, which the reader does not
check, so `Tls.statusRequestCH` is listed as not covered. -/
theorem statusRequest_decode : ∀ (b : Slice U8),
    tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.statusRequestCH.enc x = wire(b.val.take r.at.val) ∧
        (match x with
         | .ocsp ids exts => (Tls.listVec ⟨0, 2 ^ 16 - 1⟩ (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩)).syn ids ∧
             (Tls.Bound.mk 0 (2 ^ 16 - 1)).Holds exts
         | .other t _ => t ≠ Tls.statusTypeOcsp) ∧
        (match v, x with
         | .Ocsp o, .ocsp ids exts =>
             (spanOf(b, o.responders.span) = ids.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧
               o.responders.count.val = ids.length) ∧ spanOf(b, o.request_extensions) = exts
         | .Other t s, .other t' d => t'.toNat = t.val ∧ spanOf(b, s) = d
         | _, _ => False) ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsStatusRequest.statusRequest_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, ⟨hs, he⟩, -, hr⟩ := h v hv
  refine ⟨x, he, ?_, ?_⟩
  · cases x <;> exact hs
  · cases v <;> cases x <;> exact hr

#rfc_acceptance statusRequest_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from :=
    fun rd => ok (.Ok (.Other 1#u8 { start := 0#usize, «end» := 0#usize }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, he, -⟩ := h _ rfl
    rw [nil_take] at he
    cases x <;> simp [Tls.statusRequestCH, Tls.u8] at he)
  (pin := 9744091268921719376)

/-- An OCSP request with no responder IDs and no extensions: `1, 0 0, 0 0`. -/
def statusRequestS : Slice U8 := sl [1#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem statusRequest_syn : Tls.statusRequestCH.syn (.ocsp [] []) := by
  simp [Tls.statusRequestCH, Tls.listVec, Tls.opaqueVec, Tls.Bound.Holds, Tls.OcspRequestExtensions]

theorem statusRequest_enc : wire(statusRequestS.val) = Tls.statusRequestCH.enc (.ocsp [] []) := by
  simp only [statusRequestS, sl_val]; decide

/-- Decode, the other way: the whole data of every valid status request (RFC 6066's DER
conditions included) is read back, with what it carries, to its end. -/
theorem statusRequest_complete : ∀ (x : Tls.StatusRequest), Tls.statusRequestCH.syn x →
    ∀ (b : Slice U8), wire(b.val) = Tls.statusRequestCH.enc x →
    tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧
        (match v, x with
         | .Ocsp o, .ocsp ids exts =>
             (spanOf(b, o.responders.span) = ids.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧
               o.responders.count.val = ids.length) ∧ spanOf(b, o.request_extensions) = exts
         | .Other t s, .other t' d => t'.toNat = t.val ∧ spanOf(b, s) = d
         | _, _ => False) ∧ r.at.val = b.length ⦄ := by
  intro x hx b hb
  have hf : TlsStatusRequest.statusFrame.syn x := by
    cases x with
    | ocsp ids exts => exact ⟨hx.1, hx.2.1⟩
    | other t d => exact hx
  refine WP.spec_mono (TlsStatusRequest.statusRequest_top_complete x hf b hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, hr, hat⟩ := h
  refine ⟨v, hv, ?_, hat⟩
  cases v <;> cases x <;> exact hr

#rfc_acceptance statusRequest_complete
  (witness := ⟨.ocsp [] [], statusRequest_syn, statusRequestS, statusRequest_enc, trivial⟩)
  (mutant tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from :=
    fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (.ocsp [] []) statusRequest_syn statusRequestS statusRequest_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 13553162693764391592)

#rfc_coverage (spec := Tls.Spec.Presentation, Tls.Spec.VersionAndTypes, Tls.Spec.ExtensionTypes,
    Tls.Spec.AlertCodes, Tls.Spec.AlertErrorCodes, Tls.Spec.CipherSuites, Tls.Spec.NamedGroups,
    Tls.Spec.SignatureSchemes, Tls.Spec.ModesGreaseSentinels, Tls.Spec.ExtensionContainer,
    Tls.Spec.ExtensionBodies, Tls.Spec.ExtensionBodiesNameStatus, Tls.Spec.HandshakeMessages,
    Tls.Spec.Transcript, Tls.Spec.KeyShares, Tls.Spec.ReceiverOutcomes,
    Tls.Spec.ExtensionBlockRules, Tls.Spec.ClientHelloViews, Tls.Spec.ClientHelloContext,
    Tls.Spec.ClientHelloFaults, Tls.Spec.ServerHelloRetry, Tls.Spec.ServerHelloFaults,
    Tls.Spec.EncryptedExtensions, Tls.Spec.CertificateRequestContext, Tls.Spec.SignatureParameters,
    Tls.Spec.CertificateRequestFaults, Tls.Spec.CertificateChecks, Tls.Spec.SchemeKeys,
    Tls.Spec.SignatureVerify, Tls.Spec.CertFacts, Tls.Spec.CertificateFaults,
    Tls.Spec.CertificateVerify, Tls.Spec.Finished, Tls.Spec.NewSessionTicket, Tls.Spec.KeyUpdate,
    Tls.Spec.EndOfEarlyData, Tls.Spec.MessageOrder, Tls.Spec.RecordStructures,
    Tls.Spec.RecordContext, Tls.Spec.PlainRecordFaults, Tls.Spec.ProtectedRecordFaults,
    Tls.Spec.ReceiveRecord, Tls.Spec.SendingRecords, Tls.Spec.Alerts, Tls.Spec.SenderImplementation,
    Tls.Spec.ClientPolicy, Tls.Spec.ClientHelloOk, Tls.Spec.ReplayRecord, Tls.Spec.ServerPolicy,
    Tls.Spec.ServerHelloOk, Tls.Spec.EncryptedExtensionsOk, Tls.Spec.ZeroRtt, Tls.Spec.ServerReply,
    Tls.Spec.CertificateSendOk, Tls.Spec.FlightsOk, Tls.Spec.KeyChangesByState, Tls.Spec.SendEvents,
    Tls.Spec.RecordKeys, Tls.Spec.SentRecords, Tls.Spec.HandshakeHistory,
    Tls.Spec.HandshakeEnvironment, Tls.Spec.HandshakeReceivers, Tls.Spec.HandshakeNext,
    Tls.Spec.ReceiveFrames, Tls.Spec.ReceivePolicy, Tls.Spec.ReceiveRunOk, Tls.Spec.RfcExamples,
    Tls.Spec.EndpointStop)
  Tls.tlsPlaintextG => plaintext_decode
  Tls.ContentType.Defined => plaintext_decode
  Tls.PlainRecordFault => plaintext_rfc
  Tls.PlainRecordOk => plaintext_encode
  Tls.handshakeG => handshake_decode
  Tls.certificateStatusG => not covered
  Tls.statusTypeOcsp => status_refuses
  X509Spec.Ocsp.OcspResponseDer => not covered
  Tls.tlsCiphertextG => ciphertext_decode
  Tls.ProtectedRecordFault => protected_rfc
  Tls.alertG => alert_decode
  Tls.clientHelloG => clientHello_decode
  Tls.serverHelloG => serverHello_decode
  Tls.encryptedExtensionsG => encryptedExtensions_decode
  Tls.certificateRequestG => certificateRequest_decode
  Tls.certificateEntryG => certificateEntry_decode
  Tls.certificateG => certificate_decode
  Tls.certificateVerifyG => certificateVerify_decode
  Tls.finishedG => finished_decode
  Tls.endOfEarlyDataG => endOfEarlyData_decode
  Tls.newSessionTicketG => newSessionTicket_decode
  Tls.keyUpdateG => keyUpdate_decode
  Tls.extensionG => extension_decode
  Tls.NoDupExts => extensions_decode
  Tls.PaddingBody => padding_decode
  Tls.extsG => extensions_decode
  Tls.supportedVersionsCH => supportedVersions_decode
  Tls.supportedVersionsSH => supportedVersionServer_decode
  Tls.cookieG => cookie_decode
  Tls.signatureSchemeListG => signatureSchemes_decode
  Tls.certificateAuthoritiesG => certificateAuthorities_decode
  Tls.oidFilterG => oidFilter_decode
  Tls.oidFiltersG => oidFilters_decode
  Tls.postHandshakeAuthG => postHandshakeAuth_decode
  Tls.namedGroupListG => namedGroups_decode
  Tls.keyShareEntryG => keyShareEntry_decode
  Tls.keyShareCH => keyShareClient_decode
  Tls.keyShareHRR => keyShareRetry_decode
  Tls.keyShareSH => keyShareServer_decode
  Tls.pskModesG => pskModes_decode
  Tls.earlyDataEmpty => earlyDataEmpty_decode
  Tls.earlyDataNST => earlyDataTicket_decode
  Tls.certificateTypesG => certificateTypes_decode
  Tls.certificateTypeG => certificateType_decode
  Tls.pskIdentityG => pskIdentity_decode
  Tls.identitiesG => offeredPsks_decode
  Tls.bindersG => offeredPsks_decode
  Tls.offeredPsksG => offeredPsks_decode
  Tls.preSharedKeySH => preSharedKeyServer_decode
  Tls.serverNameG => serverName_decode
  Tls.serverNameListG => serverNameList_decode
  Tls.serverNameEE => serverNameEE_decode
  Tls.protocolNameListG => protocolNames_decode
  Tls.statusRequestCH => not covered
  Tls.OcspResponderId => not covered
  Tls.OcspRequestExtensions => not covered
  Tls.statusRequestCR => statusRequestCR_decode
  Tls.sctListG => scts_decode

end TlsAcceptance
