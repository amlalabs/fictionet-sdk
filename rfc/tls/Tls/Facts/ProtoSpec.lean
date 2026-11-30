import Charsets.Repertoire
import CryptoSpec.AeadValid
import CryptoSpec.KeyAgreement
import CryptoSpec.Tls13
import Tls.Spec.ProtoSpec
import X509.Facts.Algorithms

section

namespace Tls
namespace Version
end Version
namespace ContentType
end ContentType
namespace HsType
end HsType
namespace ExtType
end ExtType
namespace AlertLevel
end AlertLevel
namespace Alert
end Alert
namespace Suite
end Suite
namespace Group
end Group
namespace Sig
end Sig
namespace PskMode
end PskMode
namespace KeyUpdateRequest
end KeyUpdateRequest
namespace Grease
end Grease
namespace CertificateType
end CertificateType
theorem zeroRttRecord_append (a b : List ZeroRttHandshake) :
    zeroRttRecord (a ++ b) = zeroRttRecord a ++ zeroRttRecord b := by
  simp [zeroRttRecord]

/-- §8: an instance that never accepts 0-RTT for a ClientHello it already
accepted 0-RTT for meets the at-most-once rule. -/
theorem instanceZeroRttOk_of_fresh (pre hs : List ZeroRttHandshake)
    (start : (zeroRttRecord pre).Nodup)
    (fresh : ∀ before h after, hs = before ++ h :: after → h.accepted = true →
      h.hello ∉ zeroRttRecord (pre ++ before)) :
    (zeroRttRecord (pre ++ hs)).Nodup := by
  induction hs generalizing pre with
  | nil => simpa using start
  | cons h t ih =>
    have step : (zeroRttRecord (pre ++ [h])).Nodup := by
      rw [zeroRttRecord_append]
      cases accepted : h.accepted with
      | false => simpa [zeroRttRecord, accepted] using start
      | true =>
        have new := fresh [] h t rfl accepted
        rw [List.append_nil] at new
        simp only [zeroRttRecord, List.filter_cons, accepted, List.filter_nil, List.map_cons,
          List.map_nil, ite_true]
        exact List.nodup_append.mpr ⟨start, by simp, fun a inPre b inNew => by
          rw [List.mem_singleton] at inNew
          subst inNew
          exact fun same => new (same ▸ inPre)⟩
    have rest := ih (pre ++ [h]) step fun before x after split accepted => by
      have := fresh (h :: before) x after (by rw [split]; rfl) accepted
      simpa [List.append_assoc] using this
    simpa [List.append_assoc] using rest

/-- §8: the handshakes of one server instance, each answered under a policy
whose record holds the ClientHellos the earlier handshakes accepted 0-RTT
for (`ReplayRecord.accepted`) and that refuses 0-RTT on an apparent
replay (`EncryptedExtensionsOk`), accept 0-RTT for the same ClientHello at
most once. -/
theorem instanceZeroRttOk_of_policies (hs : List (ServerPolicy × ZeroRttHandshake))
    (records : ∀ before p after, hs = before ++ p :: after →
      p.1.replay.accepted = zeroRttRecord (before.map (·.2)))
    (refuses : ∀ p ∈ hs, p.2.accepted = true → ¬ p.1.replay.apparent p.2.hello) :
    InstanceZeroRttOk (hs.map (·.2)) := by
  have result := instanceZeroRttOk_of_fresh [] (hs.map (·.2)) (by simp [zeroRttRecord])
    fun before h after split accepted seen => by
      obtain ⟨before', p, after', rfl, rfl, rfl, rfl⟩ :
          ∃ before' p after', hs = before' ++ p :: after' ∧ before = before'.map (·.2) ∧
            h = p.2 ∧ after = after'.map (·.2) := by
        obtain ⟨l₁, l₂, whole, left, right⟩ := List.map_eq_append_iff.mp split
        obtain ⟨p, l₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp right
        exact ⟨l₁, p, l₃, whole, left.symm, rfl, rfl⟩
      rw [List.nil_append] at seen
      have recorded := records before' p after' rfl
      exact refuses p (by simp) accepted (p.1.replay.recorded _ (recorded ▸ seen))
  simpa [InstanceZeroRttOk] using result

namespace StatelessCcsExample
theorem noFault (r : TLSPlaintext) (type : r.ctype = ContentType.changeCipherSpec)
    (value : r.fragment = [0x01]) (s : Strength) (a : UInt8) :
    ¬ PlainRecordFault context r s a := by
  intro fault
  cases fault <;>
    simp_all [context, ContentType.Defined, ContentType.changeCipherSpec,
      ContentType.applicationData, ContentType.handshake, ContentType.alert]

theorem parsed (r : TLSPlaintext)
    (h : tlsPlaintextG.Parses (tlsPlaintextG.enc record) r) :
    r.ctype = ContentType.changeCipherSpec ∧ r.fragment = [0x01] := by
  have enc := h.2
  simp [tlsPlaintextG, record, u8, u16, be, List.range_succ] at enc
  exact ⟨enc.1, enc.2.2.2.2.2⟩

end StatelessCcsExample
end Tls
namespace Tls
/-! ## RFC 8879 certificate compression is left out (see Left out, with reasons) -/

/-- compress_certificate (27) is neither in scope nor in the §4.2 table. -/
theorem compressCertificate_unknown : ¬ InScope 27 ∧ ¬ InTable 27 := by
  constructor
  · unfold InScope
    decide
  · unfold InTable
    decide

/-- No conforming sender puts compress_certificate (27) in any message. -/
theorem compressCertificate_notSent (mode : Transport) (k : MsgKind) (e : Extension)
    (h : e.etype = 27) : ¬ ExtSendOk mode k e := by
  rintro (⟨_, q, _⟩ | ⟨s, _, _⟩)
  · rw [h] at q
    exact absurd q (by decide)
  · rw [h] at s
    exact compressCertificate_unknown.1 s

/-- A first ClientHello under this spec never advertises certificate
compression, so a peer may never answer it with a CompressedCertificate
(RFC 8879 §4: "The algorithm MUST be one of the algorithms listed in the
peer's compress_certificate extension"). -/
theorem clientHelloOk_noCompressCertificate {pol : ClientPolicy} {ch : ClientHello}
    (ok : ClientHelloOk pol ch) : ¬ HasExt ch.exts 27 := by
  rintro ⟨e, mem, h⟩
  rcases ok.2.2.2.2.2.2.2.2.1 e mem with sendOk | grease
  · exact compressCertificate_notSent _ _ e h sendOk
  · rw [h] at grease
    revert grease
    decide

/-- A received CompressedCertificate (type 25) is an unknown handshake type:
the receiver MUST reject it with unexpected_message (§4), and never accepts
it. -/
theorem compressedCertificate_rejected (expects : UInt8 → Prop)
    (bodyOutcome : UInt8 → Bytes → Outcome Body → Prop) (m : Handshake) (b : Body)
    (ty : m.msgType = 25) :
    ¬ KnownHsType 25 ∧ HeaderFault expects 25 .must Alert.unexpectedMessage ∧
      ¬ ReceiveHandshake expects bodyOutcome m (.accept b) := by
  have unknown : ¬ KnownHsType 25 := by
    unfold KnownHsType
    decide
  refine ⟨unknown, .unknownType _ unknown (Or.inl rfl), ?_⟩
  rintro ⟨_, _, _, known, _⟩
  rw [ty] at known
  exact unknown known

/-! ## RFC 8701 GREASE -/

/-- RFC 8701 §3.2, §4.2 ("MUST NOT treat GREASE values differently from any
unknown value"): no GREASE extension type is one whose format this spec
states, nor in the §4.2 table. So no `Recognition` recognizes one, and the
§4.2 rules that name a recognized or tabled type never fire on it in a
ClientHello, CertificateRequest or NewSessionTicket. -/
theorem grease_not_inScope {t : UInt16} (g : IsGrease t) : ¬ InScope t ∧ ¬ InTable t := by
  unfold IsGrease Grease.values at g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g
  unfold InScope InTable extTable
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

theorem Recognition.not_grease (r : Recognition) {t : UInt16} (g : IsGrease t) :
    ¬ r.recognized t :=
  fun h => (grease_not_inScope g).1 (r.withinScope t h)

theorem grease_not_allowedIn {t : UInt16} (g : IsGrease t) (k : MsgKind) : ¬ AllowedIn k t :=
  fun ⟨row, mem, eq, _⟩ => (grease_not_inScope g).2 ⟨row, mem, eq⟩

/-- RFC 8701 §3.1: a share for a GREASE group "MAY be any value", and
`SentShareValid` asks nothing of a group §4.2.7 does not define. -/
theorem sentShareValid_grease {g : UInt16} (grease : IsGrease g) (k : Bytes) :
    SentShareValid g k := by
  have ne : ∀ n, ¬ IsGrease n → g ≠ n := fun n hn h => hn (h ▸ grease)
  have p256 := ne Group.secp256r1 (by decide)
  have p384 := ne Group.secp384r1 (by decide)
  have p521 := ne Group.secp521r1 (by decide)
  have x25519 := ne Group.x25519 (by decide)
  have x448 := ne Group.x448 (by decide)
  have f2048 := ne Group.ffdhe2048 (by decide)
  have f3072 := ne Group.ffdhe3072 (by decide)
  have f4096 := ne Group.ffdhe4096 (by decide)
  have f6144 := ne Group.ffdhe6144 (by decide)
  have f8192 := ne Group.ffdhe8192 (by decide)
  exact ⟨⟨fun h => absurd h p256, fun h => absurd h p384, fun h => absurd h p521,
    fun h => absurd h x25519, fun h => absurd h x448, fun h => absurd h f2048,
    fun h => absurd h f3072, fun h => absurd h f4096, fun h => absurd h f6144,
    fun h => absurd h f8192⟩, fun h => absurd h x25519, fun h => absurd h x448,
    fun h => absurd h f2048, fun h => absurd h f3072, fun h => absurd h f4096,
    fun h => absurd h f6144, fun h => absurd h f8192⟩

/-- No GREASE cipher suite has a TLS 1.3 hash (Appendix B.4). -/
theorem suiteHash_grease {s : UInt16} (g : IsGrease s) : suiteHash s = none := by
  unfold IsGrease Grease.values at g
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

/-- RFC 8701 §3.1: the client "MUST fail the connection if a GREASE value
appears in ... The "cipher_suite" value in a ServerHello". A TLS 1.3 hello
(one with "supported_versions") naming a GREASE suite meets
`suiteNotTls13`; one without it meets `HelloVersionFault.absent`. -/
theorem suiteNotTls13_of_grease (ctx : ClientHelloCtx) {sh : ServerHello}
    (g : IsGrease sh.cipherSuite) (tls13 : HasExt sh.exts ExtType.supportedVersions) :
    HelloCommonFault ctx sh .must Alert.illegalParameter :=
  .suiteNotTls13 tls13 (suiteHash_grease g)

/-- RFC 8701 §3.2: the suite of a ServerHello a server sends is never a
GREASE value. -/
theorem ServerHelloOk_suite_not_grease {ch : ClientHello} {retry : Option ServerHello}
    {suite : UInt16} {k : KeyChoice} {sh : ServerHello} (ok : ServerHelloOk ch retry suite k sh) :
    ¬ IsGrease sh.cipherSuite := fun g => by
  have h := ok.2.2.2.2.2.2.1
  have eq := ok.2.2.2.2.1
  rw [eq] at g
  exact h (suiteHash_grease g)

end Tls

end
