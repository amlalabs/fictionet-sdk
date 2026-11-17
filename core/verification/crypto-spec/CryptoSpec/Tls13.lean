module

public import CryptoSpec.Hkdf

@[expose] public section

/-! # The TLS 1.3 key derivation (RFC 8446 section 7, 4.4.4)

HKDF-Expand-Label, Derive-Secret, the key schedule, traffic keys, key
update, exporters and Finished, for any hash. QUIC uses the same
HKDF-Expand-Label (RFC 9001 5.1, 5.2). Transcript-Hash, with its
HelloRetryRequest rule (RFC 8446 4.4.1), belongs to the TLS specification;
the functions here take the transcript hash it computes. -/

namespace CryptoSpec

open Wire

/-- RFC 8446 7.1: the label prefix "tls13 " (`ascii "tls13 "`, checked in
`CryptoSpec.Examples`). -/
def tls13Prefix : Bytes := [byte 0x74, byte 0x6c, byte 0x73, byte 0x31, byte 0x33, byte 0x20]

/-- RFC 8446 7.1: the HkdfLabel structure in the TLS presentation language:
`uint16 length = Length; opaque label<7..255> = "tls13 " + Label;
opaque context<0..255> = Context;` -- a two-octet big-endian length, then
each vector after a one-octet length. -/
def hkdfLabel (label context : Bytes) (length : Nat) : Bytes :=
  beBytes 2 length ++
    (byte (tls13Prefix.length + label.length) ::
      (tls13Prefix ++ (label ++ (byte context.length :: context))))

/-- RFC 8446 7.1: the vector bounds of HkdfLabel. `label<7..255>` holds
"tls13 " + Label, so Label has 1 to 249 octets; Context has at most 255;
Length is a uint16. -/
def HkdfLabelOk (label context : Bytes) (length : Nat) : Prop :=
  1 ≤ label.length ∧ label.length ≤ 249 ∧ context.length ≤ 255 ∧ length < 2 ^ 16

instance (label context : Bytes) (length : Nat) : Decidable (HkdfLabelOk label context length) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- RFC 8446 7.1: HKDF-Expand-Label(Secret, Label, Context, Length) =
HKDF-Expand(Secret, HkdfLabel, Length). -/
def expandLabel (H : HashFn) (secret label context : Bytes) (length : Nat) : Bytes :=
  hkdfExpand H secret (hkdfLabel label context length) length

/-- The inputs on which HKDF-Expand-Label is defined: HkdfLabel's bounds and
HKDF-Expand's (RFC 8446 7.1, RFC 5869 2.3). -/
def ExpandLabelOk (H : HashFn) (label context : Bytes) (length : Nat) : Prop :=
  HkdfLabelOk label context length ∧ HkdfExpandOk H length

instance (H : HashFn) (label context : Bytes) (length : Nat) :
    Decidable (ExpandLabelOk H label context length) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- RFC 8446 7.1: Derive-Secret(Secret, Label, Messages) =
HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length).
`transcriptHash` is Transcript-Hash(Messages). -/
def deriveSecret (H : HashFn) (secret label transcriptHash : Bytes) : Bytes :=
  expandLabel H secret label transcriptHash H.outLen

/-- RFC 8446 7.1: "If a given secret is not available, then the 0-value
consisting of a string of Hash.length bytes set to zeros is used." -/
def secretOrZero (H : HashFn) (s : Option Bytes) : Bytes := s.getD (zeros H.outLen)

/-- RFC 8446 7.1: Early Secret = HKDF-Extract(0, PSK); without a PSK it is
HKDF-Extract(0, 0). -/
def earlySecret (H : HashFn) (psk : Option Bytes) : Bytes :=
  hkdfExtract H (some (zeros H.outLen)) (secretOrZero H psk)

/-- RFC 8446 7.1: Derive-Secret(., "derived", ""), the salt of the next
extraction. The empty transcript hashes to Hash(""). -/
def derivedSalt (H : HashFn) (secret : Bytes) : Bytes :=
  deriveSecret H secret (ascii "derived") (H.digest [])

/-- RFC 8446 7.1: Handshake Secret = HKDF-Extract(Derive-Secret(Early Secret,
"derived", ""), (EC)DHE). -/
def handshakeSecret (H : HashFn) (early : Bytes) (dhe : Option Bytes) : Bytes :=
  hkdfExtract H (some (derivedSalt H early)) (secretOrZero H dhe)

/-- RFC 8446 7.1: Master Secret = HKDF-Extract(Derive-Secret(Handshake Secret,
"derived", ""), 0). -/
def masterSecret (H : HashFn) (handshake : Bytes) : Bytes :=
  hkdfExtract H (some (derivedSalt H handshake)) (zeros H.outLen)

/-- RFC 8446 7.1: the Derive-Secret labels of the key schedule, by the secret
each one derives. -/
inductive ScheduleLabel where
  /-- binder_key for an external PSK, "ext binder". -/
  | extBinder
  /-- binder_key for a resumption PSK, "res binder". -/
  | resBinder
  /-- client_early_traffic_secret, "c e traffic". -/
  | clientEarlyTraffic
  /-- early_exporter_master_secret, "e exp master". -/
  | earlyExporter
  /-- client_handshake_traffic_secret, "c hs traffic". -/
  | clientHandshakeTraffic
  /-- server_handshake_traffic_secret, "s hs traffic". -/
  | serverHandshakeTraffic
  /-- client_application_traffic_secret_0, "c ap traffic". -/
  | clientApplicationTraffic
  /-- server_application_traffic_secret_0, "s ap traffic". -/
  | serverApplicationTraffic
  /-- exporter_master_secret, "exp master". -/
  | exporterMaster
  /-- resumption_master_secret, "res master". -/
  | resumptionMaster
  deriving DecidableEq, Repr

/-- RFC 8446 7.1: the label strings. -/
def ScheduleLabel.text : ScheduleLabel → Bytes
  | .extBinder => ascii "ext binder"
  | .resBinder => ascii "res binder"
  | .clientEarlyTraffic => ascii "c e traffic"
  | .earlyExporter => ascii "e exp master"
  | .clientHandshakeTraffic => ascii "c hs traffic"
  | .serverHandshakeTraffic => ascii "s hs traffic"
  | .clientApplicationTraffic => ascii "c ap traffic"
  | .serverApplicationTraffic => ascii "s ap traffic"
  | .exporterMaster => ascii "exp master"
  | .resumptionMaster => ascii "res master"

/-- RFC 8446 7.1: a secret on the right of the schedule: Derive-Secret of the
secret on the left with its label and transcript hash. The binder keys use
the empty transcript (`H.digest []`). -/
def scheduleSecret (H : HashFn) (secret : Bytes) (l : ScheduleLabel) (transcriptHash : Bytes) :
    Bytes :=
  deriveSecret H secret l.text transcriptHash

/-- RFC 8446 7.2: application_traffic_secret_N+1 =
HKDF-Expand-Label(application_traffic_secret_N, "traffic upd", "", Hash.length). -/
def nextTrafficSecret (H : HashFn) (secret : Bytes) : Bytes :=
  expandLabel H secret (ascii "traffic upd") [] H.outLen

/-- RFC 8446 7.3: [sender]_write_key = HKDF-Expand-Label(Secret, "key", "",
key_length). -/
def trafficKey (H : HashFn) (secret : Bytes) (keyLength : Nat) : Bytes :=
  expandLabel H secret (ascii "key") [] keyLength

/-- RFC 8446 7.3: [sender]_write_iv = HKDF-Expand-Label(Secret, "iv", "",
iv_length). -/
def trafficIv (H : HashFn) (secret : Bytes) (ivLength : Nat) : Bytes :=
  expandLabel H secret (ascii "iv") [] ivLength

/-- RFC 8446 7.5: TLS-Exporter(label, context_value, key_length) =
HKDF-Expand-Label(Derive-Secret(Secret, label, ""), "exporter",
Hash(context_value), key_length). An absent context is the empty one. -/
def exporter (H : HashFn) (secret label contextValue : Bytes) (keyLength : Nat) : Bytes :=
  expandLabel H (deriveSecret H secret label (H.digest [])) (ascii "exporter")
    (H.digest contextValue) keyLength

/-- RFC 8446 4.4.4: finished_key = HKDF-Expand-Label(BaseKey, "finished", "",
Hash.length). The PSK binder (4.2.11.2) is computed the same way from the
binder key. -/
def finishedKey (H : HashFn) (baseKey : Bytes) : Bytes :=
  expandLabel H baseKey (ascii "finished") [] H.outLen

/-- RFC 8446 4.4.4: verify_data = HMAC(finished_key, Transcript-Hash(Handshake
Context, Certificate*, CertificateVerify*)). -/
def verifyData (H : HashFn) (baseKey transcriptHash : Bytes) : Bytes :=
  hmac H (finishedKey H baseKey) transcriptHash

/-! ## Facts -/

theorem length_tls13Prefix : tls13Prefix.length = 6 := rfl

theorem length_expandLabel {H : HashFn} (hv : H.Valid) (secret label context : Bytes)
    (length : Nat) : (expandLabel H secret label context length).length = length :=
  length_hkdfExpand hv _ _ _

theorem length_deriveSecret {H : HashFn} (hv : H.Valid) (secret label th : Bytes) :
    (deriveSecret H secret label th).length = H.outLen :=
  length_expandLabel hv _ _ _ _

theorem byte_inj {m n : Nat} (hm : m < 256) (hn : n < 256) (h : byte m = byte n) : m = n := by
  have := congrArg (fun b : Wire.Byte => b.val) h
  simp only [byte_val] at this
  rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this

/-- Distinct HKDF-Expand-Label inputs give distinct HKDF info strings, within
the bounds of RFC 8446 7.1: the encoding of HkdfLabel is injective. So
different labels, contexts or lengths never feed HKDF-Expand the same info. -/
theorem hkdfLabel_injective {l₁ c₁ l₂ c₂ : Bytes} {n₁ n₂ : Nat}
    (h₁ : HkdfLabelOk l₁ c₁ n₁) (h₂ : HkdfLabelOk l₂ c₂ n₂)
    (h : hkdfLabel l₁ c₁ n₁ = hkdfLabel l₂ c₂ n₂) : l₁ = l₂ ∧ c₁ = c₂ ∧ n₁ = n₂ := by
  obtain ⟨-, hl₁, -, hn₁⟩ := h₁
  obtain ⟨-, hl₂, -, hn₂⟩ := h₂
  unfold hkdfLabel at h
  obtain ⟨hb, h⟩ := List.append_inj h (by simp)
  have hn : n₁ = n₂ := by
    have := congrArg beNat hb
    have e : (256 : Nat) ^ 2 = 2 ^ 16 := by norm_num
    rwa [beNat_beBytes, beNat_beBytes, e, Nat.mod_eq_of_lt hn₁, Nat.mod_eq_of_lt hn₂] at this
  obtain ⟨hlen, h⟩ := List.cons.inj h
  have hll : l₁.length = l₂.length := by
    have := byte_inj (by rw [length_tls13Prefix]; omega) (by rw [length_tls13Prefix]; omega) hlen
    omega
  have h := List.append_cancel_left h
  obtain ⟨hl, h⟩ := List.append_inj h hll
  exact ⟨hl, (List.cons.inj h).2, hn⟩

end CryptoSpec
