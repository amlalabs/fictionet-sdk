import TlsKeyStabilityRun
import TlsEncryptedExtensions

/-! # The early-data environment of a connection (review 1907 must-fix 1)

RFC 8446 section 4.2.10: early data is protected with the traffic secret
of the first PSK the client offers, under the cipher suite and ALPN stored
with that PSK. Section 7.1: client_early_traffic_secret is
`Derive-Secret(Early Secret, "c e traffic", ClientHello)`, so the key
depends on the encoded first ClientHello, not only on the PSK. Section 7.3:
the record key and IV are expanded from that secret.

`bindEarly w k cfg ch base` is the protocol handshake environment of one
connection whose first ClientHello is `ch`: its early parameters are the
configured PSK's suite and ALPN (`pskByIdentity`), and its early AEAD and IV
are expanded from `earlyMaterial`, the secret `installEarly` derives. Every
other field is `base`'s, so it agrees with the engine whenever `base` does
(`bindEarly_agrees`).

`LabeledRun.earlyRead_bound`: when a state of the run holds an early read
key whose secret, suite and hash are those of PSK `p` for `ch`, the run's
read crypto for the early key is exactly the environment's for `p`'s
identity and suite. `installEarly_server` gives those facts for the key a
server installs from a ClientHello. -/

namespace TlsEngine

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- RFC 8446 section 7.1: client_early_traffic_secret of PSK `p` for the
ClientHello `ch`, as `installEarly` derives it. -/
def earlyMaterial (w : Codec) (k : Crypto) (p : Psk) (ch : ClientHello) : Bytes :=
  derive w k p.hash (extract k p.hash (zeros p.hash) p.secret) "c e traffic"
    (w.encode (.clientHello ch))

/-- RFC 8446 section 7.3: the early record key of PSK `p` for `ch`. -/
def earlyKey (w : Codec) (k : Crypto) (p : Psk) (ch : ClientHello) (info : SuiteInfo) : Bytes :=
  expandLabel w k p.hash (earlyMaterial w k p ch) (text "key") [] info.keyLength

/-- RFC 8446 sections 4.2.10, 7.1 and 7.3: the handshake environment of the
connection whose first ClientHello is `ch`. An identity with no configured
PSK, or a suite the crypto does not know, keeps `base`'s services. -/
def bindEarly (w : Codec) (k : Crypto) (cfg : Config) (ch : ClientHello)
    (base : Tls.HandshakeEnvironment) : Tls.HandshakeEnvironment :=
  { base with
    earlyParameters := fun id => (pskByIdentity cfg id).map fun p => (p.suite, p.alpn)
    earlyEncrypt := fun id s =>
      match pskByIdentity cfg id, k.suite s with
      | some p, some info => k.aeadSeal s (earlyKey w k p ch info)
      | _, _ => base.earlyEncrypt id s
    earlyDecrypt := fun id s =>
      match pskByIdentity cfg id, k.suite s with
      | some p, some info => k.aeadOpen s (earlyKey w k p ch info)
      | _, _ => base.earlyDecrypt id s
    earlyIv := fun id s =>
      match pskByIdentity cfg id, k.suite s with
      | some p, some info =>
          expandLabel w k p.hash (earlyMaterial w k p ch) (text "iv") [] (Tls.ivLength info.nonceMin)
      | _, _ => base.earlyIv id s }

/-- `bindEarly` changes only the early-data fields, so it agrees with the
engine whenever `base` does. -/
theorem bindEarly_agrees {base : Tls.HandshakeEnvironment} (ch : ClientHello)
    (agrees : EngineEnvironment w k cfg base) : EngineEnvironment w k cfg (bindEarly w k cfg ch base) :=
  ⟨agrees.hashFns, agrees.knownPskHash, agrees.knownPskTicket, agrees.binderKey,
    agrees.clientPskHash, agrees.statelessServer⟩

/-- Section 4.2.10: the early parameters of a configured identity are its
PSK's suite and ALPN. -/
theorem bindEarly_parameters {ch : ClientHello} {base : Tls.HandshakeEnvironment} {id : Bytes}
    {p : Psk} (found : pskByIdentity cfg id = some p) :
    (bindEarly w k cfg ch base).earlyParameters id = some (p.suite, p.alpn) := by
  simp [bindEarly, found]

/-- Section 7.1: the early key a server installs from a ClientHello that
offers early data is `earlyMaterial` of the first offered PSK, under that
PSK's suite and hash. -/
theorem installEarly_server (c : State) {ch : ClientHello} {p : Psk}
    (known : earlyPsk w cfg ch = some p) (server : cfg.side = .server) (offered : Has ch.exts 42) :
    (installEarly w k cfg c ch).earlyRead = some ⟨.early, earlyMaterial w k p ch, 0⟩ ∧
      (installEarly w k cfg c ch).earlySuite = p.suite ∧
      (installEarly w k cfg c ch).earlyHash = p.hash := by
  simp [installEarly, known, server, offered, earlyMaterial]

/-- Sections 4.2.10, 5.2 and 7.3: a run that holds, at some step `m ≤ n`,
an early read key with the secret, suite and hash of PSK `p` for `ch` reads
early records exactly as the connection's environment does for `p`'s
identity and suite. -/
theorem LabeledRun.earlyRead_bound (r : LabeledRun w k cfg) {n m : Nat} {tr : Traffic}
    {ch : ClientHello} {p : Psk} {info : SuiteInfo} {id : Bytes} (base : Tls.HandshakeEnvironment)
    (le : m ≤ n) (at_ : r.readAt m .early = some tr) (found : pskByIdentity cfg id = some p)
    (epoch : tr.epoch = .early) (secret : tr.secret = earlyMaterial w k p ch)
    (suite : (r.states m).earlySuite = p.suite) (hash : (r.states m).earlyHash = p.hash)
    (known : k.suite p.suite = some info) :
    (r.readCrypto n).decrypt .early = (bindEarly w k cfg ch base).earlyDecrypt id p.suite ∧
      (r.readCrypto n).iv .early = (bindEarly w k cfg ch base).earlyIv id p.suite := by
  obtain ⟨dec, iv⟩ := r.readCrypto_at le at_
  have ts : trafficSuite (r.states m) tr = p.suite := by simp [trafficSuite, epoch, suite]
  constructor
  · funext nonce additional ciphertext
    rw [dec]
    simp [bindEarly, found, known, ts, keyBytes, earlyKey, epoch, hash, secret]
  · rw [iv info (by rw [ts]; exact known)]
    simp [bindEarly, found, known, trafficIv, trafficHash, epoch, hash, secret]

#print axioms bindEarly_agrees
#print axioms bindEarly_parameters
#print axioms installEarly_server
#print axioms LabeledRun.earlyRead_bound

end TlsEngine
