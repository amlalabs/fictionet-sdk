import QuicKeySchedule
import CryptoSpec.AesModes

/-!
# The packet protection keys: they exist, and they are fixed

The key rules of `QuicKeySchedule` (RFC 9001 5.1, 5.2, 6.1) say which header
protection keys (`HpKeys`) and packet openers (`AeadOpen`) the packet rules
use. This file shows the rules can be met, by the keys RFC 9001 derives with
the crypto specification's AEAD_AES_128_GCM (`initial_satisfiable`,
`one_rtt_satisfiable`), and that they leave no choice: two openers and two
header protection keys that meet them agree (`initial_unique`,
`one_rtt_unique`). An endpoint that used any other keys for Initial packets,
version 1 or 2, breaks the rule (`other_initial_keys_fail`).
-/

namespace QuicSpec.KeyProperties

open QuicSpec QuicSpec.KeySchedule

/-- The header protection key and the opener of one packet type and version,
derived from the secrets of its key generations as RFC 9001 5.1 and 5.3
say. -/
def hpKeyOf (hash : CryptoSpec.HashFn) (hpKeyLen : Nat) (v : Version) (secret : Nat → Wire.Bytes) :
    Bytes :=
  fromWire (CryptoSpec.quicHp hash (cryptoVersion v) (secret 0) hpKeyLen)

def openOf (hash : CryptoSpec.HashFn) (alg : CryptoSpec.Aead) (v : Version)
    (secret : Nat → Wire.Bytes) (gen : Nat) (ad : Bytes) (pn : Nat) (ciphertext : Bytes) :
    Option Bytes :=
  (alg.decrypt (CryptoSpec.quicKey hash (cryptoVersion v) (secret gen) alg.params.keyLen)
    (CryptoSpec.xorNonce (CryptoSpec.quicIv hash (cryptoVersion v) (secret gen) alg.params) pn)
    (toWire ciphertext) (toWire ad)).map fromWire

/-- The Initial secret a receiver in role `receiver` opens with: its peer's
(RFC 9001 5.2). -/
def peerInitialSecret (receiver : Role) (v : Version) (keyDcid : Bytes) : Wire.Bytes :=
  initialSecret v (match receiver with | .client => .server | .server => .client) keyDcid

/-- A server's Initial keys for the client's first Destination Connection
ID, under the crypto specification's AEAD_AES_128_GCM and SHA-256. -/
def initialHpKeys (receiver : Role) (keyDcid : Bytes) : HpKeys := fun _ v =>
  hpKeyOf CryptoSpec.sha256 CryptoSpec.initialHp.keyLen v (fun _ => peerInitialSecret receiver v keyDcid)

def initialOpen (receiver : Role) (keyDcid : Bytes) : AeadOpen := fun _ v gen ad pn ct =>
  openOf CryptoSpec.sha256 CryptoSpec.aes128GcmRef v (fun _ => peerInitialSecret receiver v keyDcid)
    gen ad pn ct

/-- RFC 9001 5.2: the Initial keys derived from the client's first
Destination Connection ID with HKDF-Expand-Label, SHA-256 and
AEAD_AES_128_GCM meet the rule, for both versions. -/
theorem initial_satisfiable (receiver : Role) (keyDcid : Bytes) :
    InitialKeysOk CryptoSpec.aes128GcmRef receiver keyDcid (initialHpKeys receiver keyDcid)
      (initialOpen receiver keyDcid) :=
  ⟨rfl, fun _ => ⟨rfl, fun _ _ _ _ => rfl⟩⟩

/-- RFC 9001 5.1, 5.2: the rule leaves no choice of Initial keys: two pairs
of keys that meet it open every Initial packet the same way and use the same
header protection key. -/
theorem initial_unique {gcm : CryptoSpec.Aead} {receiver : Role} {keyDcid : Bytes}
    {hp hp' : HpKeys} {aead aead' : AeadOpen} (h : InitialKeysOk gcm receiver keyDcid hp aead)
    (h' : InitialKeysOk gcm receiver keyDcid hp' aead') (v : Version) :
    hp .initial v = hp' .initial v ∧ aead .initial v = aead' .initial v := by
  obtain ⟨-, k⟩ := h
  obtain ⟨-, k'⟩ := h'
  refine ⟨(k v).1.trans (k' v).1.symm, ?_⟩
  funext gen ad pn ct
  exact ((k v).2 gen ad pn ct).trans ((k' v).2 gen ad pn ct).symm

/-- RFC 9001 5.2: "The HKDF-Expand-Label function defined in TLS 1.3 MUST be
used for Initial packets": an endpoint whose Initial header protection key
is not the derived one breaks the rule. -/
theorem other_initial_keys_fail {gcm : CryptoSpec.Aead} {receiver : Role} {keyDcid : Bytes}
    {hp : HpKeys} {aead : AeadOpen} (v : Version)
    (other : hp .initial v ≠ initialHpKeys receiver keyDcid .initial v) :
    ¬ InitialKeysOk gcm receiver keyDcid hp aead := by
  rintro ⟨-, k⟩
  exact other (k v).1

/-- RFC 9001 6.1: the secret of each key generation, from the first by
"quic ku". -/
def secretAt (hash : CryptoSpec.HashFn) (v : Version) (first : Wire.Bytes) : Nat → Wire.Bytes
  | 0 => first
  | n + 1 => CryptoSpec.quicNextSecret hash (cryptoVersion v) (secretAt hash v first n)

/-- RFC 9001 5.1, 6.1: the 1-RTT keys of every generation, derived from the
secret TLS provides by "quic ku", meet the rule. -/
theorem one_rtt_satisfiable (hash : CryptoSpec.HashFn) (alg : CryptoSpec.Aead) (hpKeyLen : Nat)
    (v : Version) (first : Wire.Bytes) :
    OneRttKeysOk hash alg hpKeyLen v first
      (fun _ v' => hpKeyOf hash hpKeyLen v' (secretAt hash v first))
      (fun _ v' gen ad pn ct => openOf hash alg v' (secretAt hash v first) gen ad pn ct) :=
  ⟨secretAt hash v first, rfl, fun _ => rfl, rfl, fun _ _ _ _ => rfl⟩

/-- RFC 9001 6.1: the rule leaves no choice of 1-RTT keys: two that meet it
agree for every key generation. -/
theorem one_rtt_unique {hash : CryptoSpec.HashFn} {alg : CryptoSpec.Aead} {hpKeyLen : Nat}
    {v : Version} {first : Wire.Bytes} {hp hp' : HpKeys} {aead aead' : AeadOpen}
    (h : OneRttKeysOk hash alg hpKeyLen v first hp aead)
    (h' : OneRttKeysOk hash alg hpKeyLen v first hp' aead') :
    hp .oneRtt v = hp' .oneRtt v ∧ aead .oneRtt v = aead' .oneRtt v := by
  obtain ⟨s, s0, ss, k⟩ := h
  obtain ⟨s', s0', ss', k'⟩ := h'
  have same : ∀ n, s n = s' n := by
    intro n
    induction n with
    | zero => rw [s0, s0']
    | succ n ih => rw [ss, ss', ih]
  refine ⟨by rw [k.1, k'.1, same], ?_⟩
  funext gen ad pn ct
  rw [k.2, k'.2, same]

end QuicSpec.KeyProperties
