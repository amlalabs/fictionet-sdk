module
public import CryptoSpec.Montgomery

@[expose] public section

/-! # Key agreement groups (RFC 8446 4.2.8, 7.4; RFC 7748 6; RFC 7919)

The groups TLS 1.3 negotiates, each as a `KeyAgreement`: a public key from
a private key, the validation of a peer's public value, and the shared
secret. Every group here is concrete, so an implementation must equal it
(`CryptoSpec.Obligations`):

* X25519 and X448 (RFC 7748 6, RFC 8446 7.4.2) over the functions of
  `CryptoSpec.Montgomery`, with RFC 7748's optional all-zero check as a
  parameter and the TLS groups (`tlsX25519Group`, `tlsX448Group`) with the
  check RFC 8446 7.4.2 requires built in.
* secp256r1, secp384r1, secp521r1 (RFC 8446 4.2.8.2, 7.4.2): ECDH on the
  curves of RFC 5903 3 (the same curves as FIPS 186-4 D.1.2), with the
  point validation of 4.2.8.2 and the fixed-length x-coordinate of 7.4.2.
* ffdhe2048 to ffdhe8192 (RFC 7919 A, RFC 8446 4.2.8.1, 7.4.1): g = 2, the
  check 1 < Y < p-1, and Z left-padded to the size of p. -/

namespace CryptoSpec

open Wire

/-- A key agreement group. `PrivateKeyOk` is the group's private key domain;
`PeerOk` the check of a peer's public value; `agree priv peer` the shared
secret, or `none` when the peer value is refused (or the computation fails,
which honest keys never cause); `sharedLen` the length of every shared
secret. -/
structure KeyAgreement where
  PrivateKeyOk : Bytes → Prop
  PeerOk : Bytes → Prop
  publicKey : Bytes → Bytes
  agree : (priv peer : Bytes) → Option Bytes
  sharedLen : Nat

/-- The refusal and length rules every group here has, proved for each one.
`refuses`: RFC 8446 4.2.8.1, 4.2.8.2, peers "MUST validate" each other's
public values, so a value that fails `PeerOk` gives no secret.
`length_agree`: RFC 8446 7.4.1 (Z "left-padded with zeros up to the size of
the prime") and RFC 8446 7.4.2 (the x-coordinate "has constant length for any given
field; leading zeros found in this octet string MUST NOT be truncated";
the X25519 and X448 outputs "used raw"). -/
structure KeyAgreement.Sound (g : KeyAgreement) : Prop where
  refuses : ∀ priv peer, ¬ g.PeerOk peer → g.agree priv peer = none
  length_agree : ∀ priv peer s, g.agree priv peer = some s → s.length = g.sharedLen

/-- Diffie-Hellman agreement: with valid private keys on both sides, each
side accepts the other's public key and both compute the same secret. This
is what the protocols rely on; for the elliptic curve groups it is the
group law of the curve, which this package checks on the RFC examples
(`CryptoSpec.Examples`) and does not prove. -/
structure KeyAgreement.Valid (g : KeyAgreement) : Prop extends g.Sound where
  accepts : ∀ a b, g.PrivateKeyOk a → g.PrivateKeyOk b → (g.agree a (g.publicKey b)).isSome
  agrees : ∀ a b, g.PrivateKeyOk a → g.PrivateKeyOk b →
    g.agree a (g.publicKey b) = g.agree b (g.publicKey a)

/-! ## X25519 and X448 -/

/-- RFC 7748 6.1: "ORing all the bytes together and checking whether the
result is zero". -/
def isAllZero (k : Bytes) : Bool := k.all fun b => b.val == 0

/-- RFC 7748 6: the shared secret K = X(a, peer public key). The functions
take `len`-octet strings (RFC 7748 5; RFC 8446 4.2.8.2: "32 bytes for X25519
and 56 bytes for X448"), so a peer value of another length is refused. Both
sides "MAY check ... whether K is the all-zero value and abort if so"
(`zeroCheck`, the RFC 7748 choice). -/
def montgomeryAgree (f : Bytes → Bytes → Bytes) (len : Nat) (zeroCheck : Bool) (priv peer : Bytes) :
    Option Bytes :=
  if peer.length ≠ len then none
  else
    let k := f priv peer
    if zeroCheck && isAllZero k then none else some k

/-- X25519 as a key agreement group (RFC 7748 6.1, RFC 8446 7.4.2): a 32-octet
private key; the public key X25519(a, 9); the secret X25519(a, peer). -/
def x25519Group (zeroCheck : Bool) : KeyAgreement where
  PrivateKeyOk a := a.length = 32
  PeerOk peer := peer.length = 32
  publicKey a := x25519 a x25519Base
  agree := montgomeryAgree x25519 32 zeroCheck
  sharedLen := 32

/-- X448 as a key agreement group (RFC 7748 6.2, RFC 8446 7.4.2). -/
def x448Group (zeroCheck : Bool) : KeyAgreement where
  PrivateKeyOk a := a.length = 56
  PeerOk peer := peer.length = 56
  publicKey a := x448 a x448Base
  agree := montgomeryAgree x448 56 zeroCheck
  sharedLen := 56

/-- RFC 8446 7.4.2: "Implementations MUST check whether the computed
Diffie-Hellman shared secret is the all-zero value and abort if so". The
X25519 group TLS uses. -/
def tlsX25519Group : KeyAgreement := x25519Group true

/-- RFC 8446 7.4.2: the X448 group TLS uses, with the all-zero check. -/
def tlsX448Group : KeyAgreement := x448Group true

theorem montgomeryAgree_some {f : Bytes → Bytes → Bytes} {len : Nat} {zeroCheck : Bool}
    {priv peer s : Bytes} (h : montgomeryAgree f len zeroCheck priv peer = some s) :
    s = f priv peer ∧ (zeroCheck = true → isAllZero s = false) := by
  unfold montgomeryAgree at h
  split at h
  · cases h
  · simp only at h; split at h
    · cases h
    · next hz =>
      obtain rfl := (Option.some.inj h).symm
      refine ⟨rfl, fun hc => ?_⟩
      simpa [hc] using hz

theorem montgomeryAgree_length {f : Bytes → Bytes → Bytes} {len : Nat} {zeroCheck : Bool}
    {priv peer : Bytes} (h : peer.length ≠ len) : montgomeryAgree f len zeroCheck priv peer = none := by
  simp [montgomeryAgree, h]

/-- X25519 refuses peer values of other than 32 octets, and its shared
secrets are 32 octets (RFC 8446 4.2.8.2, 7.4.2). -/
theorem x25519Group_sound (zeroCheck : Bool) : (x25519Group zeroCheck).Sound :=
  ⟨fun _ _ h => montgomeryAgree_length h,
    fun _ _ _ h => by rw [(montgomeryAgree_some h).1, length_x25519]; rfl⟩

/-- X448: 56 octets (RFC 8446 4.2.8.2, 7.4.2). -/
theorem x448Group_sound (zeroCheck : Bool) : (x448Group zeroCheck).Sound :=
  ⟨fun _ _ h => montgomeryAgree_length h,
    fun _ _ _ h => by rw [(montgomeryAgree_some h).1, length_x448]; rfl⟩

/-- RFC 8446 7.4.2: a TLS X25519 shared secret is never all zero. -/
theorem tlsX25519Group_nonzero {priv peer s : Bytes} (h : tlsX25519Group.agree priv peer = some s) :
    isAllZero s = false :=
  (montgomeryAgree_some h).2 rfl

/-- RFC 8446 7.4.2: a TLS X448 shared secret is never all zero. -/
theorem tlsX448Group_nonzero {priv peer s : Bytes} (h : tlsX448Group.agree priv peer = some s) :
    isAllZero s = false :=
  (montgomeryAgree_some h).2 rfl

/-! ## Finite field groups (RFC 7919, RFC 8446 4.2.8.1, 7.4.1) -/

/-- RFC 7919 Appendix A: the prime p of ffdhe2048 (g = 2). -/
def ffdhe2048P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B423861285C97FFFFFFFFFFFFFFFF

/-- RFC 7919 Appendix A: the prime p of ffdhe3072 (g = 2). -/
def ffdhe3072P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B66C62E37FFFFFFFFFFFFFFFF

/-- RFC 7919 Appendix A: the prime p of ffdhe4096 (g = 2). -/
def ffdhe4096P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E655F6AFFFFFFFFFFFFFFFF

/-- RFC 7919 Appendix A: the prime p of ffdhe6144 (g = 2). -/
def ffdhe6144P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E0DD9020BFD64B645036C7A4E677D2C38532A3A23BA4442CAF53EA63BB454329B7624C8917BDD64B1C0FD4CB38E8C334C701C3ACDAD0657FCCFEC719B1F5C3E4E46041F388147FB4CFDB477A52471F7A9A96910B855322EDB6340D8A00EF092350511E30ABEC1FFF9E3A26E7FB29F8C183023C3587E38DA0077D9B4763E4E4B94B2BBC194C6651E77CAF992EEAAC0232A281BF6B3A739C1226116820AE8DB5847A67CBEF9C9091B462D538CD72B03746AE77F5E62292C311562A846505DC82DB854338AE49F5235C95B91178CCF2DD5CACEF403EC9D1810C6272B045B3B71F9DC6B80D63FDD4A8E9ADB1E6962A69526D43161C1A41D570D7938DAD4A40E329CD0E40E65FFFFFFFFFFFFFFFF

/-- RFC 7919 Appendix A: the prime p of ffdhe8192 (g = 2). -/
def ffdhe8192P : Nat :=
  0xFFFFFFFFFFFFFFFFADF85458A2BB4A9AAFDC5620273D3CF1D8B9C583CE2D3695A9E13641146433FBCC939DCE249B3EF97D2FE363630C75D8F681B202AEC4617AD3DF1ED5D5FD65612433F51F5F066ED0856365553DED1AF3B557135E7F57C935984F0C70E0E68B77E2A689DAF3EFE8721DF158A136ADE73530ACCA4F483A797ABC0AB182B324FB61D108A94BB2C8E3FBB96ADAB760D7F4681D4F42A3DE394DF4AE56EDE76372BB190B07A7C8EE0A6D709E02FCE1CDF7E2ECC03404CD28342F619172FE9CE98583FF8E4F1232EEF28183C3FE3B1B4C6FAD733BB5FCBC2EC22005C58EF1837D1683B2C6F34A26C1B2EFFA886B4238611FCFDCDE355B3B6519035BBC34F4DEF99C023861B46FC9D6E6C9077AD91D2691F7F7EE598CB0FAC186D91CAEFE130985139270B4130C93BC437944F4FD4452E2D74DD364F2E21E71F54BFF5CAE82AB9C9DF69EE86D2BC522363A0DABC521979B0DEADA1DBF9A42D5C4484E0ABCD06BFA53DDEF3C1B20EE3FD59D7C25E41D2B669E1EF16E6F52C3164DF4FB7930E9E4E58857B6AC7D5F42D69F6D187763CF1D5503400487F55BA57E31CC7A7135C886EFB4318AED6A1E012D9E6832A907600A918130C46DC778F971AD0038092999A333CB8B7A1A1DB93D7140003C2A4ECEA9F98D0ACC0A8291CDCEC97DCF8EC9B55A7F88A46B4DB5A851F44182E1C68A007E5E0DD9020BFD64B645036C7A4E677D2C38532A3A23BA4442CAF53EA63BB454329B7624C8917BDD64B1C0FD4CB38E8C334C701C3ACDAD0657FCCFEC719B1F5C3E4E46041F388147FB4CFDB477A52471F7A9A96910B855322EDB6340D8A00EF092350511E30ABEC1FFF9E3A26E7FB29F8C183023C3587E38DA0077D9B4763E4E4B94B2BBC194C6651E77CAF992EEAAC0232A281BF6B3A739C1226116820AE8DB5847A67CBEF9C9091B462D538CD72B03746AE77F5E62292C311562A846505DC82DB854338AE49F5235C95B91178CCF2DD5CACEF403EC9D1810C6272B045B3B71F9DC6B80D63FDD4A8E9ADB1E6962A69526D43161C1A41D570D7938DAD4A40E329CCFF46AAA36AD004CF600C8381E425A31D951AE64FDB23FCEC9509D43687FEB69EDD1CC5E0B8CC3BDF64B10EF86B63142A3AB8829555B2F747C932665CB2C0F1CC01BD70229388839D2AF05E454504AC78B7582822846C0BA35C35F5C59160CC046FD8251541FC68C9C86B022BB7099876A460E7451A8A93109703FEE1C217E6C3826E52C51AA691E0E423CFC99E9E31650C1217B624816CDAD9A95F9D5B8019488D9C0A0A1FE3075A577E23183F81D4A3F2FA4571EFC8CE0BA8A4FE8B6855DFE72B0A66EDED2FBABFBE58A30FAFABE1C5D71A87E2F741EF8C1FE86FEA6BBFDE530677F0D97D11D49F7A8443D0822E506A9F4614E011E2A94838FF88CD68C8BB7C5C6424CFFFFFFFFFFFFFFFF

/-- RFC 8446 4.2.8.1: "the size of p in bytes", the length of every public
value and (7.4.1) of the shared secret. -/
def ffdheLen (p : Nat) : Nat := (Nat.log2 p + 8) / 8

/-- RFC 8446 4.2.8.1: "Peers MUST validate each other's public key Y by
ensuring that 1 < Y < p-1"; Y is "encoded as a big-endian integer and padded
to the left with zeros to the size of p in bytes". -/
def ffdhePeerOk (p : Nat) (y : Bytes) : Bool :=
  y.length == ffdheLen p && 1 < beNat y && beNat y < p - 1

/-- A finite field group with generator 2 (RFC 7919 A) and prime `p`. The
private key is the exponent X as a big-endian integer; RFC 8446 does not fix
its format, and the domain 1 ≤ X < q = (p-1)/2 is the one of NIST SP
800-56A 5.6.1.1 (a choice; RFC 7919 5.2 allows short exponents, which are
in it). The public value is Y = 2^X mod p (RFC 8446 4.2.8.1) and the
shared secret Z = Y_peer^X mod p, converted to a byte string "by encoding in
big-endian form and left-padded with zeros up to the size of the prime" (RFC
8446 7.4.1). -/
def ffdheGroup (p : Nat) : KeyAgreement where
  PrivateKeyOk x := 1 ≤ beNat x ∧ beNat x < (p - 1) / 2
  PeerOk y := ffdhePeerOk p y = true
  publicKey x := beBytes (ffdheLen p) (powMod p (8 * x.length) 2 (beNat x))
  agree x y :=
    if ffdhePeerOk p y then some (beBytes (ffdheLen p) (powMod p (8 * x.length) (beNat y) (beNat x)))
    else none
  sharedLen := ffdheLen p

theorem lt_pow_ffdheLen (p : Nat) : p < 256 ^ ffdheLen p := by
  have h1 := Nat.lt_log2_self (n := p)
  have h2 : 2 ^ (Nat.log2 p + 1) ≤ 2 ^ (8 * ffdheLen p) :=
    Nat.pow_le_pow_right (by decide) (by unfold ffdheLen; omega)
  rw [Nat.pow_mul] at h2
  exact lt_of_lt_of_le h1 h2

theorem ffdheGroup_sound (p : Nat) : (ffdheGroup p).Sound where
  refuses _ _ h := by simp only [ffdheGroup] at h ⊢; simp [h]
  length_agree _ y s h := by
    simp only [ffdheGroup] at h
    split at h
    · obtain rfl := (Option.some.inj h).symm; simp [ffdheGroup]
    · cases h

theorem beNat_lt_pow_length (x : Bytes) : beNat x < 2 ^ (8 * x.length) := by
  have h := beNat_lt x
  rwa [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul] at h

/-- Diffie-Hellman agreement in a finite field group: when both sides accept
the other's public value, (2^b)^a = (2^a)^b modulo p, so both get the same
Z. -/
theorem ffdheGroup_agree_eq {p : Nat} (hp : 0 < p) {a b s t : Bytes}
    (hs : (ffdheGroup p).agree a ((ffdheGroup p).publicKey b) = some s)
    (ht : (ffdheGroup p).agree b ((ffdheGroup p).publicKey a) = some t) : s = t := by
  simp only [ffdheGroup] at hs ht
  split at hs
  case isFalse => cases hs
  split at ht
  case isFalse => cases ht
  cases hs; cases ht
  have hlt := lt_pow_ffdheLen p
  have key : ∀ x : Bytes, beNat (beBytes (ffdheLen p) (powMod p (8 * x.length) 2 (beNat x))) =
      2 ^ beNat x % p := by
    intro x
    rw [beNat_beBytes, powMod_eq _ _ _ _ (beNat_lt_pow_length x)]
    exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hp) hlt)
  rw [key, key, powMod_eq _ _ _ _ (beNat_lt_pow_length a), powMod_eq _ _ _ _ (beNat_lt_pow_length b),
    ← Nat.pow_mod, ← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

/-! ## Elliptic curve groups (RFC 8446 4.2.8.2, 7.4.2) -/

/-- A short Weierstrass curve y^2 = x^3 - 3x + b over GF(p) with a generator
(gx, gy) of prime order n, as FIPS 186-4 D.1.2 gives the NIST prime curves;
`coordLen` is the coordinate length of RFC 8446 4.2.8.2. -/
structure NistCurve where
  p : Nat
  b : Nat
  n : Nat
  gx : Nat
  gy : Nat
  coordLen : Nat

/-- An affine point; `none` is the point at infinity O. -/
abbrev EcPoint := Option (Nat × Nat)

/-- The curve equation y^2 = x^3 - 3x + b modulo p. -/
def NistCurve.onCurve (c : NistCurve) (x y : Nat) : Bool :=
  y * y % c.p == (x * x % c.p * x + (c.p - 3) * x + c.b) % c.p

/-- The inverse modulo p, x^(p-2). Every p here is below 2^528. -/
def NistCurve.fieldInv (c : NistCurve) (x : Nat) : Nat := powMod c.p 528 x (c.p - 2)

/-- Subtraction modulo p for residues. -/
def NistCurve.fieldSub (c : NistCurve) (a b : Nat) : Nat := (a % c.p + (c.p - b % c.p)) % c.p

/-- SEC 1 2.2.1 (the group law IEEE 1363 and RFC 8446 7.4.2 use): O is the
identity; P + (-P) = O; doubling with slope (3x^2 + a) / 2y, a = -3; else
slope (y2 - y1) / (x2 - x1); x3 = slope^2 - x1 - x2, y3 = slope (x1 - x3) - y1. -/
def NistCurve.add (c : NistCurve) : EcPoint → EcPoint → EcPoint
  | none, Q => Q
  | P, none => P
  | some (x1, y1), some (x2, y2) =>
    if x1 % c.p = x2 % c.p then
      if (y1 + y2) % c.p = 0 then none
      else
        let l := (3 * (x1 * x1 % c.p) + (c.p - 3)) % c.p * c.fieldInv (2 * y1 % c.p) % c.p
        let x3 := c.fieldSub (c.fieldSub (l * l % c.p) x1) x2
        some (x3, c.fieldSub (l * c.fieldSub x1 x3 % c.p) y1)
    else
      let l := c.fieldSub y2 y1 * c.fieldInv (c.fieldSub x2 x1) % c.p
      let x3 := c.fieldSub (c.fieldSub (l * l % c.p) x1) x2
      some (x3, c.fieldSub (l * c.fieldSub x1 x3 % c.p) y1)

/-- [k]P by double and add over the low `bits` bits of `k`. -/
def NistCurve.mul (c : NistCurve) (bits k : Nat) (P : EcPoint) : EcPoint :=
  (List.range bits).reverse.foldl
    (fun Q i => let Q2 := c.add Q Q; if k / 2 ^ i % 2 = 1 then c.add Q2 P else Q2) none

/-- RFC 8446 4.2.8.2: UncompressedPointRepresentation, legacy_form = 4 and X
and Y of `coordLen` octets each, big-endian. -/
def NistCurve.encode (c : NistCurve) : EcPoint → Bytes
  | none => []
  | some (x, y) => byte 4 :: (beBytes c.coordLen x ++ beBytes c.coordLen y)

/-- RFC 8446 4.2.8.2: "peers MUST validate each other's public value Q by
ensuring that the point is a valid point on the elliptic curve": the
encoding has legacy_form 4 and the coordinate length; (1) Q is not O (the
uncompressed form cannot encode O); (2) 0 ≤ x, y < p; (3) (x, y) is on the
curve. "implementors do not need to verify membership in the correct
subgroup": these curves have cofactor 1. -/
def NistCurve.decode (c : NistCurve) (k : Bytes) : EcPoint :=
  match k with
  | f :: rest =>
    if f.val = 4 ∧ rest.length = 2 * c.coordLen then
      let x := beNat (rest.take c.coordLen)
      let y := beNat (rest.drop c.coordLen)
      if x < c.p ∧ y < c.p ∧ c.onCurve x y = true then some (x, y) else none
    else none
  | [] => none

/-- ECDH on a NIST curve (RFC 8446 7.4.2: IEEE 1363 ECKAS-DH1 with the
identity KDF). The private key d is a `coordLen`-octet big-endian integer in
[1, n-1] (SEC 1 2.3.6; FIPS 186-4 B.4). The public key is [d]G, encoded per
4.2.8.2. The shared secret is the x-coordinate of [d]Q for the validated
peer value Q, as FE2OSP gives it, `coordLen` octets: it "has constant length
for any given field; leading zeros found in this octet string MUST NOT be
truncated". A result of O is refused (IEEE 1363 ECSVDP-DH outputs
"invalid"); with valid keys on these prime-order curves it does not occur. -/
def nistGroup (c : NistCurve) : KeyAgreement where
  PrivateKeyOk d := d.length = c.coordLen ∧ 1 ≤ beNat d ∧ beNat d < c.n
  PeerOk k := (c.decode k).isSome
  publicKey d := c.encode (c.mul (8 * d.length) (beNat d) (some (c.gx, c.gy)))
  agree d k :=
    match c.decode k with
    | none => none
    | some Q =>
      match c.mul (8 * d.length) (beNat d) (some Q) with
      | none => none
      | some (x, _) => some (beBytes c.coordLen x)
  sharedLen := c.coordLen

theorem nistGroup_sound (c : NistCurve) : (nistGroup c).Sound where
  refuses d k h := by
    simp only [nistGroup, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at h ⊢
    simp [h]
  length_agree d k s h := by
    simp only [nistGroup] at h
    split at h
    · cases h
    · split at h
      · cases h
      · obtain rfl := (Option.some.inj h).symm; simp [nistGroup]

/-- RFC 5903 3.1 (FIPS 186-4 D.1.2): secp256r1, y^2 = x^3 - 3x + b over GF(p), the
generator (gx, gy) of prime order n, 32-octet coordinates (RFC 8446 4.2.8.2). -/
def secp256r1 : NistCurve where
  p := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
  b := 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
  n := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
  gx := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
  gy := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
  coordLen := 32

/-- RFC 5903 3.2 (FIPS 186-4 D.1.2): secp384r1, y^2 = x^3 - 3x + b over GF(p), the
generator (gx, gy) of prime order n, 48-octet coordinates (RFC 8446 4.2.8.2). -/
def secp384r1 : NistCurve where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF
  b := 0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973
  gx := 0xAA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7
  gy := 0x3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F
  coordLen := 48

/-- RFC 5903 3.3 (FIPS 186-4 D.1.2): secp521r1, y^2 = x^3 - 3x + b over GF(p), the
generator (gx, gy) of prime order n, 66-octet coordinates (RFC 8446 4.2.8.2). -/
def secp521r1 : NistCurve where
  p := 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
  b := 0x0051953EB9618E1C9A1F929A21A0B68540EEA2DA725B99B315F3B8B489918EF109E156193951EC7E937B1652C0BD3BB1BF073573DF883D2C34F1EF451FD46B503F00
  n := 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
  gx := 0x00C6858E06B70404E9CD9E3ECB662395B4429C648139053FB521F828AF606B4D3DBAA14B5E77EFE75928FE1DC127A2FFA8DE3348B3C1856A429BF97E7E31C2E5BD66
  gy := 0x011839296A789A3BC0045C8A5FB42C7D1BD998F54449579B446817AFBD17273E662C97EE72995EF42640C550B9013FAD0761353C7086A272C24088BE94769FD16650
  coordLen := 66

/-! ## The TLS 1.3 named groups -/

/-- RFC 8446 4.2.7: the key exchange groups TLS 1.3 defines. -/
inductive NamedGroup where
  | secp256r1 | secp384r1 | secp521r1 | x25519 | x448
  | ffdhe2048 | ffdhe3072 | ffdhe4096 | ffdhe6144 | ffdhe8192
  deriving DecidableEq, Repr

/-- Each named group as a key agreement group, X25519 and X448 with the
all-zero check of RFC 8446 7.4.2. -/
def NamedGroup.group : NamedGroup → KeyAgreement
  | .secp256r1 => nistGroup CryptoSpec.secp256r1
  | .secp384r1 => nistGroup CryptoSpec.secp384r1
  | .secp521r1 => nistGroup CryptoSpec.secp521r1
  | .x25519 => tlsX25519Group
  | .x448 => tlsX448Group
  | .ffdhe2048 => ffdheGroup ffdhe2048P
  | .ffdhe3072 => ffdheGroup ffdhe3072P
  | .ffdhe4096 => ffdheGroup ffdhe4096P
  | .ffdhe6144 => ffdheGroup ffdhe6144P
  | .ffdhe8192 => ffdheGroup ffdhe8192P

/-- Every named group refuses invalid peer values and gives secrets of its
fixed length (RFC 8446 4.2.8.1, 4.2.8.2, 7.4.1, 7.4.2). -/
theorem NamedGroup.group_sound (g : NamedGroup) : g.group.Sound := by
  cases g
  all_goals first
    | exact nistGroup_sound _
    | exact x25519Group_sound true
    | exact x448Group_sound true
    | exact ffdheGroup_sound _

end CryptoSpec
