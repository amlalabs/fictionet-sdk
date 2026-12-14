import SshWire

import SshWire.Theorems
/-! # RFC 8032 §5.1.7: the verifier's choice of group equation

RFC 8032 §5.1.7 step 3: "Check the group equation [8][S]B = [8]R +
[8][k]A'. It's sufficient, but not required, to instead check [S]B = R +
[k]A'." The choice is the verifier's (`Prims.ed25519Cofactored`). The two
checks differ: `cofactored_only` is a signature, under the public key of RFC
8032 §7.1 test 1, that the first equation accepts and the second rejects. Its
R is [1]B plus the point (0, -1) of order 2, and S = 1 + k s mod L: what RFC
8032 §5.1.6 would give with r = 1, but with R moved by a point of small
order, so no signer following §5.1.6 produces it.

So a signer's rule cannot be "verifies under my own choice": a server whose
own verifier checks the first equation could send this signature, and a
client that checks the second would refuse it. RFC 8709 §6 asks for "the
64-octet signature produced in accordance with [RFC8032], Section 5.1.6",
which every verifier accepts; `SignatureSendOk` states that, and
`cofactored_only_not_sendOk` checks that it excludes this signature. -/

namespace Ssh
namespace SignerChoice

open CryptoSpec Wire

/-- The point (0, -1), of order 2. -/
def t2 : EdPoint := .ofAffine 0 (p25519 - 1)

/-- R = [1]B + (0, -1), encoded. -/
def rBytes : Wire.Bytes := edEncode (edAdd (edMul 256 1 edBase) t2)

/-- The public key of RFC 8032 §7.1 test 1. -/
def aBytes : Wire.Bytes := ed25519PublicKey ed25519Test1Priv

/-- The signed message: empty. -/
def msg : Wire.Bytes := []

/-- k = SHA-512(R || A || M) as a little-endian integer (RFC 8032 §5.1.6
step 4). -/
def kVal : Nat := leNat (sha512Digest (rBytes ++ aBytes ++ msg))

/-- The signature: R, then S = (1 + k s) mod L, little-endian. -/
def sig : Wire.Bytes := rBytes ++ leBytes 32 ((1 + kVal * ed25519Scalar ed25519Test1Priv) % edL)

/-- The cofactored equation accepts the signature and the cofactorless one
rejects it. -/
theorem cofactored_only :
    ed25519Verify true aBytes msg sig = true ∧ ed25519Verify false aBytes msg sig = false := by
  constructor <;> decide +kernel

/-- The SSH encodings of the key and the signature (RFC 8709 §4, §6). -/
def keyBlob : Bytes := encStr (nm "ssh-ed25519") ++ encStr (ofWire aBytes)
def sigBlob : Bytes := encStr (nm "ssh-ed25519") ++ encStr (ofWire sig)

theorem decode_key : decodeHostKey keyBlob = .ok (some (.ed25519 (ofWire aBytes))) := by decide +kernel
theorem decode_sig : decodeSignature sigBlob = .ok ⟨nm "ssh-ed25519", ofWire sig⟩ := by decide +kernel
theorem wire_a : toWire (ofWire aBytes) = aBytes := by decide +kernel
theorem wire_sig : toWire (ofWire sig) = sig := by decide +kernel

/-- `SignatureVerifies` on this key and signature is the verifier's check. -/
theorem verifies_iff (P : Prims) :
    SignatureVerifies P (nm "ssh-ed25519") keyBlob sigBlob (ofWire msg) ↔
      ed25519Verify P.ed25519Cofactored aBytes msg sig = true := by
  unfold SignatureVerifies
  rw [WireProps.ite_neg' (by decide), WireProps.ite_neg' (by decide), WireProps.ite_neg' (by decide),
    WireProps.ite_neg' (by decide), WireProps.ite_neg' (by decide), WireProps.ite_pos' rfl]
  constructor
  · rintro ⟨k, s, hk, -, hs, -, -, hv⟩
    rw [decode_key] at hk
    rw [decode_sig] at hs
    cases hk; cases hs
    rwa [wire_a, wire_sig] at hv
  · intro hv
    refine ⟨ofWire aBytes, ⟨nm "ssh-ed25519", ofWire sig⟩, decode_key, by decide +kernel, decode_sig,
      rfl, by decide +kernel, ?_⟩
    rw [wire_a, wire_sig]
    exact hv

/-- A verifier that checks the cofactored equation accepts the signature, and
no signer may send it, whatever its own verifier checks (`SignatureSendOk`). -/
theorem cofactored_only_not_sendOk (P : Prims) :
    SignatureVerifies { P with ed25519Cofactored := true } (nm "ssh-ed25519") keyBlob sigBlob (ofWire msg) ∧
    ¬ SignatureSendOk P (nm "ssh-ed25519") keyBlob sigBlob (ofWire msg) := by
  refine ⟨(verifies_iff _).mpr cofactored_only.1, fun h => ?_⟩
  have := (verifies_iff _).mp (h false false)
  rw [cofactored_only.2] at this
  cases this

end SignerChoice
end Ssh
