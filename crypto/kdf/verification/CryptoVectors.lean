import CryptoObligations
import CryptoSpec.Examples

set_option autoImplicit false

/-! # The RFC examples, through the translation

The published examples of RFC 4231 (HMAC), RFC 5869 (HKDF), RFC 8448 (the
TLS 1.3 key schedule) and RFC 9001 (the packet nonce), stated about the
Aeneas translation of `crypto/kdf/src/lib.rs` and `crypto/kdf/src/tls13.rs`.
Each runs the translated function with the spec's reference hash as its
trait instance (`instOf`), and the kernel checks the octets. RFC 4253
prints no examples of the SSH key derivation.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec Wire

/-- The trait instance of the spec's reference of `H`. -/
abbrev refInst (H : HashFn) := instOf (IncrementalHash.reference H)

theorem refInst_hyp (H : HashFn) (hv : H.Valid) (hb : H.blockLen ≤ blockMax) :
    HashHyp (refInst H) (IncrementalHash.reference H) H :=
  hashHyp_of _ H hv hb (IncrementalHash.reference_computes H)

theorem sha256_hyp : HashHyp (refInst sha256) (IncrementalHash.reference sha256) sha256 :=
  refInst_hyp sha256 sha256_valid (by decide)

theorem sha384_hyp : HashHyp (refInst sha384) (IncrementalHash.reference sha384) sha384 :=
  refInst_hyp sha384 sha384_valid (by decide)

theorem toSlice_fits {b : Wire.Bytes} (h : b.length ≤ sliceMax) :
    (toSlice b).val.length ≤ sliceMax := by
  rw [toSlice_val h]; exact h

/-- A call's output, when its spec gives it. -/
theorem out_eq {r : Result (Slice U8)} {v w : Wire.Bytes} (h : r ⦃ s => s.val = v ⦄)
    (hv : v = w) : output r = w := by
  rw [output_of h, hv]

/-! ## HMAC (RFC 4231 4.3, 4.7, 4.8) -/

set_option maxRecDepth 100000

/-- RFC 4231 4.3, test case 2: a key shorter than the output. -/
theorem hmac_sha256_rfc4231_2 :
    output (fictionet_kdf.hmac (refInst sha256) (toSlice (ascii "Jefe"))
      (toSlice (ascii "what do ya want for nothing?")) (toSlice (zeros 32))) =
    hex "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" := by
  have := translated_obligations.hmac_eq (IncrementalHash.reference sha256) sha256 sha256_valid
    (by decide) (IncrementalHash.reference_computes _) (ascii "Jefe")
    (ascii "what do ya want for nothing?")
    (by exact le_trans (by decide +kernel) sliceMax_ge)
    (by exact le_trans (by decide +kernel) sliceMax_ge)
  exact this.trans (by decide +kernel)

/-- RFC 4231 4.7, test case 6: a key longer than the block, hashed first. -/
theorem hmac_sha256_rfc4231_6 :
    output (fictionet_kdf.hmac (refInst sha256) (toSlice hmacKey6)
      (toSlice (ascii "Test Using Larger Than Block-Size Key - Hash Key First"))
      (toSlice (zeros 32))) =
    hex "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54" := by
  have := translated_obligations.hmac_eq (IncrementalHash.reference sha256) sha256 sha256_valid
    (by decide) (IncrementalHash.reference_computes _) hmacKey6
    (ascii "Test Using Larger Than Block-Size Key - Hash Key First")
    (by exact le_trans (by decide +kernel) sliceMax_ge)
    (by exact le_trans (by decide +kernel) sliceMax_ge)
  exact this.trans (by decide +kernel)

/-- RFC 4231 4.8, test case 7, with SHA-384 (a 128-octet block): key and data
longer than the block. -/
theorem hmac_sha384_rfc4231_7 :
    output (fictionet_kdf.hmac (refInst sha384) (toSlice hmacKey6) (toSlice hmacData7)
      (toSlice (zeros 48))) =
    hex ("6617178e941f020d351e2f254e8fd32c602420feb0b8fb9adccebb82461e99c5" ++
      "a678cc31e799176d3860e6110c46523e") := by
  have := translated_obligations.hmac_eq (IncrementalHash.reference sha384) sha384 sha384_valid
    (by decide) (IncrementalHash.reference_computes _) hmacKey6 hmacData7
    (by exact le_trans (by decide +kernel) sliceMax_ge)
    (by exact le_trans (by decide +kernel) sliceMax_ge)
  exact this.trans (by decide +kernel)

/-! ## HKDF (RFC 5869 A.1, A.3) -/

/-- RFC 5869 A.1: HKDF-Extract. -/
theorem hkdf_extract_rfc5869_1 :
    output (fictionet_kdf.hkdf_extract (refInst sha256) (some (toSlice (hex "000102030405060708090a0b0c")))
      (toSlice (List.replicate 22 (byte 0x0b))) (toSlice (zeros 32))) =
    hex "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5" := by
  have := translated_obligations.hkdfExtract_eq (IncrementalHash.reference sha256) sha256
    sha256_valid (by decide) (IncrementalHash.reference_computes _)
    (some (hex "000102030405060708090a0b0c")) (List.replicate 22 (byte 0x0b))
    (by intro s hs; simp only [Option.mem_def, Option.some.injEq] at hs; rw [← hs]
        exact le_trans (by decide +kernel) sliceMax_ge)
    (by exact le_trans (by decide +kernel) sliceMax_ge)
  exact this.trans (by decide +kernel)

/-- RFC 5869 A.1: HKDF-Expand to 42 octets. -/
theorem hkdf_expand_rfc5869_1 :
    answer (fictionet_kdf.hkdf_expand (refInst sha256)
      (toSlice (hex "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"))
      (toSlice (hex "f0f1f2f3f4f5f6f7f8f9")) (toSlice (zeros 42))) =
    some (hex ("3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf" ++
      "34007208d5b887185865")) := by
  have := translated_obligations.hkdfExpand_eq (IncrementalHash.reference sha256) sha256
    sha256_valid (by decide) (IncrementalHash.reference_computes _)
    (hex "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5")
    (hex "f0f1f2f3f4f5f6f7f8f9") 42
    (by exact le_trans (by decide +kernel) sliceMax_ge)
    (by exact le_trans (by decide +kernel) sliceMax_ge)
    (by exact le_trans (by decide) sliceMax_ge)
    (by unfold HkdfPrkOk; decide +kernel)
  exact this.trans (by decide +kernel)

/-- RFC 5869 A.3: empty salt and info. -/
theorem hkdf_rfc5869_3 :
    output (fictionet_kdf.hkdf_extract (refInst sha256) (some (toSlice []))
      (toSlice (List.replicate 22 (byte 0x0b))) (toSlice (zeros 32))) =
    hex "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04" ∧
    answer (fictionet_kdf.hkdf_expand (refInst sha256)
      (toSlice (hex "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"))
      (toSlice []) (toSlice (zeros 42))) =
    some (hex ("8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d" ++
      "9d201395faa4b61a96c8")) := by
  constructor
  · have := translated_obligations.hkdfExtract_eq (IncrementalHash.reference sha256) sha256
      sha256_valid (by decide) (IncrementalHash.reference_computes _) (some [])
      (List.replicate 22 (byte 0x0b))
      (by intro s hs; simp only [Option.mem_def, Option.some.injEq] at hs; rw [← hs]
          exact le_trans (by decide) sliceMax_ge)
      (by exact le_trans (by decide +kernel) sliceMax_ge)
    exact this.trans (by decide +kernel)
  · have := translated_obligations.hkdfExpand_eq (IncrementalHash.reference sha256) sha256
      sha256_valid (by decide) (IncrementalHash.reference_computes _)
      (hex "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04") [] 42
      (by exact le_trans (by decide +kernel) sliceMax_ge)
      (by exact le_trans (by decide) sliceMax_ge)
      (by exact le_trans (by decide) sliceMax_ge) (by unfold HkdfPrkOk; decide +kernel)
    exact this.trans (by decide +kernel)

/-! ## The TLS 1.3 key schedule (RFC 8448 section 3) -/

/-- RFC 8448 3: the early secret without a PSK. -/
theorem early_secret_rfc8448 :
    output (fictionet_kdf.tls13.early_secret (refInst sha256) none (toSlice (zeros 32))) =
    hex "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a" :=
  out_eq (early_secret_spec sha256_hyp none _ (by simp)
    (by rw [toSlice_val (by exact le_trans (by decide) sliceMax_ge)]; rfl))
    (by decide +kernel)

/-- RFC 8448 3: the handshake secret from the early secret and the X25519
shared secret. -/
theorem handshake_secret_rfc8448 :
    fictionet_kdf.tls13.handshake_secret (refInst sha256)
      (toSlice (hex "33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a"))
      (some (toSlice rfc8448Shared)) (toSlice (zeros 32)) ⦃ r =>
      r.1 = .Ok () ∧
        r.2.val = hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac" ⦄ := by
  apply WP.spec_mono (handshake_secret_spec sha256_hyp _ _ _
    (toSlice_fits (by exact le_trans (by decide +kernel) sliceMax_ge))
    (by
      intro d hd; simp only [Option.mem_def, Option.some.injEq] at hd; rw [← hd]
      exact toSlice_fits (by exact le_trans (by decide +kernel) sliceMax_ge))
    (by rw [toSlice_val (by exact le_trans (by decide) sliceMax_ge)]; rfl))
  intro r ⟨h1, h2⟩
  refine ⟨h1, h2.trans ?_⟩
  rw [toSlice_val (by exact le_trans (by decide +kernel) sliceMax_ge)]
  simp only [Option.map_some, toSlice_val
    (show rfc8448Shared.length ≤ sliceMax from le_trans (by decide +kernel) sliceMax_ge)]
  decide +kernel

/-- RFC 8448 3: the derived salt and the master secret from the handshake
secret. -/
theorem master_secret_rfc8448 :
    fictionet_kdf.tls13.master_secret (refInst sha256)
      (toSlice (hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac"))
      (toSlice (zeros 32)) ⦃ r =>
      r.1 = .Ok () ∧
        r.2.val = hex "18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919" ⦄ := by
  apply WP.spec_mono (master_secret_spec sha256_hyp _ _
    (toSlice_fits (by exact le_trans (by decide +kernel) sliceMax_ge))
    (by rw [toSlice_val (by exact le_trans (by decide) sliceMax_ge)]; rfl))
  intro r ⟨h1, h2⟩
  refine ⟨h1, h2.trans ?_⟩
  rw [toSlice_val (by exact le_trans (by decide +kernel) sliceMax_ge)]
  decide +kernel

/-- RFC 8448 3: client_handshake_traffic_secret from the handshake secret and
the hash of ClientHello and ServerHello. -/
theorem client_handshake_traffic_rfc8448 :
    answer (fictionet_kdf.tls13.schedule_secret (refInst sha256)
      (toSlice (hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac"))
      .ClientHandshakeTraffic
      (toSlice (hex "860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8"))
      (toSlice (zeros 32))) =
    some (hex "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21") := by
  have := answer_of (schedule_secret_spec sha256_hyp
    (toSlice (hex "1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac"))
    .ClientHandshakeTraffic
    (toSlice (hex "860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8"))
    (toSlice (zeros 32)) (toSlice_fits (by exact le_trans (by decide +kernel) sliceMax_ge)))
  rw [this, toSlice_val (by exact le_trans (by decide +kernel) sliceMax_ge),
    toSlice_val (by exact le_trans (by decide +kernel) sliceMax_ge),
    toSlice_val (by exact le_trans (by decide) sliceMax_ge)]
  decide +kernel

/-- RFC 8448 3: the server handshake write key and IV, and its finished key. -/
theorem server_handshake_keys_rfc8448 :
    answer (fictionet_kdf.tls13.traffic_key (refInst sha256)
      (toSlice (hex "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38"))
      (toSlice (zeros 16))) = some (hex "3fce516009c21727d0f2e4e86ee403bc") ∧
    answer (fictionet_kdf.tls13.traffic_iv (refInst sha256)
      (toSlice (hex "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38"))
      (toSlice (zeros 12))) = some (hex "5d313eb2671276ee13000b30") ∧
    answer (fictionet_kdf.tls13.finished_key (refInst sha256)
      (toSlice (hex "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38"))
      (toSlice (zeros 32))) =
      some (hex "008d3b66f816ea559f96b537e885c31fc068bf492c652f01f288a1d8cdc19fc8") := by
  have hs : (hex "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38").length ≤
      sliceMax := le_trans (by decide +kernel) sliceMax_ge
  refine ⟨?_, ?_, ?_⟩
  · rw [answer_of (traffic_key_spec sha256_hyp _ _ (by rw [toSlice_val hs]; exact hs)),
      toSlice_val hs, toSlice_val (by exact le_trans (by decide) sliceMax_ge)]
    decide +kernel
  · rw [answer_of (traffic_iv_spec sha256_hyp _ _ (by rw [toSlice_val hs]; exact hs)),
      toSlice_val hs, toSlice_val (by exact le_trans (by decide) sliceMax_ge)]
    decide +kernel
  · rw [answer_of (finished_key_spec sha256_hyp _ _ (by rw [toSlice_val hs]; exact hs)),
      toSlice_val hs, toSlice_val (by exact le_trans (by decide) sliceMax_ge)]
    decide +kernel

/-! ## The nonce (RFC 9001 A.5) -/

/-- RFC 9001 A.5: the nonce of packet number 654360564 under the
ChaCha20-Poly1305 IV. -/
theorem xor_nonce_rfc9001 :
    output (fictionet_kdf.xor_nonce (toSlice (hex "e0459b3474bdd0e44a41c144"))
      (EntropyProofs.u64Of 654360564)
      (toSlice (zeros 12))) = hex "e0459b3474bdd0e46d417eb0" := by
  have := translated_obligations.xorNonce_eq (hex "e0459b3474bdd0e44a41c144") 654360564
    (by decide +kernel) (by exact le_trans (by decide +kernel) sliceMax_ge) (by decide)
  have hl : (hex "e0459b3474bdd0e44a41c144").length = 12 := by decide +kernel
  rw [show translated.xorNonce (hex "e0459b3474bdd0e44a41c144") 654360564 =
    output (fictionet_kdf.xor_nonce (toSlice (hex "e0459b3474bdd0e44a41c144"))
      (EntropyProofs.u64Of 654360564)
      (toSlice (zeros 12))) by simp only [translated, hl]] at this
  exact this.trans (by decide +kernel)

end CryptoProofs
