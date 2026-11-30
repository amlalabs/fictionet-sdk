import Asn1.Witnesses.Fixtures
import Charsets.Repertoire
import CryptoSpec.AeadValid
import CryptoSpec.KeyAgreement
import CryptoSpec.Tls13
import Tls.Witnesses.Fixtures
import X509.Witnesses.Fixtures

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
namespace StatelessCcsExample
example : ReceiveContextBound ⟨0, true⟩ false [fragment, dropped] 1 dropped := by
  simp [ReceiveContextBound, frameHistory, framePending, runReadKey,
    receiveRunHistory, HistoryFinished, HistoryEarlyOffered,
    historyClientHellos, historyServerHellos, fragment, dropped, context]

example (rc : ReadCrypto) :
    ReceiveRecord context rc (tlsPlaintextG.enc record) .drop := by
  exact ⟨record, ⟨by change 1 < 2 ^ 16; decide, rfl⟩,
    fun a => noFault record rfl rfl .must a, Or.inl ⟨rfl, rfl⟩⟩

example (rc : ReadCrypto) (a : UInt8) :
    ¬ ReceiveRecord context rc (tlsPlaintextG.enc record) (.reject a) := by
  intro rejected
  rcases rejected.2 with malformed | ⟨r, parse, s, fault⟩
  · exact malformed.1 ⟨record, by change 1 < 2 ^ 16; decide, rfl⟩
  · exact noFault r (parsed r parse).1 (parsed r parse).2 s a fault

example (rc : ReadCrypto) :
    ¬ ReceiveRecord context rc (tlsPlaintextG.enc record) .close := by
  intro closed
  rcases closed with malformed | ⟨r, parse, s, a, fault⟩
  · exact malformed ⟨record, by change 1 < 2 ^ 16; decide, rfl⟩
  · exact noFault r (parsed r parse).1 (parsed r parse).2 s a fault

/-- Wrong CCS values and ordinary out-of-window CCS still require rejection. -/
example : PlainRecordFault context { record with fragment := [0x02] }
    .must Alert.unexpectedMessage :=
  .ccsValue rfl (by decide)

example : PlainRecordFault { context with statelessServerStart := false } record
    .must Alert.unexpectedMessage :=
  .ccsOutsideWindow rfl rfl rfl

example (rc : ReadCrypto) :
    ReceiveRecord context rc
      (tlsPlaintextG.enc { record with fragment := [0x02] })
      (.reject Alert.unexpectedMessage) := by
  refine ⟨by change ¬ ((10 : UInt8) = 0 ∨ 10 = 90); decide,
    Or.inr ⟨_, ⟨?_, rfl⟩, .must, .ccsValue rfl (by decide)⟩⟩
  change 1 < 2 ^ 16
  decide

example (rc : ReadCrypto) :
    ReceiveRecord { context with statelessServerStart := false } rc
      (tlsPlaintextG.enc record) (.reject Alert.unexpectedMessage) := by
  refine ⟨by change ¬ ((10 : UInt8) = 0 ∨ 10 = 90); decide,
    Or.inr ⟨record, ⟨?_, rfl⟩, .must,
    .ccsOutsideWindow rfl rfl rfl⟩⟩
  change 1 < 2 ^ 16
  decide

example (rc : ReadCrypto) :
    ¬ ReceiveRecord { context with statelessServerStart := false } rc
      (tlsPlaintextG.enc record) .drop := by
  rintro ⟨r, parse, valid, _⟩
  exact valid Alert.unexpectedMessage (.ccsOutsideWindow (parsed r parse).1 rfl rfl)

/-- Other record types still cannot interrupt a fragmented handshake. -/
example : PlainRecordFault context ⟨ContentType.alert, 0x0303, [1, 0]⟩
    .must Alert.unexpectedMessage :=
  .interleaved rfl (by decide) (by decide)

end StatelessCcsExample

/-!

These examples check published presentation-language values and the
CertificateVerify byte string directly, without native evaluation. The raw
RSA SPKI is RFC 7250 Appendix A.
-/

/-- RFC 8446 section 3.4: mandatory<300..400> uses two length octets,
cannot be empty, and accepts both endpoints; longer<0..800> counts octets. -/
example : lenWidth 400 = 2 ∧ lenWidth 800 = 2 ∧
    ¬ (opaqueVec ⟨300, 400⟩).syn [] ∧
    (opaqueVec ⟨300, 400⟩).syn (List.replicate 300 0) ∧
    (opaqueVec ⟨300, 400⟩).syn (List.replicate 400 0) ∧
    (u16Vec ⟨0, 800⟩).enc [1, 2, 4] = [0, 6, 0, 1, 0, 2, 0, 4] := by
  simp only [opaqueVec, Bound.Holds]
  decide +kernel

/-- RFC 8446 section 4.4.3: every byte in the published server
CertificateVerify content with a transcript hash of thirty-two 01 octets. -/
example : signedContent serverCvContext (List.replicate 32 1) =
    List.replicate 64 0x20 ++
    [0x54, 0x4C, 0x53, 0x20, 0x31, 0x2E, 0x33, 0x2C,
     0x20, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72, 0x20,
     0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63,
     0x61, 0x74, 0x65, 0x56, 0x65, 0x72, 0x69, 0x66, 0x79,
     0x00] ++ List.replicate 32 0x01 := by
  decide +kernel

/-- RFC 8446 section 4.1.3: both literal downgrade sentinels. -/
example : downgradeTls12 = "DOWNGRD".toUTF8.toList ++ [1] ∧
    downgradeTls11 = "DOWNGRD".toUTF8.toList ++ [0] ∧
    helloRetryRequestRandom =
      [0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11,
       0xBE, 0x1D, 0x8C, 0x02, 0x1E, 0x65, 0xB8, 0x91,
       0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E,
       0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C] := by
  decide +kernel

/-- RFC 8446 section 4.4.1: synthetic message_hash is a handshake message,
including the one-octet type and three-octet digest length. -/
example : messageHash (List.replicate 32 1) = [0xFE, 0, 0, 32] ++ List.replicate 32 1 := by
  decide +kernel

/-- RFC 8446 Figure 1, Figure 2 and Figure 3: full certificate, retry
and PSK-only message sequences, including the empty-certificate case; RFC
9001 §8.3: over QUIC accepted 0-RTT sends no EndOfEarlyData. -/
example :
    ServerFlight false true true = [2, 8, 13, 11, 15, 20] ∧
    ClientFlight false false false true false = [1, 11, 20] ∧
    ServerFlight true true false = [2, 2, 8, 11, 15, 20] ∧
    ServerFlight false false false = [2, 8, 20] ∧
    ClientFlight false true false false false = [1, 5, 20] ∧
    ClientFlight false true true false false = [1, 20] := by
  decide +kernel

/-- RFC 8446 section 4.2.3 and RFC 8017 Appendix A.2.3: SHA-256 PSS
certificate parameters with digest-sized salt and the default trailer omitted. -/
example : PssCertificateParametersOk .sha256 examplePssSha256Parameters none := by
  refine ⟨by decide, ⟨true, true, ?_⟩, ?_⟩
  · decide +kernel
  · intro parameters impossible
    cases impossible

/-- RFC 8446 section 4.2.3: present signing-key parameters must be identical. -/
example : ¬ PssCertificateParametersOk .sha256 examplePssSha256Parameters (some []) := by
  intro valid
  have mismatch := valid.2.2 [] rfl
  have different : examplePssSha256Parameters ≠ [] := by decide +kernel
  exact different mismatch

/-- RFC 8446 section 4.2.3: a SHA-256 certificate signature cannot use
SHA-384 for its digest or MGF1, or a thirty-one-octet salt. -/
example :
    ¬ PssCertificateParametersOk .sha256 (examplePssSha256Parameters.set 16 2) none ∧
    ¬ PssCertificateParametersOk .sha256 (examplePssSha256Parameters.set 46 2) none ∧
    ¬ PssCertificateParametersOk .sha256 (examplePssSha256Parameters.set 53 31) none := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rintro ⟨_, ⟨a, b, encoding⟩, _⟩ <;>
    cases a <;> cases b <;> revert encoding <;> decide +kernel

/-- RFC 8446 section 4.2.3: RSAE SHA-256 certificates carry the same
digest/MGF1/salt obligation even when the RSA key has NULL parameters. -/
example (facts : CertFacts) (certificate : Bytes)
    (valid : facts.CertificateSignatureOk certificate)
    (scheme : facts.sigScheme certificate = some Sig.rsaPssRsaeSha256) :
    CertificatePssSignatureOk .sha256 certificate none := by
  exact valid Sig.rsaPssRsaeSha256 .sha256 false scheme rfl

/-- RFC 8446 section 4.2.3: the RSAE obligation also covers SHA-384
and SHA-512, with their respective digest and salt lengths. -/
example (facts : CertFacts) (certificate : Bytes)
    (valid : facts.CertificateSignatureOk certificate) :
    (facts.sigScheme certificate = some Sig.rsaPssRsaeSha384 →
      CertificatePssSignatureOk .sha384 certificate none) ∧
    (facts.sigScheme certificate = some Sig.rsaPssRsaeSha512 →
      CertificatePssSignatureOk .sha512 certificate none) := by
  exact ⟨fun scheme => valid Sig.rsaPssRsaeSha384 .sha384 false scheme rfl,
    fun scheme => valid Sig.rsaPssRsaeSha512 .sha512 false scheme rfl⟩

set_option maxRecDepth 4096 in
/-- RFC 7250 Appendix A, Figures 9 and 10: all 162 octets of the
raw RSA SubjectPublicKeyInfo, with the 1024-bit modulus and exponent 65537. -/
example :
    (X509Spec.seqDer [
      (X509Spec.AlgorithmIdentifier.mk ⟨[1, 2, 840, 113549, 1, 1, 1]⟩
        (some (.prim (Asn1Spec.Tag.univ 5) []))).der,
      X509Spec.bitsDer (([0x30, 0x81, 0x89, 0x02, 0x81, 0x81, 0x00] ++
        exampleRsaModulus ++ [0x02, 0x03, 0x01, 0x00, 0x01]).flatMap
          Asn1Spec.octetBits)]).encode =
      [0x30, 0x81, 0x9F, 0x30, 0x0D, 0x06, 0x09, 0x2A, 0x86, 0x48,
       0x86, 0xF7, 0x0D, 0x01, 0x01, 0x01, 0x05, 0x00, 0x03, 0x81,
       0x8D, 0x00, 0x30, 0x81, 0x89, 0x02, 0x81, 0x81, 0x00] ++
       exampleRsaModulus ++ [0x02, 0x03, 0x01, 0x00, 0x01] := by
  decide +kernel

end Tls
namespace Tls
end Tls

end

section

namespace Tls
namespace ConnectionWitness
open RuntimeStop (at0)
open RuntimeStop (hsTypes)
/-- The client's first flight meets `ConnectionOk` for any server policy,
clock, transport and send-side AEAD (none of them is read before the
ServerHello). -/
theorem clientFirstFlight_ok (serverFor : Bool → ServerPolicy) (ages : Nat → Nat)
    (transportContinues : Bool) (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes)
    (iv : TrafficKey → Bytes) :
    ConnectionOk env client serverFor ages policy true transportContinues rc encrypt iv []
      [helloSent] [helloEvent] clientTrace gen validation schedule none := by
  refine ⟨?_, rfl, fun f h => by simp at h, clientTrace_stopOk transportContinues⟩
  have noEarly : ¬ HistoryEarlyOffered (receiveRunHistory [] ++ [helloEvent]) := by
    rintro ⟨ch, hch, hx⟩
    simp [receiveRunHistory, historyClientHellos, helloEvent] at hch
    subst hch; exact absurd hx (by has_ext)
  refine ⟨none, fun _ h => absurd h noEarly, fun _ => rfl, ?_, ?_, fun i f _ _ h => by simp at h,
    ?_, ?_, chainResultBound, fun _ _ _ h => h.elim, ?_, ?_⟩
  · refine ⟨rfl, helloContent, [helloEvent.message], false, ⟨by simp, fun h => absurd h.2 noEarly⟩,
      hello_records encrypt iv, (fun _ h => by cases h), (fun h => by cases h),
      (fun i x h => by simp at h), ?_, (fun i f h => by simp at h)⟩
    show SentSegmentOk true false [helloSent] helloContent 0 [] [] [helloSent] [helloEvent]
    have noHeard : ∀ e ∈ ([] ++ [helloEvent] : List HandshakeEvent), e.fromServer = false := by
      simp [helloEvent]
    refine ⟨by simp [helloEvent], ?_, ?_, ?_, ⟨[], ?_⟩⟩
    · intro j key wire h
      rcases j with _ | j <;> simp [helloSent] at h
    · intro n hn
      simp at hn; subst hn; trivial
    · intro _ j key kind wire h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨sh, hsh, _⟩; simp [historyServerHellos, helloEvent] at hsh
      · rintro ⟨sh, hsh, _⟩; simp [historyServerHellos, helloEvent] at hsh
      · rintro _ _ ⟨ee, hee, _⟩; simp [helloEvent] at hee
      · rintro ⟨v, hv⟩; simp [helloEvent] at hv
    · refine ⟨by simp [historyMessages, helloMessage_syn], ?_, ?_⟩
      · simp [historyMessages, helloBytes, helloContent]
      · rintro ⟨m, rest, _, h⟩
        exact Wire.handshakeG_ne_nil m (List.append_eq_nil_iff.1 h.symm).1
  · refine ⟨fun ⟨content, wire, h⟩ => ?_, fun ⟨f, h, _⟩ => by simp at h⟩
    simp [helloSent, sentRecordsThrough] at h
  · intro j e h
    rcases j with _ | j <;> simp at h
    subst h
    simp only [receiveRunHistory, List.flatMap_nil, List.take_zero, List.append_nil]
    refine ⟨⟨{}, afterHello, .start, .clientHello {} hello false rfl (by simp [hello_noPost])⟩, ?_⟩
    refine ⟨⟨rfl, rfl, fun i o h => by simp [client] at h⟩, ?_⟩
    exact hello_ok
  · intro k v h
    rcases k with _ | k <;>
      simp [sentRandomValues, sentRandomValues.go, randomFields, receiveRunHistory, helloEvent] at h
    subst h; rfl
  · intro _ c hc
    simp [receiveRunHistory, helloEvent] at hc
  · have noSh : historyServerHellos (receiveRunHistory [] ++ [helloEvent]) = [] := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro _ _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ _ _ h; cases h
    · intro sh hsh; rw [noSh] at hsh; cases hsh
    · intro sh _ _ hsh; rw [noSh] at hsh; cases hsh

/-- The rejecting server meets `ConnectionOk` for any client policy, server
policy, clock, transport and send-side AEAD. -/
theorem rejectingServer_ok (client : ClientPolicy) (serverFor : Bool → ServerPolicy)
    (ages : Nat → Nat) (transportContinues : Bool)
    (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes) :
    ConnectionOk serverEnv client serverFor ages policy false transportContinues rc encrypt iv
      [rejectFrame] [alertSent] [] rejectTrace gen validation schedule none := by
  have unexpectedError : Alert.IsError unexpected.description := by
    simp [unexpected, Alert.IsError, Alert.IsClosure, Alert.unexpectedMessage, Alert.closeNotify,
      Alert.userCanceled]
  refine ⟨?_, rfl, fun _ _ _ => ⟨at0 (.sendAlert unexpected), by simp [rejectTrace],
    unexpectedError⟩, ?_⟩
  · have noMsgs : receiveRunHistory [rejectFrame] ++ [] = [] := rfl
    refine ⟨none, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, serverChainResultBound, ?_, ?_, ?_⟩
    · intro h; cases h
    · have sent : sentRecordsThrough [rejectFrame] [rejectFrame].length ++ [alertSent] =
          [alertSent] := rfl
      have readKey0 : runReadKey [rejectFrame] 0 false = .plaintext := by
        simp [runReadKey, frameHistory, HistoryFinished, historyClientHellos, rejectFrame]
      refine ⟨rfl, fun _ => alertG.enc unexpected, [], false, by simp, ?_,
        (fun _ h => by cases h), ?_, ?_, ?_, ?_⟩
      · rw [sent]
        refine ⟨⟨by simp, ?_, fun i hi => by simp at hi, ?_, ?_, fun i m h => by simp at h⟩, ?_⟩
        · simp [alertBytes]
        · intro j key ms wire h
          rcases j with _ | j <;> simp [alertSent] at h
        · intro j key c wire h _
          rcases j with _ | j <;> simp [alertSent] at h
          exact ⟨0, le_refl _, by simp [handshakeOffset, alertBytes]⟩
        · intro j key c wire h
          rcases j with _ | j <;> simp [alertSent] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨?_, fun _ => ⟨unexpected, ⟨trivial, rfl⟩, fun _ => rfl, .inr rfl⟩, fun _ => ?_,
            fun h => absurd rfl h⟩
          · refine .inr (.inl ⟨?_, rfl, .inl ⟨?_, rfl⟩⟩)
            · rintro ⟨i, e, hi, _⟩; omega
            · rintro ⟨i, e, hi, _⟩; omega
          · refine ⟨alertRecord, false, ⟨by show (2 : Nat) < 2 ^ 16; decide, rfl⟩, rfl, rfl, by simp, ?_⟩
            exact ⟨by unfold ContentType.Defined; decide, .inl rfl, by decide, by decide,
              fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩
      · intro _ ch _ h; simp [receiveRunHistory, rejectFrame, historyClientHellos] at h
      · intro i x h
        rcases i with _ | i <;> simp [rejectFrame] at h
        subst h
        refine ⟨readKey0.symm, rfl, ?_⟩
        simp [firstCtx, RecordCtx.readProtected]
      · rw [sent]
        refine ⟨by simp, ?_, ?_, (fun h => by cases h), ⟨[], ?_⟩⟩
        · intro j key wire h
          rcases j with _ | j <;> simp [alertSent] at h
        · intro n hn; simp at hn; subst hn; trivial
        · refine ⟨by simp [rejectSentMessages, historyMessages], ?_, ?_⟩
          · simp [alertBytes, rejectSentMessages, historyMessages]
          · rintro ⟨m, rest, _, h⟩
            exact Wire.handshakeG_ne_nil m (List.append_eq_nil_iff.1 h.symm).1
      · intro i f h
        rcases i with _ | i <;> simp at h
        subst h
        rw [sent]
        refine ⟨?_, ⟨_, .start⟩, ?_, ?_, fun j e h => by simp [rejectFrame] at h, ?_⟩
        · refine ⟨readKey0.symm, ?_, ?_, ?_, ?_, ?_⟩
          · simp [rejectFrame, firstCtx, frameHistory, historyClientHellos]
          · simp [rejectFrame, firstCtx, policy]
          · simp [rejectFrame, firstCtx, framePending]
          · simp [rejectFrame, firstCtx, HistoryEarlyOffered, frameHistory, historyClientHellos]
          · simp [rejectFrame, firstCtx, HistoryEarlyOffered, frameHistory, historyClientHellos]
        · refine ⟨by simp [rejectFrame], ?_, ?_, (fun h => by cases h), ⟨[], ?_⟩⟩
          · intro j key wire h; simp [rejectFrame] at h
          · intro n hn; simp [rejectFrame] at hn
          · refine ⟨by simp only [rejectSentMessages]; simp [rejectFrame, historyMessages], ?_, ?_⟩
            · simp only [rejectSentMessages, alertBytes]; simp [rejectFrame, historyMessages]
            · rintro ⟨m, rest, _, h⟩
              exact Wire.handshakeG_ne_nil m (List.append_eq_nil_iff.1 h.symm).1
        · refine ⟨unexpectedError, .inr ⟨strayCcs, ⟨by show (1 : Nat) < 2 ^ 16; decide, rfl⟩, .must, ?_⟩⟩
          exact .ccsOutsideWindow rfl rfl rfl
        · refine ⟨rfl, rfl, rfl, ?_⟩
          intro ev hev key c wire he
          simp at hev; subst hev; simp [alertSent] at he; exact he.2.1.symm
    · refine ⟨?_, ?_⟩
      · rintro ⟨content, wire, h⟩
        simp [alertSent, sentRecordsThrough, rejectFrame] at h
      · rintro ⟨f, h, hk⟩
        simp at h; subst h; simp [rejectFrame, firstCtx] at hk
    · intro i f j e h he
      rcases i with _ | i <;> simp at h
      subst h; simp [rejectFrame] at he
    · intro _ _ h; simp at h
    · intro k v h; rw [noMsgs] at h; simp [sentRandomValues, sentRandomValues.go] at h
    · intro h; cases h
    · intro h; cases h
    · rw [noMsgs]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _ _; rfl
      · intro h; cases h
      · intro _ _ h; cases h
      · intro _ _ _ _ h; cases h
      · intro sh hsh; cases hsh
      · intro sh _ _ hsh; cases hsh
  · refine ⟨⟨?_, ⟨_, .start⟩, false, none, by simp [rejectTrace, at0, runtimeHistory,
      historyClientHellos], fun _ => rfl, by simp, ?_⟩, fun ⟨open_, _⟩ =>
        open_ (at0 .closeWrite) (by simp [rejectTrace]) rfl⟩
    · intro i step h
      rcases i with _ | _ | i <;> simp [rejectTrace] at h <;> subst h <;>
        simp [at0, RuntimeEvent.Fails, rejectTrace, unexpectedError]
    · show TraceOk false none [.sendAlert unexpected, .closeWrite]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j a hij hi _ e hj
        idx i <;> simp at hi
        idx j <;> simp at hj
        · omega
        · exact hj.symm
      · intro i j a _ hi; idx i <;> simp at hi
      · intro i j a _ hi hc; idx i <;> simp at hi
        subst hi; exact absurd hc (by decide)
      · intro j hj
        idx j <;> simp at hj
        exact .inr ⟨0, unexpected, by omega, .inl ⟨rfl, .inr unexpectedError⟩⟩
      · intro i j _ hi; idx i <;> simp at hi
      · intro i j r a _ hi; idx i <;> simp at hi
      · intro j r hj; idx j <;> simp at hj
      · intro i a hi
        idx i <;> simp at hi
        subst hi
        exact ⟨fun _ => rfl, .inr rfl⟩
      · intro j len hj; idx j <;> simp at hj
      · intro m hm; cases hm
      · intro j r hj; idx j <;> simp at hj
      · intro i j _ hi; idx i <;> simp at hi
      · intro i t r hi; idx i <;> simp at hi
      · intro i hi; idx i <;> simp at hi

end ConnectionWitness
end Tls

end
