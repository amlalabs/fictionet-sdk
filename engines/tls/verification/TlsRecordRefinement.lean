import TlsInvariant

/-! # Record sender refinement

The wire bytes in this theorem are the actual bytes in `SendRecord`, not
an independently chosen well-formed record. The encryption function is the
same fixed AEAD and derived key used by the engine. Nonces and record syntax
come from the protocol specification.

This is the record-sending part of spec done check 2. It does not establish
the separate handshake, receive-run, or runtime-trace predicates.
-/

namespace TlsEngine

noncomputable section

theorem Supported.recordServices {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : RecordServicesOk w k :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The AEAD is fixed for the connection and the directional key. The
nonce, additional data and plaintext remain its actual arguments. -/
def recordSeal (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (kind : UInt8) (info : SuiteInfo) : Bytes → Bytes → Bytes → Bytes :=
  k.aeadSeal (trafficSuite c (recordTraffic cfg c kind))
    (keyBytes w k c (recordTraffic cfg c kind) info)

def recordIv (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (kind : UInt8) (info : SuiteInfo) : Bytes :=
  let t := recordTraffic cfg c kind
  expandLabel w k (if t.epoch = .early then c.earlyHash else c.hash)
    t.secret (text "iv") [] (Tls.ivLength info.nonceMin)

theorem recordIv_length {w : Codec} {k : Crypto} (services : RecordServicesOk w k)
    (cfg : Config) (c : State) (kind : UInt8) (info : SuiteInfo) :
    (recordIv w k cfg c kind info).length = Tls.ivLength info.nonceMin := by
  exact services.expandLength _ _ _ _

/-- Every plain or encrypted send is a record permitted by the protocol
specification, including its exact serialization and cryptographic inputs. -/
theorem SendRecord.refines {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (sent : SendRecord w k cfg c kind bytes d wire) :
    (∃ r : Tls.TLSPlaintext, Tls.tlsPlaintextG.Parses wire r ∧
      r.ctype = kind ∧ r.fragment = bytes ∧
      Tls.PlainRecordOk (decide (cfg.side = .client ∧ c.firstHello = none ∧ kind = 22)) r) ∨
    (∃ info padding r, k.suite (trafficSuite c (recordTraffic cfg c kind)) = some info ∧
      Tls.tlsCiphertextG.Parses wire r ∧
      Tls.ProtectedRecordOk (recordSeal w k cfg c kind info)
        (recordIv w k cfg c kind info) (recordTraffic cfg c kind).sequence
        bytes kind padding r info.nonceMin info.nonceMax) := by
  classical
  have services := supported.recordServices
  have aead : AeadServicesOk k :=
    supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases sent with
  | plain version epoch noApp limit versionOk content =>
    refine Or.inl ⟨⟨kind, version, bytes⟩, ?_, rfl, rfl, ?_⟩
    · exact ⟨by dsimp [Tls.tlsPlaintextG]; omega, (services.recordBytes _).symm⟩
    · rcases content with ⟨types, nonempty, alert⟩
      dsimp [Tls.PlainRecordOk]
      refine ⟨?_, ?_, limit, noApp, nonempty, alert, ?_⟩
      · change kind = 20 ∨ kind = 21 ∨ kind = 22 ∨ kind = 23
        rcases types with rfl | rfl | rfl <;> simp
      · rcases versionOk with same | ⟨client, first, handshake, legacy⟩
        · exact Or.inl same
        · exact Or.inr ⟨by simp [client, first, handshake], legacy⟩
      · intro ccs
        change kind = 20 at ccs
        rcases types with h | h | h <;> simp_all
  | encrypted padding info ciphertext suite epoch noCcs seq usage reserve
      innerLimit nonempty sealed wireLimit content =>
    refine Or.inr ⟨info, padding, ⟨23, 0x0303, ciphertext⟩, suite, ?_, ?_⟩
    · constructor
      · dsimp [Tls.tlsCiphertextG]
        omega
      · exact (services.recordBytes ⟨23, 0x0303, ciphertext⟩).symm
    · obtain ⟨expansion, length⟩ := aead _ info suite
      have encryptedLength : ciphertext.length = (inner kind bytes padding).length + info.expansion := by
        rw [sealed]
        exact length _ _ _ _
      have iv := recordIv_length services cfg c kind info
      have nonceEq : nonce w k c (recordTraffic cfg c kind) info =
          Tls.recordNonce (recordIv w k cfg c kind info) (recordTraffic cfg c kind).sequence := rfl
      have headerEq : w.header 23 0x0303 ((inner kind bytes padding).length + info.expansion) =
          Tls.additionalData ⟨23, 0x0303, ciphertext⟩ := by
        rw [services.header, ← encryptedLength]
        rfl
      dsimp [Tls.ProtectedRecordOk]
      refine ⟨rfl, rfl, ?_, innerLimit, ?_, content.2.2, seq,
        services.nonceParameters _ info suite, iv, ?_, ?_, wireLimit⟩
      · change kind = 22 ∨ kind = 21 ∨ kind = 23
        rcases content.1 with h | h | h <;> simp_all
      · intro notApp
        change kind ≠ 23 at notApp
        apply nonempty
        rcases content.1 with h | h | h <;> simp_all
      · rw [nonceEq, headerEq] at sealed
        simpa only [recordSeal, inner, Tls.innerPlaintext] using sealed
      · change ciphertext.length ≤ (inner kind bytes padding).length + 255
        omega

theorem SendRecord.wire_length {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {kind : UInt8} {bytes wire : Bytes}
    (sent : SendRecord w k cfg c kind bytes d wire) : wire.length ≤ 16645 := by
  have services := supported.recordServices
  cases sent <;>
    rw [services.recordBytes] <;>
    simp only [Tls.tlsPlaintextG, Tls.u8, Tls.u16, Tls.be, List.length_append,
      List.length_map, List.length_reverse, List.length_range, List.length_singleton] <;>
    omega

#print axioms SendRecord.refines
#print axioms SendRecord.wire_length

end

end TlsEngine
