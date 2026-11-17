import TlsRecordRefinement

/-!
Handshake bytes consumed by the actual record-processing relation match
the protocol grammar. The remaining fragment is the exact suffix. Parser
soundness is an explicit obligation on the fixed wire codec; input bytes
are unrestricted. This does not prove parser completeness or its runtime.
-/

namespace TlsEngine

noncomputable section

theorem CodecFraming.message {w : Codec} (framing : CodecFraming w)
    {bytes rest : Bytes} {m : Body} (decoded : w.decode bytes = .message m rest) :
    Tls.handshakeG.Parses (w.encode m) ⟨m.msgType, m.enc⟩ ∧
      bytes = w.encode m ++ rest ∧ m.enc.length < 2 ^ 24 := by
  obtain ⟨same, valid⟩ := framing.1 bytes m rest decoded
  exact ⟨⟨valid.2, rfl⟩, same, valid.2⟩

theorem Codec.encode_length (w : Codec) (m : Body) :
    (w.encode m).length = 4 + m.enc.length := by
  simp [Codec.encode, Tls.handshakeG, Tls.u8, Tls.be]
  omega

/-- The actual accepted message has the protocol's body grammar at the
negotiated hash. Finished's size comes from the receive check, rather than
from guessing a hash in the context-free parser. -/
theorem ReceiveHandshake.body_parses {w : Codec} {k : Crypto} {cfg : Config}
    (framing : CodecFraming w) {c d : State} {bytes rest : Bytes} {m : Body}
    {effects : List Effect} (decoded : w.decode bytes = .message m rest)
    (received : ReceiveHandshake w k cfg c m rest d effects) :
    Tls.BodyParses c.hash m.msgType m.enc m := by
  have valid := (framing.1 bytes m rest decoded).2.1
  cases received with
  | accept phase order checked boundary =>
    refine ⟨rfl, ?_, rfl⟩
    cases m
    case finished verifyData =>
      have length := checked (verifyData.length = c.hash.length, 50)
        (by simp [handshakeChecks, messageChecks])
      simpa [Tls.Body.syn, Tls.finishedG] using length
    case endOfEarlyData => trivial
    all_goals cases c.hash <;> simpa [Tls.Body.syn] using valid

theorem Abort.failed {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {alert : UInt8} {effects : List Effect}
    (aborted : Abort w k cfg c alert d effects) : d.failed = true := by
  cases aborted <;> rfl

/-- Every actually accepted ServerHello or HelloRetryRequest installs the
hash assigned to its cipher-suite identifier by the protocol. -/
theorem ReceiveHandshake.suite_hash {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {hello : ServerHello}
    {rest : Bytes} {effects : List Effect}
    (received : ReceiveHandshake w k cfg c (.serverHello hello) rest d effects) :
    Tls.suiteHash hello.cipherSuite = some d.hash := by
  cases received with
  | accept phase order checked boundary =>
    have known := checked ((k.suite hello.cipherSuite).isSome, 47)
      (by simp [handshakeChecks, messageChecks, commonHelloChecks])
    cases found : k.suite hello.cipherSuite with
    | none => simp [found] at known
    | some info =>
      have assigned := supported.recordServices.suiteHash _ info found
      have applied : (applyMessage w k cfg c cfg.side.peer (.serverHello hello)).hash = info.hash := by
        simp only [applyMessage]
        split
        · simp only [found, Option.map_some, Option.getD_some]
        · simp only [installHandshake, found]
      have installed : (commitMessage w k cfg c cfg.side.peer (.serverHello hello) phase).hash =
          info.hash := by
        simp only [commitMessage, Bool.false_eq_true, or_false]
        split <;> exact applied
      rw [installed]
      exact assigned

/-- The binder prefix is the protocol's truncation of the exact encoded
hello, using the same decoded PSK list that the handshake checks inspect. -/
theorem Codec.truncateHello_exact (w : Codec) (hello : ClientHello) (offered : OfferedPsks)
    (parsed : ExtIs w hello.exts 41 (.offeredPsks offered)) :
    w.truncateHello hello = Tls.truncateClientHello (w.encode (.clientHello hello)) offered.binders := by
  obtain ⟨bytes, present, decoded⟩ := parsed
  change w.extension .ch 41 bytes = some (.offeredPsks offered) at decoded
  simp [Codec.truncateHello, present, decoded]

/-- Binder hashing after a retry uses the synthetic ClientHello1 digest,
the complete retry message and the exact truncated second ClientHello. -/
theorem binderTranscript_retry (w : Codec) (k : Crypto) (hash : HashAlg)
    (c : State) (hello first : ClientHello) (retry : ServerHello) (offered : OfferedPsks)
    (firstHello : c.firstHello = some first) (retried : c.retry = some retry)
    (parsed : ExtIs w hello.exts 41 (.offeredPsks offered)) :
    binderTranscript w k hash c hello =
      Tls.messageHash (k.hash hash (w.encode (.clientHello first))) ++
        w.encode (.serverHello retry) ++
        Tls.truncateClientHello (w.encode (.clientHello hello)) offered.binders := by
  simp only [binderTranscript, firstHello, retried, Codec.truncateHello_exact w hello offered parsed]

theorem binderTranscript_initial (w : Codec) (k : Crypto) (hash : HashAlg)
    (c : State) (hello : ClientHello) (offered : OfferedPsks)
    (first : c.firstHello = none) (parsed : ExtIs w hello.exts 41 (.offeredPsks offered)) :
    binderTranscript w k hash c hello =
      Tls.truncateClientHello (w.encode (.clientHello hello)) offered.binders := by
  simp [binderTranscript, first, Codec.truncateHello_exact w hello offered parsed]

/-- A nonfatal consume partitions exactly its input, in order, into
accepted handshake encodings and the retained fragment. Its message count
is bounded by the four-byte headers in that same input. This counts
protocol messages, not primitive instructions or cryptographic work. -/
theorem Consume.partition {w : Codec} {k : Crypto} {cfg : Config}
    (framing : CodecFraming w) {c d : State} {bytes : Bytes} {effects : List Effect}
    (consumed : Consume w k cfg c bytes d effects) (live : d.failed = false) :
    ∃ messages : List Body,
      bytes = messages.flatMap w.encode ++ d.incomingFragment ∧
      (∀ m ∈ messages, w.encodable m) ∧
      4 * messages.length + d.incomingFragment.length ≤ bytes.length ∧
      d.incomingFragment.length < 4 + 2 ^ 24 := by
  induction consumed with
  | empty => exact ⟨[], rfl, by simp, by simp, by simp⟩
  | «prefix» c bytes nonempty incomplete =>
    exact ⟨[], rfl, by simp, by simp, framing.2 bytes incomplete⟩
  | message c d e bytes rest m first tail decoded received consumed ih =>
    obtain ⟨messages, same, validMessages, count, bound⟩ := ih live
    obtain ⟨encoded, valid⟩ := framing.1 bytes m rest decoded
    refine ⟨m :: messages, ?_, ?_, ?_, bound⟩
    · rw [encoded, same]
      simp [List.append_assoc]
    · intro body member
      rcases List.mem_cons.mp member with rfl | member
      · exact valid
      · exact validMessages body member
    · have length := Codec.encode_length w m
      rw [encoded, List.length_append]
      simp only [List.length_cons]
      omega
  | malformed c d bytes effects decoded aborted
  | unknown c d bytes effects decoded aborted
  | rejected c d bytes rest m alert effects decoded fault aborted
  | boundary c d bytes rest m effects decoded boundary restNonempty aborted
  | optional c d bytes rest m alert effects decoded fault aborted =>
    have failed := aborted.failed
    simp [live] at failed

#print axioms CodecFraming.message
#print axioms ReceiveHandshake.body_parses
#print axioms ReceiveHandshake.suite_hash
#print axioms binderTranscript_retry
#print axioms binderTranscript_initial
#print axioms Consume.partition

/-- Merely shortening the input did not rule out substituting an entire
invented Finished message for four unrelated bytes. The exact contract
rejects this parser even though it meets the former progress bound. -/
private def substitutedCodec : Codec :=
  { HandshakeExample.codec with decode := fun bytes =>
      if 4 ≤ bytes.length then .message (.finished (List.replicate 32 0)) []
      else .incomplete }

example :
    (∀ bytes m rest, substitutedCodec.decode bytes = .message m rest →
      rest.length + 4 ≤ bytes.length) ∧ ¬ CodecFraming substitutedCodec := by
  constructor
  · intro bytes m rest decoded
    simp only [substitutedCodec] at decoded
    split at decoded
    · rename_i enough
      injection decoded with _ empty
      subst empty
      exact enough
    · contradiction
  · intro framing
    have same := (framing.1 [0, 0, 0, 0] (.finished (List.replicate 32 0)) [] (by decide)).1
    have lengths := congrArg List.length same
    rw [List.length_append, Codec.encode_length] at lengths
    simp [Tls.Body.enc] at lengths

/-- AES-256-GCM's registered identifier cannot silently use the SHA-256
metadata of AES-128-GCM, even in a symbolic crypto fixture. -/
example : ¬ RecordServicesOk HandshakeExample.codec
    { HandshakeExample.crypto with suite := fun _ => some HandshakeExample.info } := by
  intro services
  have assigned := services.suiteHash 0x1302 HandshakeExample.info rfl
  have different : Tls.suiteHash 0x1302 ≠ some HandshakeExample.info.hash := by decide
  exact different assigned

private def binderOffer : OfferedPsks :=
  ⟨[⟨[1], 0⟩], [List.replicate 32 7]⟩

private def binderHello : ClientHello :=
  { HandshakeExample.clientHello with
    extensions := some (HandshakeExample.clientHello.exts ++ [⟨41, Tls.offeredPsksG.enc binderOffer⟩]) }

private def binderCodec : Codec :=
  { HandshakeExample.codec with
    extension := fun place kind bytes =>
      if place = .ch ∧ kind = 41 ∧ bytes = Tls.offeredPsksG.enc binderOffer then
        some (.offeredPsks binderOffer)
      else HandshakeExample.extension place kind bytes }

/-- A real PSK extension loses only its 35-byte binder vector. The four
handshake header bytes retain the original, untruncated body length. -/
example : ExtIs binderCodec binderHello.exts 41 (.offeredPsks binderOffer) ∧
    (binderCodec.truncateHello binderHello).length + 35 =
      (binderCodec.encode (.clientHello binderHello)).length ∧
    (binderCodec.truncateHello binderHello).take 4 =
      (binderCodec.encode (.clientHello binderHello)).take 4 := by
  refine ⟨⟨Tls.offeredPsksG.enc binderOffer, ?_, ?_⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end

end TlsEngine
