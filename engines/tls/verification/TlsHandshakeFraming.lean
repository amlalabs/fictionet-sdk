import TlsRecordRefinement

/-!
Handshake bytes consumed by the actual record-processing relation match
the protocol grammar. The remaining fragment is the exact suffix. Parser
soundness is an explicit obligation on the fixed wire codec; input bytes
are unrestricted. This does not prove parser completeness or its runtime.
-/

namespace TlsEngine

noncomputable section

theorem Supported.extensions {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) : CodecExtensions w :=
  supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

def Place.protocol : Place → Tls.MsgKind
  | .ch => .ch
  | .sh => .sh
  | .hrr => .hrr
  | .ee => .ee
  | .cr => .cr
  | .cert => .ct
  | .ticket => .nst

theorem ExtValue.protocol_valid {place : Place} {kind : UInt16} {bytes : Bytes} {value : ExtValue}
    (parsed : ExtValue.Parses place kind bytes value) : Tls.ExtBodyValid place.protocol kind bytes := by
  have valid {A : Type} {grammar : Tls.Grammar A} {value : A}
      (h : grammar.Parses bytes value) : grammar.Valid bytes := ⟨value, h⟩
  cases value <;> cases place
  all_goals
    dsimp only [ExtValue.Parses, Place.protocol, Tls.ExtBodyValid,
      Tls.ExtType.clientCertificateType, Tls.ExtType.serverCertificateType,
      Tls.ExtType.serverName, Tls.ExtType.statusRequest, Tls.ExtType.supportedGroups,
      Tls.ExtType.signatureAlgorithms, Tls.ExtType.signatureAlgorithmsCert,
      Tls.ExtType.alpn, Tls.ExtType.signedCertificateTimestamp, Tls.ExtType.padding,
      Tls.ExtType.keyShare, Tls.ExtType.preSharedKey, Tls.ExtType.pskKeyExchangeModes,
      Tls.ExtType.earlyData, Tls.ExtType.cookie, Tls.ExtType.supportedVersions,
      Tls.ExtType.certificateAuthorities, Tls.ExtType.oidFilters, Tls.ExtType.postHandshakeAuth] at *
    aesop (add safe apply valid)

/-- ExtIs inspects values decoded from the exact extension bytes found in
the message; the fixed decoder cannot invent a different list or payload. -/
theorem ExtIs.parses {w : Codec} (codec : CodecExtensions w)
    {es : List Extension} {kind : UInt16} {value : ExtValue}
    (known : interpreted kind = true) (parsed : ExtIs w es kind value) :
    ∃ bytes, findExt es kind = some bytes ∧ ExtValue.Parses (payloadPlace kind value) kind bytes value := by
  obtain ⟨bytes, found, decoded⟩ := parsed
  exact ⟨bytes, found, codec.sound _ _ _ _ known decoded⟩

/-- Every interpreted extension passing the actual extension checks has
the right typed payload and the same value in ExtIs's canonical context. -/
theorem extChecks_decoded {w : Codec} (codec : CodecExtensions w)
    {place : Place} {es : List Extension} {sent : Option (List Extension)} {cookie : Bool}
    (checked : Good (extChecks w place es sent cookie)) {e : Extension}
    (member : e ∈ es) (known : interpreted e.etype = true) :
    ∃ value, w.extension place e.etype e.data = some value ∧
      ExtValue.Parses place e.etype e.data value ∧
      w.extension (payloadPlace e.etype value) e.etype e.data = some value := by
  have decoded := checked
    ((∀ e ∈ es, interpreted e.etype = true → (w.extension place e.etype e.data).isSome), 50)
    (by simp [extChecks])
  have present := decoded e member known
  cases found : w.extension place e.etype e.data with
  | none => simp [found] at present
  | some value => exact ⟨value, rfl, codec.sound _ _ _ _ known found, codec.context _ _ _ _ known found⟩

theorem findExt_member {es : List Extension} {kind : UInt16} {bytes : Bytes}
    (found : findExt es kind = some bytes) : (⟨kind, bytes⟩ : Extension) ∈ es := by
  unfold findExt at found
  cases selected : es.find? (fun e => e.etype == kind) with
  | none => simp [selected] at found
  | some e =>
    have member := List.mem_of_find?_eq_some selected
    have kindEq : e.etype = kind := by simpa using List.find?_some selected
    simp only [selected, Option.map_some, Option.some.injEq] at found
    cases e
    simp_all

theorem extChecks_found {w : Codec} (codec : CodecExtensions w)
    {place : Place} {es : List Extension} {sent : Option (List Extension)} {cookie : Bool}
    (checked : Good (extChecks w place es sent cookie)) {kind : UInt16} {bytes : Bytes}
    (known : interpreted kind = true) (found : findExt es kind = some bytes) :
    ∃ value, ExtValue.Parses place kind bytes value ∧ ExtIs w es kind value := by
  obtain ⟨value, _, parsed, canonical⟩ := extChecks_decoded codec checked (findExt_member found) known
  exact ⟨value, parsed, bytes, found, canonical⟩

theorem extChecks_protocol {w : Codec} (codec : CodecExtensions w)
    {place : Place} {es : List Extension} {sent : Option (List Extension)} {cookie : Bool}
    (checked : Good (extChecks w place es sent cookie)) {e : Extension}
    (member : e ∈ es) (known : interpreted e.etype = true) :
    Tls.ExtBodyValid place.protocol e.etype e.data := by
  obtain ⟨_, _, parsed, _⟩ := extChecks_decoded codec checked member known
  exact ExtValue.protocol_valid parsed

theorem handshakeChecks_padding {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {sender : Side} {hello : ClientHello}
    (checked : Good (handshakeChecks w k cfg c sender (.clientHello hello)))
    {e : Extension} (member : e ∈ hello.exts) (padding : e.etype = 21) : Tls.PaddingBody e.data := by
  have valid := checked ((∀ e ∈ hello.exts, e.etype = 21 → Tls.PaddingBody e.data), 47)
    (by simp [handshakeChecks, messageChecks, helloChecks])
  exact valid e member padding

/-- A syntactically accepted padding extension with a nonzero byte is a
semantic illegal_parameter, including in the first ClientHello. -/
theorem hello_padding_fault {w : Codec} {hello : ClientHello}
    (extensions : Good (extChecks w .ch hello.exts)) {e : Extension}
    (member : e ∈ hello.exts) (padding : e.etype = 21) (nonzero : ¬ Tls.PaddingBody e.data) :
    fault (helloChecks w hello) = some 47 := by
  have invalid : ¬ (∀ e ∈ hello.exts, e.etype = 21 → Tls.PaddingBody e.data) :=
    fun valid => nonzero (valid e member padding)
  unfold helloChecks
  rw [fault_append_good extensions]
  simp [fault, invalid]

theorem handshake_padding_fault {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {sender : Side} {hello : ClientHello} {phase : Phase}
    (order : nextPhase w c sender (.clientHello hello) = some phase)
    (extensions : Good (extChecks w .ch hello.exts)) {e : Extension}
    (member : e ∈ hello.exts) (padding : e.etype = 21) (nonzero : ¬ Tls.PaddingBody e.data) :
    fault (handshakeChecks w k cfg c sender (.clientHello hello)) = some 47 := by
  unfold handshakeChecks
  rw [fault_append_good (by simp [Good, order])]
  simp only [messageChecks]
  exact fault_append_some (hello_padding_fault extensions member padding nonzero) _

theorem Consume.padding_rejected {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes frame rest : Bytes} {hello : ClientHello} {phase : Phase}
    {effects : List Effect} (framed : Frame bytes frame rest)
    (decoded : w.decode frame = .message (.clientHello hello) [])
    (order : nextPhase w c cfg.side.peer (.clientHello hello) = some phase)
    (extensions : Good (extChecks w .ch hello.exts)) {e : Extension}
    (member : e ∈ hello.exts) (padding : e.etype = 21) (nonzero : ¬ Tls.PaddingBody e.data)
    (aborted : Abort w k cfg c 47 d effects) : Consume w k cfg c bytes d effects frame.length :=
  .rejected c d bytes frame rest (.clientHello hello) 47 effects framed decoded
    (handshake_padding_fault order extensions member padding nonzero) aborted

theorem ReceiveHandshake.padding {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {hello : ClientHello} {rest : Bytes} {effects : List Effect}
    (received : ReceiveHandshake w k cfg c (.clientHello hello) rest d effects)
    {e : Extension} (member : e ∈ hello.exts) (padding : e.etype = 21) : Tls.PaddingBody e.data := by
  cases received with
  | accept phase order checked boundary => exact handshakeChecks_padding checked member padding

theorem LocalFlight.padding {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {messages : List Body} {effects : List Effect}
    (flight : LocalFlight w k cfg c messages d effects)
    {hello : ClientHello} (present : .clientHello hello ∈ messages)
    {e : Extension} (member : e ∈ hello.exts) (padding : e.etype = 21) : Tls.PaddingBody e.data := by
  induction flight with
  | last c message phase order checked sent encodable =>
    have same := List.mem_singleton.mp present
    cases same
    exact handshakeChecks_padding checked member padding
  | more c d message rest phase effects boundary order checked sent encodable following ih =>
    rcases List.mem_cons.mp present with same | remaining
    · cases same
      exact handshakeChecks_padding checked member padding
    · exact ih remaining

theorem Step.send_padding {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {hello : ClientHello} {effects : List Effect}
    (sent : Step w k cfg c (.send (.clientHello hello)) d effects)
    {e : Extension} (member : e ∈ hello.exts) (padding : e.etype = 21) : Tls.PaddingBody e.data := by
  cases sent
  exact handshakeChecks_padding (w := w) (k := k) (cfg := cfg) (c := c)
    (sender := cfg.side) (by assumption) member padding

theorem ReceiveHandshake.client_extensions {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {hello : ClientHello} {rest : Bytes}
    {effects : List Effect} (received : ReceiveHandshake w k cfg c (.clientHello hello) rest d effects)
    {e : Extension} (member : e ∈ hello.exts) (known : interpreted e.etype = true) :
    Tls.ExtBodyValid .ch e.etype e.data := by
  cases received with
  | accept phase order checked boundary =>
    apply extChecks_protocol supported.extensions (place := .ch) (sent := none) (cookie := false) _ member known
    intro check membership
    apply checked check
    simp only [handshakeChecks, messageChecks, helloChecks, List.mem_append]
    exact Or.inr (Or.inl (Or.inl membership))

/-- A received ALPN selection is exactly one name from the actual offered
list. The engine's universal negotiation check cannot be satisfied by a
decoder returning an unrelated constructor or refusing the other context. -/
theorem ReceiveHandshake.alpn {w : Codec} {k : Crypto} {cfg : Config}
    (supported : Supported w k cfg) {c d : State} {es : List Extension} {rest bytes : Bytes}
    {effects : List Effect} (received : ReceiveHandshake w k cfg c (.encryptedExtensions es) rest d effects)
    (found : findExt es 16 = some bytes) :
    ∃ protocol offered offeredBytes,
      Tls.protocolNameListG.Parses bytes [protocol] ∧ protocol ∈ offered ∧
      findExt (helloOf c).exts 16 = some offeredBytes ∧
      Tls.protocolNameListG.Parses offeredBytes offered := by
  cases received with
  | accept phase order checked boundary =>
    have extensions : Good (extChecks w .ee es (some (helloOf c).exts)) := by
      intro check membership
      apply checked check
      simp only [handshakeChecks, messageChecks, eeChecks, List.mem_append]
      exact Or.inr (Or.inl membership)
    obtain ⟨value, parsed, named⟩ := extChecks_found supported.extensions extensions (by decide) found
    cases value <;> simp only [ExtValue.Parses] at parsed
    all_goals try { simp at parsed }
    rename_i names
    have offeredCheck := checked
      ((∀ ns, ExtIs w es 16 (.protocols ns) → ∃ n offeredNames,
        ns = [n] ∧ ExtIs w (helloOf c).exts 16 (.protocols offeredNames) ∧ n ∈ offeredNames), 47)
      (by simp [handshakeChecks, messageChecks, eeChecks])
    obtain ⟨protocol, offered, rfl, offeredValue, member⟩ := offeredCheck names named
    obtain ⟨offeredBytes, offeredFound, offeredParsed⟩ := offeredValue.parses supported.extensions (by decide)
    exact ⟨protocol, offered, offeredBytes, parsed.2.2, member, offeredFound, offeredParsed.2.2⟩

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
    (framing : CodecFraming w) {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat}
    (consumed : Consume w k cfg c bytes d effects work) (live : d.failed = false) :
    ∃ messages : List Body,
      bytes = messages.flatMap w.encode ++ d.incomingFragment ∧
      (∀ m ∈ messages, w.encodable m) ∧
      4 * messages.length + d.incomingFragment.length ≤ bytes.length ∧
      d.incomingFragment.length < 4 + 2 ^ 24 ∧
      work = (messages.flatMap w.encode).length := by
  induction consumed with
  | empty => exact ⟨[], rfl, by simp, by simp, by simp, rfl⟩
  | «prefix» c bytes nonempty incomplete =>
    exact ⟨[], rfl, by simp, by simp, incomplete.length_lt, rfl⟩
  | message c d e bytes frame rest m first tail work framed decoded received consumed ih =>
    obtain ⟨messages, same, validMessages, count, bound, spent⟩ := ih live
    obtain ⟨-, encoded⟩ := framing.whole framed decoded
    have valid := (framing.1 frame m [] decoded).2
    refine ⟨m :: messages, ?_, ?_, ?_, bound, ?_⟩
    · rw [framed.1, encoded, same]
      simp [List.append_assoc]
    · intro body member
      rcases List.mem_cons.mp member with rfl | member
      · exact valid
      · exact validMessages body member
    · have length := Codec.encode_length w m
      rw [framed.1, encoded, List.length_append]
      simp only [List.length_cons]
      omega
    · rw [spent, encoded]
      simp
  | malformed c d bytes frame rest effects framed decoded aborted
  | unknown c d bytes frame rest effects framed decoded aborted
  | rejected c d bytes frame rest m alert effects framed decoded fault aborted
  | boundary c d bytes frame rest m effects framed decoded boundary restNonempty aborted
  | optional c d bytes frame rest m alert effects framed decoded fault aborted =>
    have failed := aborted.failed
    simp [live] at failed

theorem Abort.fragment {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {alert : UInt8} {effects : List Effect}
    (aborted : Abort w k cfg c alert d effects) : d.incomingFragment = [] := by
  cases aborted <;> rfl

/-- Spec done check 5, reassembly (RFC 8446 sections 4 and 5.1). `work`
counts the octets the relation hands to the handshake decoder. Together
with the fragment it keeps, that is at most the octets it was given, and
exactly those octets while the connection lives. The kept fragment is never
decoded here, so no octet is decoded twice. -/
theorem Consume.decoder_work {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat}
    (consumed : Consume w k cfg c bytes d effects work) :
    work + d.incomingFragment.length ≤ bytes.length ∧
      (d.failed = false → work + d.incomingFragment.length = bytes.length) := by
  induction consumed with
  | empty => simp
  | «prefix» => simp
  | message c d e bytes frame rest m first tail work framed decoded received consumed ih =>
    have split := congrArg List.length framed.1
    rw [List.length_append] at split
    exact ⟨by omega, fun live => by have := ih.2 live; omega⟩
  | malformed c d bytes frame rest effects framed decoded aborted
  | unknown c d bytes frame rest effects framed decoded aborted
  | rejected c d bytes frame rest m alert effects framed decoded fault aborted
  | boundary c d bytes frame rest m effects framed decoded boundary restNonempty aborted
  | optional c d bytes frame rest m alert effects framed decoded fault aborted =>
    have split := congrArg List.length framed.1
    rw [List.length_append] at split
    rw [aborted.fragment]
    exact ⟨by simp; omega, fun live => by simp [aborted.failed] at live⟩

/-- Spec done check 5, per handshake record (RFC 8446 section 5.1).
`Deliver.handshake` is the only place the handshake decoder runs, on the
held fragment followed by the record's octets. The decoder work, plus the
fragment left afterwards, is at most the fragment held before plus the
record's octets. With the fragment length as potential, the decoder's
amortized work per record is at most the record's length. Reassembly that
re-decoded the held fragment on every record fails this bound: holding a
fragment of `n` octets and adding `r` would cost `n + r` with `n + r` left. -/
theorem Deliver.decoder_work {w : Codec} {k : Crypto} {cfg : Config}
    {c d : State} {bytes : Bytes} {effects : List Effect} {work : Nat}
    (consumed : Consume w k cfg c (c.incomingFragment ++ bytes) d effects work) :
    work + d.incomingFragment.length ≤ c.incomingFragment.length + bytes.length := by
  simpa using consumed.decoder_work.1

#print axioms CodecFraming.message
#print axioms ExtIs.parses
#print axioms extChecks_decoded
#print axioms extChecks_found
#print axioms ExtValue.protocol_valid
#print axioms ReceiveHandshake.client_extensions
#print axioms ReceiveHandshake.alpn
#print axioms hello_padding_fault
#print axioms Consume.padding_rejected
#print axioms ReceiveHandshake.padding
#print axioms LocalFlight.padding
#print axioms Step.send_padding
#print axioms ReceiveHandshake.body_parses
#print axioms ReceiveHandshake.suite_hash
#print axioms binderTranscript_retry
#print axioms binderTranscript_initial
#print axioms Consume.partition
#print axioms Consume.decoder_work
#print axioms Deliver.decoder_work
#print axioms CodecFraming.whole

/-- A Finished header declaring a 32-octet body, with 4 body octets
arrived, is held without decoding: the `prefix` case is reachable. -/
example : Incomplete [20, 0, 0, 32, 0, 0, 0, 0] := by
  intro n framed
  simp only [frameLength, Option.some.injEq] at framed
  subst framed
  decide

/-- The decoder contract of the earlier spec only bounded what the decoder
called incomplete by 4 + 2^24 octets. A decoder answering `incomplete` to
every short input met it, and would have held a whole Finished forever.
The header-first contract rejects it (RFC 8446 section 5.1). -/
example : ¬ CodecFraming { HandshakeExample.codec with decode := fun _ => .incomplete } := by
  intro framing
  apply framing.2 ([20, 0, 0, 0] : Bytes)
  · simp [frameLength]
  · rfl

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

private def paddedHello (bytes : Bytes) : ClientHello :=
  { HandshakeExample.clientHello with
    extensions := some (HandshakeExample.clientHello.exts ++ [⟨21, bytes⟩]) }

private def paddingCodec : Codec :=
  { HandshakeExample.codec with extension := fun place kind bytes =>
      if place = .ch ∧ kind = 21 then some (.opaque bytes)
      else HandshakeExample.extension place kind bytes }

private theorem padding_syntax (bytes : Bytes) : Good (extChecks paddingCodec .ch (paddedHello bytes).exts) := by
  simp +decide [Good, extChecks, extTypes, placements, interpreted, paddedHello,
    HandshakeExample.clientHello, Tls.ClientHello.exts, paddingCodec, HandshakeExample.extension]

example : fault (helloChecks paddingCodec (paddedHello [1])) = some 47 := by
  apply hello_padding_fault (padding_syntax [1]) (e := ⟨21, [1]⟩)
  · simp [paddedHello, Tls.ClientHello.exts]
  · rfl
  · simp [Tls.PaddingBody]

example : Good (helloChecks paddingCodec (paddedHello [0])) := by
  unfold helloChecks
  apply (good_append _ _).mpr
  refine ⟨padding_syntax [0], ?_⟩
  simp only [good_cons, good_nil, and_true]
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp +decide [paddedHello, HandshakeExample.clientHello, Tls.ClientHello.exts, Tls.PaddingBody]
  · simp [Has, findExt, paddedHello, HandshakeExample.clientHello, Tls.ClientHello.exts]
  · exact ⟨[0x0304], ⟨[2, 3, 4], by decide, by decide⟩, by decide⟩
  all_goals simp +decide [Has, findExt, ExtIs, paddedHello,
    HandshakeExample.clientHello, Tls.ClientHello.exts]

private def opaqueCodec : Codec :=
  { HandshakeExample.codec with extension := fun _ _ bytes => some (.opaque bytes) }

/-- Merely returning some value satisfied the old decoder contract. A
supported_groups extension must yield its actual group list, not opaque
bytes that make every group-list check vacuous. -/
example : Good (extChecks opaqueCodec .ch [⟨10, [0, 2, 0, 29]⟩]) ∧
    ¬ CodecExtensions opaqueCodec := by
  constructor
  · simp [Good, extChecks, extTypes, placements, opaqueCodec]
  · intro codec
    have parsed := codec.sound .ch 10 [0, 2, 0, 29] (.opaque [0, 2, 0, 29]) (by decide) rfl
    simp [ExtValue.Parses] at parsed

private def inventedVersions : Codec :=
  { HandshakeExample.codec with extension := fun _ _ _ => some (.versions [0x0304]) }

example : ¬ CodecExtensions inventedVersions := by
  intro codec
  have parsed := codec.sound .ch 43 [2, 3, 3] (.versions [0x0304]) (by decide) rfl
  have invalid : ¬ ExtValue.Parses .ch 43 [2, 3, 3] (.versions [0x0304]) := by
    dsimp [ExtValue.Parses, Tls.Grammar.Parses, Tls.supportedVersionsCH, Tls.u16Vec, Tls.Bound.Holds]
    decide +kernel
  exact invalid parsed

private def oneContextCodec : Codec :=
  { HandshakeExample.codec with extension := fun place kind bytes =>
      if place = .ee ∧ kind = 10 ∧ bytes = [0, 2, 0, 29] then some (.groups [29]) else none }

/-- Shared grammar contexts cannot disagree on whether the value exists:
the negotiation checks use the canonical context through ExtIs. -/
example : ¬ CodecExtensions oneContextCodec := by
  intro codec
  have same := codec.context .ee 10 [0, 2, 0, 29] (.groups [29]) (by decide) (by decide)
  contradiction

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
