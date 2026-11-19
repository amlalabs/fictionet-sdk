import TlsTicketExample

/-! # Crypto services whose record protection depends on the key

The example's `crypto` opens every record under every key
(`aeadOpen _ _ _ _ bytes := some bytes`) and derives every key as zeros, so
no run over it can show a record refused for its key. `keyedCrypto` is
`crypto` with three services changed:

- HKDF-Expand mixes the secret into the output: octet `i` is octet `i` of
  the secret XOR octet `i` of the HkdfLabel. So the client early, client
  handshake and server handshake traffic keys differ (their labels differ:
  "c e traffic", "c hs traffic", "s hs traffic").
- The AEAD appends a 28-octet tag, the 16-octet key followed by the
  12-octet nonce (each zero-padded or cut to its width), and
  opening checks it (RFC 5116 section 2.2: "the decryption operation will
  return an error" when the inputs were not the ones it was sealed with).
- Each suite expands records by those 28 octets. The tag carries the key
  and the nonce whole, so a record opens only under the key and the
  sequence it was sealed with: not under the other direction's key (the
  two handshake secrets differ only at octet 9), not at the next
  sequence, not under the other epoch's key.

The codec `earlyCodec` is `ticketCodec` with early_data (RFC 8446
section 4.2.10) in a ClientHello and an EncryptedExtensions, and it also
decodes `zeroRttHello`, EndOfEarlyData, the PSK ServerHello and the accepting
EncryptedExtensions. `earlyConfig` is the PSK server with an external PSK
that allows early data. `earlySupported` is `Supported` for all three. -/

namespace TlsEngine

namespace HandshakeExample

/-- `a` and `b` XORed octet by octet over `n` octets, each padded with
zeros. -/
def xorPad (a b : Bytes) (n : Nat) : Bytes :=
  (List.range n).map fun i => a.getD i 0 ^^^ b.getD i 0

@[simp] theorem xorPad_length (a b : Bytes) (n : Nat) : (xorPad a b n).length = n := by
  simp [xorPad]

/-- The octets a record grows by. -/
def tagLength : Nat := 28

/-- The example suite with a `tagLength`-octet tag. -/
def keyedInfo (h : Tls.HashAlg) : SuiteInfo := { info with hash := h, expansion := tagLength }

/-- The record tag: the key's first 16 octets, then the nonce's first 12. -/
def tag (key nonce : Bytes) : Bytes := xorPad key [] 16 ++ xorPad nonce [] 12

theorem tag_length (key nonce : Bytes) : (tag key nonce).length = tagLength := by
  simp [tag, tagLength]

def keyedSeal (key nonce plaintext : Bytes) : Bytes := plaintext ++ tag key nonce

/-- Opening succeeds exactly when the last `tagLength` octets are the tag of this
key and nonce. -/
def keyedOpen (key nonce ciphertext : Bytes) : Option Bytes :=
  if tagLength ≤ ciphertext.length ∧
      ciphertext.drop (ciphertext.length - tagLength) = tag key nonce then
    some (ciphertext.take (ciphertext.length - tagLength))
  else none

theorem keyedOpen_seal (key nonce plaintext : Bytes) :
    keyedOpen key nonce (keyedSeal key nonce plaintext) = some plaintext := by
  have len := tag_length key nonce
  have sub : (plaintext ++ tag key nonce).length - tagLength = plaintext.length := by
    simp [len]
  simp only [keyedOpen, keyedSeal, sub, List.drop_left, List.take_left]
  simp [len]

/-- A record sealed under one key and nonce does not open under a key and
nonce with another tag. -/
theorem keyedOpen_other {key nonce key' nonce' : Bytes} (plaintext : Bytes)
    (other : tag key nonce ≠ tag key' nonce') :
    keyedOpen key' nonce' (keyedSeal key nonce plaintext) = none := by
  have len := tag_length key nonce
  have sub : (plaintext ++ tag key nonce).length - tagLength = plaintext.length := by
    simp [len]
  simp only [keyedOpen, keyedSeal, sub, List.drop_left]
  simp [other]

noncomputable def keyedCrypto : Crypto :=
  { crypto with
    suite := fun s => (Tls.suiteHash s).map keyedInfo
    expand := fun _ secret label length => xorPad secret label length
    aeadSeal := fun _ key nonce _ plaintext => keyedSeal key nonce plaintext
    aeadOpen := fun _ key nonce _ ciphertext => keyedOpen key nonce ciphertext }

/-! ## The codec -/

/-- RFC 8446 sections 2.3 and 4.2.10: the external PSK with psk_ke, and
early_data. pre_shared_key stays last (section 4.2.11). -/
def zeroRttHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [
    ⟨43, [2, 3, 4]⟩, ⟨45, [1, 0]⟩, ⟨42, []⟩, ⟨41, offeredBytes⟩]⟩

/-- RFC 8446 section 4.2.10: the server accepts early data with an empty
early_data extension. -/
def acceptingExtensions : List Extension := [⟨42, []⟩]

def earlyExtension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .ch, 42 => if bytes = [] then some .empty else none
  | .ee, 42 => if bytes = [] then some .empty else none
  | _, _ => ticketExtension place kind bytes

def earlyMessage (bytes : Bytes) : Decode :=
  if bytes = encode (.clientHello zeroRttHello) then .message (.clientHello zeroRttHello) []
  else if bytes = encode .endOfEarlyData then .message .endOfEarlyData []
  else if bytes = encode (.serverHello pskReply) then .message (.serverHello pskReply) []
  else if bytes = encode (.encryptedExtensions acceptingExtensions) then
    .message (.encryptedExtensions acceptingExtensions) []
  else ticketMessage bytes

def earlyCodec : Codec := { ticketCodec with decode := earlyMessage, extension := earlyExtension }

theorem earlyExtension_cases {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : earlyExtension p t b = some v) :
    ((p = .ch ∨ p = .ee) ∧ t = 42 ∧ b = [] ∧ v = .empty) ∨ ticketExtension p t b = some v := by
  unfold earlyExtension at h
  split at h
  · split at h
    · cases h; exact Or.inl ⟨Or.inl rfl, rfl, by assumption, rfl⟩
    · cases h
  · split at h
    · cases h; exact Or.inl ⟨Or.inr rfl, rfl, by assumption, rfl⟩
    · cases h
  · exact Or.inr h

theorem earlyExtension_old {p : Place} {t : UInt16} {b : Bytes} {v : ExtValue}
    (h : ticketExtension p t b = some v) : earlyExtension p t b = some v := by
  unfold earlyExtension
  split
  · simp [ticketExtension, pskExtension, retryExtension, extension] at h
  · simp [ticketExtension, pskExtension, retryExtension, extension] at h
  · exact h

theorem emptyParses : Tls.emptyG.Parses [] () := by
  simp +decide [Tls.emptyG, Tls.Grammar.Parses]

theorem earlyCodec_extensions : CodecExtensions earlyCodec := by
  have old := ticketCodec_extensions
  constructor
  · intro p t b v inter dec
    rcases earlyExtension_cases dec with ⟨place, rfl, rfl, rfl⟩ | h
    · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, place⟩)), emptyParses⟩
    · exact old.sound p t b v inter h
  · intro p t b v inter dec
    rcases earlyExtension_cases dec with ⟨_, rfl, rfl, rfl⟩ | h
    · rfl
    · exact earlyExtension_old (old.context p t b v inter h)

theorem zeroRttHello_encodable : earlyCodec.encodable (.clientHello zeroRttHello) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG, Tls.listVec,
    Tls.extensionG, Tls.Bound.Holds, Tls.vec, zeroRttHello]

theorem endOfEarlyData_encodable : earlyCodec.encodable .endOfEarlyData := by
  simp +decide [Codec.encodable, Tls.Body.syn]

theorem pskReply_encodable' : earlyCodec.encodable (.serverHello pskReply) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.serverHelloG, Tls.extsG, Tls.listVec,
    Tls.extensionG, Tls.Bound.Holds, Tls.vec, pskReply]

theorem acceptingExtensions_encodable :
    earlyCodec.encodable (.encryptedExtensions acceptingExtensions) := by
  simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG, Tls.extsG,
    Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec, acceptingExtensions]

theorem earlyFraming : CodecFraming earlyCodec := by
  have old := ticketFraming
  refine ⟨fun bytes m rest decoded => ?_, fun frame len => ?_⟩
  · simp only [earlyCodec, earlyMessage] at decoded
    split_ifs at decoded with h1 h2 h3 h4
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h1, zeroRttHello_encodable⟩
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h2, endOfEarlyData_encodable⟩
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h3, pskReply_encodable'⟩
    · injection decoded with hm hr
      subst hm hr
      exact ⟨by simp only [List.append_nil]; exact h4, acceptingExtensions_encodable⟩
    · exact old.1 bytes m rest decoded
  · simp only [earlyCodec, earlyMessage]
    split_ifs
    · simp
    · simp
    · simp
    · simp
    · exact old.2 frame len

/-! ## The configuration -/

/-- The external PSK, now allowing 1024 octets of early data (RFC 8446
section 4.2.10, max_early_data_size). -/
def earlyPskEntry : Psk := { externalPsk with earlyLimit := 1024 }

/-- The PSK server with `earlyPskEntry`. -/
def earlyConfig : Config := { pskConfig with psks := [earlyPskEntry] }

theorem keyedSeal_length (key nonce plaintext : Bytes) :
    (keyedSeal key nonce plaintext).length = plaintext.length + tagLength := by
  simp [keyedSeal, tag_length]

theorem keyedSuites : ∀ s ∈ earlyConfig.suites, ∃ info, keyedCrypto.suite s = some info ∧
    8 ≤ info.nonceMax ∧ max 8 info.nonceMin ≤ info.nonceMax ∧
    info.expansion ≤ 255 ∧ handshakeRecords < info.recordLimit ∧ info.recordLimit ≤ 2 ^ 64 ∧
    ((s = 0x1301 ∨ s = 0x1302) → info.recordLimit * info.recordLimit < 2 ^ 49) := by
  intro s member
  simp only [earlyConfig, pskConfig, serverConfig, config, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals exact ⟨_, rfl, by decide, by decide, by decide, by decide, by decide, fun _ => by decide⟩

theorem keyedAead : AeadServicesOk keyedCrypto := by
  intro s info suite
  simp only [keyedCrypto] at suite
  cases h : Tls.suiteHash s with
  | none => rw [h] at suite; cases suite
  | some hash =>
    rw [h] at suite
    cases suite
    exact ⟨by simp [keyedInfo, info, tagLength], fun key nonce _ plaintext => keyedSeal_length key nonce plaintext⟩

/-- `earlyCodec`, `keyedCrypto` and `earlyConfig` meet `Supported`. Every
conjunct that does not read the changed services is the ticket example's. -/
theorem earlySupported : Supported earlyCodec keyedCrypto earlyConfig := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, a12, a13, a14, a15, a16, a17, _, _,
    a20, a21, _, a23⟩ := ticketSupported
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, keyedSuites, a12, a13, a14, a15, a16, a17,
    earlyFraming, keyedAead, a20, ⟨a21.1, a21.2, fun _ _ _ _ => xorPad_length _ _ _, a21.4,
    a21.5, ?_, ?_⟩, earlyCodec_extensions, a23⟩
  · intro s info suite
    simp only [keyedCrypto] at suite
    cases h : Tls.suiteHash s with
    | none => rw [h] at suite; cases suite
    | some hash => rw [h] at suite; cases suite; simp +decide [keyedInfo, info, Tls.AeadNonceParametersOk]
  · intro s info suite
    simp only [keyedCrypto] at suite
    cases h : Tls.suiteHash s with
    | none => rw [h] at suite; cases suite
    | some hash => rw [h] at suite; cases suite; rfl

#print axioms earlySupported

end HandshakeExample

end TlsEngine
