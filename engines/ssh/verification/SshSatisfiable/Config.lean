import SshSatisfiable.Prims

/-! The configuration of the example, and its services.

`config` is a server that offers the RFC 4253 algorithms, with RSA and DSS
host keys, one account with a public key and a password, the user
authentication service before the connection service, and session and
direct TCP channels. Its `Crypto` and `Codec` compute the protocol
package's functions under `toyPrims` (`services`), and it meets
`Config.Valid` (`config_valid`). -/

namespace SshSpec.Satisfiable

open Ssh SshSpec SshSpec.Interface

/-! ## Parsing strings -/

theorem pTake_append (b rest : Bytes) : pTake b.length (b ++ rest) = .ok (b, rest) := by
  simp [pTake]

theorem pStr_encStr (b rest : Bytes) (h : b.length < 2 ^ 32) :
    pStr (encStr b ++ rest) = .ok (b, rest) := by
  have hv : (UInt32.ofNat (beVal (beNat 4 b.length))).toNat = b.length := by
    rw [beVal_beNat]
    simp only [UInt32.toNat_ofNat']
    omega
  have h4 : pTake 4 (beNat 4 b.length ++ (b ++ rest)) = .ok (beNat 4 b.length, b ++ rest) := by
    have := pTake_append (beNat 4 b.length) (b ++ rest)
    rwa [length_beNat] at this
  simp only [pStr, pU32, encStr, List.append_assoc]
  show (do let x ← pTake 4 (beNat 4 b.length ++ (b ++ rest))
           pTake (UInt32.ofNat (beVal x.1)).toNat x.2 : Except DecodeError (Bytes × Bytes)) = _
  rw [h4]
  show pTake (UInt32.ofNat (beVal (beNat 4 b.length))).toNat (b ++ rest) = _
  rw [hv, pTake_append]

theorem decodeSignature_enc (f blob : Bytes) (hf : f.length < 2 ^ 32) (hb : blob.length < 2 ^ 32) :
    decodeSignature (encSignature ⟨f, blob⟩) = .ok ⟨f, blob⟩ := by
  unfold decodeSignature encSignature
  show (do let x ← pStr (encStr f ++ encStr blob)
           let y ← pStr x.2
           let z ← pEnd y.2
           pure (Signature.mk x.1 y.1, z.2) : Except DecodeError (Signature × Bytes)).map (·.1) = _
  rw [pStr_encStr f _ hf]
  show (do let y ← pStr (encStr blob)
           let z ← pEnd y.2
           pure (Signature.mk f y.1, z.2) : Except DecodeError (Signature × Bytes)).map (·.1) = _
  have := pStr_encStr blob [] hb
  rw [List.append_nil] at this
  rw [this]
  rfl

/-! ## Host keys -/

def rsaE : Int := 65537
def rsaN : Int := 3233
def dssP : Int := 23
def dssQ : Int := 11
def dssG : Int := 4
def dssY : Int := 8

def rsaHostKey : Bytes := encRsaKey rsaE rsaN
def dssHostKey : Bytes := encDssKey dssP dssQ dssG dssY

theorem decode_rsaHostKey : decodeHostKey rsaHostKey = .ok (some (.rsa rsaE rsaN)) := by rfl
theorem decode_dssHostKey : decodeHostKey dssHostKey = .ok (some (.dss dssP dssQ dssG dssY)) := by
  rfl

def hostKeyOf (alg : Bytes) : Bytes :=
  if alg = nm "ssh-rsa" then rsaHostKey else if alg = nm "ssh-dss" then dssHostKey else []

/-- The host's signature on `h`: RFC 4253 section 6.6's format, with the
example's verification functions. -/
def signWith (alg : Bytes) (h : Bytes) : Bytes :=
  if alg = nm "ssh-rsa" then encSignature ⟨nm "ssh-rsa", toyHash 20 (encMpint rsaN ++ h)⟩
  else if alg = nm "ssh-dss" then
    encSignature ⟨nm "ssh-dss", toyHash 20 (encMpint dssY ++ h) ++ List.replicate 20 0⟩
  else []

/-! ## The configuration -/

def group1 : Bytes := nm "diffie-hellman-group1-sha1"
def group14 : Bytes := nm "diffie-hellman-group14-sha1"
def group14Sha256 : Bytes := nm "diffie-hellman-group14-sha256"

/-- The offer of every key exchange. -/
def offer : KexInit :=
  { cookie := [], kexAlgs := [group14, group1], hostKeyAlgs := [nm "ssh-rsa", nm "ssh-dss"],
    encC2S := [nm "aes128-cbc", nm "3des-cbc"], encS2C := [nm "aes128-cbc", nm "3des-cbc"],
    macC2S := [nm "hmac-sha1", nm "hmac-sha1-96"], macS2C := [nm "hmac-sha1", nm "hmac-sha1-96"],
    compC2S := [nm "none", nm "zlib"], compS2C := [nm "none", nm "zlib"],
    langC2S := [], langS2C := [], firstKexFollows := false, reserved := 0 }

def alice : Bytes := nm "alice"
def aliceKey : Bytes := encRsaKey 3 55

def aliceAccount : Account :=
  { password := some (nm "secret"), expired := false, publicKeys := [(nm "ssh-rsa", aliceKey)],
    privileged := false }

/-- A truth value for a proposition, by classical choice. -/
noncomputable def cdecide (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem cdecide_iff {p : Prop} : cdecide p = true ↔ p := @decide_eq_true_iff p (Classical.propDecidable p)

noncomputable def crypto : Crypto where
  hash alg fs := alg.run toyPrims (encodeFields fs)
  sign alg _ h := signWith alg h
  verify alg key fs sig := cdecide (AuthSigVerifies toyPrims alg key sig (encodeFields fs))
  cookie k i := toyHash 16 (UInt8.ofNat i :: UInt8.ofNat (i / 256) :: List.replicate k 0)
  fakeX11Cookie _ _ := nm "00112233445566778899aabbccddeeff"
  exponent _ i q := 1 + i % (q - 1)
  modPow b e p := b ^ e % p
  modPow_eq _ _ _ := rfl

def parseU32 (b : Bytes) : Option UInt32 :=
  if b.length = 4 then some (UInt32.ofNat (beVal b)) else none

/-- RFC 4254 section 8: each decoded mode takes five octets of the stream. -/
theorem decodeModes_length : ∀ (b : Bytes) (l : List (UInt8 × UInt32)) (e : ModesEnd),
    decodeModes b = .ok (l, e) → l.length ≤ b.length
  | [], l, e, h => by simp [decodeModes] at h
  | op :: r, l, e, h => by
    unfold decodeModes at h
    by_cases h0 : op = 0
    · simp only [h0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; simp
    by_cases h1 : 160 ≤ op
    · simp only [h0, h1, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; simp
    simp only [h0, h1, ↓reduceIte] at h
    match r, h with
    | a :: b :: c :: d :: r', h =>
      dsimp only at h
      rcases hd : decodeModes r' with err | ⟨l', e'⟩
      · rw [hd] at h; simp at h
      · rw [hd] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        have := decodeModes_length r' l' e' hd
        rw [← h.1]; simp; omega
    | [], h | [_], h | [_, _], h | [_, _, _], h => simp at h

noncomputable def codec : Codec where
  identificationBody := identBody
  identificationValid v := cdecide v.SendValid
  kexPayload k := encodeMsg (.kexinit k)
  messageSendValid m := cdecide (MaySend .server m)
  encodedSize m := (encodeMsg m).length
  sendPayloadLimit _ := 32768
  receiveDataLimit := 32755
  boundPortData := encU32
  boundPortData_length p := by simp [encU32]
  parseBoundPort := parseU32
  terminalModes b := match decodeModes b with
    | .ok (l, _) => l
    | .error _ => []
  terminalModes_length b := by
    cases h : decodeModes b with
    | error _ => simp
    | ok p => exact decodeModes_length b p.1 p.2 h
  filterDisplay b := b

def algorithms : Algorithms :=
  ⟨[group1, group14, group14Sha256], [nm "ssh-dss", nm "ssh-rsa"],
    [nm "3des-cbc", nm "aes128-cbc", nm "arcfour", nm "none"],
    [nm "hmac-sha1", nm "hmac-sha1-96", nm "none"], [nm "none", nm "zlib"]⟩

/-- The example's configuration. -/
noncomputable def config : Config where
  identification := ⟨nm "2.0", nm "toyssh", none⟩
  algorithms := algorithms
  offer _ := offer
  crypto := crypto
  connection := 0
  codec := codec
  hostKey _ alg := hostKeyOf alg
  accounts u := if u = alice then some aliceAccount else none
  serviceAvailable s := s = serviceConnection
  transportServicePermitted s := s = serviceUserauth
  plans _ _ := [[nm "publickey"], [nm "password"]]
  normalizeUser u := u
  normalizePassword p := p
  passwordAcceptable _ := true
  passwordChangeSupported := true
  hostbasedSupported := false
  hostKeyBelongs _ _ _ := false
  hostLoginAllowed _ _ _ := false
  hostAddressMatches _ := false
  hostAddressCheckPossible := false
  authAlgorithms := [nm "ssh-rsa"]
  changePrompt := nm "Choose a new password"
  supportedChannel t := match t with
    | .session | .directTcpip .. => true
    | _ => false
  authorizeOpen _ _ := true
  authorizeRequest _ _ := true
  environmentAllowed _ := false
  privilegesDropped := false
  knownTerminalMode _ := true
  signalsSupported := true
  authorizeForward _ _ _ := true
  listenerMatches _ _ := true
  portAvailable _ _ _ := true
  receiveWindow := 65536
  receiveMaxPacket := 32755
  -- One channel, one held segment, one undecided channel request and one
  -- undecided global request, so the session reaches every one of these
  -- limits (`Limits`, `RequestLimits`).
  globalLimit := 1
  requestLimit := 1
  channelLimit := 1
  bufferLimit := 1

/-! ## Services -/

theorem sign_ok (alg h : Bytes) (halg : alg ∈ signingKeyAlgs) (hk : hostKeyOf alg ≠ []) :
    SignatureVerifies toyPrims alg (hostKeyOf alg) (signWith alg h) h := by
  by_cases hr : alg = nm "ssh-rsa"
  · subst hr
    have hk' : hostKeyOf (nm "ssh-rsa") = rsaHostKey := by simp [hostKeyOf]
    have hs : signWith (nm "ssh-rsa") h =
        encSignature ⟨nm "ssh-rsa", toyHash 20 (encMpint rsaN ++ h)⟩ := by simp [signWith]
    rw [hk', hs]
    unfold SignatureVerifies
    simp only [show ¬ nm "ssh-rsa" = nm "ssh-dss" by decide, ite_false, ite_true]
    refine ⟨rsaE, rsaN, _, decode_rsaHostKey,
      decodeSignature_enc _ _ (by decide) (by simp), rfl, ?_⟩
    show (beVal (toyHash 20 (encMpint rsaN ++ h)) == beVal (toyHash 20 (encMpint rsaN ++ h))) = true
    exact beq_self_eq_true _
  · by_cases hd : alg = nm "ssh-dss"
    · subst hd
      have hk' : hostKeyOf (nm "ssh-dss") = dssHostKey := by
        simp [hostKeyOf, show ¬ nm "ssh-dss" = nm "ssh-rsa" by decide]
      have hs : signWith (nm "ssh-dss") h =
          encSignature ⟨nm "ssh-dss", toyHash 20 (encMpint dssY ++ h) ++ List.replicate 20 0⟩ := by
        simp [signWith, show ¬ nm "ssh-dss" = nm "ssh-rsa" by decide]
      rw [hk', hs]
      unfold SignatureVerifies
      simp only [ite_true]
      refine ⟨dssP, dssQ, dssG, dssY, _, decode_dssHostKey,
        decodeSignature_enc _ _ (by decide) (by simp), rfl, by simp, ?_⟩
      show (beVal ((toyHash 20 (encMpint dssY ++ h) ++ List.replicate 20 0).take 20) ==
        beVal (toyHash 20 (encMpint dssY ++ h))) = true
      rw [List.take_left' (by simp)]
      exact beq_self_eq_true _
    · exact absurd (by simp [hostKeyOf, hr, hd]) hk

theorem parseU32_encU32 (p : UInt32) : parseU32 (encU32 p) = some p := by
  unfold parseU32 encU32
  simp only [length_beNat, ite_true, beVal_beNat]
  congr 1
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat']
  have := p.toNat_lt
  omega

theorem services : ServiceObligations toyPrims config where
  hash _ _ := rfl
  sign epoch alg h halg hk := sign_ok alg h halg hk
  verify alg key fs sig := by
    show cdecide _ = true ↔ _
    exact cdecide_iff
  identificationBody _ := rfl
  identificationValid _ := cdecide_iff
  kexPayload _ := rfl
  messageSendValid _ := cdecide_iff
  encodedSize _ := rfl
  boundPortData _ := rfl
  parseBoundPort p := parseU32_encU32 p

/-! ## `Config.Valid` -/

/-- US-ASCII is UTF-8 (RFC 3629 section 4). -/
theorem validUtf8_ascii : ∀ l : Bytes, (∀ b ∈ l, b ≤ 0x7F) → validUtf8 l = true
  | [], _ => by simp [validUtf8]
  | b :: r, h => by
    unfold validUtf8
    have hb : b ≤ 0x7F := h b (by simp)
    simp only [hb, ite_true]
    exact validUtf8_ascii r (fun x hx => h x (by simp [hx]))

theorem changePrompt_utf8 : validUtf8 config.changePrompt = true :=
  validUtf8_ascii _ (by decide)

theorem config_ident_valid : config.identification.SendValid :=
  ⟨rfl, by decide, by simp [config], by decide⟩

theorem offer_kexinit_valid (cookie : Bytes) (hc : cookie.length = 16) :
    MaySend .server (.kexinit { offer with cookie, firstKexFollows := false, reserved := 0 }) := by
  refine ⟨Or.inl rfl, hc, ?_, ?_, rfl⟩
  · simp only [offer, List.mem_cons, List.not_mem_nil, or_false]
    rintro l (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  · simp [offer]

/-- RFC 4254 section 5.2: CHANNEL_DATA encodes in its data plus 9 octets,
CHANNEL_EXTENDED_DATA in its data plus 13. Whether data may be sent does not
depend on its bytes (`Msg.SendValid`), so both pieces of a cut are sendable. -/
theorem config_data_bounds : config.DataBounds := by
  refine ⟨fun peer kind bytes => ?_, fun peer kind bytes ok n _ _ => ?_⟩
  · cases kind <;> simp [config, codec, dataMsg, encodeMsg, encStr, encU32, beNat,
      Wire.length_beBytes] <;> omega
  · have h := cdecide_iff.mp ok
    cases kind
    · exact ⟨cdecide_iff.mpr (by simp [dataMsg, MaySend, Msg.SendValid, senderOf]),
        cdecide_iff.mpr (by simp [dataMsg, MaySend, Msg.SendValid, senderOf])⟩
    · exact ⟨cdecide_iff.mpr (by simpa [dataMsg, MaySend, Msg.SendValid, senderOf] using h),
        cdecide_iff.mpr (by simpa [dataMsg, MaySend, Msg.SendValid, senderOf] using h)⟩

theorem config_valid : config.Valid := by
  refine ⟨?_, cdecide_iff.mpr config_ident_valid, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Algorithms.Valid; simp only [config, algorithms]
    repeat' apply And.intro
    all_goals decide
  · intro epoch
    unfold offerValid
    simp only [config, offer, algorithms, hostKeyOf]
    repeat' apply And.intro
    all_goals decide
  · intro i; simp [config, crypto]
  · intro i q hq
    simp only [config, crypto]
    have := Nat.mod_lt i (show 0 < q - 1 by omega)
    omega
  · intro alg fs; cases alg <;> simp [config, crypto, toyPrims, HashAlg.run, hashLength]
  · intro _; simp [config, codec]
  · intro epoch i
    exact cdecide_iff.mpr (offer_kexinit_valid _ (by simp [config, crypto]))
  · exact cdecide_iff.mpr ⟨Or.inr rfl, by
      show validUtf8 config.changePrompt = true ∧ validLangTag [] = true
      exact ⟨changePrompt_utf8, by decide⟩⟩
  · decide
  · simp only [config, codec, Codec.channelAdvertisementFits]; decide
  · intro user account h _
    simp only [config] at h
    split at h
    · cases h; contradiction
    · contradiction
  · intro u s plan hplan
    simp only [config, List.mem_cons, List.not_mem_nil, or_false] at hplan
    rcases hplan with rfl | rfl <;> decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, config_data_bounds⟩ <;>
      (try unfold Config.TableBounds) <;> decide

end SshSpec.Satisfiable
