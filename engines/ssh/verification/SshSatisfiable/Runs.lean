import SshSatisfiable.Engine

/-! Runs where the example does what the obligations promise.

The obligations quantify over inputs; these runs show they are not met by
doing nothing. The adapter reads a client's identification line and its
KEXINIT payload, the reader reads a client's packet from its bytes, and the
writer writes the server's identification and KEXINIT as bytes the spec
accepts. The engine identifies itself, accepts the client's
identification, starts the key exchange, sends its KEXINIT, accepts the
client's KEXINIT and KEXDH_INIT and queues its KEXDH_REPLY and NEWKEYS:
each of these inputs is accepted, and the step's result is the spec's
unique transition for it. -/

namespace SshSpec.Satisfiable.Runs

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

/-! ## The client -/

def clientIdent : Ident := ⟨nm "2.0", nm "client", none⟩

/-- The client's KEXINIT: a fixed cookie (a fixture) and its preference
lists. -/
def clientKex : KexInit :=
  { cookie := List.replicate 16 7, kexAlgs := [group14], hostKeyAlgs := [nm "ssh-rsa"],
    encC2S := [nm "aes128-cbc"], encS2C := [nm "aes128-cbc"],
    macC2S := [nm "hmac-sha1"], macS2C := [nm "hmac-sha1"],
    compC2S := [nm "none"], compS2C := [nm "none"],
    langC2S := [], langS2C := [], firstKexFollows := false, reserved := 0 }

def clientKexPayload : Bytes := encodeMsg (.kexinit clientKex)

/-! ## The adapter -/

theorem ok_of_check {ε α : Type} [DecidableEq α] {x : Except ε α} {a : α}
    (h : (match x with | .ok b => decide (b = a) | .error _ => false) = true) : x = .ok a := by
  cases x <;> simp_all

theorem clientIdent_valid : clientIdent.SendValid :=
  ⟨rfl, by decide +kernel, by simp [clientIdent], by decide +kernel⟩

theorem recv_clientIdent : recvClientIdent identMode (identLine clientIdent ++ clientKexPayload) =
    .ok (clientIdent, clientKexPayload) := by
  apply ok_of_check
  decide +kernel

/-- RFC 4253 section 4.2: the client's line is delivered as its
identification, with the bytes after it. -/
theorem identify_client :
    impl.identify (identLine clientIdent ++ clientKexPayload) =
      some (.peerIdentification clientIdent, clientKexPayload) := by
  rw [show impl.identify = identifyOf from rfl]
  unfold identifyOf
  rw [recv_clientIdent]
  simp only
  rw [ite_eq_left (cdecide_iff.mpr clientIdent_valid)]

theorem decode_clientKex :
    decodeMsg ⟨none, .other, none⟩ clientKexPayload = .ok (.kexinit clientKex) := by
  apply ok_of_check
  decide +kernel

/-- The client's KEXINIT payload, received outside a key exchange, is
delivered as that message with its payload. -/
theorem deliver_clientKex (s : State) (hs : s.exchange = none) :
    impl.deliver s clientKexPayload = .receive ⟨.kexinit clientKex, clientKexPayload⟩ := by
  rw [show impl.deliver = deliverOf from rfl]
  have hctx : recvCtx s clientKexPayload = ⟨none, .other, none⟩ := by
    simp only [recvCtx, hs]
    rfl
  have hsk : skipping s = false := by simp [skipping, hs]
  simp only [deliverOf, hsk, Bool.false_eq_true, ite_false, hctx, decode_clientKex]

/-! ## The reader -/

theorem dw_allowEmpty {R : PacketRule} {dir : Dir} {K : List KexOutput} {L : Limits}
    {pay : List Bytes} {w : Bytes} {ig : List Nat}
    (h : DirectionWire R toyPrims dir K L pay w ig false) : DirectionWire R toyPrims dir K L pay w ig true := by
  obtain ⟨comp, U, M, h1, h2, h3, h4, h5⟩ := h
  refine ⟨comp, U, M, h1, h2, h3, fun i hi => ?_, h5⟩
  obtain ⟨s, hs, hz, _, hpl, hp⟩ := h4 i hi
  exact ⟨s, hs, hz, Or.inl rfl, hpl, hp⟩

/-- The client's first packet, before any key exchange, as the example's
writer frames it. -/
def clientWire : Bytes := encode (epochAt toyPrims .c2s []) [clientKexPayload]

theorem clientWire_ok : SendDirectionOk toyPrims .c2s [] ownLimits [clientKexPayload] clientWire := by
  apply encode_ok
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  refine ⟨EpochState.initial, rfl, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have := unencOf_small EpochState.initial clientKexPayload
    have h2 : clientKexPayload.length ≤ 300 := by decide +kernel
    simp only [List.getD_cons_zero, ownLimits, defaultPeerLimits, show EpochState.initial.mac.len = 0 from rfl]
    omega
  · have := unencOf_small EpochState.initial clientKexPayload
    have h2 : clientKexPayload.length ≤ 300 := by decide +kernel
    simp only [List.getD_cons_zero]
    omega

/-- RFC 4253 section 6: the reader reads the client's KEXINIT from the bytes
of its packet. -/
theorem read_clientKex : [clientKexPayload] <+: impl.payloads [] [] clientWire := by
  show [clientKexPayload] <+: payloads [] [] clientWire
  exact readComplete [] [] [] clientWire ⟨rfl, fun _ _ h => by simp at h⟩ [clientKexPayload]
    clientWire [] (by simp) (dw_allowEmpty clientWire_ok)

/-! ## The writer -/

/-- The server's first packet: its KEXINIT, stamped with sequence 0, epoch
0 and no keys. -/
def serverKex : KexInit := { offer with cookie := List.replicate 16 1 }

noncomputable def serverOuts : List TransportOutput :=
  [.identification config.identification, .packet ⟨.kexinit serverKex, 0, 0, none⟩]

noncomputable def serverWire : Bytes :=
  identLine config.identification ++ encode (epochAt toyPrims .s2c []) [encodeMsg (.kexinit serverKex)]

theorem serverOuts_transmit : Transmits toyPrims defaultPeerLimits serverOuts serverWire := by
  refine Or.inr ⟨[], config.identification, [⟨.kexinit serverKex, 0, 0, none⟩], false,
    identLine config.identification, _, rfl, rfl,
    Or.inl ⟨config_ident_valid, by simp, by simp⟩, [], ?_, ?_, ?_, ?_⟩
  · intro p hp; simp at hp; subst hp; rfl
  · intro i p hp
    match i, hp with
    | 0, hp => simp at hp; subst hp; rfl
  · apply encode_ok
    intro i hi
    have : i = 0 := by simpa using hi
    subst this
    have := unencOf_small EpochState.initial (encodeMsg (.kexinit serverKex))
    have h2 : (encodeMsg (.kexinit serverKex)).length ≤ 300 := by decide +kernel
    refine ⟨EpochState.initial, rfl, by decide +kernel, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, defaultPeerLimits]; omega
    · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, defaultPeerLimits,
        show EpochState.initial.mac.len = 0 from rfl]
      omega
    · simp only [List.map_cons, List.map_nil, List.getD_cons_zero]; omega
  · intro i p hp
    match i, hp with
    | 0, hp => simp at hp; subst hp; rfl

/-- RFC 4253 sections 4.2, 6: the writer writes the server's identification
and KEXINIT as bytes that carry them. -/
theorem write_serverOuts : Transmits toyPrims defaultPeerLimits serverOuts (impl.write serverOuts) :=
  obligations.write serverOuts ⟨serverWire, serverOuts_transmit⟩

/-- And those bytes begin with the identification line. -/
theorem write_serverOuts_ident : identLine config.identification <+: impl.write serverOuts := by
  show identLine config.identification <+: writeOuts serverOuts
  unfold writeOuts
  simp only [serverOuts, prePart]
  have hg : greet config.identification = identLine config.identification := by
    unfold greet
    rw [ite_eq_right]
    rintro ⟨h, _⟩
    exact absurd h (by decide +kernel)
  simp only [List.map_nil, List.flatten_nil, List.nil_append, hg]
  exact List.prefix_append _ _

/-! ## The engine -/

/-- An input whose engine step has one result, which leaves the connection
open, has exactly one transition. -/
theorem unique_of_det {c : Config} {s t : State} {i : Input}
    (hdet : ∀ t', EngineStep c s i t' → t' = t) (happ : applicationCommand i = false)
    (hT : i ≠ .drainTransport) (hN : i ≠ .drainNotice) (hopen : t.closed = false) :
    ∀ o' t', Transition c s i o' t' → o' = observe s i ∧ t' = t := by
  intro o' t' h
  cases h with
  | step _ _ _ hs => exact ⟨rfl, hdet _ hs⟩
  | refused _ _ happ' _ => rw [happ] at happ'; cases happ'
  | emptyTransport _ _ => exact absurd rfl hT
  | emptyNotice _ _ => exact absurd rfl hN
  | silentFailure _ t0 _ _ _ _ _ hs _ hclosed _ _ _ =>
    rw [hdet _ hs, hopen] at hclosed
    cases hclosed

/-- Then the example's step is that transition. -/
theorem step_eq {c : Config} {s t : State} {i : Input} (hv : c.Valid) (hs : EngineStep c s i t)
    (huniq : ∀ o' t', Transition c s i o' t' → o' = observe s i ∧ t' = t) :
    impl.step (c, s) i = some (observe s i, (c, t)) := by
  show stepOf (c, s) i = _
  unfold stepOf
  have hex : ∃ o t, Transition (c, s).1 (c, s).2 i o t := ⟨_, _, .step _ _ _ hv hs⟩
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := huniq _ _ (Classical.choose_spec (Classical.choose_spec hex))
  exact congrArg some (Prod.ext h1 (Prod.ext rfl h2))

theorem flush_det {c : Config} {s : State} {m : Message} {tail : List Message}
    (hhead : s.transportReady = m :: tail) (hfresh : keysSpent s = false)
    (hvalid : c.codec.messageSendValid m = true)
    (hfits : c.codec.sendFits s.sendMaterial m = true) :
    ∀ t', EngineStep c s .flushTransport t' → t' = flushTransport c s := by
  intro t' h
  cases h
  case flushTransport => rfl
  case transportKeysSpent spent =>
    rw [hfresh] at spent
    cases spent
  case transportOutputFailure m' tail' _ _ head bad =>
    rw [hhead] at head
    cases head
    rw [hvalid, hfits] at bad
    simp at bad

/-! The server's first steps, from the start: identify, accept the client's
identification, start the key exchange, send KEXINIT, account for its
bytes, receive the client's KEXINIT, receive its KEXDH_INIT. -/

noncomputable def st0 : State := initial config
noncomputable def st1 : State :=
  { st0 with identificationSent := true, output := st0.output ++ [.identification config.identification] }
noncomputable def st2 : State := { st1 with peerIdentification := some clientIdent }
noncomputable def st3 : State := beginExchange config st2
noncomputable def st4 : State := SshSpec.flushTransport config st3
/-- The KEXINIT packet's bytes, as the writer frames them. -/
noncomputable def kexBytes : Nat :=
  (encode (epochAt toyPrims .s2c []) [encodeMsg (.kexinit (freshOffer config st2))]).length
noncomputable def st5 : State := SshSpec.transmitted config st4 0 kexBytes
noncomputable def st6 : State := SshSpec.receive config st5 ⟨.kexinit clientKex, clientKexPayload⟩
/-- The client's DH value e = g^x mod p with x = 2 (RFC 4253 section 8: 1 < x < q,
`Ssh.ClientDhOk`). -/
def clientE : Int := 4
noncomputable def st7 : State :=
  SshSpec.receive config st6 ⟨.kexdhInit clientE, encodeMsg (.kexdhInit clientE)⟩

theorem step1 : impl.step (config, st0) .identify = some (.none, (config, st1)) :=
  step_eq config_valid (.identify _ rfl rfl (initial_output_room config config_valid))
    (unique_of_det (fun t h => by cases h; rfl) rfl (by simp) (by simp) rfl)

theorem step2 : impl.step (config, st1) (.peerIdentification clientIdent) = some (.none, (config, st2)) :=
  step_eq config_valid
    (.peerIdentification _ _ rfl rfl (cdecide_iff.mpr clientIdent_valid) (by decide +kernel))
    (unique_of_det (fun t h => by cases h; rfl) rfl (by simp) (by simp) rfl)

theorem step3 : impl.step (config, st2) .rekey = some (.none, (config, st3)) :=
  step_eq config_valid (.rekey _ rfl rfl rfl)
    (unique_of_det (fun t h => by cases h; rfl) rfl (by simp) (by simp) rfl)

theorem st3_ready : st3.transportReady = [.kexinit (freshOffer config st2)] := rfl

theorem kex_valid : config.codec.messageSendValid (.kexinit (freshOffer config st2)) = true :=
  cdecide_iff.mpr (offer_kexinit_valid _ (by simp [config, crypto]))

theorem kex_fits : config.codec.sendFits st3.sendMaterial (.kexinit (freshOffer config st2)) = true := by
  decide +kernel

/-- The server sends its KEXINIT, stamped with sequence 0, epoch 0 and no
keys (RFC 4253 sections 6.4, 7.1). -/
theorem step4 : impl.step (config, st3) .flushTransport = some (.none, (config, st4)) :=
  step_eq config_valid (.flushTransport _ _ [] rfl (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) rfl st3_ready (by decide +kernel) rfl kex_valid kex_fits)
    (unique_of_det (flush_det st3_ready (by decide +kernel) kex_valid kex_fits) rfl (by simp) (by simp)
      (by decide +kernel))

theorem st4_output : st4.output =
    [.identification config.identification, .packet ⟨.kexinit (freshOffer config st2), 0, 0, none⟩] :=
  rfl

theorem step5 : impl.step (config, st4) (.transmitted 0 kexBytes) = some (.none, (config, st5)) :=
  step_eq config_valid (.transmitted _ _ _ rfl rfl)
    (unique_of_det (fun t h => by cases h; rfl) rfl (by simp) (by simp) (by decide +kernel))

theorem step6 :
    impl.step (config, st5) (.receive ⟨.kexinit clientKex, clientKexPayload⟩) = some (.none, (config, st6)) :=
  step_eq config_valid (.receive _ _ rfl rfl rfl (by unfold receiveRoom; decide +kernel))
    (unique_of_det (fun t h => by cases h; rfl) rfl (by simp) (by simp) (by decide +kernel))

/-- RFC 4253 section 7.1: the negotiation picks the client's first choices. -/
theorem st6_negotiated : (st6.exchange.bind (·.negotiated)) =
    some ⟨group14, nm "ssh-rsa", nm "aes128-cbc", nm "aes128-cbc", nm "hmac-sha1", nm "hmac-sha1",
      nm "none", nm "none"⟩ := by
  decide +kernel

theorem step7 :
    impl.step (config, st6) (.receive ⟨.kexdhInit clientE, encodeMsg (.kexdhInit clientE)⟩) =
      some (.none, (config, st7)) :=
  step_eq config_valid (.receive _ _ rfl rfl rfl (by unfold receiveRoom; decide +kernel))
    (unique_of_det (fun t h => by cases h; rfl) rfl (by simp) (by simp) (by decide +kernel))

/-- RFC 4253 section 8: the server has derived keys and queued KEXDH_REPLY,
with its RSA host key and f = 2^2 mod p, then NEWKEYS. -/
theorem st7_reply : st7.transportReady.map Ssh.msgNum = [31, 21] ∧
    (st7.transportReady.head?.map (fun m => match m with
      | .kexdhReply k f _ => (k, f)
      | _ => ([], 0))) = some (rsaHostKey, 4) ∧
    (st7.exchange.bind (·.material)).isSome = true := by
  decide +kernel

/-- A payload that decodes in the engine's context, outside a discarded
guess, is delivered as its message. -/
theorem deliver_of {s : State} {b : Bytes} {m : Message} (hsk : skipping s = false)
    (hd : decodeMsg (recvCtx s b) b = .ok m) : impl.deliver s b = .receive ⟨m, b⟩ := by
  rw [show impl.deliver = deliverOf from rfl]
  simp only [deliverOf, hsk, Bool.false_eq_true, ite_false, hd]

/-- The adapter delivers the client's KEXINIT bytes to the engine at `st5`
as the input of `step6`. -/
theorem deliver_st5 :
    impl.deliver st5 clientKexPayload = .receive ⟨.kexinit clientKex, clientKexPayload⟩ :=
  deliver_of (by decide +kernel) (by apply ok_of_check; decide +kernel)

/-- And its KEXDH_INIT bytes at `st6` as the input of `step7`; 30 decodes
as KEXDH_INIT because the negotiated method is Diffie-Hellman (RFC 4253
section 12). -/
theorem deliver_st6 :
    impl.deliver st6 (encodeMsg (.kexdhInit clientE)) =
      .receive ⟨.kexdhInit clientE, encodeMsg (.kexdhInit clientE)⟩ :=
  deliver_of (by decide +kernel) (by apply ok_of_check; decide +kernel)

/-! Then: send KEXDH_REPLY, account for it, send NEWKEYS. -/

/-- The queued KEXDH_REPLY. -/
noncomputable def replyMsg : Message := st7.transportReady.head?.getD .newkeys

theorem st7_ready : st7.transportReady = [replyMsg, .newkeys] := by decide +kernel

def isReply : Message → Bool
  | .kexdhReply .. => true
  | _ => false

theorem maySend_of_isReply {m : Message} (h : isReply m = true) : MaySend .server m := by
  cases m <;> simp [isReply] at h
  exact ⟨Or.inr rfl, trivial⟩

theorem reply_valid : config.codec.messageSendValid replyMsg = true :=
  cdecide_iff.mpr (maySend_of_isReply (by decide +kernel))

theorem reply_fits : config.codec.sendFits st7.sendMaterial replyMsg = true := by decide +kernel

noncomputable def st8 : State := SshSpec.flushTransport config st7
/-- The KEXDH_REPLY packet's bytes, as the writer frames it before NEWKEYS. -/
noncomputable def replyBytes : Nat := (encode (epochAt toyPrims .s2c []) [encodeMsg replyMsg]).length
noncomputable def st9 : State := SshSpec.transmitted config st8 0 replyBytes
noncomputable def st10 : State := SshSpec.flushTransport config st9

theorem step8 : impl.step (config, st7) .flushTransport = some (.none, (config, st8)) :=
  step_eq config_valid (.flushTransport _ _ _ rfl (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) st7_ready (by decide +kernel) (by decide +kernel)
      reply_valid reply_fits)
    (unique_of_det (flush_det st7_ready (by decide +kernel) reply_valid reply_fits) rfl (by simp) (by simp)
      (by decide +kernel))

theorem step9 : impl.step (config, st8) (.transmitted 0 replyBytes) = some (.none, (config, st9)) :=
  step_eq config_valid (.transmitted _ _ _ rfl (by decide +kernel))
    (unique_of_det (fun t h => by cases h; rfl) rfl (by simp) (by simp) (by decide +kernel))

theorem st9_ready : st9.transportReady = [.newkeys] := by decide +kernel

theorem newkeys_valid : config.codec.messageSendValid .newkeys = true :=
  cdecide_iff.mpr ⟨Or.inl rfl, trivial⟩

theorem newkeys_fits : config.codec.sendFits st9.sendMaterial .newkeys = true := by decide +kernel

/-- The server sends NEWKEYS with the old keys (RFC 4253 section 7.3). -/
theorem step10 : impl.step (config, st9) .flushTransport = some (.none, (config, st10)) :=
  step_eq config_valid (.flushTransport _ _ _ rfl (by unfold outputRoom; decide +kernel) (by unfold noticeRoom; decide +kernel) (by decide +kernel) st9_ready (by decide +kernel) (by decide +kernel)
      newkeys_valid newkeys_fits)
    (unique_of_det (flush_det st9_ready (by decide +kernel) newkeys_valid newkeys_fits) rfl (by simp) (by simp)
      (by decide +kernel))

/-- RFC 4253 section 7.3: after its NEWKEYS the server sends with the new
keys: epoch 1, the derived material. The NEWKEYS packet itself carries epoch
0, and the two packets before it sequence numbers 1 and 2 under epoch 0. -/
theorem st10_keys : st10.sendEpoch = 1 ∧ st10.sendMaterial.isSome = true ∧
    st10.output.map (fun o => match o with
      | .packet p => (Ssh.msgNum p.message, p.sequence.toNat, p.epoch, p.material.isSome)
      | _ => (0, 0, 0, false)) =
      [(0, 0, 0, false), (20, 0, 0, false), (31, 1, 0, false), (21, 2, 0, false)] := by
  decide +kernel

/-- The run: the example accepts each input, and its state after each step
is the spec's transition. -/
theorem handshake_run :
    impl.step (impl.start config) .identify = some (.none, (config, st1)) ∧
    impl.step (config, st1) (.peerIdentification clientIdent) = some (.none, (config, st2)) ∧
    impl.step (config, st2) .rekey = some (.none, (config, st3)) ∧
    impl.step (config, st3) .flushTransport = some (.none, (config, st4)) ∧
    impl.step (config, st4) (.transmitted 0 kexBytes) = some (.none, (config, st5)) ∧
    impl.step (config, st5) (.receive ⟨.kexinit clientKex, clientKexPayload⟩) =
      some (.none, (config, st6)) ∧
    impl.step (config, st6) (.receive ⟨.kexdhInit clientE, encodeMsg (.kexdhInit clientE)⟩) =
      some (.none, (config, st7)) ∧
    impl.step (config, st7) .flushTransport = some (.none, (config, st8)) ∧
    impl.step (config, st8) (.transmitted 0 replyBytes) = some (.none, (config, st9)) ∧
    impl.step (config, st9) .flushTransport = some (.none, (config, st10)) :=
  ⟨step1, step2, step3, step4, step5, step6, step7, step8, step9, step10⟩

/-! ## The codec -/

/-- An unencrypted packet determines its payload and padding. -/
theorem unencryptedPacket_inj {c pad c' pad' : Bytes}
    (h : unencryptedPacket c pad = unencryptedPacket c' pad')
    (hf : 1 + c.length + pad.length < 2 ^ 32) (hf' : 1 + c'.length + pad'.length < 2 ^ 32)
    (hp : pad.length ≤ 255) (hp' : pad'.length ≤ 255) : c = c' ∧ pad = pad' := by
  have hhead : ∀ (c pad : Bytes), (unencryptedPacket c pad).take 4 =
      beNat 4 (1 + c.length + pad.length) := by
    intro c pad
    simp only [unencryptedPacket, List.append_assoc]
    rw [List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  have hbyte : ∀ (c pad : Bytes), (unencryptedPacket c pad).drop 4 =
      UInt8.ofNat pad.length :: (c ++ pad) := by
    intro c pad
    simp only [unencryptedPacket, List.append_assoc]
    rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
    rfl
  have h4 := congrArg (List.take 4) h
  rw [hhead, hhead] at h4
  have hl := beNat_inj hf hf' h4
  have hd := congrArg (List.drop 4) h
  rw [hbyte, hbyte] at hd
  have hpl : pad.length = pad'.length := by
    have e := congrArg UInt8.toNat (List.cons.inj hd).1
    simp only [UInt8.toNat_ofNat'] at e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact List.append_inj (List.cons.inj hd).2 (by omega)

/-- RFC 4253 sections 6, 6.4: the codec frames a NEWKEYS payload before the
first key exchange (block 8, no MAC), with padding from a pool of zeros,
and opens the packet it framed. -/
theorem codec_frames_newkeys :
    ∃ u m, codecImpl.framePacket Framing.initial 35000 0 [21] (List.replicate 255 0) = some (u, m) ∧
      codecImpl.openPacket Framing.initial 35000 0 u m = some [21] := by
  have hc := codecObligations.frameComplete Framing.initial 35000 0 [21] (List.replicate 255 0)
    (fun _ _ => rfl) (by rw [List.length_replicate])
    ⟨_, _, ⟨List.replicate 10 0, by decide, by decide, by decide, by decide, by decide, rfl, rfl,
      rfl, by decide⟩⟩
  obtain ⟨⟨u, m⟩, hum⟩ := Option.isSome_iff_exists.mp hc
  refine ⟨u, m, hum, ?_⟩
  have hs := codecObligations.frameSound _ _ _ _ _ _ _ hum
  have ho := codecObligations.openComplete Framing.initial 35000 0 u m
    ⟨[21], sendPacket_recv hs⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ho
  rw [hp]
  have hr := codecObligations.openSound _ _ _ _ _ _ hp
  obtain ⟨pad, h255, _, hfit, hu, _, _, _⟩ := hr
  obtain ⟨pad', _, h255', _, _, hfit', hu', _, _, _⟩ := hs
  rw [hu'] at hu
  exact congrArg some (unencryptedPacket_inj hu.symm hfit hfit' h255 h255').1

#print axioms codec_frames_newkeys
#print axioms identify_client

#print axioms read_clientKex
#print axioms write_serverOuts
#print axioms handshake_run
#print axioms st6_negotiated
#print axioms st7_reply
#print axioms st10_keys
#print axioms deliver_st5
#print axioms deliver_st6

end SshSpec.Satisfiable.Runs
