import SshSatisfiable.Schedule

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Cookie and exponent draws share the engine's initial draw order. The
server uses one draw for its cookie and the next for its DH exponent. -/
def prims : Prims :=
  { toyPrims with randomBelow := fun c e d b => if b = 0 then 0 else (c + 2 * e + d + 1) % b }

theorem services_prims : ServiceObligations prims config where
  hash := services.hash
  sign := services.sign
  verify := services.verify
  identificationBody := services.identificationBody
  identificationValid := services.identificationValid
  kexPayload := services.kexPayload
  messageSendValid := services.messageSendValid
  encodedSize := services.encodedSize
  boundPortData := services.boundPortData
  parseBoundPort := services.parseBoundPort

theorem obligations_prims : Obligations prims identMode ownLimits defaultPeerLimits config impl where
  start := obligations.start
  step := obligations.step
  accepts := obligations.accepts
  services := services_prims
  limits := obligations.limits
  identify := obligations.identify
  deliver := obligations.deliver
  readSound := obligations.readSound
  readComplete := obligations.readComplete
  readPrefix := obligations.readPrefix
  write := obligations.write
  writePrefix := obligations.writePrefix

theorem codec_prims : Ssh.Interface.CodecObligations prims codecImpl where
  recvClientIdent := codecObligations.recvClientIdent
  recvServerIdent := codecObligations.recvServerIdent
  identLineSound := codecObligations.identLineSound
  identLineComplete := codecObligations.identLineComplete
  receive := codecObligations.receive
  encodeSound := codecObligations.encodeSound
  encodeComplete := codecObligations.encodeComplete
  frameSound := codecObligations.frameSound
  framePadding := codecObligations.framePadding
  frameComplete := codecObligations.frameComplete
  openSound := codecObligations.openSound
  openComplete := codecObligations.openComplete
  encrypt := codecObligations.encrypt
  decrypt := codecObligations.decrypt
  mac := codecObligations.mac

noncomputable def events : Trace :=
  [.send (.kexinit (freshOffer config st2)),
   .recv 0 (.kexinit clientKex) .processed,
   .recv 1 (.kexdhInit clientE) .processed,
   .send replyMsg, .send .newkeys, .recv 2 .newkeys .processed,
   .recv 3 (.serviceRequest serviceUserauth) .processed,
   .send (.serviceAccept serviceUserauth), .recv 4 login .processed, .send .userauthSuccess,
   .recv 5 (.globalRequest true global) .processed, .send .requestFailure,
   .recv 6 (.channelOpen 7 65536 32768 .session) .processed,
   .send (.channelOpenConfirmation 7 0 65536 32755 []),
   .recv 7 (.channelRequest 0 true .shell) .processed, .send (.channelSuccess 7),
   .recv 8 (.channelData 0 data) .processed, .recv 9 (.channelEof 0) .processed,
   .send (.channelRequest 7 false (.exitStatus 0)), .send (.channelClose 7),
   .recv 10 (.channelClose 0) .processed, .send (.disconnect 11 [] [])]

noncomputable def connection : Conn where
  side := .server
  ownIdent := config.identification
  peerIdent := clientIdent
  hostKeys alg := if alg = nm "ssh-rsa" then some rsaHostKey
    else if alg = nm "ssh-dss" then some dssHostKey else none
  hostKeyTrusted _ := false
  secrets := [2]
  trace := events
  recvPayloads := (recvMsgs events).map encodeMsg
  chanOutcomes := [(14, true)]
  globalOutcomes := [⟨10, false, 0, .allFamilies⟩]

def authPolicy : AuthPolicy where
  userExists u := u == alice
  serviceExists s := s == serviceConnection
  enough _ _ methods := methods.contains (nm "password") || methods.contains (nm "publickey")
  keyAuthorized u alg key := u == alice && alg == nm "ssh-rsa" && key == aliceKey
  supportsPkAlg alg := alg == nm "ssh-rsa"
  passwordCorrect u pw := u == alice && pw == nm "secret"
  passwordExpired _ := false
  newPasswordAcceptable _ _ := true
  hostbasedAuthorized _ _ _ _ _ := false
  supportsOther _ := false
  canFlush := true
  supportsHostbased := false

def capabilities : Capabilities where
  kex a := a ∈ algorithms.kex
  publicKey a := a ∈ algorithms.host
  cipher a := a ∈ algorithms.cipher
  mac a := a ∈ algorithms.mac
  compression a := a ∈ algorithms.compression
  authMethod a := a = nm "publickey" || a = nm "password"

def environment : Env where
  P := prims
  capabilities := capabilities
  ownLimits := ownLimits
  peerIndicated := none
  identMode := identMode
  auth := authPolicy
  services s := s == serviceUserauth
  globalSupported r := match r with | .other .. => false | _ => true
  chanSupported r := match r with | .other .. => false | _ => true
  knownChanType t := t == nm "session" || t == nm "direct-tcpip"
  multiStep _ := false
  commandAuthorized _ := true

/-- The trace's sends are exactly the packets committed by the engine;
identification and transport closure have their separate output forms. -/
theorem committed_sends :
    closed.output.filterMap (fun out => match out with | .packet p => some p.message | _ => none) =
      sentMsgs events := by rfl

theorem receive_sequence : recvSeqMsgs events =
    [(0, .kexinit clientKex), (1, .kexdhInit clientE), (2, .newkeys),
     (3, .serviceRequest serviceUserauth), (4, login), (5, .globalRequest true global),
     (6, .channelOpen 7 65536 32768 .session), (7, .channelRequest 0 true .shell),
     (8, .channelData 0 data), (9, .channelEof 0), (10, .channelClose 0)] := by rfl

theorem trace_length : events.length = 22 := rfl

theorem indexedFrom_zipIdx {α : Type} (l : List α) (start : Nat) :
    indexedFrom start l = (l.zipIdx start).map Prod.swap := by
  induction l generalizing start with
  | nil => rfl
  | cons x xs ih => simp [indexedFrom, ih]

theorem event_lookup (i : Nat) (e : Ev) :
    events[i]? = some e ↔ (i, e) ∈ indexed events := by
  rw [indexed, indexedFrom_zipIdx, List.mem_map]
  constructor
  · intro h
    exact ⟨(e, i), List.mk_mem_zipIdx_iff_getElem?.mpr h, rfl⟩
  · rintro ⟨⟨e', i'⟩, member, eq⟩
    cases eq
    exact List.mk_mem_zipIdx_iff_getElem?.mp member

theorem reply_shape : ∃ ks f sig, replyMsg = .kexdhReply ks f sig := by
  have h : isReply replyMsg = true := by decide +kernel
  generalize eq : replyMsg = m at h ⊢
  cases m <;> simp [isReply] at h
  exact ⟨_, _, _, rfl⟩

def sessionInfo : ChanInfo := ⟨0, 7, 13, 65536, 32768, 65536, 32755⟩

theorem channel_shape (ci : ChanInfo) : ChannelAt events ci ↔ ci = sessionInfo := by
  obtain ⟨ks, f, sig, reply⟩ := reply_shape
  cases ci
  simp only [ChannelAt, ne_eq, event_lookup]
  simp [events, login, reply, indexed, indexedFrom, sessionInfo, and_comm, and_left_comm]
  constructor
  · rintro ⟨_, hb, hc, hp, hm, hpm, hw, how, _⟩
    exact ⟨hb, hc, hp, hm, hpm, hw, how⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro i' s' w' m' ty' h' hi _ _ _ _ eq
    omega

def negotiated : Ssh.Negotiated :=
  ⟨group14, nm "ssh-rsa", nm "aes128-cbc", nm "aes128-cbc",
    nm "hmac-sha1", nm "hmac-sha1", nm "none", nm "none"⟩

noncomputable def exchangeDigest : Bytes :=
  exchangeHash prims.sha1 clientIdent config.identification clientKexPayload
    (encodeMsg (.kexinit (freshOffer config st2))) rsaHostKey 4 4 16

noncomputable def kexOutput : KexOutput := ⟨negotiated, 16, exchangeDigest⟩

theorem kex_outputs : connection.kexOutputs prims = [kexOutput] := by rfl

theorem own_kexes : (sentMsgs events).filterMap kexinitOf = [freshOffer config st2] := by rfl

theorem reply_send : MaySendIn (sendCtxAt .server events 3) .server replyMsg := by
  constructor
  · exact maySend_of_isReply (by decide +kernel)
  · apply ok_of_check
    decide +kernel

theorem may_send_trace : MaySendTraceOk .server events := by
  unfold MaySendTraceOk
  simp only [event_lookup]
  simp [indexed, indexedFrom, events]
  simp only [or_imp, forall_and]
  repeat' apply And.intro
  all_goals intro j m h
  all_goals rcases h with ⟨rfl, rfl⟩
  all_goals try exact reply_send
  all_goals unfold MaySendIn MaySend Msg.SendValid
  all_goals first
    | decide +kernel
    | (unfold KexInit.SendValid; decide +kernel)
    | (unfold ChanReq.SendValid; decide +kernel)

theorem send_windows : KexWindowOk (sentMsgs events) ∧ BeforeFirstKexOk (sentMsgs events) := by
  constructor
  · unfold KexWindowOk
    decide +kernel
  · unfold BeforeFirstKexOk
    decide +kernel

theorem auth_key_blobs : AuthKeyBlobsSendOk events := by
  obtain ⟨ks, f, sig, reply⟩ := reply_shape
  simp [AuthKeyBlobsSendOk, sentMsgs, events, reply]

theorem host_offers : HostKeyOffersOk connection := by
  intro _ ki member alg offered
  have present : ki ∈ (sentMsgs events).filterMap kexinitOf :=
    List.mem_filterMap.mpr ⟨.kexinit ki, member, rfl⟩
  rw [own_kexes, List.mem_singleton] at present
  subst ki
  have hosts : (freshOffer config st2).hostKeyAlgs = [nm "ssh-rsa", nm "ssh-dss"] := rfl
  rw [hosts] at offered
  simp only [List.mem_cons, List.not_mem_nil, or_false] at offered
  rcases offered with rfl | rfl
  · refine ⟨rsaHostKey, rfl, ?_⟩
    rw [PublicKeyBlobOk, ite_eq_right (by decide), ite_eq_left (Or.inl rfl)]
    exact ⟨rsaE, rsaN, decode_rsaHostKey⟩
  · refine ⟨dssHostKey, rfl, ?_⟩
    rw [PublicKeyBlobOk, ite_eq_left rfl]
    exact ⟨dssP, dssQ, dssG, dssY, decode_dssHostKey⟩

theorem no_receive_disconnect (i s : Nat) (m : Msg) (h : Handling)
    (received : events[i]? = some (.recv s m h)) : isDisconnectMsg m = false := by
  revert i s m h
  simp only [event_lookup]
  simp [indexed, indexedFrom, events, login, isDisconnectMsg, or_imp, forall_and, and_imp]
  repeat' apply And.intro
  all_goals rintro i s m h rfl rfl rfl rfl
  all_goals rfl

theorem closing_position (i : Nat) : isClosingAt events i = true ↔ i = 21 := by
  obtain ⟨ks, f, sig, reply⟩ := reply_shape
  rcases i with
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [isClosingAt, isDisconnectSendAt, isDisconnectMsg, events, reply]

theorem disconnect_rule : DisconnectRule events := by
  constructor
  · intro i h
    rw [closing_position] at h
    subst i
    rfl
  · intro i s m h recv disc
    rw [no_receive_disconnect i s m h recv] at disc
    cases disc

theorem own_window (k : Nat) : ownWindow events k = [(0, 4)][k]? := by
  obtain ⟨ks, f, sig, reply⟩ := reply_shape
  cases k <;> simp [ownWindow, sendPositions, events, reply, indexed, indexedFrom,
    isKexinitMsg, isNewkeysMsg]

theorem peer_window (k : Nat) : peerWindow events k = [(1, 5)][k]? := by
  cases k <;> simp [peerWindow, recvPositions, events, login, indexed, indexedFrom,
    isKexinitMsg, isNewkeysMsg]

theorem peer_kexinit (k : Nat) : peerKexinit events k = [(0, clientKex)][k]? := by rfl

theorem negotiated_at (k : Nat) : negAt .server events k = [(.ok negotiated)][k]? := by
  cases k with
  | zero => rfl
  | succ k => simp [negAt, kexPairMsgs, ownKexinit, own_kexes]

theorem kex_order : KexOrderOk events := by
  intro k w i s m h hw lower _ _ _
  rw [peer_window] at hw
  cases k with
  | succ k => simp at hw
  | zero =>
    cases hw
    exact ⟨0, 4, own_window 0, by omega⟩

theorem unimplemented_order : UnimplementedTraceOk .server events := by
  obtain ⟨ks, f, sig, reply⟩ := reply_shape
  intro n hn
  have noUnimplemented : unimplementedSent (sentMsgs (events.take n)) = [] := by
    have mapped : unimplementedSent (sentMsgs (events.take n)) <+:
        unimplementedSent (sentMsgs events) :=
      List.IsPrefix.filterMap _ (List.IsPrefix.filterMap _ (List.take_prefix n events))
    have whole : unimplementedSent (sentMsgs events) = [] := by
      simp [unimplementedSent, sentMsgs, events, reply]
    rw [whole] at mapped
    exact List.eq_nil_of_prefix_nil mapped
  rw [noUnimplemented]
  exact List.nil_prefix

theorem own_guess (k : Nat) : OwnGuessOk .server events k := by
  cases k with
  | succ k => simp [OwnGuessOk, own_window]
  | zero =>
    intro w ko hw hk
    rw [own_window] at hw
    cases hw
    rw [ownKexinit, own_kexes] at hk
    cases hk
    change ∀ j m, 0 < j → j < 4 → events[j]? = some (.send m) →
      isKexMethodSpecific (msgNum m) = true →
      ∃ p, (peerWindow events 0).map Prod.fst = some p ∧ p < j
    intro j m lower upper atJ _
    have positions : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases positions with rfl | rfl | rfl
    · simp [events] at atJ
    · simp [events] at atJ
    · exact ⟨1, by rw [peer_window]; rfl, by decide⟩

theorem peer_guess (k : Nat) : PeerGuessOk .server events k := by
  intro w sq kp cs i m h _ hk _ follows _
  rw [peer_kexinit] at hk
  cases k with
  | succ k => simp at hk
  | zero =>
    have key := congrArg Prod.snd (Option.some.inj hk)
    change clientKex = kp at key
    have noGuess : kp.firstKexFollows = false := by rw [← key]; rfl
    rw [noGuess] at follows
    cases follows

theorem negotiation_failure (k : Nat) : NegotiationFailOk .server events k := by
  cases k <;> simp [NegotiationFailOk, negotiated_at]

theorem reply_value : replyMsg = .kexdhReply rsaHostKey 4
    (config.crypto.sign (nm "ssh-rsa") rsaHostKey exchangeDigest) := by rfl

theorem dh_reply : ServerKexdhReplyOk prims Ssh.group14 clientIdent config.identification
    clientKexPayload (encodeMsg (.kexinit (freshOffer config st2)))
    (nm "ssh-rsa") rsaHostKey 4 2 replyMsg := by
  rw [reply_value]
  refine ⟨rfl, 16, ?_, ?_⟩
  · unfold ServerDhOk
    decide +kernel
  · exact services_prims.sign 0 (nm "ssh-rsa") exchangeDigest (by decide) (by decide +kernel)

theorem dh_exchange (k : Nat) : DhExchangeOk prims connection k := by
  intro kc ks neg G pair negotiation group
  change kexPairMsgs .server events k = some (kc, ks) at pair
  cases k with
  | succ k => simp [kexPairMsgs, ownKexinit, own_kexes] at pair
  | zero =>
    have actualPair : kexPairMsgs .server events 0 = some (clientKex, freshOffer config st2) := rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actualPair.symm.trans pair))
    have actualNeg : Ssh.negotiate rfcCaps clientKex (freshOffer config st2) = .ok negotiated := rfl
    have negEq := Except.ok.inj (actualNeg.symm.trans negotiation)
    subst neg
    have actualGroup : dhGroupOf negotiated.kex = some Ssh.group14 := rfl
    have groupEq := Option.some.inj (actualGroup.symm.trans group)
    subst G
    refine ⟨2, clientKexPayload, encodeMsg (.kexinit (freshOffer config st2)), (0, 4), (1, 5),
      rfl, rfl, ?_, ?_, ?_⟩
    · exact own_window 0
    · exact peer_window 0
    · change (processedInitsIn events (1, 5)).length ≤ 1 ∧
        (∀ i e, (i, e) ∈ processedInitsIn events (1, 5) → dhValueOk Ssh.group14 e = true) ∧
        (sentRepliesIn events (0, 4)).length ≤ 1 ∧
        (∀ j ks f sg, (j, ks, f, sg) ∈ sentRepliesIn events (0, 4) →
          ∃ i e key, (i, e) ∈ processedInitsIn events (1, 5) ∧ i < j ∧
            connection.hostKeys negotiated.hostKey = some key ∧
            ServerKexdhReplyOk prims Ssh.group14 connection.vC connection.vS
              clientKexPayload (encodeMsg (.kexinit (freshOffer config st2)))
              negotiated.hostKey key e 2 (.kexdhReply ks f sg)) ∧
        (∀ j, (sendPositions events isNewkeysMsg)[0]? = some j →
          ∃ r ∈ sentRepliesIn events (0, 4), r.1 < j)
      have inits : processedInitsIn events (1, 5) = [(2, 4)] := by rfl
      have replies : sentRepliesIn events (0, 4) =
          [(3, rsaHostKey, 4, config.crypto.sign (nm "ssh-rsa") rsaHostKey exchangeDigest)] := by
        simp [sentRepliesIn, sentIn, events, reply_value, indexed, indexedFrom]
      rw [inits, replies]
      refine ⟨by decide, ?_, by decide, ?_, ?_⟩
      · intro i e mem
        simp only [List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl⟩ := mem
        decide +kernel
      · intro j key f sg mem
        simp only [List.mem_singleton, Prod.mk.injEq] at mem
        obtain ⟨rfl, rfl, rfl, rfl⟩ := mem
        refine ⟨2, 4, rsaHostKey, by simp, by decide, rfl, ?_⟩
        simpa [reply_value, Conn.vC, Conn.vS, connection, negotiated] using dh_reply
      · intro j atJ
        have pos : sendPositions events isNewkeysMsg = [4] := by rfl
        rw [pos] at atJ
        cases atJ
        exact ⟨_, List.mem_cons_self, by decide⟩

theorem newkeys_ready : NewkeysReady prims connection := by
  intro j atJ
  change events[j]? = some (.send .newkeys) at atJ
  have pos : j = 4 := by
    rw [event_lookup] at atJ
    obtain ⟨ks, f, sig, reply⟩ := reply_shape
    simpa [events, reply, indexed, indexedFrom] using atJ
  subst j
  refine ⟨negotiated, rfl, ?_⟩
  intro _
  exact ⟨kexOutput, rfl⟩

theorem auth_requests : authRequestsRecv events =
    [(8, alice, serviceConnection, .password (nm "secret"))] := by rfl

theorem auth_finals : authFinalsSent events = [(9, .userauthSuccess)] := by rfl

theorem auth_with_requests (t : Trace) (sid : Bytes)
    (requests : authRequestsRecv t = [(8, alice, serviceConnection, .password (nm "secret"))])
    (finals : authFinalsSent t = [(9, .userauthSuccess)]) :
    ServerAuthTraceWith prims authPolicy sid t [.reply 9 .userauthSuccess] := by
  simp only [ServerAuthTraceWith, requests, finals, AuthOutcome.replyAt,
    List.length_cons, List.length_nil, List.filterMap_cons, List.filterMap_nil,
    List.map_cons, List.map_nil]
  refine ⟨by decide, trivial, ?_, ?_, ?_, ?_⟩
  · intro k p m atK
    cases k with
    | succ k => simp at atK
    | zero =>
      cases atK
      refine ⟨8, alice, serviceConnection, .password (nm "secret"), rfl, by decide, ?_⟩
      intro q u s a atNext
      simp at atNext
  · intro k atK
    cases k <;> simp at atK
  · intro k atK
    cases k <;> simp at atK
  · refine ⟨⟨some (alice, serviceConnection), [nm "password"], true⟩, ?_, trivial⟩
    simp [ServerAuthStep, AuthState.start, MethodReplyAllowed, authPolicy, Ssh.methodName]

theorem server_auth (sid : Bytes) : ServerAuthTraceOk prims authPolicy sid events :=
  ⟨[.reply 9 .userauthSuccess], auth_with_requests events sid auth_requests auth_finals⟩

theorem server_gate : ServerAuthGateOk events (wrongGuessAt .server events) := by
  intro i s m h received _ atLeast
  simp only [event_lookup] at received
  simp [indexed, indexedFrom, events, login] at received
  rcases received with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals first
    | (change True; trivial)
    | (simp [Ssh.msgNum, Ssh.encodeMsg] at atLeast)

theorem banner_rule : BannerTraceOk events := by
  obtain ⟨ks, f, sig, reply⟩ := reply_shape
  simp only [BannerTraceOk, event_lookup]
  simp [events, reply, indexed, indexedFrom]

theorem service_use : ServiceUseTraceOk .server events := by
  intro i m sent
  simp only [event_lookup] at sent
  simp [indexed, indexedFrom, events, reply_value] at sent
  rcases sent with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals constructor
  all_goals intro number
  all_goals first
    | decide +kernel
    | (right; exact ⟨8, 4, alice, .password (nm "secret"), .processed, rfl, rfl⟩)
    | (simp [Ssh.msgNum, Ssh.encodeMsg] at number)

theorem randomness : RandomnessOk prims connection := by
  constructor
  · intro k ki h
    change ownKexinit events k = some ki at h
    have known : [freshOffer config st2][k]? = some ki := by
      simpa only [ownKexinit, own_kexes] using h
    cases k with
    | zero =>
      have eq : ki = freshOffer config st2 := (Option.some.inj known).symm
      subst ki
      rfl
    | succ k =>
      simp at known
  constructor
  · intro k n G hn hG
    cases k with
    | zero =>
      have eq : n = negotiated := by
        have actual : negAt .server events 0 = some (.ok negotiated) := by rfl
        exact (Except.ok.inj (Option.some.inj (actual.symm.trans hn))).symm
      subst n
      have groupEq : G = Ssh.group14 := by
        have actual : dhGroupOf negotiated.kex = some Ssh.group14 := by rfl
        exact (Option.some.inj (actual.symm.trans hG)).symm
      subst G
      exact Or.inl (by rfl)
    | succ k =>
      change negAt .server events (k + 1) = some (.ok n) at hn
      simp [negAt, kexPairMsgs, ownKexinit, own_kexes] at hn
  · intro k ki w j m G hk hw follows
    have noGuess : ∀ k ki, ownKexinit events k = some ki → ki.firstKexFollows = false := by
      intro k ki h
      cases k with
      | zero =>
        have eq : ki = freshOffer config st2 := by
          have actual : ownKexinit events 0 = some (freshOffer config st2) := rfl
          exact (Option.some.inj (actual.symm.trans h)).symm
        subst ki
        rfl
      | succ k => simp [ownKexinit, own_kexes] at h
    rw [noGuess k ki hk] at follows
    cases follows

#print axioms obligations_prims
#print axioms codec_prims
#print axioms randomness
#print axioms kex_outputs
#print axioms may_send_trace
#print axioms send_windows
#print axioms auth_key_blobs
#print axioms host_offers
#print axioms disconnect_rule
#print axioms own_guess
#print axioms peer_guess
#print axioms negotiation_failure
#print axioms dh_reply
#print axioms dh_exchange
#print axioms kex_order
#print axioms unimplemented_order
#print axioms newkeys_ready
#print axioms server_auth
#print axioms server_gate
#print axioms banner_rule
#print axioms service_use

#print axioms channel_shape

#print axioms committed_sends
#print axioms receive_sequence

end SshSpec.Satisfiable.Session
