import SshConnection.Part8

namespace Ssh

namespace RfcExamples

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- RFC 4254 section 4: a local reply-order check, without an established
connection. A forwarding refusal follows its request. -/
private def forwardingRun : Trace :=
  [.recv 0 (.globalRequest true (.tcpipForward (nm "localhost") 8080)) .processed,
   .send .requestFailure]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- Reversing the same events sends an unsolicited reply. -/
private def prematureReplyRun : Trace := forwardingRun.reverse

/- States no RFC rule: a checked example. -/
example : GlobalRepliesTraceOk (fun _ => false) forwardingRun := by
  intro n hn
  rcases n with _ | n
  · simp [GlobalRepliesOk, processedMsgs, sentMsgs, wantReplyGlobals, globalReplies]
  rcases n with _ | n
  · simp [forwardingRun, GlobalRepliesOk, processedMsgs, sentMsgs, wantReplyGlobals, globalReplies]
  rcases n with _ | n
  · simp [forwardingRun, GlobalRepliesOk, processedMsgs, sentMsgs, wantReplyGlobals, globalReplies]
    intro i r m hr hm
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hm
        subst r
        subst m
        trivial
    | succ i => simp at hr
  · simp [forwardingRun] at hn

/- States no RFC rule: a checked example. -/
example : ¬ GlobalRepliesTraceOk (fun _ => false) prematureReplyRun := by
  intro h
  have first := h 1 (by decide)
  simp [prematureReplyRun, forwardingRun, GlobalRepliesOk, processedMsgs,
    sentMsgs, wantReplyGlobals, globalReplies] at first

/-! The following checks cover the complete connection relation. -/

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- RFC 4253 sections 11.4 and 11.1: answer an unknown transport message,
then close. Both packets use the initial cleartext epoch, before NEWKEYS.
Unlike a connection-service reply, UNIMPLEMENTED is allowed at this stage. -/
private def unknownMessageRun : Trace :=
  [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def exampleIdent : Ident := ⟨nm "2.0", nm "example", none⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def unknownMessageConn : Conn where
  side := .client
  ownIdent := exampleIdent
  peerIdent := exampleIdent
  hostKeys := fun _ => none
  hostKeyTrusted := fun _ => false
  secrets := []
  trace := unknownMessageRun
  recvPayloads := [[10]]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- Primitives and account policy are arbitrary: neither is used before key
exchange or authentication. The fixture supplies the mandatory capabilities. -/
private def exampleEnv (P : Prims) (A : AuthPolicy) : Env where
  P := P
  auth := A
  capabilities := ⟨fun _ => true, fun _ => true, fun _ => true,
    fun _ => true, fun _ => true, fun _ => true⟩
  ownLimits := defaultPeerLimits
  peerIndicated := none
  identMode := .strict
  services := fun _ _ => false
  globalSupported := fun _ => false
  chanSupported := fun _ => false
  knownChanType := fun _ => false
  multiStep := fun _ => false

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def unknownReplyPacket : Bytes :=
  unencryptedPacket (encodeMsg (.unimplemented 0)) [0, 0, 0, 0, 0, 0]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def unknownInputPacket : Bytes :=
  unencryptedPacket [10] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessage_get (i : Nat) (e : Ev) :
    [Ev.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed][i]? = some e ↔
      (i = 0 ∧ e = .recv 0 (.unrecognized 10 []) .ignored) ∨
      (i = 1 ∧ e = .send (.unimplemented 0)) ∨ (i = 2 ∧ e = .closed) := by
  rcases i with _ | _ | _ | i <;> simp [eq_comm]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessage_noChannel (ci : ChanInfo) :
    ¬ ChannelAt [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] ci := by
  simp [ChannelAt, unknownMessage_get]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessage_closing (i : Nat) :
    isClosingAt [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] i = true ↔ i = 2 := by
  rcases i with _ | _ | _ | i <;>
    simp [isClosingAt, isDisconnectSendAt, isDisconnectMsg]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- No KEXINIT is in the run, so strict KEX is off. -/
private theorem unknownMessage_strict :
    strictAt .client [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] =
      .off := rfl

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessage_noViolation (i : Nat) (m : Msg) :
    ¬ StrictViolation .client
      [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] i m := by
  intro h
  have := h.1
  rw [unknownMessage_strict] at this
  cases this

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- One packet has no second packet to share its sequence number. -/
private theorem seqNoWrapOk_singleton (strict : Strict) (ignored : List Nat) (p : Bytes) :
    SeqNoWrapOk strict ignored [p] := by
  intro i j hij hj
  simp only [List.length_singleton] at hj
  omega

attribute [local simp] unknownMessage_get unknownMessage_noChannel unknownMessage_closing
  unknownMessage_strict unknownMessage_noViolation

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownReply_wire (P : Prims) (dir : Dir) :
    SendDirectionOk P dir [] defaultPeerLimits
      [encodeMsg (.unimplemented 0)] unknownReplyPacket := by
  refine ⟨[encodeMsg (.unimplemented 0)], [unknownReplyPacket], [[]], rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi : i = 0 := by simpa using hi
    subst i
    refine ⟨EpochState.initial, rfl, rfl, by decide, by decide, ?_⟩
    change SendPacket Framing.initial 35000 0 (encodeMsg (.unimplemented 0)) unknownReplyPacket []
    exact ⟨[0, 0, 0, 0, 0, 0], by decide⟩
  · rfl

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownInput_wire (P : Prims) (dir : Dir) :
    DirectionWire RecvPacketForm P dir [] defaultPeerLimits [[10]] unknownInputPacket [] true := by
  refine ⟨[[10]], [unknownInputPacket], [[]], rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi : i = 0 := by simpa using hi
    subst i
    refine ⟨EpochState.initial, rfl, rfl, Or.inl rfl, by decide, ?_⟩
    change RecvPacketForm Framing.initial 35000 0 [10] unknownInputPacket []
    exact ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · rfl

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The tactic that closes each part of `ConnOk` for the three-event run. -/
local macro "unknown_tac" : tactic => `(tactic| (
  try dsimp only
  try dsimp only [unknownMessageConn, exampleEnv]
  dsimp [GreetingSendValid, ClientGreetingSendValid, Ident.SendValid, exampleIdent,
    PeerIdentOk, RecvLimits, defaultPeerLimits, CapabilitiesOk, sentMsgs,
    unknownMessageRun, Conn.kexOutputs, sendPositions, recvPositions, indexed,
    indexedFrom, isNewkeysMsg, takeSomes, unknownMessage_strict]
  repeat' apply And.intro
  all_goals try exact seqNoWrapOk_singleton _ _ _
  all_goals try dsimp [StrictSendOk, ExtInfoSendOk, IndicatorRoleOk, sentMsgs]
  all_goals try dsimp [RecvMatches, MaySendTraceOk, AuthKeyBlobsSendOk, KexWindowOk,
    BeforeFirstKexOk, DisconnectRule, HandlingOk, UnimplementedTraceOk,
    KexOrderOk, OwnGuessOk, PeerGuessOk, NegotiationFailOk, DhExchangeOk, EcdhExchangeOk,
    GexExchangeOk,
    RandomnessOk, NewkeysReady, HostKeyOffersOk, RecvStopped,
    ServiceUseTraceOk, ClientAuthTraceOk, ClientAuthSigOk,
    GlobalRepliesTraceOk, ChanRepliesTraceOk, OpenRepliesTraceOk,
    ChanSendOk, ChanNumberOk, MaxPacketAdvertTraceOk, ChannelOutcomesOk,
    ProgramOutcomesOk, TerminalTraceOk, GlobalOutcomesOk, ForwardSendOk, X11SendOk,
    ownKexinit, peerKexinit, kexPairMsgs, negAt, sentMsgs, recvSeqMsgs,
    ownWindow, peerWindow, sendPositions, recvPositions, indexed, indexedFrom,
    kexinitOf, isKexinitMsg, isNewkeysMsg, takeSomes,
    kexWindowOk, beforeFirstKexOk, kexAllowed, msgNum, isTransportGeneric,
    Ignorable, isUnrec, isDisconnectMsg, isOpenReply, isDataMsg, advertisedMax,
    MaySendIn, Msg.SendValid, MaySend, GlobalRepliesOk,
    processedMsgs, wantReplyGlobals, globalReplies, unimplementedSent,
    unimplementedOwedSeqs, wrongGuessAt, peerWindow, recvPositions, indexedFrom,
    Conn.dirs, Conn.discardedPackets]
  all_goals try simp_all
  all_goals try rfl
  all_goals try decide
  all_goals try exact unknownReply_wire P _
  all_goals try exact ⟨unknownInputPacket, [], by simp, unknownInput_wire P _⟩
  all_goals try (dsimp [chanRecipient, localNumberOf, kexinitOf]; simp_all)
  all_goals try (intro k; rcases k with _ | k <;> simp_all; rfl)
  all_goals try
    intro n hn
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn' with rfl | rfl | rfl | rfl <;> simp_all))

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_greeting (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    GreetingSendValid c.side c.ownIdent (identLine exampleIdent) ∧
    PeerIdentOk c.side E.identMode (identLine exampleIdent ++ unknownInputPacket) c.peerIdent
      unknownInputPacket ∧
    (unknownInputPacket = [] → c.recvPayloads = []) ∧
    RecvLimits E.ownLimits ∧ RecvMatches c ∧ CapabilitiesOk E.capabilities c.trace := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_sends :
    let c := unknownMessageConn
    let t := c.trace
    MaySendTraceOk c.side t ∧ AuthKeyBlobsSendOk t ∧ KexWindowOk (sentMsgs t) ∧
    BeforeFirstKexOk (sentMsgs t) ∧ DisconnectRule t := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_handling (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    HandlingOk E.P c ∧ UnimplementedTraceOk c.side t ∧ KexOrderOk t := by
  refine ⟨?_, ?_, ?_⟩
  · intro i s m h hi
    change unknownMessageRun[i]? = some _ at hi
    rcases (unknownMessage_get i _).1 hi with ⟨rfl, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> cases he
    exact ⟨fun hv => (unknownMessage_noViolation 0 _ hv).elim, Or.inr (Or.inr (Or.inl rfl))⟩
  · intro n hn
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
      change n ≤ 3 at hn
      omega
    rcases hn' with rfl | rfl | rfl | rfl <;> decide
  · intro k w i s m h hw
    have hk : recvPositions unknownMessageRun isKexinitMsg = [] := rfl
    change ((recvPositions unknownMessageRun isKexinitMsg)[k]?).map _ = _ at hw
    simp [hk] at hw

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_kex (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    (∀ k, OwnGuessOk c.side t k ∧ PeerGuessOk c.side t k ∧ NegotiationFailOk c.side t k ∧
      DhExchangeOk E.P c k ∧ EcdhExchangeOk E.P c k ∧ GexExchangeOk E.P c k) ∧
    NewkeysReady E.P c ∧ HostKeyOffersOk c := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_randomness (P : Prims) (A : AuthPolicy) :
    RandomnessOk (exampleEnv P A).P unknownMessageConn := by
  unknown_tac
  change ∀ k ki, ([] : List KexInit)[k]? = some ki → ki.cookie = P.randomCookie 0 k
  simp

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_wire (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    let kexes := c.kexOutputs E.P
    let strict := strictAt c.side t
    SendDirectionOk E.P c.dirs.1 kexes
      ⟨min E.ownSendLimits.payload (E.peerIndicated.getD defaultPeerLimits).payload,
        min E.ownSendLimits.total (E.peerIndicated.getD defaultPeerLimits).total⟩
      ((sentMsgs t).map encodeMsg) unknownReplyPacket strict ∧
    RecvDirectionSound E.P c.dirs.2 kexes E.ownLimits unknownInputPacket c.recvPayloads
      c.discardedPackets strict ∧
    (RecvStopped c ∨
      RecvDirectionComplete E.P c.dirs.2 kexes E.ownLimits unknownInputPacket c.recvPayloads
        c.discardedPackets strict) := by
  exact ⟨unknownReply_wire P _, ⟨unknownInputPacket, [], by simp, unknownInput_wire P _⟩,
    Or.inl (Or.inl ⟨2, rfl⟩)⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_auth (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    let kexes := c.kexOutputs E.P
    let sid := (sessionId (kexes.map (·.H))).getD []
    ServiceUseTraceOk c.side t ∧
    (c.side = .server → ServerAuthTraceOk E.P E.auth sid t ∧
      ServerAuthGateOk t (wrongGuessAt c.side t) ∧ BannerTraceOk t ∧
      ServiceTraceOk E.services t ∧ ServerSigAlgsOk E.auth t ∧ PublickeySupportedOk E.auth ∧
      PasswordConvertedOk E) ∧
    (c.side = .client → ClientAuthTraceOk E.multiStep t ∧ ClientAuthSigOk E.P sid t) := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_channels (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    let kexes := c.kexOutputs E.P
    GlobalRepliesTraceOk E.globalSupported t ∧ ChanRepliesTraceOk E.chanSupported t ∧
    OpenRepliesTraceOk E.knownChanType t ∧ ChanSendOk t ∧ ChanNumberOk t ∧
    MaxPacketAdvertTraceOk E.P kexes E.ownLimits c ∧
    ChannelOutcomesOk E.chanSupported E.commandAuthorized t c.chanOutcomes ∧
    ProgramOutcomesOk t c.chanOutcomes ∧ TerminalTraceOk t c.chanOutcomes c.terminalSizes ∧
    GlobalOutcomesOk E.globalSupported E.portAvailable t c.globalOutcomes ∧
    ForwardSendOk E.resolveHost t c.globalOutcomes ∧ X11SendOk t c.chanOutcomes c.x11Origins := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_seq :
    let c := unknownMessageConn
    let t := c.trace
    let strict := strictAt c.side t
    SeqNoWrapOk strict [] ((sentMsgs t).map encodeMsg) ∧
    SeqNoWrapOk strict c.discardedPackets c.recvPayloads ∧
    StrictSendOk c.side t ∧ ExtInfoSendOk c.side t ∧ IndicatorRoleOk c.side t := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_ok (P : Prims) (A : AuthPolicy) :
    ConnOk (exampleEnv P A) unknownMessageConn
      (identLine exampleIdent ++ unknownReplyPacket)
      (identLine exampleIdent ++ unknownInputPacket) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := unknownMessageConn_greeting P A
  obtain ⟨s1, s2, s3, s4, s5⟩ := unknownMessageConn_sends
  obtain ⟨s6, s7, s8⟩ := unknownMessageConn_handling P A
  obtain ⟨k1, k2, k3⟩ := unknownMessageConn_kex P A
  obtain ⟨w1, w2, w3⟩ := unknownMessageConn_wire P A
  obtain ⟨a1, a2, a3⟩ := unknownMessageConn_auth P A
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := unknownMessageConn_channels P A
  obtain ⟨q1, q2, q3, q4, q5⟩ := unknownMessageConn_seq
  exact ⟨identLine exampleIdent, unknownReplyPacket, unknownInputPacket, rfl, g1, g2, g3, g4, g5, g6,
    s1, s2, s3, s4, s5, s6, s7, s8, k1, unknownMessageConn_randomness P A, k2, k3, w1, w2, w3,
    a1, a2, a3, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, q1, q2, q3, q4, q5,
    fun h => nomatch h⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The finite conversation answers, then closes. It never waits for input:
key exchange begins immediately after the identification (RFC 4253 §4.2,
`initialKexinitObligation`), so a party that has not sent its KEXINIT may not
stop and wait. At the start it may instead close at once. It reads at the
start only, and there any message of RFC 4253 §11 may arrive instead
(`AnyTimeOk`); after another one it closes. -/
private def unknownMessageParty : Party where
  traces := fun t => t <+: unknownMessageRun ∨ t = [.closed] ∨
    ∃ m h, t = [.recv 0 m h] ∨ t = [.recv 0 m h, .closed]
  blocks := fun _ => False

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageParty_traces (t : Trace) (ht : unknownMessageParty.traces t) :
    t = [] ∨ t = [.recv 0 (.unrecognized 10 []) .ignored] ∨
      t = [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0)] ∨
      t = unknownMessageRun ∨ t = [.closed] ∨
      ∃ m h, t = [.recv 0 m h] ∨ t = [.recv 0 m h, .closed] := by
  rcases ht with ht | ht | ht
  · have hlen := ht.length_le
    have heq := List.prefix_iff_eq_take.mp ht
    change t = unknownMessageRun.take t.length at heq
    have hlen : t.length ≤ 3 := hlen
    have cases : t.length = 0 ∨ t.length = 1 ∨ t.length = 2 ∨ t.length = 3 := by omega
    rcases cases with h | h | h | h <;> simp [h, unknownMessageRun] at heq <;> subst t <;> simp [unknownMessageRun]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht))))

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageParty_wf : unknownMessageParty.Wf := by
  constructor
  · intro t h; exact h.elim
  · intro t ht hopen
    rcases unknownMessageParty_traces t ht with rfl | rfl | rfl | rfl | rfl | ⟨m, h, rfl | rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl ⟨.unimplemented 0, Or.inl (by simp [unknownMessageRun])⟩)
    · exact Or.inr (Or.inr (Or.inl (by simp [unknownMessageRun])))
    · simp [NoDisconnect, unknownMessageRun] at hopen
    · simp [NoDisconnect] at hopen
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, h, Or.inr rfl⟩)))
    · simp [NoDisconnect] at hopen

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageParty_noRun (r : Nat → Ev) : ¬ Run unknownMessageParty r := by
  intro hr
  rcases unknownMessageParty_traces _ (hr 4) with h | h | h | h | h | ⟨m, hh, h | h⟩ <;>
    have := congrArg List.length h <;> simp [runPrefix, unknownMessageRun] at this

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The party never waits and has no infinite run, so every obligation holds. -/
private theorem unknownMessageParty_obliged (o : Obligation) : Obliged unknownMessageParty o := by
  constructor
  · rintro t ⟨h, _⟩; exact h.elim
  · intro r hr
    exact False.elim (unknownMessageParty_noRun r hr)

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The run sends no KEXINIT, so it is never in a re-exchange. -/
private theorem unknownMessageParty_inFlight (side : Side) : InFlightOk side unknownMessageParty := by
  unfold InFlightOk
  intro t m ht _ _ hk _ _
  exfalso
  rcases unknownMessageParty_traces t ht with rfl | rfl | rfl | rfl | rfl | ⟨m, h, rfl | rfl⟩ <;>
    simp [unknownMessageRun, sendPositions, indexed, indexedFrom, isKexinitMsg] at hk

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- It reads only at the start, where it can read any message. -/
private theorem unknownMessageParty_anyTime : AnyTimeOk unknownMessageParty := by
  intro t m _ _ ⟨s, m', h, hr⟩ _ _
  have ht : t = [] := by
    rcases unknownMessageParty_traces _ hr with he | he | he | he | he | ⟨m2, h2, he | he⟩
    · simpa using congrArg List.length he
    · simpa using congrArg List.length he
    · simpa using congrArg List.getLast? he
    · simpa [unknownMessageRun] using congrArg List.getLast? he
    · simpa using congrArg List.getLast? he
    · simpa using congrArg List.length he
    · simpa using congrArg List.getLast? he
  subst ht
  exact ⟨.ignored, Or.inr (Or.inr ⟨m, .ignored, Or.inl rfl⟩)⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageParty_live (P : Prims) (A : AuthPolicy) :
    PartyLive .client P A unknownMessageParty := by
  refine ⟨unknownMessageParty_wf, unknownMessageParty_inFlight .client, ?_⟩
  repeat' first | apply unknownMessageParty_obliged | apply And.intro
  exact unknownMessageParty_anyTime

/- States no RFC rule: a checked example. -/
/-- This run incurs a real response obligation and sends its matching reply
before closure; it does not rely on closure to discharge that obligation. -/
example : (unimplementedObligation .client).owed unknownMessageRun 0 ∧
    (unimplementedObligation .client).met unknownMessageRun 0 := by
  constructor
  · exact ⟨0, 10, [], rfl, by decide, by decide⟩
  · exact ⟨0, 10, [], .ignored, 1, rfl, by decide, rfl⟩


/- States no RFC rule: a checked example. -/
example (P : Prims) (A : AuthPolicy) :
    ConnOk (exampleEnv P A) unknownMessageConn
      (identLine exampleIdent ++ unknownReplyPacket)
      (identLine exampleIdent ++ unknownInputPacket) ∧
    PartyLive .client P A unknownMessageParty ∧
    unknownMessageParty.traces unknownMessageRun :=
  ⟨unknownMessageConn_ok P A, unknownMessageParty_live P A, Or.inl (List.prefix_refl _)⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The local forwarding example cannot be a conforming connection: its
REQUEST_FAILURE precedes NEWKEYS and service establishment. -/
private def prematureServiceConn : Conn :=
  { unknownMessageConn with
    trace := forwardingRun ++ [.closed]
    recvPayloads := [encodeMsg (.globalRequest true (.tcpipForward (nm "localhost") 8080))] }

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def prematureServiceParty : Party where
  traces := fun t => t <+: prematureServiceConn.trace
  blocks := fun t => t = []

/- States no RFC rule: a checked example. -/
example (P : Prims) (A : AuthPolicy) (sendBytes recvBytes : Bytes) :
    ¬ (ConnOk (exampleEnv P A) prematureServiceConn sendBytes recvBytes ∧
      PartyLive .client P A prematureServiceParty ∧
      prematureServiceParty.traces prematureServiceConn.trace) := by
  rintro ⟨h, _⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfirst, _⟩
  change false = true at hfirst
  contradiction

end RfcExamples

end Ssh
