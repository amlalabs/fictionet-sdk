import Quic.Witnesses.Fixtures.Core

section

/-!
# The PTO timer, persistent congestion, bursts and the spin bit

Rules of `rfc/quic` that `QuicSatisfiable` does not reach, each met by a
concrete endpoint that does the work, and, where the RFC says the endpoint
MUST act, broken by doing nothing:

* RFC 9002 6.2.1, 6.2.2.1: a client in the handshake with an Initial in
  flight arms its PTO timer for the Initial space at the time the RFC gives
  (`pto_satisfiable`); a client that leaves the timer unset breaks the rule
  (`pto_unset_fails`, 6.2.2.1: the client MUST set the timer if it has not
  received an acknowledgment for any of its Handshake packets and the
  handshake is not confirmed).
* RFC 9002 7.6.2: two ack-eliciting packets lost 1 s apart with nothing
  acknowledged between them, after a first RTT sample, establish persistent
  congestion with a 300 ms duration (`persistent_satisfiable`); the
  controller then drops to the minimum window (`persistent_step`), and has
  no such step when persistent congestion is not established
  (`persistent_needs_establishing`). The response rule is met by that
  controller (`persistent_response_satisfiable`) and broken by keeping the
  window (`persistent_unreduced_fails`).
* RFC 9002 7 and RFC 9000 13.3: the controller of RFC 9002 meets the
  controller choice rule (`newreno_choice`); a controller that ignores a loss
  does not (`ignoring_choice_fails`).
* RFC 9002 7.7: an unpaced burst within the initial window
  (`burst_satisfiable`), and an unpaced burst above it breaks the rule
  (`burst_fails`).
* RFC 9000 17.4: a client with the spin bit enabled sends the inverse of the
  spin bit of the server's latest packet (`spin_satisfiable`); sending the
  other value breaks the rule (`spin_wrong_fails`).
-/

namespace QuicSpec.RecoverySatisfiable

open QuicSpec QuicSpec.Recovery

/-! ## The PTO timer -/

/-- A client during the handshake: an ack-eliciting Initial sent at 100 ms is
in flight, no Handshake packet is acknowledged, nothing is confirmed, no loss
timer is set. -/
def handshakeClient : PtoState where
  lastAckElicitingSent := fun sp => if sp = .initial then some 100 else none
  ackElicitingInFlight := fun sp => decide (sp = .initial)
  confirmed := false
  lossTimerSet := false
  amplificationBlocked := false
  handshakeAcked := false
  role := .client

/-- The PTO period of each space: 300 ms. -/
def period (_ : Space) : Rat := 300

/-- RFC 9002 6.2.1: the timer is set for the Initial space, one PTO after the
last ack-eliciting Initial was sent. -/
theorem pto_satisfiable :
    PtoTimerOk handshakeClient period (some (.initial, 400)) ∧
      PtoTimerValue handshakeClient period 150 (some (.initial, 400)) := by
  refine ⟨⟨fun h => by simp [handshakeClient] at h, fun t h => by simp at h,
    fun h => by simp [handshakeClient] at h, fun _ _ _ _ => rfl, ?_⟩, ?_⟩
  · intro sp t h _ sp' _ _ last hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [handshakeClient] at hl
    split at hl
    · simp only [Option.some.injEq] at hl
      subst hl
      simp [period]; norm_num
    · cases hl
  · intro sp t h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨by simp [handshakeClient], 100, by simp [handshakeClient], by simp [period]; norm_num⟩

/-- RFC 9002 6.2.2.1: such a client must arm its PTO timer; leaving it unset
breaks the rule. -/
theorem pto_unset_fails : ¬ PtoTimerOk handshakeClient period none :=
  fun h => by simpa using h.2.2.2.1 rfl rfl rfl rfl

/-! ## Persistent congestion -/

/-- RFC 9002 7.6.2: the first and last lost packets, sent at 1000 ms and
2000 ms, both ack-eliciting. -/
def firstLost : SentRecord := ⟨10, 1000, true, true, 1200⟩
def lastLost : SentRecord := ⟨20, 2000, true, true, 1200⟩

/-- RFC 9002 7.6.2: with a persistent congestion duration of 300 ms, a first
RTT sample at 50 ms, and only packets sent before 1000 ms or after 2000 ms
acknowledged, the sender establishes persistent congestion. -/
theorem persistent_satisfiable : PersistentCongestion 300 (some 50) [900, 2100] firstLost lastLost := by
  refine ⟨rfl, rfl, ?_, by simp [firstLost, lastLost]; norm_num, 50, rfl, by simp [firstLost]; norm_num⟩
  intro t m ⟨lo, hi⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · simp [firstLost] at lo; norm_num at lo
  · simp [lastLost] at hi; norm_num at hi

/-- The acknowledgment of 7.6.2 declared both packets lost. -/
def lostPackets : List SentRecord := [firstLost, lastLost]

/-- RFC 9002 7.6.2: "When persistent congestion is declared, the sender's
congestion window MUST be reduced to the minimum congestion window": the
declaration above takes a 30000-byte window to the 2400-byte minimum, and the
step leaves no other window. -/
theorem persistent_step :
    ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
        (.persistentCongestion 300 (some 50) [900, 2100] lostPackets) ⟨2400, some 15000, none⟩ ∧
      ∀ d, ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
          (.persistentCongestion 300 (some 50) [900, 2100] lostPackets) d →
        d.congestionWindow = 2400 := by
  refine ⟨.persistent ⟨firstLost, by simp [lostPackets], lastLost, by simp [lostPackets],
    persistent_satisfiable⟩, fun d h => ?_⟩
  cases h
  rfl

/-- RFC 9002 7.6.2: persistent congestion is declared only when it is
established: when the acknowledgment declared only the later packet lost,
no pair of lost packets spans the duration, and the controller has no
persistent congestion step. -/
theorem persistent_needs_establishing (d : Controller) :
    ¬ ControllerStep 1200 2400 2100 ⟨30000, some 15000, none⟩
        (.persistentCongestion 300 (some 50) [900, 2100] [lastLost]) d := by
  intro h
  cases h with
  | persistent established =>
    obtain ⟨f, hf, l, hl, pc⟩ := established
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hl
    subst hf hl
    have := pc.2.2.2.1
    simp [lastLost] at this
    norm_num at this

/-- An RTT estimator whose 7.6.1 persistent congestion duration, with
kGranularity 1 ms, max_ack_delay 10 ms and the RECOMMENDED
kPersistentCongestionThreshold of 3, is the 300 ms above:
(50 + max(4*10, 1) + 10) * 3. -/
def estimator : RttEstimator := ⟨10, 50, 10⟩

theorem estimator_duration : persistentCongestionDuration 1 10 estimator 3 = 300 := by
  simp [persistentCongestionDuration, estimator]
  norm_num

/-- RFC 9002 7.6.2: the controller that took the step above meets the
response rule. -/
theorem persistent_response_satisfiable :
    PersistentCongestionResponseOk 2400 1 10 estimator 3 (some 50) [900, 2100] lostPackets
      ⟨2400, some 15000, none⟩ :=
  fun _ => rfl

/-- RFC 9002 7.6.2: "the sender's congestion window MUST be reduced to the
minimum congestion window": a sender that keeps its 30000-byte window after
the declaration breaks the rule. -/
theorem persistent_unreduced_fails :
    ¬ PersistentCongestionResponseOk 2400 1 10 estimator 3 (some 50) [900, 2100] lostPackets
      ⟨30000, some 15000, none⟩ := by
  intro h
  have := h (by
    rw [estimator_duration]
    exact ⟨firstLost, by simp [lostPackets], lastLost, by simp [lostPackets],
      persistent_satisfiable⟩)
  simp at this

/-! ## The choice of controller -/

/-- RFC 9002 7: a sender whose controller is the one of this document meets
the rule. -/
theorem newreno_choice : ControllerChoiceOk 1200 2400 (ControllerStep 1200 2400) id False :=
  .inl fun _ _ _ _ h => h

/-- A controller that ignores every event: its window never moves. -/
def ignoring (_ : Rat) (c : Controller) (_ : CongestionEvent) (d : Controller) : Prop := d = c

/-- RFC 9000 13.3: "Upon detecting losses, a sender MUST take appropriate
congestion control action": a controller that ignores a loss is not the
controller of RFC 9002 (7.3.1: "The sender MUST exit slow start and enter a
recovery period when a packet is lost"), so without another conforming
controller the sender breaks the rule. -/
theorem ignoring_choice_fails :
    ¬ ControllerChoiceOk 1200 2400 ignoring id False := by
  rintro (h | h)
  · have step := h 5 (Controller.initial 12000) (.lost 4) (Controller.initial 12000) rfl
    cases step with
    | lossInRecovery inRecovery =>
      obtain ⟨s, hs, _⟩ := inRecovery
      simp [Controller.initial] at hs
  · exact h
/-! ## Bursts -/

/-- RFC 9002 7.7: an unpaced burst of ten 1200-byte packets fits the initial
window of 12000 bytes. -/
theorem burst_satisfiable : BurstOk false 12000 12000 := .inr (le_refl _)

/-- RFC 9002 7.7: "Senders MUST either use pacing or limit such bursts": an
unpaced burst above the initial window breaks the rule. -/
theorem burst_fails : ¬ BurstOk false 12000 13200 := by
  rintro (h | h)
  · cases h
  · omega

/-! ## The spin bit -/

/-- 17.4: a client that has seen server packet 7 with the spin bit 1. -/
def spinEvents : List SpinEvent := [.recv 7 true]

def policy : SpinPolicy := ⟨15, 1, true, false, True⟩

/-- RFC 9000 17.4: a client with the spin bit enabled (selector 3, in the
enabled 15 of 16) sends the inverse of the value it last received: 0. -/
theorem spin_satisfiable : SpinBitOk .client true policy 3 spinEvents false :=
  ⟨⟨⟨by decide, by decide, trivial⟩, by decide, fun _ => ⟨rfl, rfl, by decide⟩⟩, fun _ => by decide⟩

/-- RFC 9000 17.4: "If the spin bit is enabled for the connection, the
endpoint ... sets the spin bit in the packet header to the currently stored
value when a 1-RTT packet is sent on that path": sending the other value
breaks the rule. -/
theorem spin_wrong_fails : ¬ SpinBitOk .client true policy 3 spinEvents true := by
  rintro ⟨-, h⟩
  have := h rfl
  revert this
  decide

end QuicSpec.RecoverySatisfiable

end

section

/-!
# Stateless Reset and Version Negotiation can be met, and bind

Two exchanges of `rfc/quic` that `QuicSatisfiable` does not reach, each
checked against the sender rules and the receiver rules:

* Stateless Reset (RFC 9000 10.3). A server that lost the state of a
  connection answers a client's 50-byte 1-RTT packet with a 40-byte
  Stateless Reset carrying the token the client holds
  (`reset_sent`: `StatelessResetSendOk`). The client receives it as a
  Stateless Reset (`reset_received`: `CoalescedRecvAllowed` with the
  `statelessReset` outcome), and that is the only outcome its rules allow:
  10.3.1 "the endpoint MUST enter the draining period and not send any
  further packets on this connection" (`reset_must_drain`). Doing nothing
  (discarding the datagram) is not allowed.
* Version Negotiation (RFC 9000 6, 17.2.1). A client that supports only
  QUIC version 2 opens a connection; the server, which supports only
  version 1, answers with a Version Negotiation packet listing version 1
  (`vn_sent`: `VnDatagramSendOk`). The client may abandon the attempt
  (`vn_abandon`), and must: it may neither discard the packet nor negotiate
  (`vn_must_abandon`, 6.2: "A client that supports only this version MUST
  abandon the current connection attempt").
-/

namespace QuicSpec.ResetVnSatisfiable

open QuicSpec QuicSpec.PacketWire QuicSpec.Satisfiable

/-! ## Stateless Reset -/

/-- The token the server issued with the client's connection ID to the
server (10.3), which the client holds for it. -/
def token : Bytes := List.replicate 16 0xa5

/-- The client's 1-RTT packet that triggers the reset: 50 bytes. -/
def trigger : Bytes := 0x41 :: List.replicate 49 0x33

/-- 10.3: the Stateless Reset: Header Form 0, Fixed Bit 1 (0x40), 23
unpredictable bytes, then the token; 40 bytes in all. -/
def reset : Bytes := 0x40 :: List.replicate 23 0x55 ++ token

/-- RFC 9000 10.3, 10.3.3: the server, with no state for the connection,
sends a Stateless Reset smaller than the trigger. -/
theorem reset_sent : StatelessResetSendOk True False trigger token reset :=
  ⟨trivial, ⟨by decide, by decide, by decide, by decide⟩, by decide, fun _ => by decide⟩

/-- The client's connection: its own connection ID `clientCid` (sequence 0)
and the server's, `[1, ..., 8]`, with the server's token; it is in the
handshake-confirmed 1-RTT phase and the reset arrives as datagram `w`. -/
def clientCid : Bytes := [21, 22, 23, 24, 25, 26, 27, 28]

def clientConn (w : Bytes) (processed : Prop) : RecvConn where
  role := .client
  cidLen := 8
  originalVersion := .v1
  negotiatedVersion := .v1
  originalDcid := [9, 9, 9, 9, 9, 9, 9, 9]
  retryScid := none
  sawServerInitialOrRetry := True
  datagramLen := w.length
  expected := fun _ => 1
  processed := fun _ n => n = 0
  dropBelow := fun _ => 0
  initialAbandoned := True
  helloBeforeRetry := none
  curGen := 0
  pnGen := fun _ => none
  peerUpdateUnacked := False
  firstInDatagram := True
  datagramProcessed := processed
  datagramTail := w.drop (w.length - 16)
  resetTokens := [token]
  peerScid := some [1, 2, 3, 4, 5, 6, 7, 8]
  pnsBeforeRetry := fun _ _ => False
  authFailures := 0
  smallRecv := false
  keysHeld := fun pt v g => pt = .oneRtt ∧ v = .v1 ∧ g ≤ 1
  oneRttKeysReady := True
  peerHandshakeConfirmed := True
  acknowledgedCurrentKeyPhase := False
  peerMayUpdate := True
  nextKeysDeferred := False
  localCids := [clientCid]
  activeIssuedCids := [clientCid]
  issuedCidSeqs := [(0, clientCid)]
  addrMatches := False

theorem clientConn_ok (w : Bytes) (processed : Prop) : RecvConnOk (clientConn w processed) := by
  refine ⟨by simp [clientConn], fun sp => by simp [clientConn, pnMax], fun sp => by simp [clientConn],
    fun _ => trivial, by simp [clientConn], fun h => h.elim, fun c m => m,
    fun c m => ⟨0, by simpa [clientConn] using m⟩, fun n d m h h' => ?_,
    fun _ => ⟨by simp [clientConn], fun _ _ => by simp [clientConn], fun h => by simp [clientConn] at h⟩,
    fun h => by simp [clientConn] at h⟩
  simp only [clientConn, List.mem_singleton, Prod.mk.injEq] at h h'
  rw [h.1, h'.1]

theorem reset_short : ¬ IsLong reset := by unfold IsLong byte0; decide

/-- 5.2: the bytes where a Destination Connection ID would be are none of the
client's connection IDs, so the reset is not a packet of the connection. -/
theorem reset_unmatched (processed : Prop) : ¬ DcidMatches (clientConn reset processed) reset := by
  rintro ⟨d, hd, m⟩
  rcases hd with ⟨long, -⟩ | ⟨-, -, rfl⟩
  · exact reset_short long
  · revert m
    simp only [clientConn]
    decide

/-- RFC 9000 10.3.1: the comparison is due and matches. -/
theorem reset_due (gcm : AesGcm128) (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) :
    MustTreatAsReset (clientConn reset False) gcm P suite hpKey aead reset :=
  ⟨trivial, fun h => h, ⟨by decide, by simp [clientConn]; decide⟩,
    fun ⟨nd, _⟩ => nd (.inl (reset_unmatched False))⟩

/-- RFC 9000 10.3.1: the client treats the datagram as a Stateless Reset. -/
theorem reset_allowed (gcm : AesGcm128) (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) :
    RecvAllowed (clientConn reset False) gcm P suite hpKey aead clientRecv none reset .statelessReset :=
  ⟨clientConn_ok _ _, server_recv_ok, rfl, fun h => absurd h (reset_unmatched False),
    (reset_due gcm P suite hpKey aead).2.2.1⟩

/-- RFC 9000 10.3.1: "If the last 16 bytes of the datagram are identical in
value to a stateless reset token, the endpoint MUST enter the draining
period and not send any further packets on this connection." No other
outcome is allowed: not discarding, buffering, accepting or closing. -/
theorem reset_must_drain (gcm : AesGcm128) (P : HpPrims) (suite : Aead) (hpKey : HpKeys)
    (aead : AeadOpen) (o : Outcome) (h : o ≠ .statelessReset)
    (allowed : RecvAllowed (clientConn reset False) gcm P suite hpKey aead clientRecv none reset o) : False := by
  have due := reset_due gcm P suite hpKey aead
  have mdh : MustDiscardHeader (clientConn reset False) gcm reset := .inl (reset_unmatched False)
  obtain ⟨-, -, -, -, ok⟩ := allowed
  cases o with
  | statelessReset => exact h rfl
  | discard => exact ok.1 due
  | buffer => exact ok.1 mdh
  | accept p n fs => exact ok.1 mdh
  | close e =>
    obtain ⟨-, spec, -, exact⟩ := ok
    rcases exact with ⟨nr, -⟩ | ⟨nr, -⟩ | ⟨nm, -⟩ | ⟨nm, -⟩
    · exact nr due
    · exact nr due
    · exact nm mdh
    · exact nm mdh

/-- RFC 9000 12.2, 10.3.1: the whole datagram, with its one attempt. -/
theorem reset_received (gcm : AesGcm128) (P : HpPrims) (suite : Aead) (hpKey : HpKeys) (aead : AeadOpen) :
    CoalescedRecvAllowed gcm P suite hpKey aead clientRecv reset
      [⟨clientConn reset False, none, .statelessReset⟩] := by
  refine ⟨[reset], reset, List.replicate 8 0x55, .packet (by decide) (.inl ⟨reset_short, rfl, rfl⟩) .empty,
    rfl, ⟨_, rfl, .inl (.inr ⟨reset_short, by decide, by decide⟩)⟩, ?_, ?_⟩
  · refine .cons ?_ (fun next rest h => by simp at h) .nil
    simp only [clientRecv, serverRecv, Bool.false_eq_true, ite_false]
    exact .inl (reset_allowed gcm P suite hpKey aead)
  · intro i a h
    match i, h with
    | 0, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨rfl, rfl, by simp [clientConn], ?_⟩
      simp [clientConn]

/-! ## Version Negotiation -/

/-- The Destination Connection ID of the client's first Initial. -/
def firstDcid : Bytes := List.replicate 8 9

/-- RFC 9000 17.2.1: Version 0, the client's Source Connection ID echoed as
Destination, its Destination Connection ID as Source, then version 1. -/
def vnPacket : Packet := .versionNegotiation 0 clientCid firstDcid [1]

def vnWire : Bytes :=
  [UInt8.ofNat (0x80 + 0)] ++ beBytes 4 0 ++ [UInt8.ofNat clientCid.length] ++ clientCid ++
    [UInt8.ofNat firstDcid.length] ++ firstDcid ++ [1].flatMap (beBytes 4)

theorem vn_image : PacketImage 0 vnPacket vnWire 0 :=
  ⟨by decide, by decide, by decide, by simp, rfl, rfl⟩

/-- The server has received the client's 1200-byte Initial (8.1) on an
unvalidated path. -/
def serverDg : DatagramSendCtx := ⟨.server, True, 1200, 0, false, 1200, False⟩

/-- RFC 9000 5.2.2, 6.1, 17.2.1, 12.2, 8.1: the server, which supports only
version 1, answers the client's version 2 Initial (Version 0x6b3343cf, in a
1200-byte datagram) with a Version Negotiation packet that lists version 1,
alone in its datagram and within the anti-amplification limit. -/
theorem vn_sent :
    VnDatagramSendOk serverDg (fun v => v = .v1) [.v1] Version.v2.wire 1200 firstDcid clientCid
      vnPacket vnWire := by
  refine ⟨rfl, ⟨by decide, ?_, le_refl _, rfl, rfl, ?_, ⟨1, by simp, .v1, rfl, rfl⟩⟩,
    fun v m => by simpa using m, ⟨fun v m => by simp at m; subst m; simp [Version.wire],
      fun v m => .inl ⟨.v1, by simp, by simpa [Version.wire] using m⟩⟩, vn_image, ?_⟩
  · rintro ⟨v, hv, sv⟩
    subst sv
    simp [Version.wire] at hv
  · intro x m
    simp only [List.mem_singleton] at m
    subst m
    exact .inl ⟨.v1, rfl, rfl⟩
  · refine ⟨by simp, by simp, fun _ _ _ => by simp, fun i h => by simp at h, ?_, fun h => by
      simp [serverDg] at h, fun _ ⟨p, m, init, _⟩ => ?_, fun _ => by
      simp only [serverDg]; decide, ?_, ?_, fun p m => by simp [SmallPacketOk, serverDg], fun h => h.elim⟩
    · intro p mp q mq
      simp only [List.mem_singleton] at mp mq
      subst mp mq
      rfl
    · simp only [List.mem_singleton] at m
      subst m
      simp [SentPacket.isInitial, vnPacket, Packet.packetType?] at init
    · rintro ⟨p, m, d, hd⟩
      simp only [List.mem_singleton] at m
      subst m
      simp at hd
    · rintro ⟨p, m, d, hd⟩
      simp only [List.mem_singleton] at m
      subst m
      simp at hd

/-- The client's receive rule for the packet: it supports only version 2,
it has processed nothing, its connection ID is `clientCid`, and it chose
`firstDcid`. -/
def vnRecv : VnOutcome → Prop :=
  VnRecvAllowed .client False .v2 (fun v => v = .v2) (fun d => d = clientCid) firstDcid vnWire

theorem vn_decode : VnDecode vnWire vnPacket :=
  ⟨by unfold IsLong byte0; decide, by decide, vn_image⟩

theorem vn_valid : ¬ VnMustDiscard False .v2 (fun d => d = clientCid) firstDcid vnPacket := by
  simp [VnMustDiscard, vnPacket, Version.wire]

/-- RFC 9000 6.2: the client abandons the connection attempt. -/
theorem vn_abandon : vnRecv .abandon :=
  ⟨rfl, vnPacket, vn_decode, vn_valid, fun ⟨v, hv, m⟩ => by
    subst hv
    simp [Version.wire] at m⟩

/-- RFC 9000 6.2: "A client that supports only this version of QUIC MUST
abandon the current connection attempt if it receives a Version Negotiation
packet, with the following two exceptions." It may not discard the packet, and has no
version to negotiate. -/
theorem vn_must_abandon : ¬ vnRecv .discard ∧ ¬ vnRecv .negotiate := by
  refine ⟨?_, fun ⟨_, p, dp, _, listed⟩ => ?_⟩
  rotate_left
  · obtain ⟨rfl, -⟩ := packetImage_unique dp.2.2 vn_decode.2.2
    obtain ⟨v, hv, m⟩ := listed
    subst hv
    simp [Version.wire] at m
  rintro (server | nodec | ⟨p, dp, must⟩)
  · cases server
  · exact nodec ⟨_, vn_decode⟩
  · obtain ⟨rfl, -⟩ := packetImage_unique dp.2.2 vn_decode.2.2
    exact vn_valid must

end QuicSpec.ResetVnSatisfiable

end

section

/-!
# Compatible version negotiation can be met, and binds

RFC 9368 and RFC 9369: a client that supports QUIC versions 1 and 2 starts
in version 1 and lists both in its Version Information; the server, which
has both fully deployed, negotiates version 2 (compatible with 1, RFC 9369
4) and sends its own Version Information with version 2 chosen. The whole
authenticated exchange meets `VersionInformationExchangeOk`
(`exchange_satisfiable`): the client's selection policy, both send
obligations, and both endpoints' validation of the other's parameter.

And the rules bind:

* `silent_client_fails`: RFC 9369 4, "Any QUIC endpoint that supports QUIC
  version 2 MUST send, process, and validate the version_information
  transport parameter": a client that supports version 2 and sends no
  Version Information breaks the exchange.
* `downgrade_detected`: RFC 9368 4: a server parameter whose Chosen Version
  is not the negotiated version is a violation; the client may not accept
  it, and must close with VERSION_NEGOTIATION_ERROR.
* `compatible_satisfiable`, `unconverted_must_abort`: the server's compatible
  negotiation (RFC 9368 2.3), and a server that cannot convert the first
  flight and does not abort breaks it.
* `incompatible_satisfiable`, `abort_with_listed_fails`: the client's
  incompatible negotiation (RFC 9368 2.1), and aborting while a supported
  version is listed breaks it.
-/

namespace QuicSpec.VersionInfoSatisfiable

open QuicSpec QuicSpec.PacketWire

def v2wire : Nat := 0x6b3343cf

theorem v1_wire : Version.v1.wire = 1 := rfl
theorem v2_wire : Version.v2.wire = v2wire := rfl

/-- The client's selection policy (RFC 9368 2.1): version 1 if listed,
else version 2 if listed. -/
def select (offered : List Nat) : Option Version :=
  if 1 ∈ offered then some .v1 else if v2wire ∈ offered then some .v2 else none

/-- The observations of the exchange: no Version Negotiation, first flight
and original version 1, negotiated version 2. -/
def ctx : VersionInformationCtx where
  role := .client
  original := .v1
  firstFlight := .v1
  negotiated := .v2
  clientAvailable := [1, v2wire]
  actedOnVn := none
  supported := fun _ => True
  selectVersion := select

def clientInfo : VersionInformation := ⟨1, [1, v2wire]⟩
def serverInfo : VersionInformation := ⟨v2wire, [1, v2wire]⟩

def encode (i : VersionInformation) : Bytes := beBytes 4 i.chosen ++ i.available.flatMap (beBytes 4)

def clientParam : Option Bytes := some (encode clientInfo)
def serverParam : Option Bytes := some (encode serverInfo)

theorem client_parsed : VersionInformationParsed .client clientInfo (encode clientInfo) := by
  simp [VersionInformationParsed, VersionInformationEnc, encode, clientInfo, v2wire]

theorem server_parsed (role : Role) : VersionInformationParsed role serverInfo (encode serverInfo) := by
  simp [VersionInformationParsed, VersionInformationEnc, encode, serverInfo, v2wire]

/-- RFC 9368 3: a Version Information payload has one reading. -/
theorem enc_unique {i j : VersionInformation} {p : Bytes} (hi : VersionInformationEnc i p)
    (hj : VersionInformationEnc j p) : i = j := by
  obtain ⟨ci, ai, rfl⟩ := hi
  obtain ⟨cj, aj, e⟩ := hj
  obtain ⟨h1, h2⟩ := append_inj_len e (by simp)
  have pw : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
  have c := beBytes_inj (by rw [← pw]; exact ci) (by rw [← pw]; exact cj) h1
  have a := flatMap_beBytes_inj ai aj h2
  cases i
  cases j
  simp_all

theorem effective_client {c : VersionInformationCtx} {info : VersionInformation} (hr : c.role = .server)
    (h : EffectiveVersionInformation c clientParam info) : info = clientInfo := by
  rcases h with ⟨payload, hp, parsed⟩ | ⟨-, role, -⟩
  · simp only [clientParam, Option.some.injEq] at hp
    subst hp
    exact enc_unique parsed.1 client_parsed.1
  · rw [hr] at role
    cases role

theorem effective_server {c : VersionInformationCtx} {info : VersionInformation}
    (h : EffectiveVersionInformation c serverParam info) : info = serverInfo := by
  rcases h with ⟨payload, hp, parsed⟩ | ⟨hp, -⟩
  · simp only [serverParam, Option.some.injEq] at hp
    subst hp
    exact enc_unique parsed.1 (server_parsed .server).1
  · cases hp

theorem selection_ok : VersionSelectionOk ctx := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro offered selected h
    simp only [ctx, select] at h ⊢
    split at h
    · cases h
      exact ⟨trivial, by simpa [v1_wire]⟩
    · split at h
      · cases h
        exact ⟨trivial, by simpa [v2_wire]⟩
      · cases h
  · intro offered
    simp only [ctx, select]
    constructor
    · rintro ⟨v, -, m⟩
      cases v
      · simp [v1_wire] at m
        simp [m]
      · simp [v2_wire] at m
        split <;> simp_all
    · rintro ⟨v, h⟩
      split at h
      · exact ⟨.v1, trivial, by simpa [v1_wire]⟩
      · split at h
        · exact ⟨.v2, trivial, by simpa [v2_wire]⟩
        · cases h
  · intro left right agree
    have a1 := agree .v1 trivial
    have a2 := agree .v2 trivial
    simp only [v1_wire, v2_wire] at a1 a2
    simp only [ctx, select, a1, a2]
  · intro offered m
    simp only [ctx, v1_wire] at m
    simp [ctx, select, m]

theorem client_accepts : VersionInformationAcceptAllowed { ctx with role := .client } serverParam := by
  intro e h
  cases h with
  | malformed hp np =>
    simp only [serverParam, Option.some.injEq] at hp
    subst hp
    exact np ⟨_, server_parsed _⟩
  | serverChosen hr => cases hr
  | clientChosen _ eff ne =>
    rw [effective_server eff] at ne
    exact ne rfl
  | clientNotOffered _ eff nm =>
    rw [effective_server eff] at nm
    exact nm (by simp [ctx, serverInfo])
  | clientDowngrade _ acted => cases acted
  | missingAfterVn _ acted => cases acted

theorem server_accepts : VersionInformationAcceptAllowed { ctx with role := .server } clientParam := by
  intro e h
  cases h with
  | malformed hp np =>
    simp only [clientParam, Option.some.injEq] at hp
    subst hp
    exact np ⟨_, client_parsed⟩
  | serverChosen _ eff ne =>
    rw [effective_client rfl eff] at ne
    exact ne rfl
  | clientChosen hr => cases hr
  | clientNotOffered hr => cases hr
  | clientDowngrade hr => cases hr
  | missingAfterVn hr => cases hr

/-- RFC 9368 2.3, 3, 4 and RFC 9369 4: the client starts in version 1, the
server negotiates version 2, both send and validate Version Information, and
the exchange meets every rule. -/
theorem exchange_satisfiable :
    VersionInformationExchangeOk ctx true true [.v1, .v2] clientParam serverParam := by
  refine ⟨selection_ok, ⟨fun _ => trivial, fun _ => rfl⟩, fun _ => rfl, ?_, ?_, ?_, fun _ _ => trivial,
    fun _ => by simp [ctx, v2_wire], server_accepts, client_accepts⟩
  · refine ⟨fun _ => rfl, fun payload hp => ⟨clientInfo, ?_, rfl, fun _ => ?_, fun h => by cases h⟩⟩
    · simp only [clientParam, Option.some.injEq] at hp
      subst hp
      exact client_parsed
    · intro v m
      simp only [clientInfo, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> exact .inl (by decide)
  · refine ⟨fun _ => rfl, fun payload hp => ⟨serverInfo, ?_, rfl, fun h => (by cases h), fun _ => ⟨?_, ?_⟩⟩⟩
    · simp only [serverParam, Option.some.injEq] at hp
      subst hp
      exact server_parsed _
    · intro v
      cases v <;> simp [serverInfo, Version.wire, v2wire]
    · intro v m
      simp only [serverInfo, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact .inl ⟨.v1, by simp, rfl⟩
      · exact .inl ⟨.v2, by simp, rfl⟩
  · exact ⟨clientInfo, client_parsed, rfl⟩

/-! ## The rules bind -/

/-- RFC 9369 4: "Any QUIC endpoint that supports QUIC version 2 MUST send,
process, and validate the version_information transport parameter": a client
that supports version 2 and sends none breaks the exchange. -/
theorem silent_client_fails :
    ¬ VersionInformationExchangeOk { ctx with clientAvailable := [] } true true [.v1, .v2] none
      serverParam := by
  rintro ⟨-, -, -, ⟨send, -⟩, -⟩
  cases send rfl

/-- The server's parameter rewritten by an attacker to choose version 1. -/
def forgedServerParam : Option Bytes := some (encode ⟨1, [1, v2wire]⟩)

/-- RFC 9368 4: a server Chosen Version that is not the negotiated version
is a violation: the client may not accept it, and the error it must close
with is VERSION_NEGOTIATION_ERROR. -/
theorem downgrade_detected :
    ¬ VersionInformationAcceptAllowed { ctx with role := .client } forgedServerParam ∧
      VersionInformationViolation { ctx with role := .client } forgedServerParam
        .versionNegotiationError := by
  have v : VersionInformationViolation { ctx with role := .client } forgedServerParam
      .versionNegotiationError :=
    .clientChosen (info := ⟨1, [1, v2wire]⟩) rfl
      (.inl ⟨_, rfl, by simp [VersionInformationParsed, VersionInformationEnc, encode, v2wire]⟩)
      (by simp [ctx, v2_wire, v2wire])
  exact ⟨fun h => h _ v, v⟩


/-! ## The server's negotiation (RFC 9368 2.2, 2.3) and the client's (2.1) -/

/-- RFC 9368 2.3: the server, supporting both versions, negotiates version 2
from the client's Chosen Version 1 and its Available Versions, and converts
the first flight. -/
theorem compatible_satisfiable :
    Connection.CompatibleNegotiationOk (fun _ => True) [1, v2wire] .v1 .v2 true false :=
  ⟨trivial, .inr (by simp [v2_wire]), .inr (.inl ⟨rfl, rfl⟩), fun h => by cases h⟩

/-- RFC 9368 2.3: "if the server is unable to convert the first flight, it
MUST abort the handshake": a server that neither converts nor aborts breaks
the rule. -/
theorem unconverted_must_abort :
    ¬ Connection.CompatibleNegotiationOk (fun _ => True) [1, v2wire] .v1 .v2 false false :=
  fun ⟨_, _, _, h⟩ => by cases h rfl

/-- RFC 9368 2.1: a client that supports only version 2, receiving a Version
Negotiation packet that lists version 2, selects it. -/
theorem incompatible_satisfiable :
    Connection.IncompatibleNegotiationOk (· = .v2) [v2wire] (some .v2) :=
  ⟨rfl, by simp [v2_wire]⟩

/-- RFC 9368 2.1: "If it doesn't find one, it SHALL abort the connection
attempt. Otherwise, it SHALL select a mutually supported version": a client
that aborts although the list has a version it supports breaks the rule. -/
theorem abort_with_listed_fails :
    ¬ Connection.IncompatibleNegotiationOk (· = .v2) [v2wire] none :=
  fun h => h .v2 rfl (by simp [v2_wire])
end QuicSpec.VersionInfoSatisfiable

end

section

/-!
# 0-RTT can be met, and binds

RFC 9000 7.4.1 and 17.2.3: a client resuming a connection sends its request
in a 0-RTT packet, checked against the transport parameters it remembered
from the earlier connection; the server accepts the 0-RTT data and keeps
every remembered limit; the client takes the handshake-only parameters from
the new handshake.

* `zero_rtt_sends`: the client's 0-RTT payload, the request "GET" on stream
  0, meets `PayloadSendOk` in a 0-RTT packet, and the limits it is checked
  against are the remembered ones (`ZeroRttSendCtxOk`).
* `server_accepts`: the server, which restored the remembered values and
  raises the connection data limit, may accept (`ZeroRttAcceptOk`).
* `handshake_only_ok`: the client uses the server's new ack_delay_exponent
  and the default max_ack_delay (`HandshakeOnlyParametersOk`).

And the rules bind:

* `updated_limit_fails`: a client that checks its 0-RTT frames against a
  MAX_DATA value it learned in this connection breaks `ZeroRttSendCtxOk`.
* `lowered_limit_fails`: a server that accepts 0-RTT while lowering the
  stream data limit breaks `ZeroRttAcceptOk`.
* `remembered_parameter_fails`: a client that keeps the remembered
  ack_delay_exponent breaks `HandshakeOnlyParametersOk`.
-/

namespace QuicSpec.ZeroRttSatisfiable

open QuicSpec QuicSpec.WireProofs QuicSpec.Satisfiable

/-- The transport parameters the client remembered with its session ticket
(7.4.1). -/
def remembered : ZeroRttLimits := ⟨2, 1000, 1000, 1000, 1000, 100, 100⟩

/-- The client writing a 0-RTT packet: no handshake complete yet, and the
limits of `remembered`. -/
def zeroCtx : SendCtx :=
  { clientCtx with pt := .zeroRtt, handshakeComplete := False, confirmed := False }

def frames : List Frame := [.stream 0 0 request true]

def payload : Bytes := frames.flatMap frameBytes

theorem fields : ∀ f ∈ frames, FieldsOk f := by
  intro f mem
  simp only [frames, List.mem_singleton] at mem
  subst mem
  simp [FieldsOk, request, varintMax, Wire.Varint.max]

/-- RFC 9000 7.4.1: the limits the client checks its 0-RTT frames against
are the remembered ones. -/
theorem remembered_limits : ZeroRttSendCtxOk remembered zeroCtx := by
  intro _
  refine ⟨rfl, rfl, fun s => ?_, fun d => ?_, rfl⟩
  · simp only [zeroCtx, clientCtx, remembered, ZeroRttLimits.streamData]
    split <;> simp
  · cases d <;> rfl

/-- RFC 9000 2.2, 3.1, 4.1, 7.4.1, 12.4, 17.2.3: the client's 0-RTT payload
meets every rule on sending it. -/
theorem zero_rtt_payload : PayloadSendOk zeroCtx clientSend frames payload := by
  refine ⟨?_, ?_, by simp [frames], ?_, frames_enc_exists fields⟩
  · refine ⟨by simp [zeroCtx, clientCtx, varintMax, Wire.Varint.max], fun _ => by
      simp [zeroCtx, clientCtx, varintMax, Wire.Varint.max], fun _ => by simp [zeroCtx, clientCtx],
      by simp [zeroCtx, clientCtx]⟩
  · refine ⟨?_, fun _ => by simp [clientSend], fun _ _ => rfl, by simp [clientSend]⟩
    simp only [clientSend]
    exact (sum_zero _).symm
  · refine .cons ?_ .nil
    refine ⟨by simp [Frame.PermittedIn, Frame.pkts, zeroCtx, clientCtx], ?_, ?_⟩
    · intro s hs
      simp only [Frame.streamId?, Option.some.injEq] at hs
      subst hs
      refine ⟨fun _ => by decide, fun h => by simp [zeroCtx, clientCtx, streamInitiator] at h,
        fun _ => ⟨by simp [RecvOnly, streamDir], by simp [clientSend], by simp [clientSend]⟩,
        fun h => h.elim⟩
    · simp only
      refine ⟨by simp [clientSend], by simp [clientSend], by
        simp [request, varintMax, Wire.Varint.max], by simp [zeroCtx, clientCtx, request], ?_,
        by simp [clientSend], fun _ => by simp [clientSend]⟩
      simp [SendState.advance, clientSend, zeroCtx, clientCtx, request]

/-- The server's transport parameters of this handshake: the remembered
values, with a higher connection data limit. -/
def current : ZeroRttLimits := ⟨2, 4000, 1000, 1000, 1000, 100, 100⟩

/-- RFC 9000 7.4.1: the server restored the remembered values and lowers
none of them, so it may accept the 0-RTT data. -/
theorem server_accepts : ZeroRttAcceptOk (some remembered) current true :=
  fun _ => ⟨remembered, rfl, by simp [ZeroRttLimitsKept, remembered, current]⟩

/-- The server's handshake-only parameters: an ack_delay_exponent of 4, no
max_ack_delay, and its connection IDs and token. -/
def sent : HandshakeOnlyParameters :=
  ⟨some 4, none, some [1, 2, 3, 4], some [5, 6, 7, 8], none, none, some (List.replicate 16 9)⟩

/-- What the client uses: the server's values and the 25 ms default. -/
def used : HandshakeOnlyParameters :=
  ⟨some 4, some 25, some [1, 2, 3, 4], some [5, 6, 7, 8], none, none, some (List.replicate 16 9)⟩

/-- RFC 9000 7.4.1: "The client MUST use the server's new values in the
handshake instead; if the server does not provide new values, the default
values are used." -/
theorem handshake_only_ok : HandshakeOnlyParametersOk sent used :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- RFC 9000 7.4.1, all three at once. -/
theorem zero_rtt_satisfiable :
    PayloadSendOk zeroCtx clientSend frames payload ∧ ZeroRttSendCtxOk remembered zeroCtx ∧
      ZeroRttAcceptOk (some remembered) current true ∧ HandshakeOnlyParametersOk sent used :=
  ⟨zero_rtt_payload, remembered_limits, server_accepts, handshake_only_ok⟩

/-! ## The rules bind -/

/-- RFC 9000 7.4.1: "it MUST NOT use updated values that it learns from the
server's updated transport parameters or from frames received in 1-RTT
packets": checking 0-RTT frames against a larger MAX_DATA breaks the rule. -/
theorem updated_limit_fails :
    ¬ ZeroRttSendCtxOk remembered { zeroCtx with peerMaxData := 4000 } := by
  intro h
  have := (h rfl).2.1
  simp [remembered] at this

/-- RFC 9000 7.4.1: "a server that accepts 0-RTT data MUST NOT set values for
the following parameters (Section 18.2) that are smaller than the remembered
values of the parameters": lowering initial_max_stream_data_bidi_remote and
accepting breaks the rule. -/
theorem lowered_limit_fails :
    ¬ ZeroRttAcceptOk (some remembered) ⟨2, 4000, 1000, 500, 1000, 100, 100⟩ true := by
  intro h
  obtain ⟨r, hr, kept⟩ := h rfl
  simp only [Option.some.injEq] at hr
  subst hr
  have := kept.2.2.2.1
  simp [remembered] at this

/-- RFC 9000 7.4.1: "A client MUST NOT use remembered values for the
following parameters: ack_delay_exponent, max_ack_delay,
initial_source_connection_id, original_destination_connection_id,
preferred_address, retry_source_connection_id, and stateless_reset_token.":
keeping the remembered
exponent 3 when the server sent 4 breaks the rule. -/
theorem remembered_parameter_fails :
    ¬ HandshakeOnlyParametersOk sent { used with ackDelayExponent := some 3 } := by
  rintro ⟨h, -⟩
  simp [sent] at h

end QuicSpec.ZeroRttSatisfiable

end
