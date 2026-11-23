import QuicPacketWire
import QuicSatisfiable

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

theorem length_reset : reset.length = 40 := by decide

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

#print axioms reset_sent
#print axioms reset_received
#print axioms reset_must_drain
#print axioms vn_sent
#print axioms vn_abandon
#print axioms vn_must_abandon

end QuicSpec.ResetVnSatisfiable
