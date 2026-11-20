import QuicHandshakePrefix
import QuicConnSilentWitness

/-!
# Two Handshake probes after the Initial space is gone (RFC 9002 sections 6.2.1 and 6.2.4; RFC 9001 section 4.9.1)

A client whose Initial space is discarded keeps its PTO backoff across the
Handshake packets it sends: only the first Handshake send, which discards
Initial keys, resets it (RFC 9002 Appendix A.11). The run, from the acked
prefix `g11 rows` (QuicHandshakePrefix, the owed Initial ACK sent at 1 ms) on
a table of at least four rows:

* at 1 ms the server's Handshake packet with its flight is received and
  delivered; TLS installs the 1-RTT read secret, writes the client Finished
  at the Handshake level, which goes out in Handshake 0 with the owed
  Handshake ACK (the Initial space is discarded there, once), and installs
  the 1-RTT write secret, in the order the TLS walk gives them (RFC 9001
  section 4.1.3);
* the clock stops at the burst wake (2 ms), then at the Handshake PTO
  (1 + 1001 = 1002 ms): a probe is owed, the backoff goes to 1, and a PING
  goes out in Handshake 1 and is flushed;
* the clock stops at the burst wake (1003 ms), then at the next PTO
  (1002 + 2002 = 3004 ms): a second probe, the backoff goes to 2, and a PING
  goes out in Handshake 2 and is flushed.

`handshake_probes` states the outcome: both probe sends are real
transmissions with their own numbers and datagrams, each keeps the
increment its probe made, and neither discards the Initial space again.

The Finished takes two rows besides the two Initial rows it frees (`room`
keeps one row free), so the run needs four.
-/

namespace QuicConnSpec.TlsFit

open QuicSpec
open QuicConnSpec.TrackedWitness (pad pad_eq mem_pad pad_any pad_all pad_bytes flushed sendOut atMost_single
  atMost_empty clocked probed initial_smoothed received)
open QuicConnSpec.SilentWitness (atMost_pair pto_value)

/-! ## The bytes and packets -/

/-- The client's TLS Finished as the example TLS writes it (RFC 8446 section 4.4.4). -/
def clientFinBytes : List UInt8 := exampleCodec.encode (.finished TlsEngine.QuicExample.clientFin)

/-- RFC 8446 section 4.4.4: a four-byte handshake header and 32 bytes of verify data. -/
theorem clientFinBytes_length : clientFinBytes.length = 36 := by decide +kernel

/-- RFC 9002 section 6.2.1: the Handshake period before any RTT sample, at
backoff 0 and 1. -/
theorem handshake_period_values :
    PtoPeriod initialRtt .handshake false 25 0 = 1001 ∧
      PtoPeriod initialRtt .handshake false 25 1 = 2002 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The client's Handshake packets: to the server's Source Connection ID, from
its own (RFC 9000 section 7.2), with a one-byte packet number. -/
def hsHdr (n : Nat) : Header :=
  { address := exampleAddress, destinationId := srvId, sourceId := [1], token := [],
    bits := 8, truncated := n, keyPhase := false }

/-- RFC 9000 sections 13.2.1 and 19.3: the Finished with the ACK of the
server's Handshake 0, whose receive time is 0 (`controlledReceiveTime`) and
the clock 1 ms: 1000 µs at exponent 3. -/
def finFrames : List Frame := [.crypto 0 clientFinBytes, .ack 0 125 0 [] none]

/-- RFC 9002 section 6.2.4: a PING probe, padded so the header protection
sample fits (RFC 9001 section 5.4.2). -/
def probeFrames : List Frame := [.ping] ++ pad 3

/-- RFC 9000 section 17.2.4: the encoded size of a client Handshake packet. -/
def hsSize (frames : List Frame) : Nat := PacketBytes .handshake srvId [1] [] 1 (FramesBytes frames)

/-! ## The states -/

noncomputable def p12 (rows : Nat) : Machine :=
  received (g11 rows) hsPacket (cryptoIn (g11 rows) .handshake flightBytes)
noncomputable def p13 (rows : Nat) : Machine := credited (p12 rows) .handshake flightBytes.length
noncomputable def p14 (rows : Nat) : Machine := delivered (p13 rows) .handshake flightBytes
/-- TLS installs the 1-RTT read secret. -/
noncomputable def p15 (rows : Nat) : Machine :=
  { p14 rows with readKeys := setAt (p14 rows).readKeys .application true }
/-- TLS writes the client Finished at the Handshake level. -/
noncomputable def p16 (rows : Nat) : Machine :=
  { p15 rows with
    sendOffset := setAt (p15 rows).sendOffset .handshake
      ((p15 rows).sendOffset .handshake + clientFinBytes.length)
    sendData := setAt (p15 rows).sendData .handshake (fun n =>
      if (p15 rows).sendOffset .handshake ≤ n then clientFinBytes[n - (p15 rows).sendOffset .handshake]?
      else (p15 rows).sendData .handshake n) }
noncomputable def p17 (rows : Nat) : Machine :=
  recordSend (p16 rows) .handshake 0 (hsSize finFrames) (hsHdr 0) finFrames
noncomputable def p18 (rows : Nat) : Machine := flushed (p17 rows) (hsSize finFrames) exampleAddress
/-- TLS installs the 1-RTT write secret. -/
noncomputable def p19 (rows : Nat) : Machine :=
  { p18 rows with writeKeys := setAt (p18 rows).writeKeys .application true,
                  tlsWriteLevel := .application }
/-- The burst wake. -/
noncomputable def p20 (rows : Nat) : Machine := clocked (p19 rows) 2
/-- The Handshake PTO. -/
noncomputable def p21 (rows : Nat) : Machine := clocked (p20 rows) 1002
noncomputable def p22 (rows : Nat) : Machine := probed (p21 rows) .handshake
noncomputable def p23 (rows : Nat) : Machine :=
  recordSend (p22 rows) .handshake 1 (hsSize probeFrames) (hsHdr 1) probeFrames
noncomputable def p24 (rows : Nat) : Machine := flushed (p23 rows) (hsSize probeFrames) exampleAddress
/-- The burst wake. -/
noncomputable def p25 (rows : Nat) : Machine := clocked (p24 rows) 1003
/-- The next Handshake PTO, at twice the period. -/
noncomputable def p26 (rows : Nat) : Machine := clocked (p25 rows) 3004
noncomputable def p27 (rows : Nat) : Machine := probed (p26 rows) .handshake
noncomputable def p28 (rows : Nat) : Machine :=
  recordSend (p27 rows) .handshake 2 (hsSize probeFrames) (hsHdr 2) probeFrames
noncomputable def p29 (rows : Nat) : Machine := flushed (p28 rows) (hsSize probeFrames) exampleAddress

set_option linter.unusedSimpArgs false in
/-- Evaluates the premises of a step on this file's states. -/
macro "psimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate,
  Frame.isAck, List.filter_cons,
  p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29,
  hsHdr, finFrames, probeFrames, hsSize, clientFinBytes_length, pto_value, probed,
  g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, rowStart, rowConfig, ackHdr, ackFrames,
  cryptoIn, credited, delivered,
  srvPacket, srvFrames, si_size, hs_size, pad_cost, siPacket, hsPacket, srvId, rxCrypto, received, clocked,
  BurstLimit, initial_smoothed,
  peerMaxAckDelay, exampleConfig, exampleAddress, helloHdr,
  helloFrames, exampleBytes_len, exampleBytes_ne, shBytes_ne, shBytes_length, flightBytes_length, initial,
  List.foldl_append, frames_bytes_append, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  recordSend, flushed, expirePaths, CurrentBytes, OutstandingBytes,
  FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable, SendFrame, FrameAllowed,
  WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid, NumberEncoding,
  IdOnPath, Probing, ProbingFrame, SendPermit, InFlight, CountsInFlight,
  Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead, InitialWindow, Error.code,
  Error.Transport, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState, Tracked,
  creditNew, creditBytes, Known, observePath, recordReceive, applyGeneration, discard,
  ImmediateAck, Expected, WindowFloor, ackDue, countEcn, Routable, PacketVersionAllowed,
  AcceptsDestination, DecodeNumber, SerialArithmetic.Quic.appendixCandidate,
  SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken,
  SmallInitial, OldKeysAfterNew, MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked,
  CarriesStreamFrame, ChallengeFrames, ChosenId, authenticationEffect,
  TruthfulAck, AckRanges, AckIntervals, AckTail, AckTailValid, AckCurrent, AckDelay, Covers, Processed,
  Frame.ackRanges, Frame.ackCovers, Machine.pto,
  Space.rank, List.range_succ, List.range_zero] $[$loc]?)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
-- The states are nested record updates back to `initial`; evaluating a
-- premise on the late ones passes the default limit.
set_option maxHeartbeats 4000000

section Steps

variable {rows : Nat}

/-! ## The server's flight, the Finished, and the 1-RTT secrets -/

theorem g11_crypto : (g11 rows).crypto .handshake = ⟨fun _ => none, 0⟩ ∧
    (g11 rows).receiveHigh .handshake = 0 := by
  psimp

theorem pRecv : Step (g11 rows) (.packet hsPacket)
    (recvOut (g11 rows) hsPacket [] (cryptoIn (g11 rows) .handshake flightBytes)) (p12 rows) := by
  have frames := crypto_frames (g11 rows) .handshake flightBytes flightBytes_len (by psimp) (by psimp)
    g11_crypto.1 (by psimp) (by psimp) (by psimp)
  exact .receive (validates := false) (migrate := false) (by psimp)
    (by psimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by psimp)
    rfl (by psimp) (by psimp) (by psimp)
    (by psimp) (by psimp)
    (by psimp) rfl (by intro full; psimp at full) frames (fun h => by cases h)
    (by psimp)

theorem pRead : Step (p12 rows) (.read .handshake flightBytes.length) [] (p13 rows) := .read (by psimp)

theorem pDeliver : Step (p13 rows) (.deliver .handshake flightBytes)
    [.crypto .handshake ((p13 rows).crypto .handshake).delivered flightBytes] (p14 rows) := by
  refine .deliver (by psimp) (by psimp) (by psimp) ⟨?_, ?_, ?_⟩
  · psimp
  · psimp
  · intro i b at_
    psimp
    simpa [rxCrypto] using at_

theorem pReadSecret : Step (p14 rows) (.readSecret .application) [] (p15 rows) := by
  have h := Step.readSecret (s := p14 rows) (space := .application) (by psimp) (by decide) (by psimp)
    (by psimp) (fun older lt => by cases older <;> psimp at lt ⊢)
  simpa [p15] using h

theorem pWrite : Step (p15 rows) (.write .handshake clientFinBytes) [] (p16 rows) :=
  .write (by psimp) (by psimp) (by psimp) (by psimp) (by psimp)

/-- The Finished with the owed Handshake ACK in Handshake 0. The two Initial
rows are still held when it is built, so it needs four rows. -/
theorem pSendFin (four : 4 ≤ rows) : Step (p16 rows) (.send .handshake 0 (hsSize finFrames) (hsHdr 0) finFrames)
    (sendOut (p16 rows) .handshake 0 (hsSize finFrames) (hsHdr 0) finFrames) (p17 rows) := by
  have two : AtMost (SentHeld (p16 rows)) 2 :=
    atMost_pair (a := (Space.initial, 0)) (b := (Space.initial, 1)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
      cases sp <;> by_cases k0 : k = 0 <;> by_cases k1 : k = 1 <;> psimp at at_ ⊢ <;> simp_all
  refine Step.send (after := 1)
    { sending := ?_, keys := ?_, reserve := .next (by psimp) (by decide) (fun _ => rfl),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by psimp; omega) two, responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨exampleAddress, ?_, ?_⟩, ?_, ?_⟩ <;> psimp))
  all_goals first | (psimp; done) | (psimp; intro higher; cases higher <;> simp) | psimp

theorem pFlushFin : Step (p17 rows) (.flush (hsSize finFrames)) [.datagram (hsSize finFrames) exampleAddress]
    (p18 rows) := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals psimp

theorem pWriteSecret : Step (p18 rows) (.writeSecret .application)
    (if Space.application = .handshake then [.recoveryHandshakeKeys] else []) (p19 rows) :=
  .writeSecret (by psimp) (by decide) (by psimp) (by psimp) (by psimp)
    (fun older lt => by cases older <;> psimp at lt ⊢)

theorem pClock2 : Step (p19 rows) (.clock 2) [] (p20 rows) :=
  .clock (by psimp) (by psimp) (by simp only [IdleDue, EffectiveIdle]; psimp)

theorem pClock1002 : Step (p20 rows) (.clock 1002) [] (p21 rows) :=
  .clock (by psimp) (by psimp) (by simp only [IdleDue, EffectiveIdle]; psimp)

/-! ## The PTO in the Handshake space -/

/-- RFC 9002 section 6.2.1: the PTO of an eligible space of a live client with
no loss pending (no acknowledgment above an unacknowledged packet in a kept
space), from the space's last ack-eliciting send. -/
theorem space_pto_at {s : Machine} {sp : Space} {L : Nat} (live : Live s.phase)
    (client : s.role = .client)
    (noAcks : ∀ other k, s.discarded other = false → s.peerAcked other k = false)
    (elig : PtoEligible s sp) (last : s.lastEliciting sp = some L) :
    PtoAt s sp
      (L + PtoPeriod s.rtt sp (decide (s.phase = .confirmed)) (peerMaxAckDelay s) s.ptoCount) := by
  unfold PtoAt AmplificationBlocked LossPending
  refine ⟨live, ?_, ?_, .inl ⟨elig, L, last, rfl⟩⟩
  · rintro ⟨server, -⟩
    rw [client] at server
    cases server
  · rintro ⟨other, _, _, later, kept, _, _, _, _, _, _, acked⟩
    rw [noAcks other later kept] at acked
    cases acked

/-- RFC 9002 section 6.2.1: with only `sp` eligible, its expired PTO is the
earliest, so the PTO is due there. -/
theorem space_pto_due {s : Machine} {sp : Space} {d : Nat} (at_ : PtoAt s sp d)
    (elig : PtoEligible s sp) (onlyIn : ∀ other, PtoEligible s other → other = sp)
    (due : d ≤ s.now) : PtoDue s sp := by
  refine ⟨d, at_, due, fun other d' at' => ?_⟩
  have at'' := at'
  obtain ⟨-, -, -, own | anti⟩ := at'
  · have e := onlyIn other own.1
    subst e
    exact Nat.le_of_eq (pto_at_unique at_ at'')
  · exact absurd elig (anti.2.1 sp)

/-- RFC 9002 section 6.2.1 and Appendix A.8: with the Initial space discarded
and the handshake not confirmed, only the Handshake space can hold the PTO. -/
theorem handshake_only {s : Machine} (gone : s.discarded .initial = true)
    (unconfirmed : s.phase ≠ .confirmed) : ∀ other, PtoEligible s other → other = .handshake := by
  intro other ⟨kept, _, app⟩
  cases other with
  | initial => rw [gone] at kept; cases kept
  | handshake => rfl
  | application => exact absurd (app rfl) unconfirmed

/-- The Finished, sent at 1 ms, is the one ack-eliciting row. -/
theorem p21_elig : PtoEligible (p21 rows) .handshake :=
  ⟨by psimp, ⟨0, _, by psimp; rfl, by psimp, by psimp, by psimp⟩, fun h => by cases h⟩

/-- RFC 9002 section 6.2.1: 1 + 1001 = 1002, at backoff 0 (the first
Handshake send discarded the Initial space and reset it; RFC 9002 Appendix
A.11). -/
theorem p21_pto : PtoAt (p21 rows) .handshake 1002 := by
  have h := space_pto_at (s := p21 rows) (sp := .handshake) (L := 1) (by psimp) (by psimp)
    (fun other k kept => by cases other <;> psimp at kept ⊢) p21_elig (by psimp)
  have p := handshake_period_values.1
  psimp at h ⊢
  simpa [p] using h

theorem p21_due : PtoDue (p21 rows) .handshake :=
  space_pto_due p21_pto p21_elig (handshake_only (by psimp) (by psimp)) (by psimp)

/-- The rows held after the Initial space is gone: Handshake 0 alone. -/
theorem p21_held : AtMost (SentHeld (p21 rows)) 1 :=
  atMost_single (a := (Space.handshake, 0)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
    cases sp <;> by_cases k0 : k = 0 <;> psimp at at_ ⊢ <;> simp_all

theorem pProbe1 (four : 4 ≤ rows) : Step (p21 rows) (.probe .handshake) [] (p22 rows) :=
  .probe (by psimp) (by psimp) p21_due (AtMost.le (by psimp; omega) p21_held)

/-- The first probe: a PING in Handshake 1. -/
theorem pSendProbe1 (four : 4 ≤ rows) :
    Step (p22 rows) (.send .handshake 1 (hsSize probeFrames) (hsHdr 1) probeFrames)
      (sendOut (p22 rows) .handshake 1 (hsSize probeFrames) (hsHdr 1) probeFrames) (p23 rows) := by
  have one : AtMost (SentHeld (p22 rows)) 1 :=
    atMost_single (a := (Space.handshake, 0)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
      cases sp <;> by_cases k0 : k = 0 <;> psimp at at_ ⊢ <;> simp_all
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by psimp) (by decide) (fun h => by psimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by psimp; omega) one, responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨exampleAddress, ?_, ?_⟩, ?_, ?_⟩ <;> psimp))
  all_goals first | (psimp; done) | (psimp; intro higher; cases higher <;> simp) | psimp

theorem pFlushProbe1 : Step (p23 rows) (.flush (hsSize probeFrames))
    [.datagram (hsSize probeFrames) exampleAddress] (p24 rows) := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals psimp

theorem pClock1003 : Step (p24 rows) (.clock 1003) [] (p25 rows) :=
  .clock (by psimp) (by psimp) (by simp only [IdleDue, EffectiveIdle]; psimp)

theorem pClock3004 : Step (p25 rows) (.clock 3004) [] (p26 rows) :=
  .clock (by psimp) (by psimp) (by simp only [IdleDue, EffectiveIdle]; psimp)

theorem p26_elig : PtoEligible (p26 rows) .handshake :=
  ⟨by psimp, ⟨0, _, by psimp; rfl, by psimp, by psimp, by psimp⟩, fun h => by cases h⟩

/-- RFC 9002 section 6.2.1: the probe sent at 1002 ms, plus the period at
backoff 1 (2002 ms): the send of the probe kept the increment. -/
theorem p26_pto : PtoAt (p26 rows) .handshake 3004 := by
  have h := space_pto_at (s := p26 rows) (sp := .handshake) (L := 1002) (by psimp) (by psimp)
    (fun other k kept => by cases other <;> psimp at kept ⊢) p26_elig (by psimp)
  have p := handshake_period_values.2
  psimp at h ⊢
  simpa [p] using h

theorem p26_due : PtoDue (p26 rows) .handshake :=
  space_pto_due p26_pto p26_elig (handshake_only (by psimp) (by psimp)) (by psimp)

theorem p26_held : AtMost (SentHeld (p26 rows)) 2 :=
  atMost_pair (a := (Space.handshake, 0)) (b := (Space.handshake, 1)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
    cases sp <;> by_cases k0 : k = 0 <;> by_cases k1 : k = 1 <;> psimp at at_ ⊢ <;> simp_all

theorem pProbe2 (four : 4 ≤ rows) : Step (p26 rows) (.probe .handshake) [] (p27 rows) :=
  .probe (by psimp) (by psimp) p26_due (AtMost.le (by psimp; omega) p26_held)

/-- The second probe: a PING in Handshake 2. -/
theorem pSendProbe2 (four : 4 ≤ rows) :
    Step (p27 rows) (.send .handshake 2 (hsSize probeFrames) (hsHdr 2) probeFrames)
      (sendOut (p27 rows) .handshake 2 (hsSize probeFrames) (hsHdr 2) probeFrames) (p28 rows) := by
  have two : AtMost (SentHeld (p27 rows)) 2 :=
    atMost_pair (a := (Space.handshake, 0)) (b := (Space.handshake, 1)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
      cases sp <;> by_cases k0 : k = 0 <;> by_cases k1 : k = 1 <;> psimp at at_ ⊢ <;> simp_all
  refine Step.send (after := 3)
    { sending := ?_, keys := ?_, reserve := .next (by psimp) (by decide) (fun h => by psimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by psimp; omega) two, responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨exampleAddress, ?_, ?_⟩, ?_, ?_⟩ <;> psimp))
  all_goals first | (psimp; done) | (psimp; intro higher; cases higher <;> simp) | psimp

theorem pFlushProbe2 : Step (p28 rows) (.flush (hsSize probeFrames))
    [.datagram (hsSize probeFrames) exampleAddress] (p29 rows) := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals psimp

/-! ## The run -/

/-- The run from `initial`: the acked prefix, then every step of this file. -/
theorem probes_reachable (four : 4 ≤ rows) : Reachable (p29 rows) :=
  .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
    (.step (.step (.step (.step (acked_reachable (by omega)) pRecv) pRead) pDeliver) pReadSecret)
    pWrite) (pSendFin four)) pFlushFin) pWriteSecret) pClock2) pClock1002) (pProbe1 four))
    (pSendProbe1 four)) pFlushProbe1) pClock1003) pClock3004) (pProbe2 four)) (pSendProbe2 four))
    pFlushProbe2

/-- RFC 9002 sections 6.2.1 and 6.2.4, Appendix A.11 (review 1709 QUIC-H1):
with the Initial space discarded by the Finished's send and no acknowledgment
from the peer, two consecutive Handshake PTO expirations use successive
backoff counts. The first falls due at 1002 ms at backoff 0 and raises it to
1; the probe's send keeps 1 and discards nothing (no `.recoveryDiscard`),
so the next PTO is one doubled period later, at 3004 ms, and raises it to 2,
which the second probe's send keeps too. Both probes are transmitted, in
Handshake 1 and 2, and flushed as datagrams. -/
theorem handshake_probes (four : 4 ≤ rows) :
    Reachable (p29 rows) ∧
    (p21 rows).discarded .initial = true ∧ (p21 rows).ptoCount = 0 ∧
      PtoAt (p21 rows) .handshake 1002 ∧ PtoDue (p21 rows) .handshake ∧
    Step (p21 rows) (.probe .handshake) [] (p22 rows) ∧ (p22 rows).ptoCount = 1 ∧
    Step (p22 rows) (.send .handshake 1 (hsSize probeFrames) (hsHdr 1) probeFrames)
      (sendOut (p22 rows) .handshake 1 (hsSize probeFrames) (hsHdr 1) probeFrames) (p23 rows) ∧
    .recoveryDiscard .initial ∉ sendOut (p22 rows) .handshake 1 (hsSize probeFrames) (hsHdr 1) probeFrames ∧
    Step (p23 rows) (.flush (hsSize probeFrames)) [.datagram (hsSize probeFrames) exampleAddress] (p24 rows) ∧
    (p26 rows).ptoCount = 1 ∧ PtoAt (p26 rows) .handshake 3004 ∧ PtoDue (p26 rows) .handshake ∧
    Step (p26 rows) (.probe .handshake) [] (p27 rows) ∧ (p27 rows).ptoCount = 2 ∧
    Step (p27 rows) (.send .handshake 2 (hsSize probeFrames) (hsHdr 2) probeFrames)
      (sendOut (p27 rows) .handshake 2 (hsSize probeFrames) (hsHdr 2) probeFrames) (p28 rows) ∧
    .recoveryDiscard .initial ∉ sendOut (p27 rows) .handshake 2 (hsSize probeFrames) (hsHdr 2) probeFrames ∧
    Step (p28 rows) (.flush (hsSize probeFrames)) [.datagram (hsSize probeFrames) exampleAddress] (p29 rows) ∧
    (p29 rows).ptoCount = 2 := by
  refine ⟨probes_reachable four, by psimp, by psimp, p21_pto, p21_due, pProbe1 four, by psimp,
    pSendProbe1 four, ?_, pFlushProbe1, by psimp, p26_pto, p26_due, pProbe2 four, by psimp,
    pSendProbe2 four, ?_, pFlushProbe2, by psimp⟩
  · simp only [sendOut]
    psimp
  · simp only [sendOut]
    psimp

end Steps

end QuicConnSpec.TlsFit

#print axioms QuicConnSpec.TlsFit.probes_reachable
#print axioms QuicConnSpec.TlsFit.handshake_probes
