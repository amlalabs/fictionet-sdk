import QuicHandshakeRun

/-!
# The client handshake prefix at any table size (review 1907 item 4, must-fix B2)

`flightTrace` (QuicHandshakeRun) runs on `exampleConfig`, whose sent table
holds 128 rows. This file runs the same client, with the same bytes, on
`rowConfig rows` for any `rows ≥ 2` (`LocalValid`'s least table):

* `g9 rows` (`prefix_reachable`): the ClientHello sent and flushed, the clock
  at 1, the server's padded Initial with the ServerHello received and
  delivered, both Handshake secrets installed. The client owes an ACK of the
  server's Initial 0 (`g9_owes`). `twoRowStart` is `g9 2`.
* `g11 rows` (`acked_reachable`, must-fix B2): from `g9 rows`, with
  `rows ≥ 3`, the client sends that ACK in Initial 1, padded to 1200 bytes
  (RFC 9000 section 14.1), and flushes it, before any clock step
  (`g11_no_owed`). PADDING puts the packet in flight (RFC 9002 section 2), so
  it needs a row besides the ClientHello's and one kept free (`Step.send`'s
  `room`). At two rows `room` refuses it; that is the PTO route of fork C's
  `initial_ack_by`, which starts from `twoRowStart`.
-/

namespace QuicConnSpec.TlsFit

open QuicSpec
open QuicConnSpec.TrackedWitness (pad pad_eq mem_pad pad_any pad_all pad_bytes flushed sendOut atMost_single
  atMost_empty clocked initial_smoothed received)

/-- `exampleConfig` with a sent table of `rows` rows. -/
def rowConfig (rows : Nat) : Local := { exampleConfig with sentLimit := rows }

def rowStart (rows : Nat) : Machine :=
  initial .client .aes128Gcm (rowConfig rows) [1] (List.replicate 8 7) (List.replicate 8 7) []
    exampleAddress false

/-- The state after TLS hands the connection the ClientHello. -/
def g1 (rows : Nat) : Machine :=
  { rowStart rows with
    sendOffset := setAt (rowStart rows).sendOffset .initial
      ((rowStart rows).sendOffset .initial + exampleBytes.length)
    sendData := setAt (rowStart rows).sendData .initial (fun n =>
      if (rowStart rows).sendOffset .initial ≤ n then exampleBytes[n - (rowStart rows).sendOffset .initial]?
      else (rowStart rows).sendData .initial n) }

def g2 (rows : Nat) : Machine := recordSend (g1 rows) .initial 0 1200 helloHdr helloFrames
def g3 (rows : Nat) : Machine := flushed (g2 rows) 1200 exampleAddress
def g4 (rows : Nat) : Machine := clocked (g3 rows) 1
noncomputable def g5 (rows : Nat) : Machine :=
  received (g4 rows) siPacket (cryptoIn (g4 rows) .initial shBytes)
noncomputable def g6 (rows : Nat) : Machine := credited (g5 rows) .initial shBytes.length
noncomputable def g7 (rows : Nat) : Machine := delivered (g6 rows) .initial shBytes
noncomputable def g8 (rows : Nat) : Machine :=
  { g7 rows with readKeys := setAt (g7 rows).readKeys .handshake true, tlsReadLevel := .handshake }
noncomputable def g9 (rows : Nat) : Machine :=
  { g8 rows with writeKeys := setAt (g8 rows).writeKeys .handshake true, tlsWriteLevel := .handshake }

/-- The client at the smallest table, owing the ACK of the server's Initial 0. -/
noncomputable def twoRowStart : Machine := g9 2

/-- The client's Initial packets after the server's Initial: to the server's
Source Connection ID (RFC 9000 section 7.2). -/
def ackHdr : Header :=
  { address := exampleAddress, destinationId := srvId, sourceId := [1], token := [],
    bits := 8, truncated := 1, keyPhase := false }

/-- RFC 9000 sections 13.2.1, 14.1 and 19.3: an ACK of Initial 0, with an ACK Delay from
its receive time 0 (`controlledReceiveTime`) to the clock at 1 ms (`AckDelay`, 1000 µs at exponent 3), padded
to a 1200-byte Initial packet. -/
def ackFrames : List Frame := [.ack 0 125 0 [] none] ++ pad 1158

noncomputable def g10 (rows : Nat) : Machine := recordSend (g9 rows) .initial 1 1200 ackHdr ackFrames
noncomputable def g11 (rows : Nat) : Machine := flushed (g10 rows) 1200 exampleAddress

set_option linter.unusedSimpArgs false in
/-- Evaluates the premises of a step on this file's states. -/
macro "gsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate,
  Frame.isAck, List.filter_cons,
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
  Frame.ackRanges, Frame.ackCovers,
  Space.rank, List.range_succ, List.range_zero] $[$loc]?)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section Steps

variable {rows : Nat}

theorem row_start_reachable (two : 2 ≤ rows) : Reachable (rowStart rows) :=
  .start (by simp [LocalValid, KnownVersion, rowConfig, exampleConfig, two])
    (by simp [InitialChoice]) (fun _ => (initial_token_fits_iff _ _).mpr (by simp [VarintBytes]))

theorem gWrite : Step (rowStart rows) (.write .initial exampleBytes) [] (g1 rows) :=
  .write (by gsimp) rfl (by gsimp) (by gsimp) (by gsimp)

theorem gSend : Step (g1 rows) (.send .initial 0 1200 helloHdr helloFrames)
    (sendOut (g1 rows) .initial 0 1200 helloHdr helloFrames) (g2 rows) := by
  refine Step.send (after := 1)
    { sending := ?_, keys := ?_, reserve := .next (by gsimp) (by decide) (fun _ => rfl), skip := ?_,
      applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => atMost_empty _ (fun sp k => by cases sp <;> gsimp), responseCount := ?_,
      doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_,
      packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨exampleAddress, ?_, ?_⟩, ?_, ?_⟩ <;> gsimp))
  all_goals first | (gsimp; done) | (gsimp; intro higher; cases higher <;> simp) | gsimp

theorem gFlush : Step (g2 rows) (.flush 1200) [.datagram 1200 exampleAddress] (g3 rows) := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals gsimp

theorem gClock : Step (g3 rows) (.clock 1) [] (g4 rows) :=
  .clock (by gsimp) (by gsimp) (by simp only [IdleDue, EffectiveIdle]; gsimp)

theorem g4_crypto (sp : Space) : (g4 rows).crypto sp = ⟨fun _ => none, 0⟩ ∧ (g4 rows).receiveHigh sp = 0 := by
  cases sp <;> gsimp

theorem gRecv : Step (g4 rows) (.packet siPacket)
    (recvOut (g4 rows) siPacket [] (cryptoIn (g4 rows) .initial shBytes)) (g5 rows) := by
  have frames := crypto_frames (g4 rows) .initial shBytes shBytes_len (by gsimp) (by gsimp)
    (g4_crypto .initial).1 (by gsimp) (by gsimp) (by gsimp)
  exact .receive (validates := false) (migrate := false) (by gsimp)
    (by gsimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by gsimp)
    rfl (by gsimp) (by gsimp) (by gsimp)
    (by gsimp) (by gsimp)
    (by gsimp) rfl (by intro full; gsimp at full) frames (fun h => by cases h)
    (by gsimp)

theorem gRead : Step (g5 rows) (.read .initial shBytes.length) [] (g6 rows) := .read (by gsimp)

theorem gDeliver : Step (g6 rows) (.deliver .initial shBytes)
    [.crypto .initial ((g6 rows).crypto .initial).delivered shBytes] (g7 rows) := by
  refine .deliver (by gsimp) (by gsimp) (by gsimp) ⟨?_, ?_, ?_⟩
  · gsimp
  · gsimp
  · intro i b at_
    gsimp
    simpa [rxCrypto] using at_

theorem gReadSecret : Step (g7 rows) (.readSecret .handshake) [] (g8 rows) :=
  .readSecret (by gsimp) (by decide) (by gsimp) (by gsimp)
    (fun older lt => by cases older <;> gsimp at lt ⊢)

theorem gWriteSecret : Step (g8 rows) (.writeSecret .handshake)
    (if Space.handshake = .handshake then [.recoveryHandshakeKeys] else []) (g9 rows) :=
  .writeSecret (by gsimp) (by decide) (by gsimp) (by gsimp) (by gsimp)
    (fun older lt => by cases older <;> gsimp at lt ⊢)

/-- The prefix is a run from `initial` at every table of at least two rows. -/
theorem prefix_reachable (two : 2 ≤ rows) : Reachable (g9 rows) :=
  .step (.step (.step (.step (.step (.step (.step (.step (.step (row_start_reachable two) gWrite)
    gSend) gFlush) gClock) gRecv) gRead) gDeliver) gReadSecret) gWriteSecret

theorem two_row_reachable : Reachable twoRowStart := prefix_reachable (Nat.le_refl 2)

/-- RFC 9000 section 13.2.1: the server's Initial 0 is ack-eliciting... the
CRYPTO frame makes it so; its acknowledgment is owed at `g9`. -/
theorem g9_owes : (g9 rows).ackOwed .initial 0 ≠ none ∧ (g9 rows).config.sentLimit = rows := by
  constructor <;> gsimp

set_option maxHeartbeats 2000000 in
/-- Must-fix B2: the owed Initial ACK goes out in Initial 1, before any clock step. -/
theorem gAck (three : 3 ≤ rows) : Step (g9 rows) (.send .initial 1 1200 ackHdr ackFrames)
    (sendOut (g9 rows) .initial 1 1200 ackHdr ackFrames) (g10 rows) := by
  have one : AtMost (SentHeld (g9 rows)) 1 :=
    atMost_single (a := (Space.initial, 0)) fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
      cases sp <;> by_cases k0 : k = 0 <;> gsimp at at_ ⊢ <;> simp_all
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by gsimp) (by decide) (fun h => by gsimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by gsimp; omega) one, responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨exampleAddress, ?_, ?_⟩, ?_, ?_⟩ <;> gsimp))
  all_goals first | (gsimp; done) | (gsimp; intro higher; cases higher <;> simp) | gsimp

theorem gAckFlush : Step (g10 rows) (.flush 1200) [.datagram 1200 exampleAddress] (g11 rows) := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals gsimp

theorem acked_reachable (three : 3 ≤ rows) : Reachable (g11 rows) :=
  .step (.step (prefix_reachable (by omega)) (gAck three)) gAckFlush

/-- After the flush nothing is owed in Initial and the clock has not moved. -/
theorem g11_no_owed : (g11 rows).ackOwed .initial 0 = none ∧ (g11 rows).now = (g9 rows).now ∧
    (g11 rows).datagram = [] := by
  refine ⟨?_, ?_, ?_⟩
  · gsimp
  · gsimp
  · gsimp

end Steps

end QuicConnSpec.TlsFit

#print axioms QuicConnSpec.TlsFit.prefix_reachable
#print axioms QuicConnSpec.TlsFit.two_row_reachable
#print axioms QuicConnSpec.TlsFit.g9_owes
#print axioms QuicConnSpec.TlsFit.acked_reachable
#print axioms QuicConnSpec.TlsFit.g11_no_owed
