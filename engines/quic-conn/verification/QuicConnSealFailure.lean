import QuicConnTimed
import QuicConnTrackedWitness

/-!
# QUIC connection: a failed seal closes the connection (supervisor Decision 1)

RFC 9001 section 5.3 gives sealing no failure outcome, so a failed seal is a
local fault. `Step.sealFailure` closes the connection with INTERNAL_ERROR (RFC
9000 sections 10.2 and 20.1), once, and spends the packet's number, so the
CONNECTION_CLOSE packet never reuses its nonce (RFC 9001 section 5.3). Before
this, a failure left the connection live and could repeat at one clock value
until `next` left the encodable range.

* `seal_failure_closes`: after a failure the connection is not live, `next` is
  one past the failed number, and the outputs are the close and the stream
  close.
* `seal_failure_once`: a trace has at most one failure.
* `failedClose`: a real run from `initial`. The client takes its ClientHello
  from TLS (`c1`, so an Initial packet is there to seal), fails to seal Initial
  0, sends CONNECTION_CLOSE (INTERNAL_ERROR) in Initial 1 padded to 1200
  bytes, and flushes it; a second failure is refused before and after the
  close packet.
-/

namespace QuicConnSpec.SealFailure

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness

/-- RFC 9000 sections 10.2 and 20.1; RFC 9001 section 5.3: a failed seal
closes the connection with INTERNAL_ERROR and spends the failed number. -/
theorem seal_failure_closes {s t : Machine} {sp : Space} {n : Nat} {out : List Effect}
    (h : Step s (.sealFailure sp n) out t) :
    ¬ Live t.phase ∧ t.next sp = n + 1 ∧ out = [.closed .internal, .streamClosed] := by
  cases h with
  | sealFailure _ _ reserve =>
    cases reserve
    exact ⟨by simp [closing, Live], by simp [closing, setAt], rfl⟩

/-- A failed seal needs a live connection, so a state that is not live has none. -/
theorem seal_failure_needs_live {s t : Machine} {sp : Space} {n : Nat} {out : List Effect}
    (h : Step s (.sealFailure sp n) out t) : Live s.phase := by
  cases h with
  | sealFailure live => exact live

/-- At most one failed seal on any trace: the first closes the connection, and
a connection that is not live stays so (`trace_not_live`). -/
theorem seal_failure_once (tr : Trace) {i j : Nat} (ij : i < j) (jlt : j < tr.steps)
    {sp sp' : Space} {n n' : Nat} (first : tr.event i = .sealFailure sp n) :
    tr.event j ≠ .sealFailure sp' n' := by
  intro second
  have hi := tr.valid i (by omega)
  rw [first] at hi
  have dead := trace_not_live tr (show i + 1 ≤ j by omega) (by omega) (seal_failure_closes hi).1
  have hj := tr.valid j jlt
  rw [second] at hj
  exact dead (seal_failure_needs_live hj)

/-! ## `failedClose`: a failed seal, then the close packet -/

/-- After the failed seal of Initial 0. -/
def f1 : Machine := closing { c1 with next := setAt c1.next .initial 1 } .internal [] (3 * c1.pto)

/-- CONNECTION_CLOSE with INTERNAL_ERROR (0x01, RFC 9000 section 20.1),
padded to 1200 bytes. -/
def internalClose : List Frame := [.connectionCloseQuic 1 0 []] ++ pad 1153

/-- After the close packet, Initial 1. -/
def f2 : Machine := recordSend f1 .initial 1 1200 (hdr 1) internalClose

/-- After the flush. -/
def f3 : Machine := flushed f2 1200 addr

macro "fsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate,
  Frame.isAck, List.filter_cons, f1, f2, f3, internalClose, c1, c0,
  clocked, probed, BurstLimit, peerMaxAckDelay, initial_smoothed,
  initial, hdr, hello, cfg, addr, cid, own,
  List.foldl_append, frames_bytes_append, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  recordSend, flushed, closing, CurrentBytes, OutstandingBytes,
  FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable, SendFrame, FrameAllowed,
  WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid, NumberEncoding,
  IdOnPath, Probing, ProbingFrame, SendPermit, InFlight, CountsInFlight,
  Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead, InitialWindow, Error.code,
  Error.Transport, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState, Tracked,
  Space.rank, List.range_succ, List.range_zero] $[$loc]?)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- RFC 9001 section 5.3: sealing Initial 0 fails; the connection closes with
INTERNAL_ERROR and Initial 0 is spent. -/
theorem fail0 : Step c1 (.sealFailure .initial 0) [.closed .internal, .streamClosed] f1 :=
  .sealFailure (by fsimp) (by fsimp) (.next (by fsimp) (by decide) (fun _ => rfl)) (by fsimp)
    (by fsimp) (Nat.le_refl _)

set_option maxHeartbeats 1000000 in
/-- RFC 9000 section 10.2.1: the CONNECTION_CLOSE goes out in Initial 1, above
the failed number. -/
theorem closeSend : Step f1 (.send .initial 1 1200 (hdr 1) internalClose)
    (sendOut f1 .initial 1 1200 (hdr 1) internalClose) f2 := by
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by fsimp) (by decide) (fun h => by fsimp at h),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun live _ => absurd live (by fsimp), responseCount := ?_, doneFirst := ?_,
      firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_, sameId := ?_, packetSize := ?_,
      permit := ?_, paced := fun live _ _ => absurd live (by fsimp) }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> fsimp))
  all_goals first | (fsimp; done) | (fsimp; intro higher; cases higher <;> simp) |
    (fsimp; exact ⟨"", by simp⟩) | (fsimp; exact ⟨"", by decide⟩)

theorem closeFlush : Step f2 (.flush 1200) [.datagram 1200 addr] f3 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals fsimp

theorem f3_reachable : Reachable f3 :=
  .step (.step (.step (.step c0_reachable write0) fail0) closeSend) closeFlush

/-- The run's facts: an Initial packet was there to seal (`c1` holds the
ClientHello bytes), the close packet's number is above the failed one, and the
flushed close datagram is the one the closing state replays. -/
theorem failed_close_facts :
    c1.sendOffset .initial = hello.length ∧ f1.next .initial = 1 ∧ f2.next .initial = 2 ∧
      f3.phase = .closing ∧ f3.closeDatagram = some (1200, addr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fsimp

/-- No second failure: not after the first, not after the close packet. -/
theorem second_failure_refused (sp : Space) (n : Nat) :
    (¬ ∃ out t, Step f1 (.sealFailure sp n) out t) ∧
      (¬ ∃ out t, Step f3 (.sealFailure sp n) out t) := by
  refine ⟨fun ⟨_, _, h⟩ => ?_, fun ⟨_, _, h⟩ => ?_⟩ <;>
    exact absurd (seal_failure_needs_live h) (by fsimp)

#print axioms seal_failure_closes
#print axioms seal_failure_once
#print axioms fail0
#print axioms closeSend
#print axioms f3_reachable
#print axioms failed_close_facts
#print axioms second_failure_refused

end QuicConnSpec.SealFailure
