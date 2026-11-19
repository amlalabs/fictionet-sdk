import QuicConnDutiesWitness

/-!
# A 1200-byte Initial ACK with no PADDING (review 1441 QUIC-H2)

At `laterOwed` (QuicConnDutiesWitness: `sentLimit 2`, the ClientHello in
Initial 0 holding a row, a server Initial with a PING received at 0) the
client owes an ACK of Initial 0, and no in-flight packet can leave
(`later_owed_no_row`). But an Initial packet whose frames are all ACK frames
is not in flight (RFC 9002 section 2: in flight means ack-eliciting or
carrying PADDING), so it takes no row and needs no window, and with enough
copies of the ACK frame it reaches the 1200 bytes `FlushOk` asks of a
client's Initial datagram. `ack_fill_send` is that step: Initial 1, 1200
bytes, 225 ACK frames and 4 ACK_ECN frames, all acknowledging 0. It meets the
duty (`ack_fill_meets`).

RFC 9000 section 14.1 says how a client reaches 1200 bytes: "by adding PADDING
frames to the Initial packet or by coalescing the Initial packet". Repeated
ACK frames are neither, so this step is outside the RFC, and `FlushOk` is
weaker than section 14.1. `OldLevelFrame` admits ACK frames at an older level,
so installing Handshake keys first changes nothing.
-/

namespace QuicConnSpec.InitialAckWitness

open QuicSpec
open QuicConnSpec
open QuicConnSpec.TrackedWitness
open QuicConnSpec.DutiesWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- `k` copies of one frame. Irreducible, so that evaluation never spells
them out; the lemmas below are what the proofs use. -/
@[irreducible] def copies (k : Nat) (f : Frame) : List Frame := List.replicate k f

theorem copies_eq (k : Nat) (f : Frame) : copies k f = List.replicate k f := by unfold copies; rfl

@[simp] theorem mem_copies {g f : Frame} {k : Nat} : g ∈ copies k f ↔ k ≠ 0 ∧ g = f := by
  rw [copies_eq]; exact List.mem_replicate

@[simp] theorem copies_any (p : Frame → Bool) (k : Nat) (f : Frame) :
    (copies k f).any p = if k = 0 then false else p f := by
  rw [copies_eq]; simp [List.any_replicate]

@[simp] theorem copies_all (p : Frame → Bool) (k : Nat) (f : Frame) :
    (copies k f).all p = if k = 0 then true else p f := by
  rw [copies_eq]; simp [List.all_replicate]

@[simp] theorem copies_filter (p : Frame → Bool) (k : Nat) (f : Frame) :
    (copies k f).filter p = if p f then copies k f else [] := by
  rw [copies_eq]; simp [List.filter_replicate]

@[simp] theorem copies_filterMap {α : Type} (g : Frame → Option α) (k : Nat) (f : Frame)
    (h : g f = none) : (copies k f).filterMap g = [] := by
  rw [copies_eq]; simp [h]

@[simp] theorem copies_nil {k : Nat} {f : Frame} : copies k f = [] ↔ k = 0 := by
  rw [copies_eq]; exact List.replicate_eq_nil_iff f

@[simp] theorem copies_bytes (k : Nat) (f : Frame) : FramesBytes (copies k f) = k * FrameBytes f := by
  rw [copies_eq]
  induction k with
  | zero => simp [FramesBytes]
  | succ k ih => simp only [List.replicate_succ, frames_bytes_cons, ih]; rw [Nat.succ_mul]; omega

theorem copies_foldl (g : Machine → Frame → Machine) (s : Machine) (k : Nat) (f : Frame)
    (h : ∀ x, g x f = x) : (copies k f).foldl g s = s := by
  rw [copies_eq]
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.foldl_cons, h]; exact ih

@[simp] theorem copies_foldl_send (a : Address) (s : Machine) (k : Nat) (largest delay first : Nat)
    (ranges : List AckRange) (ecn : Option EcnCounts) :
    (copies k (.ack largest delay first ranges ecn)).foldl (sendFrameState a) s = s :=
  copies_foldl _ s k _ (fun _ => rfl)

/-- The header after the server's first Initial: its Source Connection ID is the
client's destination now (RFC 9000 section 7.2). -/
def hdrS (n : Nat) : Header := { hdr n with destinationId := retryPeer }

/-- An ACK of Initial 0 with no delay: five bytes. -/
def ack0 : Frame := .ack 0 0 0 [] none

/-- The same with ECN counts, all zero: eight bytes. -/
def ackEcn0 : Frame := .ack 0 0 0 [] (some ⟨0, 0, 0⟩)

/-- 1157 bytes of ACK frames: with `hdr` the Initial packet is 1200 bytes. -/
def ackFill : List Frame := copies 225 ack0 ++ copies 4 ackEcn0

theorem ack_fill_bytes : FramesBytes ackFill = 1157 := by
  simp [ackFill, ack0, ackEcn0, frames_bytes_append, FrameBytes, VarintBytes]

/-- The client after the 1200-byte ACK-only Initial 1. -/
noncomputable def filled : Machine := recordSend laterOwed .initial 1 1200 (hdrS 1) ackFill
macro "asimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate,
  laterOwed, q1, rec0, retryPeer, c3, c2, c1, c0, initial, hdr, chFrames, chCore, hello,
  cfg, addr, cid, own, recordSend, flushed, received, creditNew, creditBytes, Known, observePath,
  recordReceive, applyGeneration, discard, Live, Retiring, KeysSpent, Unusable, SendFrame,
  FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid,
  NumberEncoding, IdOnPath, Probing, ProbingFrame, FrameBytes, PacketBytes, TagBytes, SampleRoom,
  VarintBytes, SendPermit, InFlight, CountsInFlight, Eliciting, CloseFrame, ExceedsConfidentiality,
  SpaceAead, InitialWindow, SentHeld, setAt, usableCid, sendFrameState, Tracked, Space.rank,
  SpaceFlight, ImmediateAck, Expected, WindowFloor, ackDue, countEcn, Routable, PacketVersionAllowed,
  AcceptsDestination, DecodeNumber, SerialArithmetic.Quic.appendixCandidate,
  SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken,
  SmallInitial, OldKeysAfterNew, MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked,
  CarriesStreamFrame, ChallengeFrames, ChosenId, List.range_succ, List.range_zero,
  ackFill, ack0, ackEcn0, filled, sendOut, frames_bytes_append, ack_fill_bytes, TruthfulAck,
  AckCurrent, AckDelay, AckRanges, AckIntervals, Covers, Processed, Frame.ackCovers, Frame.ackRanges,
  AckTailValid, AckTail, FlushOk, Tracked, hdrS, retryPeer] $[$loc]?)

set_option maxHeartbeats 4000000 in
/-- RFC 9000 section 13.2.1 met at once, with the table's last row still free:
Initial 1 carries 225 ACK frames and 4 ACK_ECN frames acknowledging 0, is
1200 bytes, and is not in flight. -/
theorem ack_fill_send : Step laterOwed (.send .initial 1 1200 (hdrS 1) ackFill)
    (sendOut laterOwed .initial 1 1200 (hdrS 1) ackFill) filled := by
  unfold filled sendOut
  apply Step.send (after := 2) (reserve := .next (by asimp) (by decide) (fun h => by asimp at h))
    (room := fun _ fl => absurd fl (by asimp)) (padded := .inl ?_)
  all_goals (try asimp)
  case ackOnly => exact ⟨0, 0, 0, [], none, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩


/-- The step meets the ACK duty of `later_owed_due`. -/
theorem ack_fill_meets : Meets laterOwed (.ack .initial 0) (.send .initial 1 1200 (hdrS 1) ackFill)
    (sendOut laterOwed .initial 1 1200 (hdrS 1) ackFill) :=
  ⟨1, 1200, hdrS 1, ackFill, rfl, by simp [sendOut], ack0, by simp [ackFill], by
    simp [ack0, Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩

/-- So the ACK is enabled at `laterOwed` (`later_owed_no_row` refuses only
in-flight packets), and `Urgent` forbids the clock to move before it is sent. -/
theorem later_owed_enabled : Enabled laterOwed (.ack .initial 0) :=
  ⟨_, _, _, ack_fill_send, ack_fill_meets⟩

/-- The packet takes no row and is not counted in flight: Initial 0 is still
the only held row, and the ACK is no longer owed. -/
theorem filled_rows : AtMost (SentHeld filled) 1 ∧ filled.inFlight = laterOwed.inFlight ∧
    filled.ackOwed .initial 0 = none := by
  refine ⟨AtMost.mono (fun ⟨sp, k⟩ ⟨r, at_, ua, ul⟩ => ⟨r, by asimp at at_ ⊢; exact at_, ua, ul⟩)
    later_owed_held.2, by asimp, by asimp⟩

#print axioms ack_fill_send
#print axioms ack_fill_meets
#print axioms later_owed_enabled
#print axioms filled_rows

end QuicConnSpec.InitialAckWitness
