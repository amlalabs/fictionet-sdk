import QuicConnTracked
import QuicTlsFitReceive

/-!
# Which sent packets get a row: witnesses (RFC 9002 sections 2, 6.2.4 and 7; RFC 9000 section 10.2.1)

* `fullAtPto`: a client with `sentLimit := 2` sends its ClientHello and a
  padded PING in two Initial packets. Both are tracked, so the table is full.
  Its PTO expires; no probe can be tracked (`¬ AtMost (SentHeld _) 1`, which
  `RecoveryContract.probeRoom` requires of a probe), so the expired timer is
  discharged by the loss alternative of RFC 9002 section 6.2.4: Initial 0 is
  declared lost, and the ClientHello goes out again in Initial 2.
* `closeAtLimit`: the same client, table full, closes. The CONNECTION_CLOSE
  packet is sent (it takes no row), which is what `Duty.close` (QuicConnDuties) asks. The
  same full state has no step at all for a live in-flight send.
* `ackOnlyThree`: a server with `sentLimit := 2` receives three ack-eliciting
  client Initial packets and answers each with an ACK-only Initial packet. No
  ACK takes a row, every acknowledgment owed is met, and under the old rule
  (every live send takes a row and needs room) the third ACK has no room.
-/

namespace QuicConnSpec.TrackedWitness

open QuicSpec
open QuicConnSpec

/-! ## Helpers -/

/-- At most one thing satisfies `P` when every member is `a`. -/
theorem atMost_single {α : Type} {P : α → Prop} {a : α} (sole : ∀ x, P x → x = a) :
    AtMost P 1 := by
  intro items distinct members
  match items, distinct, members with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: _, distinct, members =>
    have hx := sole x (members x (by simp))
    have hy := sole y (members y (by simp))
    exact absurd (by rw [hx, hy]; simp) (List.nodup_cons.mp distinct).1

/-- Two distinct members exceed a bound of one. -/
theorem not_atMost_one {α : Type} {P : α → Prop} {a b : α} (ne : a ≠ b) (pa : P a) (pb : P b) :
    ¬ AtMost P 1 := by
  intro h
  have := h [a, b] (by simp [ne]) (by simp [pa, pb])
  simp at this

/-- The output of `Step.send`. -/
def sendOut (s : Machine) (space : Space) (number bytes : Nat) (header : Header)
    (frames : List Frame) : List Effect :=
  [.transmit space number bytes header frames,
    .recoverySent space number bytes (frames.any Eliciting) (CountsInFlight frames)] ++
    (if s.role = .client ∧ space = .handshake then [.recoveryDiscard .initial] else [])

/-- The state after `Step.flush`. -/
def flushed (s : Machine) (bytes : Nat) (address : Address) : Machine :=
  { s with datagram := [], datagramProbe := false,
           closeDatagram := if s.phase = .closing then some (bytes, address) else s.closeDatagram,
           closeResponseAt := if s.phase = .closing then some s.now else s.closeResponseAt,
           smallChallenges := if bytes < 1200
             then addSmall s.challenges s.smallChallenges (s.datagram.map (·.challenges)).flatten
             else s.smallChallenges,
           closePending := if s.phase = .closing then false else s.closePending,
           probeBudget := if s.datagramProbe then s.probeBudget - 1 else s.probeBudget }

/-! ## The client: states -/

def cfg : Local :=
  { maxIdleTimeout := 0, maxAckDelay := 25, activeIdLimit := 2,
    protocols := [[104, 51]], largeConfidentiality := false, smallPackets := false,
    sentLimit := 2 }

def addr : Address := ⟨[192, 0, 2, 1], 443⟩

/-- The client's chosen Destination Connection ID (8 bytes, RFC 9000 section 7.2). -/
def cid : List UInt8 := List.replicate 8 1

def own : List UInt8 := List.replicate 8 2

/-- The TLS bytes of the ClientHello (the connection does not parse them). -/
def hello : List UInt8 := [1, 0, 0, 0]

def hdr (n : Nat) : Header :=
  { address := addr, destinationId := cid, sourceId := own, token := [], bits := 8,
    truncated := n, keyPhase := false }

/-- `k` PADDING frames (RFC 9000 section 19.1), one byte each. Irreducible, so
that evaluation never spells out a thousand of them; the lemmas below are what
the proofs use. -/
@[irreducible] def pad (k : Nat) : List Frame := List.replicate k .padding

theorem pad_eq (k : Nat) : pad k = List.replicate k .padding := by unfold pad; rfl

@[simp] theorem mem_pad : f ∈ pad k ↔ k ≠ 0 ∧ f = .padding := by
  rw [pad_eq]; exact List.mem_replicate

@[simp] theorem pad_any (p : Frame → Bool) : (pad k).any p = if k = 0 then false else p .padding := by
  rw [pad_eq]; simp [List.any_replicate]

@[simp] theorem pad_all (p : Frame → Bool) : (pad k).all p = if k = 0 then true else p .padding := by
  rw [pad_eq]; simp [List.all_replicate]

@[simp] theorem pad_filter (p : Frame → Bool) : (pad k).filter p = if p .padding then pad k else [] := by
  rw [pad_eq]; simp [List.filter_replicate]

@[simp] theorem pad_filterMap {α : Type} (f : Frame → Option α) (h : f .padding = none) :
    (pad k).filterMap f = [] := by
  rw [pad_eq]; simp [h]

@[simp] theorem pad_bytes : FramesBytes (pad k) = k := by rw [pad_eq]; exact frames_bytes_padding k

@[simp] theorem frames_bytes_cons (f : Frame) (fs : List Frame) :
    FramesBytes (f :: fs) = FrameBytes f + FramesBytes fs := by simp [FramesBytes]

@[simp] theorem frames_bytes_nil : FramesBytes [] = 0 := rfl

/-- PADDING changes no connection state (`sendFrameState`). -/
theorem pad_foldl (g : Machine → Frame → Machine) (s : Machine) (h : ∀ x, g x .padding = x) :
    (pad k).foldl g s = s := by
  rw [pad_eq]
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.foldl_cons, h]; exact ih

@[simp] theorem pad_foldl_send (a : Address) (s : Machine) : (pad k).foldl (sendFrameState a) s = s :=
  pad_foldl _ s (fun _ => rfl)

@[simp] theorem pad_foldl_lose (s : Machine) : (pad k).foldl loseFrame s = s :=
  pad_foldl _ s (fun _ => rfl)

/-- The ClientHello's CRYPTO frame alone (7 bytes). -/
def chCore : List Frame := [.crypto 0 hello]

/-- RFC 9000 section 14.1: the ClientHello padded to a 1200-byte Initial packet.
With this header (8-byte IDs, no token, one-byte packet number) the frames
take 1157 bytes (`PacketBytes`). -/
def chFrames : List Frame := chCore ++ pad 1150

/-- A padded PING, 1200 bytes: ack-eliciting and in flight. -/
def pingFrames : List Frame := [.ping] ++ pad 1156

/-- A CONNECTION_CLOSE, padded to 1200 bytes. -/
def closeFrames : List Frame := [.connectionCloseQuic 0 0 []] ++ pad 1153

def c0 : Machine := initial .client .aes128Gcm cfg own cid cid [] addr false

def c1 : Machine :=
  { c0 with
    sendOffset := setAt c0.sendOffset .initial (c0.sendOffset .initial + hello.length),
    sendData := setAt c0.sendData .initial (fun n =>
      if c0.sendOffset .initial ≤ n then hello[n - c0.sendOffset .initial]? else c0.sendData .initial n) }

def c2 : Machine := recordSend c1 .initial 0 1200 (hdr 0) chFrames
def c3 : Machine := flushed c2 1200 addr
def c4 : Machine := recordSend c3 .initial 1 1200 (hdr 1) pingFrames
/-- Two tracked packets outstanding: the table is full. -/
def c5 : Machine := flushed c4 1200 addr

/-- The row of Initial 0. -/
def rec0 : Sent := ⟨1200, 0, 0, 0, chFrames, false, false, addr⟩
/-- The row of Initial 1. -/
def rec1 : Sent := ⟨1200, 0, 0, 0, pingFrames, false, false, addr⟩

def c6 : Machine :=
  { c5 with recoveryDeadline := some InitialPto, window := c5.window, inFlight := FlightBytes c5,
            pto := InitialPto, recoveryCredit := false }
def c7 : Machine := { expirePaths c6 (max c6.now InitialPto) with now := max c6.now InitialPto }
def c8 : Machine :=
  lose { c7 with
    inFlight := c7.inFlight - CurrentBytes c7 rec0,
    sent := setAt c7.sent .initial (setAt (c7.sent .initial) 0 (some { rec0 with lost := true })) } rec0
def c9 : Machine := recordSend c8 .initial 2 1200 (hdr 2) chFrames

def k6 : Machine := closing c5 .noError [] (3 * c5.pto)
def k7 : Machine := recordSend k6 .initial 2 1200 (hdr 2) closeFrames
def k8 : Machine := flushed k7 1200 addr

set_option linter.unusedSimpArgs false in
/-- Evaluates the premises of a step on this file's concrete states. -/
macro "wsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0, k6, k7, k8,
  rec0, rec1, initial, hdr, chFrames, chCore, pingFrames, closeFrames, hello, cfg, addr, cid, own,
  List.foldl_append, frames_bytes_append, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  recordSend, flushed, closing, lose, loseFrame, expirePaths, CurrentBytes, OutstandingBytes,
  FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable, SendFrame, FrameAllowed,
  WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid, NumberEncoding,
  IdOnPath, Probing, ProbingFrame, SendPermit, InFlight, CountsInFlight,
  Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead, InitialWindow, Error.code,
  Error.Transport, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState, Tracked, Space.rank,
  List.range_succ, List.range_zero] $[$loc]?)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The client: steps -/

theorem cfg_valid : LocalValid cfg := by
  simp [LocalValid, KnownVersion, cfg]

theorem c0_reachable : Reachable c0 :=
  .start cfg_valid (by simp [InitialChoice, cid, own]) (fun _ => by decide)

theorem write0 : Step c0 (.write .initial hello) [] c1 :=
  .write (by wsimp) (by wsimp) (by wsimp) (by wsimp) (by wsimp)

/-- Nothing is outstanding in a state whose table is empty. -/
theorem atMost_empty {s : Machine} (n : Nat) (empty : ∀ sp k, s.sent sp k = none) :
    AtMost (SentHeld s) n :=
  AtMost.le (Nat.zero_le _) (AtMost.none fun k ⟨_, at_, _⟩ => by rw [empty] at at_; cases at_)

theorem send0 : Step c1 (.send .initial 0 1200 (hdr 0) chFrames)
    (sendOut c1 .initial 0 1200 (hdr 0) chFrames) c2 := by
  refine .send (after := 1) ?_ ?_ (.next (by wsimp) (by decide) (fun _ => rfl)) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ _ => atMost_empty _ (by wsimp))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
  all_goals wsimp

theorem flush0 : Step c2 (.flush 1200) [.datagram 1200 addr] c3 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals wsimp

theorem c3_sent0 : c3.sent .initial 0 = some rec0 := by wsimp

theorem send1 : Step c3 (.send .initial 1 1200 (hdr 1) pingFrames)
    (sendOut c3 .initial 1 1200 (hdr 1) pingFrames) c4 := by
  apply Step.send (after := 2) (padded := .inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
    (reserve := .next (by wsimp) (by decide) (fun h => by wsimp at h))
    (room := fun _ _ => AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 0))
      fun ⟨sp, k⟩ ⟨r, at_, _, _⟩ => by
        cases sp <;> by_cases k0 : k = 0 <;> wsimp at at_ ⊢ <;> simp_all))
  all_goals first | (wsimp; done) | (wsimp; intro higher; cases higher <;> simp)

theorem flush1 : Step c4 (.flush 1200) [.datagram 1200 addr] c5 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals wsimp

theorem c5_sent : c5.sent .initial 0 = some rec0 ∧ c5.sent .initial 1 = some rec1 := by
  wsimp

/-- The table is full: two tracked packets are outstanding at `sentLimit = 2`. -/
theorem c5_full : ¬ AtMost (SentHeld c5) (c5.config.sentLimit - 1) := by
  have e : c5.config.sentLimit - 1 = 1 := by wsimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 0)) (b := (Space.initial, 1)) (by simp)
    ⟨rec0, c5_sent.1, rfl, rfl⟩ ⟨rec1, c5_sent.2, rfl, rfl⟩

theorem c5_reachable : Reachable c5 :=
  .step (.step (.step (.step (.step c0_reachable write0) send0) flush0) send1) flush1

/-! ## `fullAtPto`: the PTO expires with the table full -/

/-- RFC 9002 section 6.2.1: recovery arms the PTO for the outstanding
ack-eliciting packets, at the initial PTO period. -/
theorem recovery5 :
    Step c5 (.recovery (some InitialPto) c5.window (FlightBytes c5) InitialPto false) [] c6 :=
  .recovery (by wsimp) (by wsimp) rfl

/-- The clock reaches the PTO deadline; recovery is told its timer fired. -/
theorem clock6 : Step c6 (.clock InitialPto) [.recoveryTime] c7 := by
  have h := Step.clock (s := c6) (now := InitialPto) (by wsimp) (by wsimp) (by wsimp)
  have e : (if (c6.recoveryDeadline.isSome && decide (c6.recoveryDeadline.getD 0 ≤ max c6.now InitialPto))
      then [Effect.recoveryTime] else []) = [Effect.recoveryTime] := by wsimp
  rw [e] at h
  exact h

/-- RFC 9002 section 6.2.4 with `RecoveryContract.probeRoom`: at the expired
PTO no probe can be tracked, since both rows are outstanding. -/
theorem c7_full : ¬ AtMost (SentHeld c7) (c7.config.sentLimit - 1) := by
  have e : c7.config.sentLimit - 1 = 1 := by wsimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 0)) (b := (Space.initial, 1)) (by simp)
    ⟨rec0, by wsimp, rfl, rfl⟩ ⟨rec1, by wsimp, rfl, rfl⟩

/-- The loss alternative of RFC 9002 section 6.2.4: Initial 0 is declared lost. -/
theorem lost7 : Step c7 (.lost .initial 0) [.feedback .initial 0 false] c8 := by
  have h := Step.lost (s := c7) (space := .initial) (number := 0) (record := rec0)
    (by wsimp) (by wsimp) rfl rfl
  have e : (if rec0.epoch = c7.pathEpoch then [Effect.feedback .initial 0 false] else []) =
      [Effect.feedback .initial 0 false] := by wsimp
  rw [e] at h
  exact h

/-- After the loss only Initial 1 is outstanding. -/
theorem c8_held (sp : Space) (k : Nat) (r : Sent) (at_ : c8.sent sp k = some r)
    (unlost : r.lost = false) : (sp, k) = (Space.initial, 1) := by
  have zero : c8.sent .initial 0 = some { rec0 with lost := true } := by wsimp
  by_cases here : sp = .initial ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := here
    rw [zero, Option.some.injEq] at at_
    rw [← at_] at unlost
    cases unlost
  · cases sp <;> by_cases k1 : k = 1 <;> wsimp at at_ here ⊢ <;> simp_all

/-- The ClientHello goes out again in Initial 2, which now has room. -/
theorem send8 : Step c8 (.send .initial 2 1200 (hdr 2) chFrames)
    (sendOut c8 .initial 2 1200 (hdr 2) chFrames) c9 := by
  apply Step.send (after := 3) (padded := .inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
    (reserve := .next (by wsimp) (by decide) (fun h => by wsimp at h))
    (room := fun _ _ => AtMost.le (by wsimp) (atMost_single (a := (Space.initial, 1))
      fun ⟨sp, k⟩ ⟨r, at_, _, unlost⟩ => c8_held sp k r at_ unlost))
  all_goals first | (wsimp; done) | (wsimp; intro higher; cases higher <;> simp)

/-- `fullAtPto` is a run from `initial`. -/
theorem c9_reachable : Reachable c9 :=
  .step (.step (.step (.step c5_reachable recovery5) clock6) lost7) send8

/-! ## `closeAtLimit`: a close with the table full -/

theorem close5 : Step c5 (.close .noError []) [.closed .noError, .streamClosed] k6 :=
  .close (by wsimp) (by decide) (by decide) (Nat.le_refl _)

/-- RFC 9000 section 10.2.1: the CONNECTION_CLOSE packet goes out although the
table is full. It takes no row. -/
theorem send6 : Step k6 (.send .initial 2 1200 (hdr 2) closeFrames)
    (sendOut k6 .initial 2 1200 (hdr 2) closeFrames) k7 := by
  apply Step.send (after := 3) (padded := .inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> wsimp))
    (reserve := .next (by wsimp) (by decide) (fun h => by wsimp at h))
    (room := fun live _ => absurd live (by wsimp))
  all_goals first | (wsimp; done) | (wsimp; intro higher; cases higher <;> simp) | (wsimp; exact ⟨"", by simp⟩) | (wsimp; exact ⟨"", by decide⟩)

theorem flush7 : Step k7 (.flush 1200) [.datagram 1200 addr] k8 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals wsimp

theorem k8_reachable : Reachable k8 :=
  .step (.step (.step c5_reachable close5) send6) flush7

/-- `Duty.close` met at the closing state: at the same clock value a
packet carrying the CONNECTION_CLOSE frame is transmitted. -/
theorem close_sent : k7.now = k6.now ∧
    Effect.transmit .initial 2 1200 (hdr 2) closeFrames ∈ sendOut k6 .initial 2 1200 (hdr 2) closeFrames ∧
    ∃ f ∈ closeFrames, CloseFrame .initial k6.closeError k6.closeReason f := by
  refine ⟨by wsimp, by simp [sendOut], .connectionCloseQuic 0 0 [], by simp [closeFrames], ?_⟩
  wsimp

/-- The old rule's failure: the same full state has no step at all for a live
in-flight send, whatever its space, number, size, header or frames. -/
theorem c5_no_tracked_send (frames : List Frame) (inFlight : InFlight frames) :
    ¬ ∃ out t, Step c5 (.send space number bytes header frames) out t := by
  rintro ⟨out, t, h⟩
  cases h with
  | send _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ room =>
    exact c5_full (AtMost.le (by split <;> omega) (room (by wsimp) inFlight))
  | exhaust _ exhausted => cases space <;> wsimp at exhausted
  | keysExhausted _ spent =>
    obtain ⟨sp, keys, spentKeys, _⟩ := spent
    cases sp <;> wsimp at keys spentKeys

/-! ## `ackOnlyThree`: a server answers three ack-eliciting packets with ACKs

The server has `sentLimit := 2` and a token-validated client address (RFC 9000
section 8.1.3), so amplification does not limit it. The client's Initial 0
carries the ClientHello, Initial 1 and 2 a PING. The server answers each with
an ACK-only Initial packet. A server's ACK-only Initial needs no padding (RFC
9000 section 14.1 pads only ack-eliciting server Initial packets), so these
packets stay ACK-only once frame sizes are checked. -/

/-- A client Initial packet numbered `n`. -/
def cpkt (n : Nat) (frames : List Frame) : Packet :=
  { source := addr, space := .initial, number := n, bits := 8, truncated := n, bytes := 1200,
    datagramBytes := 1200, version := 1, destinationId := cid, leadId := cid, sourceId := some [],
    token := [], generation := 0, fixedBit := true, reservedZero := true, authenticated := true,
    frames }

def p0 : Packet := cpkt 0 chCore
def p1 : Packet := cpkt 1 [.ping]
def p2 : Packet := cpkt 2 [.ping]

/-- The server's header for Initial `n`: the client chose an empty Source
Connection ID. -/
def shdr (n : Nat) : Header :=
  { address := addr, destinationId := [], sourceId := own, token := [], bits := 8,
    truncated := n, keyPhase := false }

/-- An ACK of `0 ..= n`. -/
def ackTo (n : Nat) : List Frame := [.ack n 0 n [] none]

def s0 : Machine := initial .server .aes128Gcm cfg own cid [] [] addr true

/-- After the CRYPTO frame of Initial 0. -/
def s0f : Machine :=
  { s0 with crypto := setAt s0.crypto .initial (TlsFit.rxCrypto hello 0),
            receiveHigh := setAt s0.receiveHigh .initial (max (s0.receiveHigh .initial) (0 + hello.length)) }

/-- The state after receiving `p` with `target` the state after its frames. -/
noncomputable def received (s : Machine) (p : Packet) (target : Machine) : Machine :=
  creditNew s p (observePath
    (if s.role = .server ∧ p.space = .handshake
     then discard (recordReceive target p false) .initial
     else recordReceive target p false) p false)

noncomputable def s1 : Machine := received s0 p0 s0f
noncomputable def s2 : Machine := recordSend s1 .initial 0 39 (shdr 0) (ackTo 0)
noncomputable def s3 : Machine := flushed s2 39 addr
noncomputable def s4 : Machine := received s3 p1 s3
noncomputable def s5 : Machine := recordSend s4 .initial 1 39 (shdr 1) (ackTo 1)
noncomputable def s6 : Machine := flushed s5 39 addr
noncomputable def s7 : Machine := received s6 p2 s6
noncomputable def s8 : Machine := recordSend s7 .initial 2 39 (shdr 2) (ackTo 2)
noncomputable def s9 : Machine := flushed s8 39 addr

/-- The table the old rule (a row for every live send) would hold before the
third ACK: the first two ACK packets, outstanding, since nothing acknowledges
an ACK-only packet. -/
def oldTable : Space → Nat → Option Sent :=
  setAt (fun _ _ => none) .initial (fun k =>
    if k = 0 then some ⟨39, 0, 0, 0, ackTo 0, false, false, addr⟩
    else if k = 1 then some ⟨39, 0, 0, 0, ackTo 1, false, false, addr⟩ else none)

noncomputable def old7 : Machine := { s7 with sent := oldTable }

/-- Evaluates the premises of a step on the server's concrete states. -/
macro "ssimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, s9, s8, s7, s6, s5,
  s4, s3, s2, s1, s0f, s0, old7, oldTable, received, p0, p1, p2, cpkt, shdr, ackTo, initial,
  chCore, hello, cfg, addr, cid, own, TlsFit.rxCrypto, creditNew, creditBytes, Known,
  observePath, recordReceive, applyGeneration, discard, recordSend, flushed, Live, Retiring,
  KeysSpent, Unusable, SendFrame, FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination,
  ActivePeer, PeerCid, NumberEncoding, IdOnPath, Probing, ProbingFrame, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  SendPermit, InFlight, CountsInFlight, Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead,
  InitialWindow, SentHeld, setAt, usableCid, sendFrameState, Tracked, Space.rank, TruthfulAck, Processed, AckCurrent,
  AckDelay, AckRanges, AckIntervals, AckTail, AckTailValid, Covers, Frame.ackCovers,
  Frame.ackRanges, ImmediateAck, Expected, WindowFloor, ackDue, countEcn, Routable,
  PacketVersionAllowed, AcceptsDestination, DecodeNumber, SerialArithmetic.Quic.appendixCandidate,
  SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken,
  SmallInitial, OldKeysAfterNew, MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked, CarriesStreamFrame,
  ChallengeFrames, ChosenId, List.range_succ, List.range_zero] $[$loc]?)

theorem s0_reachable : Reachable s0 :=
  .start cfg_valid (by simp [InitialChoice, cid, own]) (fun h => by cases h)

theorem recv0 : ∃ out, Step s0 (.packet p0) out s1 := by
  have frames : Frames (applyGeneration s0 p0) p0 p0.frames (.ok [] s0f) := by
    have gen : applyGeneration s0 p0 = s0 := by ssimp
    rw [gen]
    have insert : Insert (s0.crypto p0.space) 0 hello (TlsFit.rxCrypto hello 0) :=
      ⟨by ssimp, rfl, fun i => by simp [s0, initial, TlsFit.rxCrypto, p0, cpkt]⟩
    refine .cons (by ssimp) (.crypto (by ssimp) insert ⟨?_, ?_⟩
      (by ssimp)) .nil
    · exact AtMost.le (Nat.zero_le _) (AtMost.none fun i ⟨_, present, notFront⟩ => notFront
        ⟨Nat.zero_le _, fun j _ hj => by
          have : i < hello.length := by
            apply Classical.byContradiction
            intro ge
            exact present (by simp [TlsFit.rxCrypto]; omega)
          simp [TlsFit.rxCrypto]; omega⟩)
    · exact fun items d m => Nat.le_trans
        (TlsFit.rx_held hello items d fun i mem => ⟨(m i mem).1, (m i mem).2.2 i (m i mem).1 (by omega)⟩)
        (by ssimp)
  exact ⟨_, .receive (validates := false) (migrate := false) (by ssimp) (by ssimp) rfl (by ssimp)
    rfl (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) rfl
    (by intro full; ssimp at full) frames (fun h => by cases h) (by ssimp)⟩

theorem sendA0 : Step s1 (.send .initial 0 39 (shdr 0) (ackTo 0))
    (sendOut s1 .initial 0 39 (shdr 0) (ackTo 0)) s2 := by
  apply Step.send (after := 1) (padded := .inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> ssimp))
    (reserve := .next (by ssimp) (by decide) (fun _ => rfl))
    (room := fun _ inFlight => absurd inFlight (by ssimp))
  all_goals first | (ssimp; done) | (ssimp; intro higher; (cases higher <;> simp); done) | (ssimp; omega) | (ssimp; exact ⟨1, by simp⟩) | (ssimp; exact ⟨2, by simp⟩)

theorem sflush0 : Step s2 (.flush 39) [.datagram 39 addr] s3 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ssimp

theorem recv1 : ∃ out, Step s3 (.packet p1) out s4 := by
  have frames : Frames (applyGeneration s3 p1) p1 p1.frames (.ok [] s3) := by
    have gen : applyGeneration s3 p1 = s3 := by ssimp
    rw [gen]
    exact .cons (by ssimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by ssimp) (by ssimp) rfl (by ssimp)
    rfl (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) rfl
    (by intro full; ssimp at full) frames (fun h => by cases h) (by ssimp)⟩

set_option maxHeartbeats 2000000 in
theorem sendA1 : Step s4 (.send .initial 1 39 (shdr 1) (ackTo 1))
    (sendOut s4 .initial 1 39 (shdr 1) (ackTo 1)) s5 := by
  apply Step.send (after := 2) (padded := .inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> ssimp))
    (reserve := .next (by ssimp) (by decide) (fun h => by ssimp at h))
    (room := fun _ inFlight => absurd inFlight (by ssimp))
  all_goals first | (ssimp; done) | (ssimp; intro higher; (cases higher <;> simp); done) | (ssimp; omega) | (ssimp; exact ⟨1, by simp⟩) | (ssimp; exact ⟨2, by simp⟩)

theorem sflush1 : Step s5 (.flush 39) [.datagram 39 addr] s6 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ssimp

theorem recv2 : ∃ out, Step s6 (.packet p2) out s7 := by
  have frames : Frames (applyGeneration s6 p2) p2 p2.frames (.ok [] s6) := by
    have gen : applyGeneration s6 p2 = s6 := by ssimp
    rw [gen]
    exact .cons (by ssimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by ssimp) (by ssimp) rfl (by ssimp)
    rfl (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) (by ssimp) rfl
    (by intro full; ssimp at full) frames (fun h => by cases h) (by ssimp)⟩

set_option maxHeartbeats 2000000 in
theorem sendA2 : Step s7 (.send .initial 2 39 (shdr 2) (ackTo 2))
    (sendOut s7 .initial 2 39 (shdr 2) (ackTo 2)) s8 := by
  apply Step.send (after := 3) (padded := .inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> ssimp))
    (reserve := .next (by ssimp) (by decide) (fun h => by ssimp at h))
    (room := fun _ inFlight => absurd inFlight (by ssimp))
    (noAckLoop := fun _ _ => ⟨2, 0, .ack 2 0 2 [] none, by ssimp, by simp [ackTo],
      by simp [Frame.ackCovers, Frame.ackRanges, AckIntervals, AckTail]⟩)
  all_goals first | (ssimp; done) | (ssimp; intro higher; (cases higher <;> simp); done) | (ssimp; omega) | ssimp

theorem sflush2 : Step s8 (.flush 39) [.datagram 39 addr] s9 := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals ssimp

theorem s9_reachable : Reachable s9 := by
  obtain ⟨_, r0⟩ := recv0
  obtain ⟨_, r1⟩ := recv1
  obtain ⟨_, r2⟩ := recv2
  exact .step (.step (.step (.step (.step (.step (.step (.step (.step s0_reachable r0) sendA0)
    sflush0) r1) sendA1) sflush1) r2) sendA2) sflush2

/-- RFC 9002 section 7: after three ACK-only packets nothing is outstanding. -/
theorem s9_nothing_held (k : Space × Nat) : ¬ SentHeld s9 k := by
  rintro ⟨r, at_, _⟩
  obtain ⟨sp, n⟩ := k
  cases sp <;> ssimp at at_

/-- RFC 9000 section 13.2.1: every acknowledgment the server owed is met. -/
theorem s9_owed_met : s9.ackOwed .initial 0 = none ∧ s9.ackOwed .initial 1 = none ∧
    s9.ackOwed .initial 2 = none := by
  ssimp

/-- The old rule's failure: had the first two ACK packets taken rows, the
table would be full before the third ACK, so a rule requiring room of every
live send would refuse it. -/
theorem old_rule_full : ¬ AtMost (SentHeld old7) (old7.config.sentLimit - 1) := by
  have e : old7.config.sentLimit - 1 = 1 := by ssimp
  rw [e]
  exact not_atMost_one (a := (Space.initial, 0)) (b := (Space.initial, 1)) (by simp)
    ⟨⟨39, 0, 0, 0, ackTo 0, false, false, addr⟩, by ssimp, rfl, rfl⟩
    ⟨⟨39, 0, 0, 0, ackTo 1, false, false, addr⟩, by ssimp, rfl, rfl⟩

/-- The current rule sends that third ACK from the same state:
`ack_send_ignores_table` carries `sendA2` to the old table. -/
theorem old_table_still_sends : ∃ out t, Step old7 (.send .initial 2 39 (shdr 2) (ackTo 2)) out t :=
  ack_send_ignores_table sendA2 (by ssimp) oldTable (fun client => by ssimp at client)
    (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> ssimp)

#print axioms c9_reachable
#print axioms c7_full
#print axioms k8_reachable
#print axioms close_sent
#print axioms c5_no_tracked_send
#print axioms s9_reachable
#print axioms s9_nothing_held
#print axioms s9_owed_met
#print axioms old_rule_full
#print axioms old_table_still_sends


/-! ## A Retry token an Initial can carry (Fable decision 5; RFC 9000 sections 8.1.2, 14.1, 17.2.5.2)

The sizes are `PacketBytes`, the encoded length (QuicConnProtocol
`packet_bytes_image`). With an 8-byte client ID and a 20-byte server ID, the
first Initial with its duty frames (`InitialDutyFrames`, 70 bytes) and a
four-byte packet number takes 119 + 8 bytes, the Token Length and the token:
a token of 1071 bytes (two-byte Token Length) makes it exactly 1200 bytes, and
one of 1072 bytes makes it 1201. -/

def retryPeer : List UInt8 := List.replicate 8 3

def shortToken : List UInt8 := List.replicate 16 9

/-- The longest token `InitialTokenFits` takes for an 8-byte client ID. -/
def edgeToken : List UInt8 := List.replicate 1071 9

/-- One byte longer: refused. -/
def overToken : List UInt8 := List.replicate 1072 9

/-- Taken by the old rule (`token.length ≤ maxUdpPayload`), and too long for
any first Initial once the server picks a 20-byte connection ID. -/
def longToken : List UInt8 := List.replicate 1144 9

theorem long_length : longToken.length = 1144 := List.length_replicate ..

theorem own_length : own.length = 8 := List.length_replicate ..

/-- A 20-byte connection ID, the most RFC 9000 section 17.2 allows. -/
def wideId : List UInt8 := List.replicate 20 7

/-- The first Initial with its duty frames is exactly 1200 bytes with the
1071-byte token, and 1201 bytes with the 1072-byte one. -/
theorem edge_sizes :
    PacketBytes .initial wideId own edgeToken 4 (FramesBytes InitialDutyFrames) = 1200 ∧
      PacketBytes .initial wideId own overToken 4 (FramesBytes InitialDutyFrames) = 1201 := by
  simp [-List.reduceReplicate, List.length_replicate, PacketBytes, initial_duty_frames_bytes, TagBytes, VarintBytes, wideId, own, edgeToken,
    overToken]

/-- `InitialTokenFits` takes the 1071-byte token and refuses the 1072-byte one. -/
theorem edge_token_fits : InitialTokenFits own edgeToken ∧ ¬ InitialTokenFits own overToken := by
  constructor
  · exact (initial_token_fits_iff _ _).2 (by simp [-List.reduceReplicate, List.length_replicate, own, edgeToken, VarintBytes])
  · intro h
    have := (initial_token_fits_iff _ _).1 h
    simp [-List.reduceReplicate, List.length_replicate, own, overToken, VarintBytes] at this

/-- The fresh client takes a Retry with a 16-byte token. -/
theorem retry_short_taken :
    ∃ t, Step c0 (.retry retryPeer shortToken) [.recoveryDiscard .initial] t ∧ t.token = shortToken :=
  ⟨_, .retry rfl rfl rfl rfl (by simp [shortToken]) (by simp [retryPeer])
    (by simp [c0, initial, retryPeer, cid]) (by decide) rfl, rfl⟩

/-- It takes the Retry with the 1071-byte token. -/
theorem retry_edge_taken :
    ∃ t, Step c0 (.retry retryPeer edgeToken) [.recoveryDiscard .initial] t ∧ t.token = edgeToken :=
  ⟨_, .retry rfl rfl rfl rfl (by simp [-List.reduceReplicate, edgeToken]) (by simp [retryPeer])
    (by simp [c0, initial, retryPeer, cid]) edge_token_fits.1 rfl, rfl⟩

/-- It ignores the one with the 1072-byte token: every step for that Retry is
`Step.noRetry`, which changes nothing. -/
theorem retry_over_ignored (h : Step c0 (.retry retryPeer overToken) out t) : t = c0 ∧ out = [] := by
  cases h with
  | retry _ _ _ _ _ _ _ fits _ => exact absurd fits edge_token_fits.2
  | noRetry => exact ⟨rfl, rfl⟩

/-- It ignores one whose token leaves no room for an Initial packet. -/
theorem retry_long_ignored (h : Step c0 (.retry retryPeer longToken) out t) : t = c0 ∧ out = [] := by
  cases h with
  | retry _ _ _ _ _ _ _ fits _ =>
    have := (initial_token_fits_iff _ _).1 fits
    rw [show c0.localId = own from rfl, long_length, own_length] at this
    omega
  | noRetry => exact ⟨rfl, rfl⟩

/-- The rule it replaces (`token.length ≤ maxUdpPayload`) took that token, and
afterwards, once the server uses a 20-byte connection ID (RFC 9000 section 17.2
allows it), no first Initial fits the 1200 bytes every QUIC path carries:
whatever its packet number length, a packet with even a one-byte CRYPTO frame
(RFC 9000 section 17.2.2) is longer. -/
theorem long_token_old_rule :
    longToken.length ≤ c0.config.maxUdpPayload ∧
      ∀ peer : List UInt8, peer.length = 20 → ∀ numberBytes, 1 ≤ numberBytes →
        1200 < PacketBytes .initial peer c0.localId longToken numberBytes
          (FrameBytes (.crypto 0 [0])) := by
  refine ⟨by rw [long_length]; decide, fun peer len numberBytes one => ?_⟩
  have pos := varint_bytes_pos (numberBytes + FrameBytes (.crypto 0 [0]) + TagBytes)
  have tok : VarintBytes longToken.length = 2 := by rw [long_length]; decide
  simp only [PacketBytes, show c0.localId = own from rfl, own_length, len, tok]
  simp only [long_length] at pos ⊢
  have crypto : FrameBytes (.crypto 0 [0]) = 4 := by decide
  rw [crypto] at pos ⊢
  simp only [TagBytes] at pos ⊢
  omega

#print axioms edge_sizes
#print axioms edge_token_fits
#print axioms retry_short_taken
#print axioms retry_edge_taken
#print axioms retry_over_ignored
#print axioms retry_long_ignored
#print axioms long_token_old_rule
end QuicConnSpec.TrackedWitness
