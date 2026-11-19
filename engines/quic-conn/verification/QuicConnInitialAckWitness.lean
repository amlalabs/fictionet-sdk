import QuicConnDutiesWitness

/-!
# No 1200-byte Initial of ACK frames (review 1441 QUIC-H2, supervisor Decision 3)

At `laterOwed` (QuicConnDutiesWitness: `sentLimit 2`, the ClientHello in
Initial 0 holding a row, a server Initial with a PING received at 0) the
client owes an ACK of Initial 0, and no in-flight packet can leave
(`later_owed_no_row`). An Initial packet whose frames are all ACK frames is
not in flight (RFC 9002 section 2: in flight means ack-eliciting or carrying
PADDING), so it takes no row. Before `Step.send` had `oneAck`, 225 ACK frames
and 4 ACK_ECN frames of Initial 0 (`ackFill`) made such a packet of 1200
bytes, the size `FlushOk` asks of a client's Initial datagram, with no
PADDING. RFC 9000 section 14.1 says how a client reaches 1200 bytes: "by
adding PADDING frames to the Initial packet or by coalescing the Initial
packet". Repeated ACK frames are neither.

With `oneAck` (engine choice under RFC 9000 sections 13.2.3 and 19.3: one ACK
frame carries every range the sender reports):

* `ack_fill_refused`: no step sends `ackFill` from `laterOwed`.
* `later_owed_not_enabled`: no step meets the ACK duty at `laterOwed`. A
  packet that is not in flight is one truthful ACK frame of Initial 0, at most
  100 bytes, and no other space has keys to coalesce with. The ACK waits for
  the PTO and goes out with the probe (`ackPiggyback`).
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


@[simp] theorem copies_length (k : Nat) (f : Frame) : (copies k f).length = k := by
  rw [copies_eq]; exact List.length_replicate

macro "asimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons,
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
  ackFill, ack0, ackEcn0, sendOut, frames_bytes_append, ack_fill_bytes, TruthfulAck,
  AckCurrent, AckDelay, AckRanges, AckIntervals, Covers, Processed, Frame.ackCovers, Frame.ackRanges,
  AckTailValid, AckTail, FlushOk, Tracked, hdrS, retryPeer] $[$loc]?)

/-- RFC 9000 sections 13.2.3 and 19.3 (`Step.send`'s `oneAck`): `ackFill`
holds 229 ACK frames, so no step sends it from `laterOwed`. -/
theorem ack_fill_refused :
    ¬ ∃ out t, Step laterOwed (.send .initial 1 1200 (hdrS 1) ackFill) out t := by
  rintro ⟨out, t, h⟩
  cases h with
  | send _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ oneAck =>
    simp [ackFill, ack0, ackEcn0, Frame.isAck, List.filter_append] at oneAck
  | exhaust _ exhausted => asimp at exhausted
  | keysExhausted _ spent =>
    obtain ⟨sp, keys, spentKeys, _⟩ := spent
    cases sp <;> asimp at keys spentKeys

/-- RFC 9002 section 2 and RFC 9000 section 10.2: a live connection's packet
that is not in flight holds only ACK frames. PADDING and every ack-eliciting
frame count in flight, and CONNECTION_CLOSE is sent only while closing. -/
theorem not_in_flight_acks {s : Machine} {space : Space} {address : Address}
    {frames : List Frame} (live : Live s.phase)
    (valid : ∀ f ∈ frames, SendFrame s space address f) (fl : ¬ InFlight frames) :
    ∀ f ∈ frames, f.isAck = true := by
  intro f m
  have nf : (Eliciting f || f == .padding) = false := by
    cases h : (Eliciting f || f == .padding)
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨f, m, h⟩) fl
  have v := valid f m
  cases f with
  | ack => rfl
  | connectionCloseQuic =>
    simp only [SendFrame] at v
    exact absurd v.2.2.1 (live_not_retiring live)
  | connectionCloseApp =>
    simp only [SendFrame] at v
    exact absurd v.2.2.1 (live_not_retiring live)
  | _ => simp [Eliciting] at nf

/-- `laterOwed` has processed Initial 0 and no other Initial packet. -/
theorem later_owed_processed {n : Nat} (p : Processed laterOwed .initial n) : n = 0 := by
  asimp at p
  omega

/-- RFC 9000 sections 13.1 and 19.3: a truthful, well-formed ACK frame of
`laterOwed`'s Initial space acknowledges 0 alone, in one range of at most 36
bytes. -/
theorem later_owed_ack_small {address : Address} {g : Frame}
    (valid : SendFrame laterOwed .initial address g) (wf : WellFormedFrame g)
    (ack : g.isAck = true) : FrameBytes g ≤ 36 := by
  cases g with
  | ack largest delay first ranges ecn =>
    simp only [SendFrame] at valid
    obtain ⟨⟨-, truthful⟩, -⟩ := valid.2.2
    obtain ⟨firstLe, -, shape, -⟩ := wf
    have top : largest = 0 := later_owed_processed
      (truthful largest ⟨largest - first, largest, by simp [AckIntervals], by omega, Nat.le_refl _⟩)
    subst top
    have : first = 0 := by omega
    subst this
    cases ranges with
    | cons r rest =>
      cases rest <;> simp [AckIntervals, AckTail, AckRanges] at shape <;> omega
    | nil =>
      have d := varint_bytes_le delay
      cases ecn with
      | none =>
        have z : VarintBytes 0 = 1 := by decide
        simp only [FrameBytes, List.length_nil, List.map_nil, List.sum_nil, z]
        omega
      | some e =>
        have a := varint_bytes_le e.ect0
        have b := varint_bytes_le e.ect1
        have c := varint_bytes_le e.ce
        have z : VarintBytes 0 = 1 := by decide
        simp only [FrameBytes, List.length_nil, List.map_nil, List.sum_nil, z]
        omega
  | _ => simp [Frame.isAck] at ack

/-- RFC 9000 section 14.1: a coalescing packet needs write keys for a space
the datagram does not yet hold (`Coalescable`'s `keys` and `onePerLevel`). -/
theorem coalescable_space {s : Machine} (co : Coalescable s) :
    ∃ sp, s.writeKeys sp = true ∧ ∀ q ∈ s.datagram, q.space ≠ sp := by
  obtain ⟨sp, _, _, _, _, _, _, keys, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _,
    _, _, onePerLevel, -⟩ := co
  exact ⟨sp, keys, onePerLevel⟩

set_option maxHeartbeats 4000000 in
/-- RFC 9000 sections 13.2.1, 13.2.3, 14.1 and 19.3, with `Step.send`'s
`oneAck`: at `laterOwed` the owed ACK of Initial 0 is not enabled. An
in-flight packet has no row (`later_owed_no_row`). A packet that is not in
flight holds only ACK frames (`not_in_flight_acks`), so one, of at most 36
bytes (`later_owed_ack_small`): with its header the packet is at most 100 bytes,
short of the 1200 a client's Initial datagram needs, and only the Initial
space has write keys, so nothing can coalesce with it. The ACK waits for the
PTO and goes out with the probe (`ackPiggyback`). -/
theorem later_owed_not_enabled : ¬ Enabled laterOwed (.ack .initial 0) := by
  rintro ⟨e, out, t, step, number, bytes, header, frames, rfl, tx, -⟩
  by_cases fl : InFlight frames
  · exact later_owed_no_row frames fl ⟨out, t, step⟩
  have live : Live laterOwed.phase := by asimp
  cases step with
  | exhaust => simp at tx
  | keysExhausted => simp at tx
  | send _ _ _ _ _ _ _ nonempty _ _
      framesValid encoded _ headerOk _ _ _ _ _
      _ oneAck _ _ _ _ _
      _ _ _ _ _ _ _ _
      packetSize _ _ padded =>
    have acks := not_in_flight_acks live framesValid fl
    rw [List.filter_eq_self.mpr acks] at oneAck
    obtain ⟨g, rfl⟩ : ∃ g, frames = [g] := by
      rcases frames with _ | ⟨g, _ | ⟨g', rest⟩⟩
      · exact absurd rfl nonempty
      · exact ⟨g, rfl⟩
      · simp at oneAck
    have small := later_owed_ack_small (framesValid g (by simp)) (encoded g (by simp))
      (acks g (by simp))
    obtain ⟨usableDest, source, token, -, numbering⟩ := headerOk
    have dest := usable_short later_owed_reachable usableDest
    have sourceLen : header.sourceId.length = 8 := by rw [source (by decide)]; asimp
    have tokenEq : header.token = [] := by rw [token rfl]; asimp
    have numberBytes : header.bits / 8 ≤ 4 := by
      rcases numbering with ⟨bits, -⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at bits
      omega
    obtain ⟨-, -, ⟨eq, -⟩, -, -⟩ := packetSize
    have body := varint_bytes_le (header.bits / 8 + FramesBytes [g] + TagBytes)
    have short : bytes ≤ 100 := by
      rw [eq]
      simp only [PacketBytes, sourceLen, tokenEq, FramesBytes, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_nil, TagBytes] at body ⊢
      have : VarintBytes 0 = 1 := by decide
      omega
    have sent : ∃ q ∈ (recordSend laterOwed .initial number bytes header [g]).datagram,
        q.space = .initial ∧ (recordSend laterOwed .initial number bytes header [g]).datagram.map
          (·.bytes) = [bytes] := by
      have client : ¬ (laterOwed.role = .client ∧ Space.initial = .handshake) := by simp
      have empty : laterOwed.datagram = [] := by asimp
      simp only [recordSend, client, ↓reduceIte, empty, List.nil_append, List.mem_singleton,
        List.map_cons, List.map_nil]
      exact ⟨_, rfl, by simp⟩
    obtain ⟨q, qIn, qSpace, sum⟩ := sent
    rcases padded with ok | co
    · have big := ok.2.2.2.1 (by rw [record_send_role]; asimp) ⟨q, qIn, qSpace⟩
      rw [sum] at big
      simp at big
      omega
    · obtain ⟨sp, spKeys, fresh⟩ := coalescable_space co
      rw [record_send_keys _ _ _ _ _ _ _ (.inr (by simp))] at spKeys
      cases sp with
      | initial => exact fresh q qIn qSpace
      | handshake => asimp at spKeys
      | application => asimp at spKeys

#print axioms ack_fill_refused
#print axioms not_in_flight_acks
#print axioms later_owed_ack_small
#print axioms later_owed_not_enabled

end QuicConnSpec.InitialAckWitness
