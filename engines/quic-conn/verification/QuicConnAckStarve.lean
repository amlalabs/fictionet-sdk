import QuicConnInitialAckWitness
import QuicConnInitialAck

/-!
# The 4-and-7 run: an owed Initial ACK starved by `AckCurrent` alone

RFC 9000 section 13.2.1: "an endpoint MUST acknowledge all ack-eliciting
Initial and Handshake packets immediately". Today `Step.send` asks only that an
ACK frame cover the largest processed number (`AckCurrent`). The client of
`TrackedWitness` (`sentLimit 2`) sends its ClientHello in Initial 0, then
receives server Initial PINGs numbered 4 and 7 at 0 ms (state 5 of `tr`).
At the PTO (1001 ms) its probe carries an ACK of 7 alone; at the next expiry
(3003 ms) the full table loses Initial 0 and the probe's row stays held, so no
packet can carry an ACK of 4. At 3004 ms, past `InitialAckBound` of state 5,
4 is still owed (`starve_owed`), although the run is `Urgent` and `Punctual`
(`starve_urgent`, `starve_punctual`) and no `AckEscape` fires
(`starve_no_escape`). So `initial_ack_by` needs its `top` hypothesis under
today's rules; this run is the reason for Decision 2's `ackOldest`.
-/

namespace QuicConnSpec.AckStarve

open QuicSpec QuicConnSpec QuicConnSpec.TrackedWitness
open QuicConnSpec.DutiesWitness QuicConnSpec.InitialAckWitness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 4000000

/-- Two Initial PINGs arrive at zero. The first PTO sends an ACK of seven
alone. At the second PTO the full table loses the ClientHello, retaining the
probe's row. That row still prevents an ACK of four while time passes the bound. -/
def packetFour : Packet := { q1 with number := 4, truncated := 4 }
def packetSeven : Packet := { q1 with number := 7, truncated := 7 }
noncomputable def a : Machine := received c3 packetFour c3
noncomputable def b : Machine := received a packetSeven a
noncomputable def c : Machine := clocked b 1
noncomputable def d : Machine := clocked c 1001
noncomputable def e : Machine := probed d .initial
def ackSeven : Frame := .ack 7 125125 0 [] none
def probeFrames : List Frame := [.ping, ackSeven] ++ pad 1148
noncomputable def f : Machine := recordSend e .initial 1 1200 (hdrS 1) probeFrames
noncomputable def g : Machine := flushed f 1200 addr
noncomputable def h : Machine := clocked g 1002
noncomputable def i : Machine := clocked h 3003
noncomputable def j : Machine :=
  lose { i with
    inFlight := i.inFlight - CurrentBytes i rec0,
    sent := setAt i.sent .initial (setAt (i.sent .initial) 0 (some { rec0 with lost := true })),
    ptoCount := i.ptoCount + 1, timerSet := i.now } rec0
noncomputable def z : Machine := clocked j 3004
def probeRecord : Sent := ⟨1200, 1001, 0, 0, probeFrames, false, false, addr⟩

local macro "xsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate,
  Frame.isAck, List.filter_cons, z, j, i, h, g, f, e, d, c, b, a, packetFour, packetSeven,
  probeRecord, probeFrames, ackSeven, hdrS, q1, retryPeer, rec0, c3, c2, c1, c0, initial,
  hdr, chFrames, chCore, hello, cfg, addr, cid, own, recordSend, flushed, received, creditNew,
  creditBytes, Known, observePath, recordReceive, applyGeneration, discard, Live, Retiring,
  clocked, probed, expirePaths, lose, loseFrame, CurrentBytes, OutstandingBytes, FlightBytes,
  KeysSpent, Unusable, SendFrame, FrameAllowed, WellFormedFrame, OldLevelFrame, UsableDestination,
  ActivePeer, PeerCid, NumberEncoding, IdOnPath, Probing, ProbingFrame, FrameBytes, PacketBytes,
  TagBytes, SampleRoom, VarintBytes, SendPermit, InFlight, CountsInFlight, Eliciting, CloseFrame,
  ExceedsConfidentiality, SpaceAead, InitialWindow, SentHeld, setAt, usableCid, sendFrameState,
  Tracked, Space.rank, SpaceFlight, ImmediateAck, Expected, WindowFloor, ackDue, countEcn,
  Routable, PacketVersionAllowed, AcceptsDestination, DecodeNumber,
  SerialArithmetic.Quic.appendixCandidate, SerialArithmetic.Quic.window,
  SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken, SmallInitial, OldKeysAfterNew,
  MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked, CarriesStreamFrame, ChallengeFrames,
  ChosenId, List.range_succ, List.range_zero, List.foldl_append, frames_bytes_append,
  TruthfulAck, AckCurrent, AckDelay, AckRanges, AckIntervals, Covers, Processed,
  Frame.ackCovers, Frame.ackRanges, AckTailValid, AckTail, FlushOk, IdleDue, EffectiveIdle,
  BurstLimit, peerMaxAckDelay, initial_smoothed] $[$loc]?)

theorem receive_four : ∃ out, Step c3 (.packet packetFour) out a := by
  have frames : Frames (applyGeneration c3 packetFour) packetFour packetFour.frames (.ok [] c3) := by
    have gen : applyGeneration c3 packetFour = c3 := by xsimp
    rw [gen]
    exact .cons (by xsimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by xsimp)
    (by xsimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by xsimp)
    rfl (by xsimp) (by xsimp) (by xsimp) (by xsimp) (by xsimp)
    (by xsimp) rfl (by intro full; xsimp at full) frames (fun q => by cases q) (by xsimp)⟩

theorem receive_seven : ∃ out, Step a (.packet packetSeven) out b := by
  have frames : Frames (applyGeneration a packetSeven) packetSeven packetSeven.frames (.ok [] a) := by
    have gen : applyGeneration a packetSeven = a := by xsimp
    rw [gen]
    exact .cons (by xsimp) .ping .nil
  exact ⟨_, .receive (validates := false) (migrate := false) (by xsimp)
    (by xsimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by xsimp)
    rfl (by xsimp) (by xsimp) (by xsimp) (by xsimp) (by xsimp)
    (by xsimp) rfl (by intro full; xsimp at full) frames (fun q => by cases q) (by xsimp)⟩

theorem clock_one : Step b (.clock 1) [] c := .clock (by xsimp) (by xsimp) (by xsimp)
theorem clock_first : Step c (.clock 1001) [] d := .clock (by xsimp) (by xsimp) (by xsimp)

theorem d_eligible : PtoEligible d .initial :=
  ⟨by xsimp, ⟨0, rec0, by xsimp, rfl, rfl, by xsimp⟩, fun q => by cases q⟩

theorem d_timer : PtoAt d .initial 1001 := by
  have at_ := pto_at_of (s := d) (L := 0) (by xsimp) (by xsimp)
    (fun sp n => by cases sp <;> xsimp) d_eligible (by xsimp)
  have eq : 0 + PtoPeriod d.rtt .initial (decide (d.phase = .confirmed))
      (peerMaxAckDelay d) d.ptoCount = 1001 := by xsimp; decide
  rwa [eq] at at_

theorem d_due : PtoDue d .initial := pto_due_initial d_timer d_eligible
  (only_initial fun sp n ne => by cases sp <;> first | exact absurd rfl ne | xsimp) (by xsimp)

theorem probe_first : Step d (.probe .initial) [] e := by
  apply Step.probe (by xsimp) (by xsimp) d_due
  apply AtMost.le (n := 1) (by xsimp)
  exact atMost_single (a := (Space.initial, 0)) fun ⟨sp, n⟩ ⟨r, at_, _, _⟩ => by
    cases sp <;> by_cases zero : n = 0 <;> xsimp at at_ ⊢ <;> simp_all

theorem send_probe : Step e (.send .initial 1 1200 (hdrS 1) probeFrames)
    (sendOut e .initial 1 1200 (hdrS 1) probeFrames) f := by
  refine Step.send (after := 2)
    { sending := ?_, keys := ?_, reserve := .next (by xsimp) (by decide) (fun q => by xsimp at q),
      skip := ?_, applicationReady := ?_, fresh := ?_, usable := ?_, nonempty := ?_, version := ?_,
      negotiated := ?_, framesValid := ?_, encoded := ?_, oldLevel := ?_, headerOk := ?_,
      path := ?_, preferredId := ?_, closingRate := ?_, noAckLoop := ?_, ackOnly := ?_,
      ackPiggyback := ?_, oneAck := ?_, closeContents := ?_, closeLevel := ?_, pathUsable := ?_,
      oneChallenge := ?_, challengeRate := ?_, challengeRoom := ?_,
      room := fun _ _ => AtMost.le (by xsimp)
        (atMost_single (a := (Space.initial, 0)) fun ⟨sp, n⟩ ⟨r, at_, _, _⟩ => by
          cases sp <;> by_cases zero : n = 0 <;> xsimp at at_ ⊢ <;> simp_all),
      responseCount := ?_, doneFirst := ?_, firstCrypto := ?_, lastShort := ?_, onePerLevel := ?_,
      sameId := ?_, packetSize := ?_, permit := ?_, paced := ?_ }
    (.inl (by refine ⟨?_, ?_, ⟨addr, ?_, ?_⟩, ?_, ?_⟩ <;> xsimp))
  all_goals first | (xsimp; done) | (xsimp; omega) |
    (xsimp; intro top got largest; have seven := largest 7 (by simp); omega) |
    (xsimp; exact ⟨7, 0, 0, [], none, by simp⟩) |
    (xsimp; intro higher rank; cases higher <;> simp_all)

theorem flush_probe : Step f (.flush 1200) [.datagram 1200 addr] g := by
  refine .flush ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals xsimp

theorem clock_burst : Step g (.clock 1002) [] h := .clock (by xsimp) (by xsimp) (by xsimp)
theorem clock_second : Step h (.clock 3003) [] i := .clock (by xsimp) (by xsimp) (by xsimp)

theorem i_eligible : PtoEligible i .initial :=
  ⟨by xsimp, ⟨0, rec0, by xsimp, rfl, rfl, by xsimp⟩, fun q => by cases q⟩

theorem i_timer : PtoAt i .initial 3003 := by
  have at_ := pto_at_of (s := i) (L := 1001) (by xsimp) (by xsimp)
    (fun sp n => by cases sp <;> xsimp) i_eligible (by xsimp)
  have eq : 1001 + PtoPeriod i.rtt .initial (decide (i.phase = .confirmed))
      (peerMaxAckDelay i) i.ptoCount = 3003 := by xsimp; decide
  rwa [eq] at at_

theorem i_due : PtoDue i .initial := pto_due_initial i_timer i_eligible
  (only_initial fun sp n ne => by cases sp <;> first | exact absurd rfl ne | xsimp) (by xsimp)

theorem i_full : ¬ AtMost (SentHeld i) (i.config.sentLimit - 1) := by
  have bound : i.config.sentLimit - 1 = 1 := by xsimp
  rw [bound]
  exact not_atMost_one (a := (Space.initial, 0)) (b := (Space.initial, 1)) (by simp)
    ⟨rec0, by xsimp, rfl, rfl⟩ ⟨probeRecord, by xsimp, rfl, rfl⟩

theorem lose_first : Step i (.lost .initial 0) [.feedback .initial 0 false] j := by
  have loss : PtoLoss i .initial 0 rec0 :=
    ⟨rfl, rfl, by xsimp, by xsimp, ⟨.initial, i_due⟩, i_full⟩
  have step := Step.lost (s := i) (space := .initial) (number := 0) (record := rec0)
    (count := i.ptoCount + 1) (by xsimp) (by xsimp) rfl rfl (.inr ⟨loss, rfl⟩)
  have eq : (if rec0.epoch = i.pathEpoch then [Effect.feedback .initial 0 false] else []) =
      [.feedback .initial 0 false] := by xsimp
  rwa [eq] at step

theorem clock_last : Step j (.clock 3004) [] z := .clock (by xsimp) (by xsimp) (by xsimp)

noncomputable def state : Nat → Machine
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => a | 5 => b | 6 => c | 7 => d
  | 8 => e | 9 => f | 10 => g | 11 => h | 12 => i | 13 => j | _ => z

def event : Nat → Event
  | 0 => .write .initial hello | 1 => .send .initial 0 1200 (hdr 0) chFrames
  | 2 => .flush 1200 | 3 => .packet packetFour | 4 => .packet packetSeven
  | 5 => .clock 1 | 6 => .clock 1001 | 7 => .probe .initial
  | 8 => .send .initial 1 1200 (hdrS 1) probeFrames | 9 => .flush 1200
  | 10 => .clock 1002 | 11 => .clock 3003 | 12 => .lost .initial 0 | _ => .clock 3004

noncomputable def output : Nat → List Effect
  | 1 => sendOut c1 .initial 0 1200 (hdr 0) chFrames | 2 => [.datagram 1200 addr]
  | 8 => sendOut e .initial 1 1200 (hdrS 1) probeFrames | 9 => [.datagram 1200 addr]
  | 3 => Classical.choose receive_four | 4 => Classical.choose receive_seven
  | 12 => [.feedback .initial 0 false] | _ => []

noncomputable def tr : Trace where
  steps := 14
  state := state
  event := event
  output := output
  start := ⟨.client, .aes128Gcm, cfg, own, cid, cid, [], addr, false,
    ⟨by simp [InitialChoice, cid, own], cfg_valid, fun _ => by decide⟩, rfl⟩
  valid n lt := by
    match n, lt with
    | 0, _ => exact write0 | 1, _ => exact send0 | 2, _ => exact flush0
    | 3, _ => exact Classical.choose_spec receive_four | 4, _ => exact Classical.choose_spec receive_seven
    | 5, _ => exact clock_one | 6, _ => exact clock_first | 7, _ => exact probe_first
    | 8, _ => exact send_probe | 9, _ => exact flush_probe
    | 10, _ => exact clock_burst | 11, _ => exact clock_second | 12, _ => exact lose_first
    | 13, _ => exact clock_last

theorem starve_owed :
    5 < 14 ∧ 14 ≤ tr.steps ∧ Due (tr.state 5) (.ack .initial 4) ∧
    (tr.state 5).ackOwed .initial 4 = some 0 ∧
    (tr.state 14).ackOwed .initial 4 = some 0 ∧
    InitialAckBound (tr.state 5) < (tr.state 14).now ∧
    (Space.initial, 4) ∉ (tr.state 5).pendingStreamPackets ∧
    (tr.state 5).role = .client ∧ (tr.state 5).phase = .handshaking ∧
    ¬ PeerValidated (tr.state 5) ∧ (tr.state 5).received .initial 7 = true := by
  simp only [tr, state, Due, InitialAckBound, AckWait]
  xsimp
  simp only [PeerValidated]
  xsimp
  decide

theorem tail_length {previous : Nat} {ranges : List AckRange}
    (valid : AckTailValid previous ranges) : ranges.length ≤ previous := by
  induction ranges generalizing previous with
  | nil => simp
  | cons r rest ih =>
    obtain ⟨le, tail⟩ := valid
    have := ih tail
    simp only [List.length_cons]
    omega

theorem range_bytes (ranges : List AckRange) :
    (ranges.map (fun r => VarintBytes r.gap + VarintBytes r.len)).sum ≤ 16 * ranges.length := by
  induction ranges with
  | nil => simp
  | cons r rest ih =>
    have gap := varint_bytes_le r.gap
    have len := varint_bytes_le r.len
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem ack_small {s : Machine} {address : Address} {frame : Frame}
    (top : ∀ n, Processed s .initial n → n ≤ 7)
    (valid : SendFrame s .initial address frame) (wf : WellFormedFrame frame)
    (ack : frame.isAck = true) : FrameBytes frame ≤ 200 := by
  cases frame with
  | ack largest delay first ranges ecn =>
    obtain ⟨⟨_, truthful⟩, _⟩ := valid.2.2
    have largestLe := top largest (truthful largest
      ⟨largest - first, largest, by simp [AckIntervals], by omega, Nat.le_refl _⟩)
    have count := tail_length wf.2.1
    have rb := range_bytes ranges
    have vl := varint_bytes_le largest
    have vd := varint_bytes_le delay
    have vf := varint_bytes_le first
    have vr := varint_bytes_le ranges.length
    cases ecn with
    | none => simp only [FrameBytes]; omega
    | some ec =>
      have v0 := varint_bytes_le ec.ect0
      have v1 := varint_bytes_le ec.ect1
      have vc := varint_bytes_le ec.ce
      simp only [FrameBytes]
      omega
  | _ => simp [Frame.isAck] at ack

theorem ack_blocked {s : Machine} (r : Reachable s) (live : Live s.phase)
    (client : s.role = .client) (source : s.localId.length = 8) (token : s.token = [])
    (empty : s.datagram = []) (noProbe : s.probeOwed = none) (limit : s.config.sentLimit = 2)
    (held : ∃ sp n, SentHeld s (sp, n))
    (keys : ∀ sp, sp ≠ .initial → s.writeKeys sp = false)
    (top : ∀ n, Processed s .initial n → n ≤ 7) (number : Nat) :
    ¬ Enabled s (.ack .initial number) := by
  rintro ⟨ev, out, t, step, x, bytes, header, frames, rfl, tx, _⟩
  have noRoom : ¬ AtMost (SentHeld s) 0 := by
    obtain ⟨sp, n, held⟩ := held
    intro atMost
    have := atMost [(sp, n)] (by simp) (by simpa using held)
    simp at this
  match step with
  | .exhaust .. => simp at tx
  | .keysExhausted .. => simp at tx
  | .send ok padded =>
    have nonempty := ok.nonempty
    have framesValid := ok.framesValid
    have encoded := ok.encoded
    have headerOk := ok.headerOk
    have oneAck := ok.oneAck
    have room := ok.room
    have packetSize := ok.packetSize
    have notFlight : ¬ InFlight frames := by
      intro flight
      have room := room live flight
      simp only [noProbe, reduceCtorEq, and_false, ↓reduceIte, limit] at room
      exact noRoom room
    have acks := not_in_flight_acks live framesValid notFlight
    rw [List.filter_eq_self.mpr acks] at oneAck
    obtain ⟨frame, rfl⟩ : ∃ frame, frames = [frame] := by
      rcases frames with _ | ⟨frame, _ | ⟨other, rest⟩⟩
      · exact absurd rfl nonempty
      · exact ⟨frame, rfl⟩
      · simp at oneAck
    have small := ack_small top (framesValid frame (by simp)) (encoded frame (by simp))
      (acks frame (by simp))
    obtain ⟨usable, src, tok, _, numbering⟩ := headerOk
    have dest := usable_short r usable
    have sourceLen : header.sourceId.length = 8 := by rw [src (by decide), source]
    have tokenEq : header.token = [] := by rw [tok rfl, token]
    have numberBytes : header.bits / 8 ≤ 4 := by
      obtain ⟨bits, _⟩ := numbering
      simp only [List.mem_cons, List.not_mem_nil, or_false] at bits
      omega
    obtain ⟨_, _, ⟨size, _⟩, _, _⟩ := packetSize
    have body := varint_bytes_le (header.bits / 8 + FramesBytes [frame] + TagBytes)
    have short : bytes ≤ 300 := by
      rw [size]
      simp only [PacketBytes, sourceLen, tokenEq, FramesBytes, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, List.length_nil, TagBytes] at body ⊢
      have zero : VarintBytes 0 = 1 := by decide
      omega
    have sent : ∃ q ∈ (recordSend s .initial x bytes header [frame]).datagram,
        q.space = .initial ∧ (recordSend s .initial x bytes header [frame]).datagram.map
          (·.bytes) = [bytes] := by
      simp only [recordSend, client, reduceCtorEq, and_false, ↓reduceIte, empty,
        List.nil_append, List.mem_singleton, List.map_cons, List.map_nil]
      exact ⟨_, rfl, by simp⟩
    obtain ⟨q, mem, space, sum⟩ := sent
    rcases padded with ok | co
    · have big := ok.2.2.2.1 (by rw [record_send_role]; exact client) ⟨q, mem, space⟩
      rw [sum] at big
      simp at big
      omega
    · obtain ⟨sp, write, fresh⟩ := coalescable_space co
      rw [record_send_keys _ _ _ _ _ _ _ (.inr (by simp))] at write
      by_cases initial : sp = .initial
      · exact fresh q mem (space.trans initial.symm)
      · rw [keys sp initial] at write
        cases write

def ClockState (s : Machine) : Prop := s = b ∨ s = c ∨ s = g ∨ s = h ∨ s = j

theorem clock_reachable {s : Machine} (mem : ClockState s) : Reachable s := by
  have rb := tr.reachable (n := 5) (by decide)
  have rc := tr.reachable (n := 6) (by decide)
  have rg := tr.reachable (n := 10) (by decide)
  have rh := tr.reachable (n := 11) (by decide)
  have rj := tr.reachable (n := 13) (by decide)
  (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> assumption

theorem clock_held {s : Machine} (mem : ClockState s) : ∃ sp n, SentHeld s (sp, n) := by
  (rcases mem with rfl | rfl | rfl | rfl | rfl)
  · exact ⟨.initial, 0, rec0, by xsimp, rfl, rfl⟩
  · exact ⟨.initial, 0, rec0, by xsimp, rfl, rfl⟩
  · exact ⟨.initial, 0, rec0, by xsimp, rfl, rfl⟩
  · exact ⟨.initial, 0, rec0, by xsimp, rfl, rfl⟩
  · exact ⟨.initial, 1, probeRecord, by xsimp, rfl, rfl⟩

theorem clock_ack_blocked {s : Machine} (mem : ClockState s) (sp : Space) (number : Nat) :
    ¬ Enabled s (.ack sp number) := by
  cases sp with
  | initial =>
    apply ack_blocked (clock_reachable mem)
      (by (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp) (by (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp)
      (by (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp) (by (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp)
      (by (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp) (by (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp)
      (by (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp) (clock_held mem)
      (by intro sp ne; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> cases sp <;> xsimp at ne ⊢)
    intro n got
    (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at got <;> omega
  | handshake | application =>
    rintro ⟨ev, out, t, step, n, bytes, hdr, frames, rfl, tx, _⟩
    match step with
    | .send ok _ =>
      have keys := ok.keys
      (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at keys
    | .exhaust .. => simp at tx
    | .keysExhausted .. => simp at tx

theorem clock_eligible {s : Machine} (mem : ClockState s) : PtoEligible s .initial := by
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by xsimp, ⟨0, rec0, by xsimp, rfl, rfl, by xsimp⟩, fun q => by cases q⟩
  · exact ⟨by xsimp, ⟨0, rec0, by xsimp, rfl, rfl, by xsimp⟩, fun q => by cases q⟩
  · exact ⟨by xsimp, ⟨0, rec0, by xsimp, rfl, rfl, by xsimp⟩, fun q => by cases q⟩
  · exact ⟨by xsimp, ⟨0, rec0, by xsimp, rfl, rfl, by xsimp⟩, fun q => by cases q⟩
  · exact ⟨by xsimp, ⟨1, probeRecord, by xsimp, rfl, rfl, by xsimp⟩, fun q => by cases q⟩

theorem clock_timer {s : Machine} (mem : ClockState s) :
    PtoAt s .initial (if s.ptoCount = 0 then 1001 else if s.ptoCount = 1 then 3003 else 5005) := by
  have eligible := clock_eligible mem
  (rcases mem with rfl | rfl | rfl | rfl | rfl)
  all_goals
    first
    | (have at_ := pto_at_of (L := 0) (by xsimp) (by xsimp)
        (fun sp n => by cases sp <;> xsimp) eligible (by xsimp)
       convert at_ using 1; xsimp; decide)
    | (have at_ := pto_at_of (L := 1001) (by xsimp) (by xsimp)
        (fun sp n => by cases sp <;> xsimp) eligible (by xsimp)
       convert at_ using 1; xsimp; decide)

theorem clock_pto_late {s : Machine} (mem : ClockState s) {sp : Space} {time : Nat}
    (at_ : PtoAt s sp time) :
    time = (if s.ptoCount = 0 then 1001 else if s.ptoCount = 1 then 3003 else 5005) ∧
    s.now < time := by
  have eligible := clock_eligible mem
  have same : sp = .initial := by
    obtain ⟨_, _, _, own | anti⟩ := at_
    · apply only_initial (s := s) ?_ sp own.1
      intro other n ne
      (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> cases other <;> xsimp at ne ⊢
    · exact False.elim (anti.2.1 .initial eligible)
  subst sp
  have eq := pto_at_unique at_ (clock_timer mem)
  refine ⟨eq, ?_⟩
  rw [eq]
  (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp

theorem clock_settled {s : Machine} (mem : ClockState s) : SettledOn Duty.Timed s := by
  intro duty timed due
  cases duty with
  | ack sp n => exact clock_ack_blocked mem sp n
  | flush => exfalso; apply due; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp
  | probe sp => obtain ⟨_, owed⟩ := due; exfalso; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at owed
  | verdict sp n =>
    obtain ⟨_, rec, _, acked, _⟩ := due
    exfalso; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> cases sp <;> xsimp at acked
  | done => obtain ⟨_, pending⟩ := due; exfalso; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at pending
  | response address data => obtain ⟨_, pending⟩ := due; exfalso; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at pending
  | close sp => obtain ⟨phase, _⟩ := due; exfalso; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at phase
  | deliver sp =>
    obtain ⟨_, _, data, target, nonempty, credit, _⟩ := due
    exfalso
    have zero : s.readCredit sp = 0 := by (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> cases sp <;> xsimp
    rw [zero] at credit
    exact nonempty (List.eq_nil_of_length_eq_zero (by omega))
  | process sp n => obtain ⟨_, pending⟩ := due; exfalso; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at pending
  | pto sp =>
    obtain ⟨time, at_, le, _⟩ := due
    have := (clock_pto_late mem at_).2
    omega
  | loss sp n =>
    obtain ⟨_, rec, _, _, _, _, _, later, _, acked, _⟩ := due
    exfalso; (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> cases sp <;> xsimp at acked
  | crypto _ _ | retire _ | announce _ | token _ | stream _ | elicit _ => exact False.elim timed

theorem clocks {k now : Nat} (lt : k < 14) (ev : event k = .clock now) :
    (k = 5 ∧ now = 1) ∨ (k = 6 ∧ now = 1001) ∨
    (k = 10 ∧ now = 1002) ∨ (k = 11 ∧ now = 3003) ∨ (k = 13 ∧ now = 3004) := by
  match k, lt with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 7, _ | 8, _ | 9, _ | 12, _ => simp [event] at ev
  | 5, _ | 6, _ | 10, _ | 11, _ | 13, _ => simp only [event, Event.clock.injEq] at ev; simp_all

theorem starve_urgent : Urgent tr := by
  intro k ⟨lt, now, ev, _⟩
  rcases clocks lt ev with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  all_goals apply clock_settled; simp [tr, state, ClockState]

theorem clock_wakes {s : Machine} (mem : ClockState s) {time : Nat}
    (wake : WakeAt s time) (early : s.now < time) :
    (if s.now = 1 then 1001 else if s.now = 1002 then 3003 else s.now + 1) ≤ time := by
  cases wake with
  | ack owed =>
    rename_i sp number
    (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> cases sp <;> xsimp at owed early ⊢
    all_goals split_ifs at owed <;> simp_all <;> omega
  | pto armed =>
    have eq := (clock_pto_late mem armed).1
    (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at eq early ⊢ <;> omega
  | lossTime _ _ _ _ _ _ acked =>
    (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at acked
  | idle _ effective => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at effective
  | closed retiring => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at retiring
  | burst spent => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at spent ⊢
  | closeResponse at_ => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at at_
  | challenge at_ => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at at_
  | validation at_ => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at at_
  | oldKeys at_ => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at at_
  | oldKeysKept at_ => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at at_
  | keyUpdate at_ => (rcases mem with rfl | rfl | rfl | rfl | rfl) <;> xsimp at at_

theorem starve_punctual : Punctual tr := by
  intro k now lt ev time wake early
  rcases clocks lt ev with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    have bound := clock_wakes (s := tr.state _) (by simp [tr, state, ClockState]) wake early
    simp only [tr, state] at bound
    xsimp at bound
    exact bound

theorem clock_no_escape {k : Nat} (mem : ClockState (tr.state k))
    (noMeet : ¬ Meets (tr.state k) (.ack .initial 4) (tr.event k) (tr.output k))
    (noDiscard : (tr.state (k + 1)).discarded .initial = false)
    (phase : (tr.state (k + 1)).phase = .handshaking)
    (noPacket : ¬ ∃ p, tr.event k = .packet p)
    (noRetry : ¬ ∃ peer token, tr.event k = .retry peer token) : ¬ AckEscape tr k 4 := by
  intro escape
  rcases escape with met | discarded | changed | packet | retry | ⟨_, room⟩ | ⟨sp, _, due, _⟩ |
    ⟨sp, _, due, _⟩
  · exact noMeet met
  · rw [noDiscard] at discarded; cases discarded
  · exact changed phase
  · exact noPacket packet
  · exact noRetry retry
  · obtain ⟨sp, n, held⟩ := clock_held mem
    have limit : (tr.state k).config.sentLimit = 2 := by
      have all : ∀ s, ClockState s → s.config.sentLimit = 2 := by
        intro s mem
        rcases mem with rfl | rfl | rfl | rfl | rfl <;> xsimp
      exact all _ mem
    have bound := room [(sp, n)] (by simp) (by simpa using held)
    rw [limit] at bound
    simp at bound
  · obtain ⟨time, at_, le, _⟩ := due
    have := (clock_pto_late mem at_).2
    omega
  · obtain ⟨_, owed⟩ := due
    have noProbe : ∀ s, ClockState s → s.probeOwed = none := by
      intro s mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> xsimp
    rw [noProbe _ mem] at owed
    cases owed

theorem starve_no_escape : ∀ k, 5 ≤ k → k < 14 → ¬ AckEscape tr k 4 := by
  intro k le lt
  match k, le, lt with
  | 5, _, _ | 6, _, _ | 10, _, _ | 11, _, _ | 13, _, _ =>
    apply clock_no_escape (by simp [tr, state, ClockState])
    all_goals first | (simp [Meets, Sends, tr, event]; done) | (simp only [tr, state]; xsimp; done)
  | 7, _, _ | 8, _, _ | 9, _, _ | 12, _, _ =>
    simp only [AckEscape, Stuck, Advances, tr, event, state, output]
    xsimp
    simp [Meets, Sends, sendOut, probeFrames, ackSeven, Frame.ackCovers,
      Frame.ackRanges, AckIntervals, AckTail]

#print axioms receive_four
#print axioms receive_seven
#print axioms clock_one
#print axioms clock_first
#print axioms d_eligible
#print axioms d_timer
#print axioms d_due
#print axioms probe_first
#print axioms send_probe
#print axioms flush_probe
#print axioms clock_burst
#print axioms clock_second
#print axioms i_eligible
#print axioms i_timer
#print axioms i_due
#print axioms i_full
#print axioms lose_first
#print axioms clock_last
#print axioms starve_owed
#print axioms tail_length
#print axioms range_bytes
#print axioms ack_small
#print axioms ack_blocked
#print axioms clock_reachable
#print axioms clock_held
#print axioms clock_ack_blocked
#print axioms clock_eligible
#print axioms clock_timer
#print axioms clock_pto_late
#print axioms clock_settled
#print axioms clocks
#print axioms clock_wakes
#print axioms clock_no_escape
#print axioms starve_urgent
#print axioms starve_punctual
#print axioms starve_no_escape

end QuicConnSpec.AckStarve
