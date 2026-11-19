import QuicConnLossyWitness

/-!
# What reaches the wire (RFC 9000 sections 12.2, 12.3 and 13.1)

`ElicitingAt` (QuicConnTimed) counts a packet when the builder's `.send`
places it in the datagram being built. A built datagram can still be dropped
(`Step.dropDatagram`, which emits nothing), so a path promise read at `.send`
can charge the peer for a packet that never left. Here a packet counts when a
`.flush` emits the datagram that holds it (`WireElicitingAt`, which reads the
packet number `Outgoing.number` that `recordSend` stores), and the path's
promise is an acknowledgment that arrives in a packet from the peer
(`AckArrives`), an input, not the engine's own `peerAcked` table.

* `drop_is_no_wire_send`: a dropped batch puts nothing on the wire.
* `Accepted`: a packet the engine must process: routable, authenticated, not
  a duplicate, and outside the RFC's discard permissions (`MayDiscard`). These
  are the premises of `done_packet_resolves` in the engine spec.
* `WireAcksOneOf`: the path premise at the wire.
* `arrival_acks`, `wire_acked`: the engine's half, proved. An accepted packet
  whose ACK frame covers `n` sets `peerAcked n` (`FrameStep.ack`,
  `FrameStep.ackConfirms`), unless the packet ends the connection.
* `packet_settles_wire`: `packet_settles` with the path premise at the wire.
* `silent_wire`, `silent_no_wire_acks`: the flushes of `silentRun`, and no
  wire promise holds there (the server never answers).
* `lossy_wire_acks`, `lossy_settles_wire`: on `lossyRun` the probe leaves at
  step 7, the server's ACK of it arrives at step 10, and `packet_settles_wire`
  resolves Initial 0 (lost at step 12).
-/

namespace QuicConnSpec

open QuicSpec

/-- An ack-eliciting packet of `space`, numbered `number`, leaves in the UDP
datagram that step `j` emits. -/
def WireElicitingAt (tr : Trace) (space : Space) (j number : Nat) : Prop :=
  j < tr.steps ∧ ∃ bytes address q, tr.event j = .flush bytes ∧
    Effect.datagram bytes address ∈ tr.output j ∧ q ∈ (tr.state j).datagram ∧
    q.space = space ∧ q.number = number ∧ q.eliciting = true

/-- A dropped batch is no wire send. -/
theorem drop_is_no_wire_send {tr : Trace} {space : Space} {j number : Nat}
    (e : tr.event j = .dropDatagram) : ¬ WireElicitingAt tr space j number := by
  rintro ⟨_, _, _, _, flush, _⟩
  rw [e] at flush
  cases flush

/-- RFC 9000 sections 9, 12.3, 13.1 and 17; RFC 9001 section 5: a packet the
engine must process. It is routable, its protection was removed, its number
was not received before (section 12.3: the peer never reuses a number), and
none of the discard permissions of `MayDiscard` applies. -/
def Accepted (s : Machine) (p : Packet) : Prop :=
  Routable s p ∧ p.authenticated = true ∧ Fresh s p ∧ ¬ MayDiscard s p

/-- A packet from the peer that the engine must process arrives at step `k`
with an ACK frame that covers `number` in `space` (RFC 9000 section 13.1: ACK
frames acknowledge packets of the packet's own number space). -/
def AckArrives (tr : Trace) (space : Space) (k number : Nat) : Prop :=
  k < tr.steps ∧ ∃ p : Packet, tr.event k = .packet p ∧ p.space = space ∧
    Accepted (tr.state k) p ∧ ∃ f ∈ p.frames, f.ackCovers number = true

/-- The input alone (Decision 12): an authenticated packet of `space` whose ACK
frame covers `n` arrives at step `i`. Nothing of the engine's state is read:
whether the engine has room for it, keys for it or a floor below it is the
engine's side (`Refused`). -/
def AckInputAt (tr : Trace) (space : Space) (i n : Nat) : Prop :=
  i < tr.steps ∧ ∃ p : Packet, tr.event i = .packet p ∧ p.space = space ∧
    p.authenticated = true ∧ ∃ f ∈ p.frames, f.ackCovers n = true

/-- Why the engine did not process an arriving packet: it cannot route it
(`Routable`: its form, the installed read keys, the key generation), it is not
fresh (`Fresh`: a duplicate or below the receive floor), the peer's or the
path's side (`PeerFault`), or a configured limit (`ReceiveFull`). -/
def Refused (s : Machine) (p : Packet) : Prop :=
  ¬ Routable s p ∨ ¬ Fresh s p ∨ PeerFault s p ∨ ReceiveFull s p

/-- An arriving ACK of `n` in `space` at step `i` that the engine refused. -/
def RefusedAt (tr : Trace) (space : Space) (i n : Nat) : Prop :=
  i < tr.steps ∧ ∃ p : Packet, tr.event i = .packet p ∧ p.space = space ∧
    p.authenticated = true ∧ (∃ f ∈ p.frames, f.ackCovers n = true) ∧ Refused (tr.state i) p

/-- Step `i` drops the batch being built, and it held the ack-eliciting packet
`n` of `space`. -/
def DroppedEliciting (tr : Trace) (space : Space) (i n : Nat) : Prop :=
  i < tr.steps ∧ tr.event i = .dropDatagram ∧
    ∃ q ∈ (tr.state i).datagram, q.space = space ∧ q.number = n ∧ q.eliciting = true

/-- The path and the peer, counted at the wire: of any `k` distinct
ack-eliciting packets of `space` emitted from step `start` on, an
acknowledgment of one arrives from the peer within `delay` of the last
emission. An input: the engine's state is not read. -/
def WireAcksOneOf (tr : Trace) (space : Space) (start k delay : Nat) : Prop :=
  ∀ sends : List (Nat × Nat), sends.length = k → sends.Pairwise (fun a b => a.2 < b.2) →
    (∀ p ∈ sends, start ≤ p.1 ∧ WireElicitingAt tr space p.1 p.2) →
    ∀ m, m ≤ tr.steps → (∀ p ∈ sends, (tr.state p.1).now + delay < (tr.state m).now) →
      ∃ p ∈ sends, ∃ a, p.1 < a ∧ a < m ∧ AckInputAt tr space a p.2

/-- A packet the engine must process is one it did not refuse. -/
theorem accepted_iff {s : Machine} {p : Packet} (auth : p.authenticated = true) :
    Accepted s p ↔ ¬ Refused s p := by
  constructor
  · rintro ⟨ro, -, fr, nd⟩ (r | r | r | r)
    · exact r ro
    · exact r fr
    · exact nd (.inr r)
    · exact nd (.inl r)
  · intro nr
    refine ⟨Classical.byContradiction fun r => nr (.inl r), auth,
      Classical.byContradiction fun r => nr (.inr (.inl r)), ?_⟩
    rintro (r | r)
    · exact nr (.inr (.inr (.inr r)))
    · exact nr (.inr (.inr (.inl r)))

theorem arrives_input {tr : Trace} {space : Space} {a n : Nat} (arr : AckArrives tr space a n) :
    AckInputAt tr space a n :=
  let ⟨lt, p, ev, sp, acc, cov⟩ := arr
  ⟨lt, p, ev, sp, acc.2.1, cov⟩

#print axioms drop_is_no_wire_send

/-! ## The engine's half: an arrived ACK sets `peerAcked` -/

/-- RFC 9000 section 13.1, RFC 9002 Appendix A.7: an ACK frame that covers `n`
marks `n` acknowledged. The frame's `sent` premise says `n` was sent. -/
theorem frame_ack_acks {s t : Machine} {p : Packet} {f : Frame} {out : List Effect}
    (h : FrameStep s p f out t) {n : Nat} (cov : f.ackCovers n = true) :
    t.peerAcked p.space n = true := by
  cases h
  case ack =>
    have expanded := ‹_ = AckIntervals _ _ _›
    have sent := ‹∀ n, Covers _ n → n < s.next p.space›
    have any : (AckIntervals _ _ _).any (fun r => decide (r.1 ≤ n ∧ n ≤ r.2)) = true := cov
    rw [← expanded] at any
    obtain ⟨r, mem, hr⟩ := List.any_eq_true.mp any
    have lt := sent n ⟨r.1, r.2, mem, (of_decide_eq_true hr).1, (of_decide_eq_true hr).2⟩
    show setAt s.peerAcked p.space _ p.space n = true
    simp [setAt, lt]
    exact .inr ⟨r.1, r.2, mem, (of_decide_eq_true hr).1, (of_decide_eq_true hr).2⟩
  case ackConfirms =>
    have expanded := ‹_ = AckIntervals _ _ _›
    have sent := ‹∀ n, Covers _ n → n < s.next p.space›
    have any : (AckIntervals _ _ _).any (fun r => decide (r.1 ≤ n ∧ n ≤ r.2)) = true := cov
    rw [← expanded] at any
    obtain ⟨r, mem, hr⟩ := List.any_eq_true.mp any
    have lt := sent n ⟨r.1, r.2, mem, (of_decide_eq_true hr).1, (of_decide_eq_true hr).2⟩
    show setAt s.peerAcked p.space _ p.space n = true
    simp [setAt, lt]
    exact .inr ⟨r.1, r.2, mem, (of_decide_eq_true hr).1, (of_decide_eq_true hr).2⟩
  all_goals first
    | (simp [Frame.ackCovers, Frame.ackRanges] at cov; done)
    | (cases f <;> simp_all [Frame.ackCovers, Frame.ackRanges, StreamFrame])

/-- RFC 9000 sections 12.4 and 13.1: when a packet's frames are processed, an
ACK frame among them that covers `n` leaves `n` acknowledged, unless a
CONNECTION_CLOSE before it ended processing. -/
theorem frames_ack_acks {s t : Machine} {p : Packet} {fs : List Frame} {out : List Effect}
    (h : Frames s p fs (.ok out t)) {f : Frame} (mem : f ∈ fs) {n : Nat}
    (cov : f.ackCovers n = true) : t.peerAcked p.space n = true ∨ Retiring t.phase := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => simp at mem
  | stop retiring => cases result; exact .inr retiring
  | later => cases result
  | fail => cases result
  | cons _ frame rest ih =>
      cases result
      rcases List.mem_cons.mp mem with head | tail
      · subst head
        exact .inl (frames_peer_acked rest (frame_ack_acks frame cov))
      · exact ih tail rfl

/-- RFC 9000 section 13.1: an accepted packet whose ACK frame covers `n`
leaves `n` acknowledged, or the packet ends the connection (a frame error, a
CONNECTION_CLOSE). -/
theorem arrival_acks {s t : Machine} {p : Packet} {out : List Effect}
    (step : Step s (.packet p) out t) (live : Live s.phase) (acc : Accepted s p)
    {f : Frame} (mem : f ∈ p.frames) {n : Nat} (cov : f.ackCovers n = true) :
    t.peerAcked p.space n = true ∨ ¬ Live t.phase := by
  obtain ⟨routable, authentic, fresh, notDiscarded⟩ := acc
  cases step <;> try contradiction
  case receive framesStep _ _ =>
    rcases frames_ack_acks framesStep mem cov with acked | retiring
    · left
      rw [credit_new_peer, observe_peer]
      split
      · rw [discard_peer, record_receive_peer]; exact acked
      · rw [record_receive_peer]; exact acked
    · right
      split
      · exact retiring_not_live retiring
      · exact retiring_not_live retiring
  case forged failed => simp_all
  case integrityLimit failed => simp_all
  case badPacket => exact .inr (by simp [closing, Live])
  case closingPacket phase => simp_all [Live]
  case closingPeer phase => simp_all [Live]
  case drainingPacket phase => simp_all [Live]

/-- `arrival_acks` on a trace. -/
theorem wire_acked {tr : Trace} {space : Space} {a n : Nat} (arr : AckArrives tr space a n) :
    (tr.state (a + 1)).peerAcked space n = true ∨ ¬ Live (tr.state (a + 1)).phase := by
  obtain ⟨lt, p, ev, sp, acc, f, mem, cov⟩ := arr
  have h := tr.step lt
  rw [ev] at h
  by_cases live : Live (tr.state a).phase
  · subst sp
    exact arrival_acks h live acc mem cov
  · exact .inr (step_not_live h live)

/-- Decision 12: an arriving ACK of `n` leaves `n` acknowledged, or the
connection is no longer live, or the engine refused the packet (`Refused`,
each reason named). -/
theorem input_acks {tr : Trace} {space : Space} {i n : Nat} (inp : AckInputAt tr space i n) :
    (tr.state (i + 1)).peerAcked space n = true ∨ ¬ Live (tr.state (i + 1)).phase ∨
      RefusedAt tr space i n := by
  obtain ⟨lt, p, ev, sp, auth, f, mem, cov⟩ := inp
  by_cases r : Refused (tr.state i) p
  · exact .inr (.inr ⟨lt, p, ev, sp, auth, ⟨f, mem, cov⟩, r⟩)
  have h := tr.step lt
  rw [ev] at h
  by_cases live : Live (tr.state i).phase
  · subst sp
    rcases arrival_acks h live ((accepted_iff auth).mpr r) mem cov with a | d
    · exact .inl a
    · exact .inr (.inl d)
  · exact .inr (.inl (step_not_live h live))

/-- RFC 9002 Appendix A.7: what the peer acknowledged stays acknowledged along
a trace. -/
theorem trace_peer_acked {tr : Trace} {space : Space} {n i j : Nat} (ij : i ≤ j)
    (j_le : j ≤ tr.steps) (acked : (tr.state i).peerAcked space n = true) :
    (tr.state j).peerAcked space n = true := by
  induction ij with
  | refl => exact acked
  | @step j ij ih => exact step_peer_acked (tr.step (show j < tr.steps by omega)) (ih (by omega))

#print axioms frame_ack_acks
#print axioms frames_ack_acks
#print axioms arrival_acks
#print axioms wire_acked

/-! ## `packet_settles` at the wire -/

/-- RFC 9002 section 6.1, with the path counted at the wire: an outstanding
packet does not outlive `k` later ack-eliciting packets of its space that
reach the wire. Under `Urgent` and `Punctual`, with `WireAcksOneOf` and the
periods bounded by `base`, once the clock is past `delay + base` after each of
the `k` emissions, some step has resolved the packet, or the engine refused an
arriving ACK (`RefusedAt`, Decision 12). The emitted packets are numbered at
or above the space's next number at `start`, so each is sent after the
outstanding one. -/
theorem packet_settles_wire (tr : Trace) (urgent : Urgent tr) (punctual : Punctual tr)
    {start k delay base number : Nat} {space : Space} {record : Sent}
    (path : WireAcksOneOf tr space start k delay) (periods : PeriodsWithin tr space start base)
    (start_le : start ≤ tr.steps)
    (outstanding : Liveness.Outstanding (tr.state start) space number record)
    (sends : List (Nat × Nat)) (count : sends.length = k)
    (ordered : sends.Pairwise (fun a b => a.2 < b.2))
    (later : ∀ p ∈ sends, start ≤ p.1 ∧ WireElicitingAt tr space p.1 p.2 ∧
      (tr.state start).next space ≤ p.2) :
    ∀ m, m ≤ tr.steps → (∀ p ∈ sends, (tr.state p.1).now + delay + base < (tr.state m).now) →
      (∃ j, start ≤ j ∧ j < m ∧ PacketResolved tr j space number) ∨
      ∃ a n, start ≤ a ∧ a < m ∧ RefusedAt tr space a n := by
  classical
  intro m m_le past
  obtain ⟨row, ua, ul, el⟩ := outstanding
  have flight := Liveness.eliciting_in_flight el
  have wire : ∀ p ∈ sends, start ≤ p.1 ∧ WireElicitingAt tr space p.1 p.2 :=
    fun p hp => ⟨(later p hp).1, (later p hp).2.1⟩
  have pastDelay : ∀ p ∈ sends, (tr.state p.1).now + delay < (tr.state m).now :=
    fun p hp => by have := past p hp; omega
  obtain ⟨p0, hp0, a0, p0a, a0m, -⟩ := path sends count ordered wire m m_le pastDelay
  have p0start := (later p0 hp0).1
  have p0lt := (later p0 hp0).2.1.1
  have startM : start < m := by omega
  by_cases live : Live (tr.state start).phase
  case neg =>
    exact .inl ⟨start, Nat.le_refl _, startM,
      .inr (.inr (.inr (step_not_live (tr.step (by omega)) live)))⟩
  -- The first step from `start` at which every emission is `delay` in the past.
  have ex : ∃ x, start ≤ x ∧ ∀ p ∈ sends, (tr.state p.1).now + delay < (tr.state x).now :=
    ⟨m, by omega, pastDelay⟩
  obtain ⟨x, xSpec, xMin⟩ : ∃ x, (start ≤ x ∧ ∀ p ∈ sends, (tr.state p.1).now + delay <
      (tr.state x).now) ∧ ∀ y, y < x → ¬ (start ≤ y ∧ ∀ p ∈ sends, (tr.state p.1).now + delay <
      (tr.state y).now) :=
    exists_least (fun x => start ≤ x ∧ ∀ p ∈ sends, (tr.state p.1).now + delay < (tr.state x).now) ex
  have xm : x ≤ m := by
    refine Classical.byContradiction fun gt => ?_
    exact xMin m (by omega) ⟨by omega, pastDelay⟩
  have sx : start < x := by
    rcases Nat.lt_or_ge start x with lt | ge
    · exact lt
    · have xs : x = start := by omega
      have := xSpec.2 p0 hp0
      rw [xs] at this
      have := trace_now_mono tr p0start (Nat.le_of_lt p0lt)
      omega
  -- Before `x`, some emission is not yet `delay` in the past.
  obtain ⟨p1, hp1, notYet⟩ : ∃ p ∈ sends, (tr.state (x - 1)).now ≤ (tr.state p.1).now + delay := by
    refine Classical.byContradiction fun none_ => ?_
    apply xMin (x - 1) (by omega)
    refine ⟨by omega, fun p hp => ?_⟩
    apply Nat.lt_of_not_le
    intro le
    exact none_ ⟨p, hp, le⟩
  have xlt : x - 1 < tr.steps := by omega
  have h := tr.step xlt
  rw [show x - 1 + 1 = x by omega] at h
  -- So step `x - 1` moves the clock.
  have clockStep : ∃ c, tr.event (x - 1) = .clock c := by
    rcases step_now h with same | ⟨c, ev, _⟩
    · have := xSpec.2 p1 hp1
      omega
    · exact ⟨c, ev⟩
  obtain ⟨c, ev⟩ := clockStep
  -- An acknowledgment arrives before `x`, and not at the clock step.
  obtain ⟨p2, hp2, a, p2a, ax, arr⟩ := path sends count ordered wire x (by omega) xSpec.2
  have p2start := (later p2 hp2).1
  have notClock : a ≠ x - 1 := by
    intro e
    obtain ⟨_, q, evq, -⟩ := arr
    rw [e, ev] at evq
    cases evq
  rcases input_acks arr with ackA | dead | refused
  · have ackI : (tr.state (x - 1)).peerAcked space p2.2 = true :=
      trace_peer_acked (show a + 1 ≤ x - 1 by omega) (by omega) ackA
    -- The acknowledged packet is numbered above the outstanding one.
    have above : number < p2.2 := by
      have below : number < (tr.state start).next space := by
        apply Nat.lt_of_not_le
        intro le
        have := (reachable_flight (tr.reachable start_le)).below space number le
        rw [this] at row; cases row
      have := (later p2 hp2).2.2
      omega
    rcases row_tracked tr (show start ≤ x - 1 by omega) (by omega) row live with
      ⟨j, sj, jx, res⟩ | ⟨rowI, liveI⟩
    · exact .inl ⟨j, sj, by omega, res⟩
    have timeStart := (timer_past (tr.reachable start_le)).2 space number record row
    have p1lt := (later p1 hp1).2.1.1
    have nowP1 := trace_now_mono tr (later p1 hp1).1 (Nat.le_of_lt p1lt)
    have late1 := past p1 hp1
    obtain ⟨j, ij, jm, res⟩ := settle_from tr urgent punctual periods (show start ≤ x - 1 by omega)
      (show x - 1 ≤ m by omega) m_le rowI liveI ua ul flight above ackI (by omega) (by omega)
    exact .inl ⟨j, by omega, jm, res⟩
  · exact .inl ⟨a, by omega, by omega, .inr (.inr (.inr dead))⟩
  · exact .inr ⟨a, p2.2, by omega, by omega, refused⟩

#print axioms packet_settles_wire

namespace SilentWitness

open TrackedWitness

/-- The flushes of `silentRun` put Initial 0 and the two probes on the wire. -/
theorem silent_wire : WireElicitingAt silentRun .initial 2 0 ∧ WireElicitingAt silentRun .initial 7 1 ∧
    WireElicitingAt silentRun .initial 12 2 := by
  refine ⟨⟨by decide, 1200, addr, ⟨.initial, 0, 1200, true, false, [], cid, addr⟩, rfl,
      by simp [silentRun, silentOutput], ?_, rfl, rfl, rfl⟩,
    ⟨by decide, 1200, addr, ⟨.initial, 1, 1200, true, false, [], cid, addr⟩, rfl,
      by simp [silentRun, silentOutput], ?_, rfl, rfl, rfl⟩,
    ⟨by decide, 1200, addr, ⟨.initial, 2, 1200, true, false, [], cid, addr⟩, rfl,
      by simp [silentRun, silentOutput], ?_, rfl, rfl, rfl⟩⟩
  · show _ ∈ (e2 3).datagram
    esimp
  · show _ ∈ (e6 3).datagram
    esimp
  · show _ ∈ g10.datagram
    esimp

/-- No path promise is owed for `silentRun`'s probes: the server never
answers, and `WireAcksOneOf` fails for one emission and any delay below the
time from the first probe to the end. -/
theorem silent_no_wire_acks : ¬ WireAcksOneOf silentRun .initial 0 1 1000 := by
  intro h
  obtain ⟨p, mem, a, -, am, ⟨_, q, ev, -⟩⟩ :=
    h [(7, 1)] rfl (List.pairwise_singleton _ _)
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨Nat.zero_le _, silent_wire.2.1⟩)
      15 (le_refl _) (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp
        show (e7 3).now + 1000 < g13.now
        esimp)
  have : a < 15 := am
  match a, this with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ => simp [silentRun, silentEvent] at ev
  | _ + 15, h => exact absurd h (by omega)

#print axioms silent_wire
#print axioms silent_no_wire_acks

end SilentWitness

namespace LossyWitness

open TrackedWitness

/-- The ack-eliciting packets `lossyRun` puts on the wire: Initial 0 at step 2
and the probe, Initial 1, at step 7. The CONNECTION_CLOSE flushed at step 15
is not ack-eliciting. -/
theorem lossy_wire {k n : Nat} (e : WireElicitingAt lossyRun .initial k n) :
    (k = 2 ∧ n = 0) ∨ (k = 7 ∧ n = 1) := by
  obtain ⟨lt, bytes, address, q, ev, -, mem, -, num, el⟩ := e
  match k, lt with
  | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ | 6, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 16, _ | 17, _ => simp [lossyRun, lossyEvent] at ev
  | _ + 18, h => exact absurd h (by simp [lossyRun])
  | 2, _ =>
      have mem : q ∈ c2.datagram := mem
      wsimp at mem
      subst mem
      exact .inl ⟨rfl, num.symm⟩
  | 7, _ =>
      have mem : q ∈ c6.datagram := mem
      wsimp at mem
      subst mem
      exact .inr ⟨rfl, num.symm⟩
  | 15, _ =>
      have mem : q ∈ l14.datagram := mem
      losimp at mem
      subst mem
      losimp at el

/-- The server's Initial at 1041 ms is one the client must process. -/
theorem qb_accepted : Accepted l9 qb := by
  have gen : applyGeneration l9 qb = l9 := by losimp
  refine ⟨by losimp; exact ⟨0, by simp [ActiveLocal, LocalCid]; rfl⟩, rfl, by losimp, ?_⟩
  rintro (full | small | token | lead | ⟨source, -⟩ | ⟨source, -⟩ | ⟨-, ⟨error, bad⟩ | ⟨error, bad⟩⟩)
  · losimp at full
  · losimp at small
  · losimp at token
  · losimp at lead
  · losimp at source
  · losimp at source
  · cases bad with
    | reserved bad => losimp at bad
    | empty none => losimp at none
    | encoding member bad =>
        simp only [qb, List.mem_singleton] at member
        subst member
        losimp at bad
    | wrongLevel member _ bad =>
        simp only [qb, List.mem_singleton] at member
        subst member
        losimp at bad
    | token bad => losimp at bad
    | small bad => losimp at bad
    | oldKeys bad => losimp at bad
    | consecutive bad => simp [ConsecutiveUpdate, qb, DutiesWitness.q1] at bad
  · rw [gen] at bad
    have frames : qb.frames = [ackOne] := rfl
    rw [frames] at bad
    cases bad with
    | later _ _ rest => cases rest
    | fail _ bad =>
        cases bad with
        | ackUnsent expanded _ unsent =>
            obtain ⟨n, ⟨lo, hi, mem, low, high⟩, big⟩ := unsent
            rw [expanded] at mem
            losimp at mem big
            omega
        | ackOldKeys _ level => simp [qb, DutiesWitness.q1] at level

/-- The server's ACK of the probe, Initial 1, arrives at step 10. -/
theorem lossy_arrives : AckArrives lossyRun .initial 10 1 :=
  ⟨by decide, qb, rfl, rfl, qb_accepted, ackOne, by simp [qb], by decide⟩

/-- The one packet `lossyRun` receives is processed: no ACK is refused. -/
theorem lossy_no_refused {a n : Nat} : ¬ RefusedAt lossyRun .initial a n := by
  rintro ⟨lt, p, ev, -, auth, -, r⟩
  have lt' : a < 18 := lt
  match a, lt' with
  | 10, _ =>
    have ev : Event.packet qb = Event.packet p := ev
    cases ev
    exact (accepted_iff auth).mp qb_accepted r
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 11, _ | 12, _ | 13, _
  | 14, _ | 15, _ | 16, _ | 17, _ => simp [lossyRun, lossyEvent] at ev
  | _ + 18, h => exact absurd h (by omega)

/-- RFC 9002 section 6.1, the path's count at the wire: of any one
ack-eliciting Initial packet emitted from step 3, an acknowledgment arrives
before the first state more than 40 ms after its emission. -/
theorem lossy_wire_acks : WireAcksOneOf lossyRun .initial 3 1 40 := by
  intro sends len _ later m m_le past
  match sends, len with
  | [p], _ =>
    have hp := later p (by simp)
    rcases lossy_wire hp.2 with ⟨k2, -⟩ | ⟨k7, n1⟩
    · omega
    refine ⟨p, by simp, 10, by omega, ?_, by rw [n1]; exact arrives_input lossy_arrives⟩
    have sendNow : (lossyRun.state p.1).now = 1001 := by rw [k7]; show c6.now = 1001; wsimp
    have late := past p (by simp)
    rw [sendNow] at late
    rcases lossy_now m m_le with early | big
    · omega
    · omega

/-- The ack-eliciting packets put on the wire from step 3: the probe alone. -/
theorem lossy_wire_next : WireElicitingAt lossyRun .initial 7 1 ∧ (lossyRun.state 3).next .initial ≤ 1 := by
  refine ⟨⟨by decide, 1200, addr, ⟨.initial, 1, 1200, true, false, [], cid, addr⟩, rfl,
      by simp [lossyRun, lossyOutput], ?_, rfl, rfl, rfl⟩, ?_⟩
  · show _ ∈ c6.datagram
    wsimp
  · show c3.next .initial ≤ 1
    wsimp

/-- `packet_settles_wire` on `lossyRun`: Initial 0, outstanding at step 3, is
resolved before the last state (6100000 ms, past 1001 + 40 + 1001). The
resolution is its loss at step 12 (`lossy_resolved`). -/
theorem lossy_settles_wire : ∃ j, 3 ≤ j ∧ j < 18 ∧ PacketResolved lossyRun j .initial 0 :=
  (packet_settles_wire lossyRun lossy_urgent lossy_punctual lossy_wire_acks lossy_periods
    (by decide) c3_outstanding [(7, 1)] rfl (List.pairwise_singleton _ _)
    (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨by decide, lossy_wire_next.1, lossy_wire_next.2⟩)
    18 (le_refl _) (fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      rw [lossy_now_18]
      show c6.now + 40 + 1001 < 6100000
      wsimp)).resolve_right fun ⟨_, _, _, _, r⟩ => lossy_no_refused r

#print axioms lossy_wire
#print axioms qb_accepted
#print axioms lossy_arrives
#print axioms lossy_wire_acks
#print axioms lossy_settles_wire

end LossyWitness

end QuicConnSpec
