module

public import QuicShapeProofs
import QuicStreamSend
import Table
import all Aeneas.Std.Scalar.SaturatingOps

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape
open fictionet_engine_quic_shape.recovery

namespace QuicPacketRecovery

theorem getD_read {T : Type} (a : Array T 128#usize) (i : Nat) (default value : T)
    (inside : i < 128) (read : value = a.val[i]'(by simpa using inside)) :
    a.val.getD i default = value := by
  rw [List.getD, List.getElem?_eq_getElem (by simpa using inside), ← read]
  rfl

/-- Verdicts compare both status bits. A first ACK of a retained lost packet
has the same stream effect as a first ACK of an outstanding packet. -/
def verdictAt (before : SentStatuses) (after : PacketSpace) (row : Nat) :
    Option StreamVerdict :=
  if after.sent_acknowledged.val.getD row false then
    if before.acknowledged.val.getD row false then none else some .Acknowledged
  else if before.outstanding.val.getD row false && !after.sent_outstanding.val.getD row false then
    some .Lost
  else none

theorem change_spec (before : SentStatuses) (after : PacketSpace) (row : Usize)
    (within : row.val < 128) :
    before.change after row ⦃ result => result = verdictAt before after row.val ⦄ := by
  unfold SentStatuses.change verdictAt
  step as ⟨acked, hAcked⟩
  rw [getD_read _ _ _ _ within hAcked]
  cases acked
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨outstanding, hOutstanding⟩
    rw [getD_read _ _ _ _ within hOutstanding]
    cases outstanding
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      step as ⟨stillOut, hStillOut⟩
      rw [getD_read _ _ _ _ within hStillOut]
      cases stillOut <;> simp
  · simp only [↓reduceIte]
    step as ⟨known, hKnown⟩
    rw [getD_read _ _ _ _ within hKnown]
    cases known <;> simp

structure Event where
  number : Nat
  streamRow : Nat
  offsetBytes : U64
  lengthBytes : U64
  fin : Bool
  verdict : StreamVerdict

def view (event : StreamRecovery) : Event :=
  ⟨event.packet_number.val, event.stream_row.val, event.offset_bytes,
    event.length_bytes, event.fin, event.verdict⟩

def eventAt (before : SentStatuses) (after : PacketSpace) (position : Nat) : Option Event :=
  let row := (before.head.val + position) % 128
  let stream := (after.sent_stream.val.getD row 0#u64).val
  (verdictAt before after row).bind fun verdict =>
    if stream < 16 then some ⟨before.base.val + position, stream,
      after.sent_offset.val.getD row 0#u64, after.sent_stream_bytes.val.getD row 0#u64,
      after.sent_fin.val.getD row false, verdict⟩
    else none

def SnapshotBound (before : SentStatuses) : Prop :=
  before.head.val < 128 ∧ before.len.val ≤ 128 ∧ before.base.val + before.len.val ≤ U64.max

/-- The physical row in the original ring determines the precise packet
number and copied STREAM metadata. A transition without a STREAM carries
no stream verdict. RFC 9000 section 13.3. -/
theorem event_spec (before : SentStatuses) (after : PacketSpace) (position : Usize)
    (bounds : SnapshotBound before) (present : position.val < before.len.val) :
    before.event after position ⦃ result => result.map view = eventAt before after position.val ⦄ := by
  obtain ⟨hd, cap, base⟩ := bounds
  have fits : before.head.val + position.val ≤ Usize.max := by scalar_tac
  unfold SentStatuses.event eventAt
  rw [SENT_SLOTS]
  step as ⟨combined, added⟩
  step as ⟨row, index⟩
  have rowBound : row.val < 128 := by scalar_tac
  have atIndex : row.val = (before.head.val + position.val) % 128 := by scalar_tac
  rw [← atIndex]
  step with change_spec before after row rowBound as ⟨change, status⟩
  rw [← status]
  cases change with
  | none => simp
  | some verdict =>
    step as ⟨stream, hStream⟩
    have streamRead := getD_read _ _ 0#u64 _ rowBound hStream
    have streamCount : UScalar.cast .U64 16#usize = 16#u64 := by
      apply UScalar.eq_of_val_eq
      rw [QuicStreamSend.usize_u64]
      rfl
    simp only [Option.bind_some, streamRead, lift, bind_ok, STREAMS,
      streamCount]
    split
    · rename_i outside
      rw [ite_eq_right (by scalar_tac : ¬ stream.val < 16)]
      simp
    · rename_i inside
      have hInside : stream.val < 16 := by scalar_tac
      rw [ite_eq_left hInside]
      have numberFits : before.base.val + (UScalar.cast .U64 position).val ≤ U64.max := by
        rw [QuicStreamSend.usize_u64]
        omega
      step with U64.add_spec numberFits as ⟨number, numbered⟩
      step as ⟨offset, hOffset⟩
      step as ⟨length, hLength⟩
      step as ⟨fin, hFin⟩
      have streamCast : (UScalar.cast .Usize stream).val = stream.val := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        scalar_tac
      simp only [Option.map_some, view, numbered, streamCast,
        QuicStreamSend.usize_u64, getD_read _ _ 0#u64 _ rowBound hOffset,
        getD_read _ _ 0#u64 _ rowBound hLength, getD_read _ _ false _ rowBound hFin]

def events (before : SentStatuses) (after : PacketSpace) (start : Nat) : List Event :=
  (List.range' start (before.len.val - start)).filterMap (eventAt before after)

private def StatusMatches (before : SentStatuses) (after : PacketSpace) (row : Nat) : Prop :=
  before.acknowledged.val.getD row false = after.sent_acknowledged.val.getD row false ∧
  before.outstanding.val.getD row false = after.sent_outstanding.val.getD row false

@[step]
private theorem same_status_spec (before : SentStatuses) (after : PacketSpace) (row : Usize)
    (inside : row.val < 128) :
    before.same_status after row ⦃ result => result = true ↔ StatusMatches before after row.val ⦄ := by
  unfold SentStatuses.same_status StatusMatches
  step as ⟨priorAck, pa⟩
  step as ⟨afterAck, aa⟩
  step as ⟨priorFlight, pf⟩
  step as ⟨afterFlight, af⟩
  rw [getD_read _ _ false _ inside pa, getD_read _ _ false _ inside aa,
    getD_read _ _ false _ inside pf, getD_read _ _ false _ inside af]
  simp

private theorem group_unchanged (before : SentStatuses) (after : PacketSpace) (position : Usize)
    (bounds : SnapshotBound before) (present : position.val < before.len.val) :
    before.unchanged_group after position ⦃ skip => skip = true →
      position.val + 8 ≤ before.len.val ∧
        ∀ i, i < 8 → eventAt before after (position.val + i) = none ⦄ := by
  have head := bounds.1
  have cap := bounds.2.1
  unfold SentStatuses.unchanged_group
  rw [RECOVERY_GROUP, SENT_SLOTS]
  step as ⟨left, leftEq⟩
  split
  · simp
  · rename_i fits
    have count : position.val + 8 ≤ before.len.val := by scalar_tac
    step as ⟨total, totalEq⟩
    step as ⟨row, rowMod⟩
    step as ⟨last, lastEq⟩
    split
    · simp
    · rename_i contiguous
      have rowFits : row.val + 8 ≤ 128 := by scalar_tac
      have rowEq : row.val = (before.head.val + position.val) % 128 := by scalar_tac
      step with same_status_spec as ⟨b0, h0⟩
      step as ⟨r1, e1⟩
      step with same_status_spec as ⟨b1, h1⟩
      step as ⟨r2, e2⟩
      step with same_status_spec as ⟨b2, h2⟩
      step as ⟨r3, e3⟩
      step with same_status_spec as ⟨b3, h3⟩
      step as ⟨r4, e4⟩
      step with same_status_spec as ⟨b4, h4⟩
      step as ⟨r5, e5⟩
      step with same_status_spec as ⟨b5, h5⟩
      step as ⟨r6, e6⟩
      step with same_status_spec as ⟨b6, h6⟩
      step as ⟨r7, e7⟩
      step with same_status_spec as ⟨b7, h7⟩
      simp only [Bool.and_eq_true]
      rintro ⟨⟨⟨⟨⟨⟨⟨s0, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩
      refine ⟨count, fun i hi => ?_⟩
      have same : StatusMatches before after (row.val + i) := by
        interval_cases i
        · simpa using h0.mp s0
        · simpa only [e1] using h1.mp s1
        · simpa only [e2] using h2.mp s2
        · simpa only [e3] using h3.mp s3
        · simpa only [e4] using h4.mp s4
        · simpa only [e5] using h5.mp s5
        · simpa only [e6] using h6.mp s6
        · simpa only [e7] using h7.mp s7
      have slot : (before.head.val + (position.val + i)) % 128 = row.val + i := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod, ← rowEq, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨ack, flight⟩ := same
      unfold eventAt verdictAt
      rw [slot]
      dsimp only
      rw [← ack, ← flight]
      cases before.acknowledged.val.getD (row.val + i) false <;>
        cases before.outstanding.val.getD (row.val + i) false <;> rfl

private theorem events_skip_unchanged (before : SentStatuses) (after : PacketSpace) (pos : Nat)
    (room : pos + 8 ≤ before.len.val) (unchanged : ∀ i, i < 8 →
      eventAt before after (pos + i) = none) :
    events before after pos = events before after (pos + 8) := by
  have split : before.len.val - pos = 8 + (before.len.val - (pos + 8)) := by omega
  have nothing : (List.range' pos 8).filterMap (eventAt before after) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro number hNumber
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hNumber
    simpa using unchanged i hi
  unfold events
  rw [split, ← List.range'_append_1, List.filterMap_append, nothing, List.nil_append]

def SinkLaw {R S : Type} (inst : StreamRecoverySink R) (observe : R → S)
    (applyEvent : S → Event → S) : Prop :=
  ∀ sink event, inst.stream_recovery sink event ⦃ next =>
    observe next = applyEvent (observe sink) (view event) ⦄

private theorem deliver_loop_spec {R S : Type} (inst : StreamRecoverySink R)
    (observe : R → S) (applyEvent : S → Event → S) (law : SinkLaw inst observe applyEvent)
    (before : SentStatuses) (after : PacketSpace) (bounds : SnapshotBound before) :
    ∀ (fuel : Nat) (position : Usize) (sink : R), before.len.val - position.val = fuel →
      before.deliver_loop inst after sink position ⦃ next =>
        observe next = (events before after position.val).foldl applyEvent (observe sink) ⦄ := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro position sink remaining
    rw [SentStatuses.deliver_loop.eq_1]
    split
    next present =>
      have present' : position.val < before.len.val := by scalar_tac
      step with group_unchanged before after position bounds present' as ⟨skip, checked⟩
      cases skip
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact visit_one fuel position sink remaining ih present'
      · simp only [↓reduceIte, RECOVERY_GROUP]
        obtain ⟨room, unchanged⟩ := checked rfl
        step as ⟨next, advanced⟩
        rw [events_skip_unchanged before after position.val room unchanged]
        have below : before.len.val - next.val < fuel := by omega
        simpa [advanced] using ih _ below next sink rfl
    next finished =>
      have done : before.len.val - position.val = 0 := by scalar_tac
      simp [events, done]
where
  visit_one (fuel : Nat) (position : Usize) (sink : R)
      (_remaining : before.len.val - position.val = fuel)
      (ih : ∀ n < fuel, ∀ (pos : Usize) (acc : R), before.len.val - pos.val = n →
        before.deliver_loop inst after acc pos ⦃ next =>
          observe next = (events before after pos.val).foldl applyEvent (observe acc) ⦄)
      (present : position.val < before.len.val) :
      (do
        let event ← before.event after position
        let updated ← match event with
          | none => ok sink
          | some e => inst.stream_recovery sink e
        let next ← position + 1#usize
        before.deliver_loop inst after updated next) ⦃ next =>
        observe next = (events before after position.val).foldl applyEvent (observe sink) ⦄ := by
    have within : position.val + 1 ≤ Usize.max := by
      have cap := bounds.2.1
      scalar_tac
    have rest : before.len.val - position.val = before.len.val - (position.val + 1) + 1 := by omega
    have smaller : before.len.val - (position.val + 1) < fuel := by omega
    step with event_spec before after position bounds present as ⟨event, projected⟩
    unfold events
    rw [rest, List.range'_succ]
    cases event with
    | none =>
      simp only [Option.map_none] at projected
      simp only [projected.symm, List.filterMap_cons_none, bind_ok]
      step as ⟨next, hNext⟩
      simpa [events, hNext] using ih _ smaller next sink (by omega)
    | some event =>
      simp only [Option.map_some] at projected
      step with law sink event as ⟨updated, hUpdated⟩
      step as ⟨next, hNext⟩
      simpa [events, hNext, hUpdated, ← projected] using ih _ smaller next updated (by omega)

/-- The translated dispatch visits the original slots in packet number
order and applies exactly the new stream verdicts to the sink. -/
theorem deliver_spec {R S : Type} (inst : StreamRecoverySink R)
    (observe : R → S) (applyEvent : S → Event → S) (law : SinkLaw inst observe applyEvent)
    (before : SentStatuses) (after : PacketSpace) (bounds : SnapshotBound before) (sink : R) :
    before.deliver inst after sink ⦃ next =>
      observe next = (events before after 0).foldl applyEvent (observe sink) ⦄ :=
  deliver_loop_spec inst observe applyEvent law before after bounds _ _ sink rfl

def snapshot (space : PacketSpace) : SentStatuses :=
  ⟨space.base, space.head, space.len, space.sent_outstanding, space.sent_acknowledged⟩

theorem snapshot_bound (s : PacketSpace) (ring : QuicShapeProofs.Ring s) :
    SnapshotBound (snapshot s) := by
  obtain ⟨len, head, next, domain⟩ := ring
  exact ⟨head, len, by change s.base.val + s.len.val ≤ U64.max; scalar_tac⟩

def DeliveryResult {R S : Type} (observe : R → S) (applyEvent : S → Event → S)
    (before after : PacketSpace) (sink final : R) :
    core.result.Result Received ReceiveError → Prop
  | .Err _ => final = sink
  | .Ok accepted => if accepted.summary.ranges = 0#u64 then final = sink
    else observe final = (events (snapshot before) after 0).foldl applyEvent (observe sink)

/-- Receiving one complete packet either preserves the sink or delivers
exactly the changed STREAM verdicts. In either case the result, connection
and packet are the same as in the translated protected receiver. -/
theorem receive_with_recovery_spec {A R S : Type} (crypto : Aead A) (inst : StreamRecoverySink R)
    (observe : R → S) (applyEvent : S → Event → S) (law : SinkLaw inst observe applyEvent)
    (s : Connection A) (packet : Slice U8) (now : fictionet_core.Time) (sink : R)
    (ring : QuicShapeProofs.Ring s.application)
    (outcome : core.result.Result Received ReceiveError) (next : Connection A) (out : Slice U8)
    (received : Connection.receive crypto s packet now = ok (outcome, next, out)) :
    recovery.Connection.receive_with_recovery crypto inst s packet now sink ⦃ r =>
      r.1 = outcome ∧ r.2.1 = next ∧ r.2.2.1 = out ∧
        DeliveryResult observe applyEvent s.application next.application sink r.2.2.2 outcome ⦄ := by
  unfold recovery.Connection.receive_with_recovery
  rw [show SentStatuses.snapshot s.application = ok (snapshot s.application) from rfl, bind_ok,
    received, bind_ok]
  cases outcome with
  | Err _ => simp [DeliveryResult]
  | Ok accepted =>
    by_cases owes : accepted.summary.ranges = 0#u64
    · simp [DeliveryResult, owes]
    · obtain ⟨updated, ran, delivered⟩ := TableProofs.ok_of_spec
        (deliver_spec inst observe applyEvent law (snapshot s.application) next.application
          (snapshot_bound _ ring) sink)
      have nonzero : accepted.summary.ranges.val ≠ 0 := fun h => owes (UScalar.eq_of_val_eq h)
      simp [DeliveryResult, owes, nonzero, ran, delivered]

#print axioms event_spec
#print axioms deliver_spec
#print axioms receive_with_recovery_spec

/-- Successful frame processing passes the draft directly to the next frame.
The retirement at the end of the loop cannot run between these two calls. -/
theorem frame_walk_continue (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize)
    (walk : Walk) (payload : Slice U8) (context : AckContext) (position next : Usize)
    (more : position < Slice.len payload)
    (space' : PacketSpace) (streams' : Streams) (peer' : PeerIds) (link' : Link)
    (crypto' : Array U8 4096#usize) (walk' : Walk)
    (decoded : read_frame space streams peer link crypto walk payload position context =
      ok (.Ok next, space', streams', peer', link', crypto', walk')) :
    read_frames_in_order_loop space streams peer link crypto walk payload context position =
      read_frames_in_order_loop space' streams' peer' link' crypto' walk' payload context next := by
  rw [read_frames_in_order_loop.eq_1]
  simp [more, decoded]

/-- Retirement happens after the last frame, and only if an ACK was read. -/
theorem frame_walk_finish (space : PacketSpace) (streams : Streams) (peer : PeerIds)
    (link : Link) (crypto : Array U8 4096#usize)
    (walk : Walk) (payload : Slice U8) (context : AckContext) (position : Usize)
    (done : ¬ position < Slice.len payload) :
    read_frames_in_order_loop space streams peer link crypto walk payload context position =
      if walk.summary.ranges.val = 0
      then ok (core.result.Result.Ok (), space, streams, peer, link, crypto, walk)
      else (do
        let delay ← rtt_loss_delay walk.recovery.rtt
        let (detected, ready, stats) ← space.detect_lost streams context.now_ms delay walk.summary
        let timer ← if stats.lost != walk.summary.lost then ok context.now_ms else ok walk.recovery.timer_set
        let retired ← detected.retire
        ok (core.result.Result.Ok (), retired, ready, peer, link, crypto,
          { walk with recovery := { walk.recovery with timer_set := timer }, summary := stats })) := by
  rw [read_frames_in_order_loop.eq_1]
  simp [done]

#print axioms frame_walk_continue
#print axioms frame_walk_finish

/-- The ring has no packet verdict for a range wholly below its retained
base. This describes the boundary for late ACKs after retirement. -/
theorem mark_before_base_spec (space : PacketSpace) (low high : U64) (summary : Summary)
    (ring : QuicShapeProofs.Ring space) (old : high.val < space.base.val) :
    space.mark_range low high summary = ok (space, summary) := by
  obtain ⟨_, _, edge, next⟩ := ring
  unfold PacketSpace.mark_range
  by_cases empty : space.len = 0#usize
  · simp [empty]
  · have positive : 0 < space.len.val := by
      have nonempty : space.len.val ≠ 0 := fun h => empty (UScalar.eq_of_val_eq h)
      omega
    have lenCast := QuicStreamSend.usize_u64 space.len
    have fits : space.base.val + (UScalar.cast .U64 space.len).val ≤ U64.max := by scalar_tac
    obtain ⟨endNumber, advance, endVal⟩ := TableProofs.ok_of_spec (U64.add_spec fits)
    have subtracts : (1#u64 : U64).val ≤ endNumber.val := by scalar_tac
    obtain ⟨last, subtracted, _⟩ := TableProofs.ok_of_spec (U64.sub_spec subtracts)
    have below : high < space.base := by scalar_tac
    simp only [empty, ↓reduceIte, lift, bind_ok, advance, subtracted, below]
    split <;> rfl

#print axioms mark_before_base_spec

namespace Witness

def retained (s : PacketSpace) : PacketSpace := { s with
  base := 41#u64
  next := 43#u64
  head := 127#usize
  len := 2#usize
  sent_outstanding := (Array.repeat 128#usize false).set 0#usize true
  sent_acknowledged := Array.repeat 128#usize false
  sent_stream := Array.repeat 128#usize 0#u64
  sent_offset := Array.repeat 128#usize 6#u64
  sent_stream_bytes := Array.repeat 128#usize 2#u64
  sent_fin := (Array.repeat 128#usize false).set 127#usize true }

def settled (s : PacketSpace) : PacketSpace :=
  let old := retained s
  { old with sent_acknowledged := old.sent_acknowledged.set 127#usize true }

def record (history : List Event) (event : Event) : List Event := history ++ [event]

def sink : StreamRecoverySink (List Event) := ⟨fun history event => ok (record history (view event))⟩

private theorem collector : SinkLaw sink id record := by
  intro history event
  simp [sink]

private theorem retained_ring (s : PacketSpace) : QuicShapeProofs.Ring (retained s) := by
  change (2 : Nat) ≤ 128 ∧ 127 < 128 ∧ 41 + 2 = 43 ∧ 43 < 2 ^ 62
  decide

private theorem settled_ring (s : PacketSpace) : QuicShapeProofs.Ring (settled s) := by
  change (2 : Nat) ≤ 128 ∧ 127 < 128 ∧ 41 + 2 = 43 ∧ 43 < 2 ^ 62
  decide

private theorem late_events (s : PacketSpace) :
    events (snapshot (retained s)) (settled s) 0 =
      [⟨41, 0, 6#u64, 2#u64, true, .Acknowledged⟩] := by
  simp [events, List.range'_succ, eventAt, verdictAt, snapshot, retained, settled,
    Array.repeat, List.getD]

private theorem settled_events (s : PacketSpace) :
    events (snapshot (settled s)) (settled s) 0 = [] := by
  simp [events, List.range'_succ, eventAt, verdictAt, snapshot, retained, settled,
    Array.repeat, List.getD]

/-- A first ACK of a lost packet at the physical end of a wrapped ring
delivers its precise range and FIN. Re-observing the settled row delivers
nothing. The other packet remains outstanding. -/
theorem late_ack_run (s : PacketSpace) :
    ∃ stats repeatedStats,
      (retained s).acknowledge 41#u64 ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩ =
        ok (settled s, stats) ∧
      stats.acked = 1#u64 ∧
      (settled s).acknowledge 41#u64 ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩ =
        ok (settled s, repeatedStats) ∧ repeatedStats.acked = 0#u64 ∧
      (snapshot (retained s)).deliver sink (settled s) [] =
        ok [⟨41, 0, 6#u64, 2#u64, true, .Acknowledged⟩] ∧
      (snapshot (settled s)).deliver sink (settled s) [] = ok [] ∧
      stats.newly_eliciting = s.sent_eliciting.val.getD 127 false ∧
      stats.newly = 41#u64 ∧ repeatedStats.newly_eliciting = false ∧ repeatedStats.newly = 0#u64 := by
  obtain ⟨⟨after, stats⟩, ran, row, atSlot, updated, counted, _, eliciting, newly⟩ := TableProofs.ok_of_spec
    (QuicShapeProofs.acknowledge_after_loss_spec (retained s)
      ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩ 41#u64 (retained_ring s)
      (by change (41 : Nat) ≤ 41; decide) (by change (41 : Nat) < 41 + 2; decide)
      (by simp [retained, Array.repeat]) (by simp [retained, Array.repeat])
      (by change (0 : Nat) < U64.max; scalar_tac) (by change (0 : Nat) < U64.max; scalar_tac))
  have slot : row = 127#usize := UScalar.eq_of_val_eq (by simpa [retained] using atSlot)
  subst row
  change after = settled s at updated
  subst after
  obtain ⟨⟨after, repeatedStats⟩, duplicate, unchanged, duplicateCount, _, duplicateEliciting, duplicateNewly⟩ :=
    TableProofs.ok_of_spec (QuicShapeProofs.acknowledge_duplicate_spec (settled s)
      ⟨false, 0#u64, 0#u64, false, 0#u64, 0#u64, 0#u64, 0#u64⟩ 41#u64 (settled_ring s)
      (by change (41 : Nat) ≤ 41; decide) (by change (41 : Nat) < 41 + 2; decide)
      (by simp [settled, retained, Array.repeat]) (by change (0 : Nat) < U64.max; scalar_tac))
  change after = settled s at unchanged
  subst after
  obtain ⟨first, delivered, firstEvents⟩ := TableProofs.ok_of_spec
    (deliver_spec sink id record collector (snapshot (retained s)) (settled s)
      (snapshot_bound _ (retained_ring s)) [])
  obtain ⟨second, repeated, secondEvents⟩ := TableProofs.ok_of_spec
    (deliver_spec sink id record collector (snapshot (settled s)) (settled s)
      (snapshot_bound _ (settled_ring s)) [])
  have firstExact : first = [⟨41, 0, 6#u64, 2#u64, true, .Acknowledged⟩] := by
    simpa [late_events, record] using firstEvents
  have secondExact : second = [] := by simpa [settled_events] using secondEvents
  exact ⟨stats, repeatedStats, ran, UScalar.eq_of_val_eq counted, duplicate, duplicateCount,
    firstExact ▸ delivered, secondExact ▸ repeated, by simpa [retained] using eliciting,
    newly, duplicateEliciting, duplicateNewly⟩

#print axioms late_ack_run

end Witness

end QuicPacketRecovery
