import QuicStreamsCapacity

/-!
# QUIC streams: capacity witnesses (RFC 9000 sections 4.1 and 21.7)

Three reachable runs that exercise the send room and the receive windows:

* `room_depends_on_chunking`: two streams with the same written bytes and
  the same acknowledgements, one written in one piece and one in two. A
  one-byte write is a step on the first and not on the second (slots), so no
  premise stated on `sendBytes` and `acknowledged` alone can be the room.
* `send_run`: each send limit refuses a write, and an acknowledgement
  releases an owner so a refused write becomes a step.
* `receive_run`: a stream holds exactly its window, advertisements stop at
  the windows, and a frame past the window closes the connection with
  FLOW_CONTROL_ERROR.
-/

namespace QuicStreamSpec

open scoped Classical
open ByteStream.Ownership

noncomputable section

/-! ## Machines with only stream 0 -/

def OnlyZero (m : Machine) : Prop := ∀ i, i ≠ 0 → m.streams i = none

theorem total_only_zero {m : Machine} {s : Stream} {f : Stream → Nat} (only : OnlyZero m)
    (member : m.streams 0 = some s) : total m f = f s + m.retiredTotal f := by
  unfold total
  rw [Finset.sum_eq_single 0]
  · simp [member]
  · intro i _ ne
    simp [only i ne]
  · intro h
    exact absurd (Finset.mem_range.mpr (by unfold bound; positivity)) h

theorem onlyZero_replace {m : Machine} {t : Stream} (only : OnlyZero m) :
    OnlyZero (replace m 0 t) := by
  intro i ne
  simp only [replace, Function.update_of_ne ne]
  exact only i ne

theorem replace_zero (m : Machine) (t : Stream) : (replace m 0 t).streams 0 = some t := by
  simp [replace]

theorem openThrough_zero (m : Machine) (empty : ∀ i, m.streams i = none)
    (fresh : m.nextNames 0 = 0) :
    OnlyZero (openThrough m 0) ∧ (openThrough m 0).streams 0 = some (initial m 0) := by
  refine ⟨?_, ?_⟩
  · intro i ne
    simp only [openThrough, empty]
    rw [ite_eq_right]
    rintro ⟨kind, -, below⟩
    omega
  · simp [openThrough, empty, fresh, Admission.Unused]

theorem charge_live {s : Stream} (live : ¬ SendReset s.send) : charge s = s.emitted := by
  unfold charge
  rw [ite_eq_right live]

/-- With nothing acknowledged, every write of positive size is an owner. -/
theorem ownedFrom_all {s : Stream} (none : ∀ i, ¬ s.acknowledged i) :
    ∀ o ws, (∀ f ∈ ws, 0 < f.size) → (ownedFrom s o ws).map (·.2) = ws
  | _, [], _ => rfl
  | o, f :: rest, pos => by
    have owed : Owed s o f := ⟨o, le_refl _, by have := pos f List.mem_cons_self; omega, none o⟩
    simp only [ownedFrom]
    rw [ite_eq_left owed, List.map_cons,
      ownedFrom_all none _ rest (fun g h => pos g (List.mem_cons_of_mem _ h))]

theorem footprints_unacknowledged {s : Stream} (live : ¬ SendReset s.send)
    (none : ∀ i, ¬ s.acknowledged i) (pos : ∀ f ∈ s.writes, 0 < f.size) :
    sendFootprints s = s.writes := by
  unfold sendFootprints
  rw [sendOwners_live live]
  exact ownedFrom_all none 0 s.writes pos

/-- The stream after the application writes `span`. -/
def written (s : Stream) (span : ByteStream.Service.Range) : Stream :=
  { s with sendBytes := s.sendBytes ++ span.bytes, writes := s.writes ++ [span.footprint],
           writeBlockedNotified := false }

/-- A write on the only stream, with its credit read from that stream. -/
theorem write_step {m : Machine} {s : Stream} {span : ByteStream.Service.Range}
    (only : OnlyZero m) (member : m.streams 0 = some s) (sid : s.id = 0)
    (live : m.closed = false) (phase : s.send = .ready ∨ s.send = .send)
    (open_ : s.sendFinal = none) (range : s.sendBytes.length + span.bytes.length < bound)
    (room : WriteRoom s span.footprint) (sent : s.emitted + m.retiredTotal (·.emitted) ≤ m.peerMaxData)
    (charged : charge s + m.retiredTotal charge ≤ m.peerMaxData) :
    MachineStep m (.write s.id span) [] (replace m s.id (written s span)) := by
  have member' : m.streams s.id = some s := by rw [sid]; exact member
  exact (owned_write_taken span live member' phase open_ range room
    (by unfold emitted; rw [total_only_zero only member]; exact sent)
    (by unfold claimed; rw [total_only_zero only member]; exact charged)).1

/-! ## A client with one bidirectional stream -/

/-- 16 bytes of credit and one stream of each type, in both directions. -/
def sendParameters : Parameters := ⟨16, 16, 16, 16, 1, 1, fun _ => streamBound⟩

theorem sendParameters_valid : sendParameters.Valid := by
  constructor <;> simp [sendParameters, bound, streamBound]

def sendStart (limits : Limits) : Machine :=
  init false sendParameters sendParameters 1000 65536 65536 limits

def sendOpened (limits : Limits) : Machine :=
  { openThrough (sendStart limits) 0 with
    openDemand := Function.update (sendStart limits).openDemand .bidi false }

theorem sendOpened_reachable {limits : Limits} (valid : limits.Valid) :
    Reachable (sendOpened limits) := by
  have start : Initial (sendStart limits) :=
    ⟨false, sendParameters, sendParameters, 1000, 65536, 65536, limits, sendParameters_valid,
      sendParameters_valid, by norm_num,
      ⟨by decide, by decide, by decide, by decide, valid⟩, rfl⟩
  exact .step (.start start) (.open (k := 0) rfl rfl
    (show 0 < 1 ∧ 0 < streamBound from ⟨by decide, by decide⟩) rfl)

theorem sendOpened_streams (limits : Limits) :
    OnlyZero (sendOpened limits) ∧
      (sendOpened limits).streams 0 = some (initial (sendStart limits) 0) :=
  openThrough_zero (sendStart limits) (fun _ => rfl) rfl

/-! ## Witness 1: the room depends on how the bytes were written -/

def chunkLimits : Limits := ⟨2, 8, 4, 16⟩

def onePiece : ByteStream.Service.Range := ⟨[1, 2], 2⟩
def firstHalf : ByteStream.Service.Range := ⟨[1], 1⟩
def secondHalf : ByteStream.Service.Range := ⟨[2], 1⟩
def probe : ByteStream.Service.Range := ⟨[3], 1⟩

def chunkStream : Stream := initial (sendStart chunkLimits) 0

def wholeStream : Stream := written chunkStream onePiece
def halvesStream : Stream := written (written chunkStream firstHalf) secondHalf

def wholeMachine : Machine := replace (sendOpened chunkLimits) 0 wholeStream
def halvesMachine : Machine :=
  replace (replace (sendOpened chunkLimits) 0 (written chunkStream firstHalf)) 0 halvesStream

theorem chunk_valid : chunkLimits.Valid := show 0 < 2 ∧ 0 < 4 ∧ 4 ≤ 8 by decide

theorem notReset_of {s : Stream} (h : s.send = .ready) : ¬ SendReset s.send := by
  rw [h]
  unfold SendReset
  decide

theorem whole_footprints : sendFootprints wholeStream = [⟨2, 2⟩] :=
  footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)

theorem halves_footprints : sendFootprints halvesStream = [⟨1, 1⟩, ⟨1, 1⟩] :=
  footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)

theorem whole_reachable : Reachable wholeMachine := by
  obtain ⟨only, member⟩ := sendOpened_streams chunkLimits
  have room : WriteRoom chunkStream onePiece.footprint := by
    rw [WriteRoom, footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)]
    decide
  exact .step (sendOpened_reachable chunk_valid)
    (write_step only member rfl rfl (.inl rfl) rfl (by decide) room (by decide)
      (by rw [charge_live (notReset_of rfl)]; decide))

theorem halves_reachable : Reachable halvesMachine := by
  obtain ⟨only, member⟩ := sendOpened_streams chunkLimits
  have room1 : WriteRoom chunkStream firstHalf.footprint := by
    rw [WriteRoom, footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)]
    decide
  have r1 := Reachable.step (sendOpened_reachable chunk_valid)
    (write_step only member rfl rfl (.inl rfl) rfl (by decide) room1 (by decide)
      (by rw [charge_live (notReset_of rfl)]; decide))
  have room2 : WriteRoom (written chunkStream firstHalf) secondHalf.footprint := by
    rw [WriteRoom, footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)]
    decide
  exact .step r1
    (write_step (onlyZero_replace only) (replace_zero _ _) rfl rfl (.inl rfl) rfl (by decide)
      room2 (by decide) (by rw [charge_live (notReset_of rfl)]; decide))

/-- RFC 9000 section 21.7: two reachable streams with the same written bytes,
the same acknowledgements, phase, final size and emitted offset. A one-byte
write is a step after one two-byte write and not after two one-byte writes:
the second stream's two owners fill both slots. -/
theorem room_depends_on_chunking :
    ∃ mA mB sA sB, Reachable mA ∧ Reachable mB ∧ mA.streams 0 = some sA ∧
      mB.streams 0 = some sB ∧ sA.sendBytes = sB.sendBytes ∧
      sA.acknowledged = sB.acknowledged ∧ sA.send = sB.send ∧ sA.sendFinal = sB.sendFinal ∧
      sA.emitted = sB.emitted ∧
      (∃ e m', MachineStep mA (.write 0 probe) e m') ∧
      ¬ ∃ e m', MachineStep mB (.write 0 probe) e m' := by
  obtain ⟨only, member⟩ := sendOpened_streams chunkLimits
  refine ⟨wholeMachine, halvesMachine, wholeStream, halvesStream, whole_reachable,
    halves_reachable, replace_zero _ _, replace_zero _ _, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · have room : WriteRoom wholeStream probe.footprint := by
      rw [WriteRoom, whole_footprints]
      decide
    exact ⟨_, _, write_step (onlyZero_replace only) (replace_zero _ _) rfl rfl (.inl rfl) rfl
      (by decide) room (by decide) (by rw [charge_live (notReset_of rfl)]; decide)⟩
  · apply write_refused (replace_zero _ _)
    rw [WriteRoom, halves_footprints]
    decide

/-! ## Witness 2: a send run against every send limit -/

def runLimits : Limits := ⟨3, 8, 4, 16⟩

def four : ByteStream.Service.Range := ⟨[0, 0, 0, 0], 4⟩
def three : ByteStream.Service.Range := ⟨[0, 0, 0], 3⟩
def one : ByteStream.Service.Range := ⟨[0], 1⟩
def two : ByteStream.Service.Range := ⟨[0, 0], 2⟩
def five : ByteStream.Service.Range := ⟨[0, 0, 0, 0, 0], 5⟩
def heavy : ByteStream.Service.Range := ⟨[0], 17⟩

def run0 : Stream := initial (sendStart runLimits) 0
def run1 : Stream := written run0 four
def run2 : Stream := written run1 three
def run3 : Stream := written run2 one

/-- `run3` after STREAM [0, 4) is sent. -/
def run4 : Stream :=
  { run3 with
    send := .send, emitted := max run3.emitted (0 + [(0 : UInt8), 0, 0, 0].length),
    sent := fun i => run3.sent i ∨ 0 ≤ i ∧ i < 0 + [(0 : UInt8), 0, 0, 0].length,
    lostBytes := fun i => run3.lostBytes i ∧ ¬ (0 ≤ i ∧ i < 0 + [(0 : UInt8), 0, 0, 0].length),
    finLost := run3.finLost && !false,
    finSent := run3.finSent || false }

/-- `run4` after STREAM [0, 4) is acknowledged. -/
def run5 : Stream := acknowledgeStream run4 0 [0, 0, 0, 0] false

def machine1 : Machine := replace (sendOpened runLimits) 0 run1
def machine2 : Machine := replace machine1 0 run2
def machine3 : Machine := replace machine2 0 run3
def machine4 : Machine := replace machine3 0 run4
def machine5 : Machine := acknowledge machine4 (.stream 0 0 [0, 0, 0, 0] false)

theorem run_valid : runLimits.Valid := show 0 < 3 ∧ 0 < 4 ∧ 4 ≤ 8 by decide

theorem run_only : OnlyZero machine3 ∧ OnlyZero machine4 :=
  let o := onlyZero_replace (onlyZero_replace (onlyZero_replace (sendOpened_streams runLimits).1))
  ⟨o, onlyZero_replace o⟩

theorem run3_footprints : sendFootprints run3 = [⟨4, 4⟩, ⟨3, 3⟩, ⟨1, 1⟩] :=
  footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)

theorem machine2_reachable : Reachable machine2 := by
  obtain ⟨only, member⟩ := sendOpened_streams runLimits
  have room1 : WriteRoom run0 four.footprint := by
    rw [WriteRoom, footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)]
    decide
  have r1 : Reachable machine1 := .step (sendOpened_reachable run_valid)
    (write_step only member rfl rfl (.inl rfl) rfl (by decide) room1 (by decide)
      (by rw [charge_live (notReset_of rfl)]; decide))
  have room2 : WriteRoom run1 three.footprint := by
    rw [WriteRoom, footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)]
    decide
  exact .step r1
    (write_step (onlyZero_replace only) (replace_zero _ _) rfl rfl (.inl rfl) rfl (by decide)
      room2 (by decide) (by rw [charge_live (notReset_of rfl)]; decide))

theorem machine3_reachable : Reachable machine3 := by
  obtain ⟨only, member⟩ := sendOpened_streams runLimits
  have room3 : WriteRoom run2 one.footprint := by
    rw [WriteRoom, footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)]
    decide
  exact .step machine2_reachable
    (write_step (onlyZero_replace (onlyZero_replace only)) (replace_zero _ _) rfl rfl (.inl rfl)
      rfl (by decide) room3 (by decide) (by rw [charge_live (notReset_of rfl)]; decide))

theorem content_take (s : Stream) (k : Nat) :
    Content s 0 (s.sendBytes.take k) := by
  refine ⟨by simp, fun i b h => ?_⟩
  rw [Nat.zero_add]
  rw [List.getElem?_take] at h
  split at h
  · exact h
  · cases h

theorem machine4_step :
    MachineStep machine3 (.transmit (.stream 0 0 [0, 0, 0, 0] false))
      [.wire (.stream 0 0 [0, 0, 0, 0] false)] machine4 := by
  have content : Content run3 0 [0, 0, 0, 0] := content_take run3 4
  have phase : (if run3.send = .dataSent then SendState.send = .dataSent
      else SendStep run3.send (if false = true then .finish else .data) .send) := by
    rw [ite_eq_right (by decide)]
    exact .data (.inl rfl)
  have step : StreamStep run3 (.transmit (.stream run3.id 0 [0, 0, 0, 0] false))
      [.wire (.stream run3.id 0 [0, 0, 0, 0] false)] run4 :=
    .transmit content (fun h => by cases h) (fun _ _ _ h => h) (fun h => by cases h) (.inl rfl)
      ⟨by decide, by decide⟩ (fun h => by cases h) (fun _ h => by cases h)
      (fun h => by cases h) (fun h => by cases h) phase
  have priority : TransmissionPriority machine3 run3 run4
      (.transmit (.stream run3.id 0 [0, 0, 0, 0] false)) := by
    intro offset bytes fin _ _ id other mem _ lost
    by_cases h : id = 0
    · subst h
      have : run4 = other := Option.some.inj ((replace_zero machine3 run4).symm.trans mem)
      subst this
      rcases lost with ⟨i, hl, -⟩ | ⟨hf, -⟩
      · exact False.elim hl.1
      · exact absurd hf Bool.false_ne_true
    · have mem0 : (replace machine3 0 run4).streams id = some other := mem
      rw [(onlyZero_replace run_only.1) id h] at mem0
      cases mem0
  have member : machine3.streams run3.id = some run3 := replace_zero _ _
  exact .stream rfl member step priority
    (show total machine4 (·.emitted) ≤ machine3.peerMaxData by
      rw [total_only_zero run_only.2 (replace_zero _ _)]; decide)
    (show total machine4 charge ≤ machine3.peerMaxData by
      rw [total_only_zero run_only.2 (replace_zero _ _),
        charge_live (by unfold SendReset; decide)]; decide)

theorem acknowledgeStream_send_same {s : Stream} {o : Nat} {b : List UInt8} {f : Bool}
    (h1 : s.send ≠ .dataSent) (h2 : s.send ≠ .resetSent) :
    (acknowledgeStream s o b f).send = s.send := by
  unfold acknowledgeStream
  split
  · show (if _ then _ else _) = _
    rw [ite_eq_right (fun h => by rcases h.1 with h | h <;> contradiction)]
  · rfl

theorem acknowledgeStream_acknowledged {s : Stream} {o : Nat} {b : List UInt8} {f : Bool}
    (sent : ∀ j, o ≤ j → j < o + b.length → s.sent j) :
    (acknowledgeStream s o b f).acknowledged =
      fun j => s.acknowledged j ∨ o ≤ j ∧ j < o + b.length := by
  unfold acknowledgeStream
  rw [ite_eq_left sent]

theorem acknowledgeStream_keeps (s : Stream) (o : Nat) (b : List UInt8) (f : Bool) :
    (acknowledgeStream s o b f).emitted = s.emitted ∧ (acknowledgeStream s o b f).id = s.id := by
  unfold acknowledgeStream
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem run5_send : run5.send = .send :=
  acknowledgeStream_send_same (by decide) (by decide)

theorem run5_acknowledged : run5.acknowledged = fun j => False ∨ 0 ≤ j ∧ j < 0 + 4 :=
  acknowledgeStream_acknowledged (fun _ _ hj => Or.inr ⟨Nat.zero_le _, hj⟩)

/-- After the acknowledgement the first write is released and the last two
stay owned, at offsets 4 and 7. -/
theorem run5_owners : sendOwners run5 = [(4, ⟨3, 3⟩), (7, ⟨1, 1⟩)] := by
  have live : ¬ SendReset run5.send := by
    rw [run5_send]
    unfold SendReset
    decide
  have writes : run5.writes = [⟨4, 4⟩, ⟨3, 3⟩, ⟨1, 1⟩] :=
    (acknowledgeStream_fields run4 0 [0, 0, 0, 0] false).1
  have released : ¬ Owed run5 0 ⟨4, 4⟩ := by
    rintro ⟨i, -, hi, owed⟩
    rw [run5_acknowledged] at owed
    exact owed (.inr ⟨Nat.zero_le _, hi⟩)
  have kept4 : Owed run5 4 ⟨3, 3⟩ := ⟨4, le_refl _, by decide, by
    rw [run5_acknowledged]; simp⟩
  have kept7 : Owed run5 7 ⟨1, 1⟩ := ⟨7, le_refl _, by decide, by
    rw [run5_acknowledged]; simp⟩
  rw [sendOwners_live live, writes]
  simp only [ownedFrom]
  rw [ite_eq_right released]
  rw [ite_eq_left kept4]
  rw [ite_eq_left kept7]

theorem machine5_eq : machine5 = replace machine4 0 run5 := by
  unfold machine5 acknowledge
  rw [ite_eq_right (by decide)]
  simp only [machine4, replace_zero]
  rfl

/-- RFC 9000 section 21.7: a client with limits ⟨3, 8, 4, 16⟩ and peer credit
16. On the open stream a five-byte write (segment) and a one-byte write with
17 bytes of backing are refused; after writes of 4 and 3 bytes a two-byte
write is refused with a slot free (bytes); after a 1-byte write, a further
one-byte write is refused (slots, and bytes); STREAM [0, 4) is sent and
acknowledged, leaving owners at 4 and 7, and the two-byte write is then a step. -/
theorem send_run :
    Reachable (sendOpened runLimits) ∧
    (¬ ∃ e m', MachineStep (sendOpened runLimits) (.write 0 five) e m') ∧
    (¬ ∃ e m', MachineStep (sendOpened runLimits) (.write 0 heavy) e m') ∧
    Reachable machine2 ∧
    (sendFootprints run2).length < runLimits.slots ∧
    (¬ ∃ e m', MachineStep machine2 (.write 0 two) e m') ∧
    Reachable machine3 ∧
    (¬ ∃ e m', MachineStep machine3 (.write 0 one) e m') ∧
    Reachable machine5 ∧ machine5.streams 0 = some run5 ∧
    sendOwners run5 = [(4, ⟨3, 3⟩), (7, ⟨1, 1⟩)] ∧
    ∃ e m', MachineStep machine5 (.write 0 two) e m' := by
  obtain ⟨only, member⟩ := sendOpened_streams runLimits
  have empty : sendFootprints run0 = [] :=
    footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)
  have run2_footprints : sendFootprints run2 = [⟨4, 4⟩, ⟨3, 3⟩] :=
    footprints_unacknowledged (notReset_of rfl) (fun _ h => h) (by decide)
  have r5 : Reachable machine5 :=
    .step (.step machine3_reachable machine4_step) (.acknowledge (sentAt := 0))
  have member5 : machine5.streams 0 = some run5 := by
    rw [machine5_eq]
    exact replace_zero _ _
  have only5 : OnlyZero machine5 := by
    rw [machine5_eq]
    exact onlyZero_replace run_only.2
  have fields := acknowledgeStream_fields run4 0 [0, 0, 0, 0] false
  have limits5 : run5.sendLimits = runLimits :=
    (acknowledgeStream_receive run4 0 [0, 0, 0, 0] false).2.2.2.2.2.2.2
  have footprints5 : sendFootprints run5 = [⟨3, 3⟩, ⟨1, 1⟩] := by
    unfold sendFootprints
    rw [run5_owners]
    rfl
  have emitted5 : run5.emitted = 4 := (acknowledgeStream_keeps run4 0 [0, 0, 0, 0] false).1
  have live5 : ¬ SendReset run5.send := by
    rw [run5_send]
    unfold SendReset
    decide
  refine ⟨sendOpened_reachable run_valid, ?_, ?_, machine2_reachable, ?_, ?_, machine3_reachable,
    ?_, r5, member5, run5_owners, ?_⟩
  · apply write_refused (s := run0) member
    rw [WriteRoom, empty]
    decide
  · apply write_refused (s := run0) member
    rw [WriteRoom, empty]
    decide
  · rw [run2_footprints]
    decide
  · apply write_refused (replace_zero _ _)
    rw [WriteRoom, run2_footprints]
    decide
  · apply write_refused (replace_zero _ _)
    rw [WriteRoom, run3_footprints]
    decide
  · have room : WriteRoom run5 two.footprint := by
      rw [WriteRoom, footprints5, limits5]
      decide
    have sid : run5.id = 0 := (acknowledgeStream_keeps run4 0 [0, 0, 0, 0] false).2
    have final5 : run5.sendFinal = none := fields.2.2.1
    have bytes5 : run5.sendBytes = run4.sendBytes := fields.2.1
    have step := write_step only5 member5 sid (by rw [machine5_eq]; rfl) (.inr run5_send)
      final5 (by rw [bytes5]; decide) room
      (by rw [emitted5]; rw [machine5_eq]; decide)
      (by rw [charge_live live5, emitted5, machine5_eq]; decide)
    rw [sid] at step
    exact ⟨_, _, step⟩

/-! ## Witness 3: a receive run against both windows -/

/-- This endpoint's parameters: 8 bytes of connection credit, 4 per stream. -/
def receiveParameters : Parameters := ⟨8, 4, 4, 4, 1, 1, fun _ => streamBound⟩

theorem receiveParameters_valid : receiveParameters.Valid := by
  constructor <;> simp [receiveParameters, bound, streamBound]

/-- A server with stream window 4 and connection window 8. -/
def recvStart : Machine := init true receiveParameters receiveParameters 1000 4 8

/-- Keep the first copy of data, report final-size errors, close with
FLOW_CONTROL_ERROR. -/
def recvChoice : Choice := ⟨false, false, false, false, false, none, true, .flowControl⟩

theorem recvChoice_valid : recvChoice.Valid := fun _ h => by cases h

def recvStream0 : Stream := initial recvStart 0
def recvStream1 : Stream := dataStream recvChoice recvStream0 0 [1, 2, 3, 4] false
def recvMachine1 : Machine := replace (openThrough recvStart 0) 0 recvStream1

def recvSpan : ByteStream.Service.Range := ⟨[1, 2], 0⟩

/-- `recvStream1` after the application reads two bytes. -/
def recvStream2 : Stream :=
  { recvStream1 with
    read := recvStream1.read + recvSpan.bytes.length,
    readableNotified := false, deliveredCount := recvStream1.deliveredCount + recvSpan.bytes.length,
    delivered := fun i => recvStream1.delivered i ∨
      recvStream1.read ≤ i ∧ i < recvStream1.read + recvSpan.bytes.length }

def recvMachine2 : Machine := replace recvMachine1 0 recvStream2

theorem recv_initial : Initial recvStart :=
  ⟨true, receiveParameters, receiveParameters, 1000, 4, 8, ⟨16, 65536, 16384, 65536⟩,
    receiveParameters_valid, receiveParameters_valid, by norm_num,
    ⟨by decide, by decide, by decide, by decide,
      show 0 < 16 ∧ 0 < 16384 ∧ 16384 ≤ 65536 by decide⟩, rfl⟩

theorem recv_only : OnlyZero recvMachine1 ∧ OnlyZero recvMachine2 :=
  let o := onlyZero_replace (openThrough_zero recvStart (fun _ => rfl) rfl).1
  ⟨o, onlyZero_replace o⟩

theorem recv_input :
    input recvChoice recvStart (.stream 0 0 [1, 2, 3, 4] false) =
      (recvMachine1, opened recvStart 0) := by
  have prepared : prepare recvStart 0 false =
      .ok (openThrough recvStart 0, recvStream0, opened recvStart 0) := rfl
  have data : receiveData recvChoice recvStream0 0 [1, 2, 3, 4] false = .ok recvStream1 := by
    unfold receiveData
    rw [ite_eq_right (by decide), ite_eq_right (fun h => Bool.false_ne_true h.1),
      ite_eq_right (fun h => h (by
        unfold ConsistentSize
        exact ⟨fun _ hs => by simp [recvStream0, initial] at hs, fun hf => absurd hf (by decide)⟩)),
      ite_eq_right (by decide)]
    rfl
  have fits : received (replace (openThrough recvStart 0) 0 recvStream1) ≤
      (openThrough recvStart 0).receiveMaxData := by
    show total recvMachine1 (·.high) ≤ _
    rw [total_only_zero recv_only.1 (replace_zero _ _)]
    decide
  have frame : receiveFrame recvChoice recvStart (.stream 0 0 [1, 2, 3, 4] false) =
      .ok (recvMachine1, opened recvStart 0) := by
    have range : ¬ 0 + ([1, 2, 3, 4] : List UInt8).length ≥ bound := by decide
    have active : ¬ RetiredName recvStart 0 false := by simp [RetiredName, recvStart, init]
    simp only [receiveFrame, ite_eq_right range, ite_eq_right active, prepared, data]
    unfold commit
    exact ite_eq_left fits
  unfold input
  rw [ite_eq_right (by decide), frame]

theorem recv_bytes (i : Nat) : recvStream1.receiveBytes i = [1, 2, 3, 4][i]? := by
  simp [recvStream1, dataStream, insertBytes, ByteStream.Sparse.store,
    ByteStream.OffsetData.get, recvStream0, initial, Local, recvStart, init]

theorem recv_reachable1 : Reachable recvMachine1 := by
  have h := Reachable.step (.start recv_initial)
    (MachineStep.receive (c := recvChoice) (f := .stream 0 0 [1, 2, 3, 4] false) recvChoice_valid)
  rw [recv_input] at h
  exact h

theorem recv_deliver :
    MachineStep recvMachine1 (.deliver 0 recvSpan) [.deliver (.data 0 0 recvSpan)] recvMachine2 := by
  have content : ∀ i b, recvSpan.bytes[i]? = some b →
      recvStream1.receiveBytes (recvStream1.read + i) = some b := by
    intro i b h
    rw [recv_bytes, show recvStream1.read = 0 from rfl, Nat.zero_add]
    match i, h with
    | 0, h => exact h
    | 1, h => exact h
    | n + 2, h => simp [recvSpan] at h
  have step : StreamStep recvStream1 (.deliver recvStream1.id recvSpan)
      [.deliver (.data recvStream1.id recvStream1.read recvSpan)] recvStream2 :=
    .deliver (.inl rfl) rfl rfl (fun h => by cases h) content (by decide)
  exact .stream rfl (replace_zero _ _) step (fun _ _ _ h => by cases h)
    (show total recvMachine2 (·.emitted) ≤ recvMachine1.peerMaxData by
      rw [total_only_zero recv_only.2 (replace_zero _ _)]; decide)
    (show total recvMachine2 charge ≤ recvMachine1.peerMaxData by
      rw [total_only_zero recv_only.2 (replace_zero _ _),
        charge_live (by unfold SendReset; decide)]; decide)

/-- RFC 9000 sections 4.1 and 21.7: a server with stream window 4 and
connection window 8 receives four bytes on stream 0, which then holds exactly
its window; MAX_STREAM_DATA 5 is not a step; a five-byte STREAM closes the
connection with FLOW_CONTROL_ERROR. After the application reads two bytes,
MAX_STREAM_DATA 6 and MAX_DATA 10 are steps, and 7 and 11 are not. -/
theorem receive_run :
    Reachable recvMachine1 ∧ recvMachine1.streams 0 = some recvStream1 ∧
    Set.ncard {i | recvStream1.read ≤ i ∧ (recvStream1.receiveBytes i).isSome} =
      recvMachine1.receiveWindow.toNat ∧
    (¬ ∃ e m', MachineStep recvMachine1 (.transmit (.maxStreamData 0 5)) e m') ∧
    input recvChoice recvMachine1 (.stream 0 0 [1, 2, 3, 4, 5] false) =
      closeWith recvMachine1 .flowControl (.stream 0 0 [1, 2, 3, 4, 5] false) ∧
    Reachable recvMachine2 ∧
    (∃ e m', MachineStep recvMachine2 (.transmit (.maxStreamData 0 6)) e m') ∧
    (¬ ∃ e m', MachineStep recvMachine2 (.transmit (.maxStreamData 0 7)) e m') ∧
    (∃ e m', MachineStep recvMachine2 (.transmit (.maxData 10)) e m') ∧
    ¬ ∃ e m', MachineStep recvMachine2 (.transmit (.maxData 11)) e m' := by
  have r1 := recv_reachable1
  have r2 : Reachable recvMachine2 := .step r1 recv_deliver
  have member1 : recvMachine1.streams 0 = some recvStream1 := replace_zero _ _
  have member2 : recvMachine2.streams 0 = some recvStream2 := replace_zero _ _
  have released2 : total recvMachine2 released = 2 := by
    rw [total_only_zero recv_only.2 member2]
    decide
  refine ⟨r1, member1, ?_, ?_, ?_, r2, ?_, ?_, ?_, ?_⟩
  · have set : {i | recvStream1.read ≤ i ∧ (recvStream1.receiveBytes i).isSome} =
        (Finset.range 4 : Set Nat) := by
      ext i
      simp [recv_bytes, show recvStream1.read = 0 from rfl]
    rw [set, Set.ncard_coe_finset, Finset.card_range]
    rfl
  · exact advertise_beyond_window_refused member1 (by decide)
  · obtain ⟨⟨e, failed⟩, violation⟩ := beyond_window_fails (c := recvChoice)
      (offset := 0) (bytes := [1, 2, 3, 4, 5]) (fin := false) r1 member1 (by decide) (by decide)
    have required : ¬ (e = .finalSize ∧ recvChoice.reportFinalSize = false ∧
        ∀ e', Violation recvMachine1 (.stream 0 0 [1, 2, 3, 4, 5] false) e' → e' = .finalSize) :=
      fun ⟨_, _, all⟩ => by cases all _ violation
    have chosen : closeCodeFor recvChoice recvMachine1 (.stream 0 0 [1, 2, 3, 4, 5] false) e =
        .flowControl := by
      unfold closeCodeFor
      exact ite_eq_left (.inl violation)
    unfold input
    rw [ite_eq_right (by decide), failed]
    show (if _ then _ else _) = _
    rw [ite_eq_right required, chosen]
  · have step : StreamStep recvStream2 (.transmit (.maxStreamData recvStream2.id 6))
        [.wire (.maxStreamData recvStream2.id 6)]
        { recvStream2 with receiveLimit := max recvStream2.receiveLimit 6 } :=
      .advertiseStreamData rfl (by decide) (by decide)
    exact ⟨_, _, .stream rfl member2 step (fun _ _ _ h => by cases h)
      (show total (replace recvMachine2 0 { recvStream2 with
          receiveLimit := max recvStream2.receiveLimit 6 }) (·.emitted) ≤ recvMachine2.peerMaxData by
        rw [total_only_zero (onlyZero_replace recv_only.2) (replace_zero _ _)]; decide)
      (show total (replace recvMachine2 0 { recvStream2 with
          receiveLimit := max recvStream2.receiveLimit 6 }) charge ≤ recvMachine2.peerMaxData by
        rw [total_only_zero (onlyZero_replace recv_only.2) (replace_zero _ _),
          charge_live (by unfold SendReset; decide)]; decide)⟩
  · exact advertise_beyond_window_refused member2 (by decide)
  · exact ⟨_, _, .maxData rfl (by decide) (by rw [released2]; decide)⟩
  · exact max_data_beyond_window_refused (by rw [released2]; decide)

#print axioms room_depends_on_chunking
#print axioms send_run
#print axioms receive_run

end

end QuicStreamSpec
