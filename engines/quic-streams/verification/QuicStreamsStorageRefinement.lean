import QuicStreamsStorage

/-!
The live send store represents the reference history without retaining it.
Every byte still owed has an owner, every owned byte has its original
content and offset, and bitmap bits exactly reflect reference ACKs.
-/

namespace QuicStreamSpec.Storage

def Entry.AckExact (entry : Entry) (reference : Stream) : Prop :=
  ∀ i, i < entry.span.bytes.length →
    (entry.acknowledged[i]? = some true ↔
      reference.acknowledged (entry.offset.toNat + i))

structure Represents (state : State) (reference : Stream) : Prop where
  next : state.next.toNat = reference.sendBytes.length
  content : ∀ entry ∈ state.entries, Content reference entry.offset.toNat entry.span.bytes
  acknowledgements : ∀ entry ∈ state.entries, entry.AckExact reference
  retained : ¬ SendReset reference.send → ∀ i, i < reference.sendBytes.length →
    ¬ reference.acknowledged i → ∃ entry ∈ state.entries,
      entry.offset.toNat ≤ i ∧ i < entry.offset.toNat + entry.span.bytes.length

theorem Entry.AckExact.sound {entry : Entry} {reference : Stream}
    (agrees : entry.AckExact reference)
    (size : entry.acknowledged.length = entry.span.bytes.length) : entry.AckSound reference := by
  intro i marked
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp marked
  exact (agrees i (by omega)).mp marked

theorem initial_represents (reference : Stream) (empty : reference.sendBytes = []) :
    Represents {} reference := by
  refine ⟨by simp [empty], ?_, ?_, ?_⟩
  · simp
  · simp
  · intro _ i inside _
    simp [empty] at inside

theorem content_append {reference : Stream} {offset : Nat} {bytes : List UInt8}
    (content : Content reference offset bytes) (tail : List UInt8) :
    Content { reference with sendBytes := reference.sendBytes ++ tail } offset bytes := by
  constructor
  · simp only [List.length_append]
    exact content.1.trans (Nat.le_add_right _ _)
  · intro i byte found
    have old := content.2 i byte found
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp old
    simpa only [List.getElem?_append_left inside] using old

theorem appended_content (reference : Stream) (bytes : List UInt8) :
    Content { reference with sendBytes := reference.sendBytes ++ bytes }
      reference.sendBytes.length bytes := by
  constructor
  · simp
  · intro i byte found
    simpa only [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] using found

theorem write_represents {c : ByteStream.Ownership.Limits} {state next : State}
    {reference : Stream} {span : Range} (rep : Represents state reference)
    (bounded : StreamBounded reference)
    (live : reference.send = .ready ∨ reference.send = .send)
    (unsealed : reference.sendFinal = none)
    (taken : write c state span = some next) (healthy : next.exhausted = false) :
    Represents next
      { reference with sendBytes := reference.sendBytes ++ span.bytes, writeBlockedNotified := false } := by
  obtain ⟨_, offset, entries⟩ := write_refines taken healthy rep.next live unsealed
  refine ⟨offset, ?_, ?_, ?_⟩
  · intro entry member
    rw [entries] at member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact content_append (rep.content entry old) span.bytes
    · simpa only [Content, rep.next] using appended_content reference span.bytes
  · intro entry member i inside
    rw [entries] at member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with old | rfl
    · exact rep.acknowledgements entry old i inside
    · have notAck : ¬ reference.acknowledged (state.next.toNat + i) := by
        intro ack
        have sent := bounded.acknowledgedSent _ ack
        have high := bounded.sentEmitted _ sent
        have prefixBound := bounded.emittedBelow
        rw [rep.next] at high
        omega
      change (List.replicate span.bytes.length false)[i]? = some true ↔ _
      simp [inside, notAck]
  · intro notReset i inside notAck
    change i < (reference.sendBytes ++ span.bytes).length at inside
    by_cases earlier : i < reference.sendBytes.length
    · obtain ⟨entry, member, range⟩ := rep.retained notReset i earlier notAck
      exact ⟨entry, by rw [entries]; simp [member], range⟩
    · refine ⟨⟨state.next, span, List.replicate span.bytes.length false⟩, ?_, ?_⟩
      · rw [entries]; simp
      · simp only [List.length_append] at inside
        change state.next.toNat ≤ i ∧ i < state.next.toNat + span.bytes.length
        rw [rep.next]
        omega

theorem acknowledgeEntry_exact {entry next : Entry} {reference : Stream} {offset : Nat}
    {bytes : List UInt8} {fin : Bool} (agrees : entry.AckExact reference)
    (size : entry.acknowledged.length = entry.span.bytes.length)
    (sent : ∀ i, offset ≤ i → i < offset + bytes.length → reference.sent i)
    (kept : acknowledgeEntry offset (offset + bytes.length) entry = some next) :
    next.AckExact (acknowledgeStream reference offset bytes fin) := by
  unfold acknowledgeEntry at kept
  dsimp only at kept
  split at kept
  · contradiction
  · cases kept
    intro i inside
    have index : i < entry.acknowledged.length := by simpa only [size] using inside
    have present := List.getElem?_eq_getElem index
    have marked := mark_get present entry.offset.toNat offset (offset + bytes.length)
    have previous := agrees i inside
    rw [present] at previous
    simp only [Option.some.injEq] at previous
    change (mark entry.offset.toNat offset (offset + bytes.length) entry.acknowledged)[i]? =
      some true ↔ _
    rw [marked]
    simp only [Option.some.injEq, Bool.or_eq_true, decide_eq_true_eq,
      acknowledgeStream, ite_eq_left sent]
    exact or_congr previous Iff.rfl

theorem acknowledge_history (reference : Stream) (offset : Nat) (bytes : List UInt8) (fin : Bool) :
    (acknowledgeStream reference offset bytes fin).sendBytes = reference.sendBytes := by
  unfold acknowledgeStream
  split <;> rfl

theorem acknowledge_retains_old {reference : Stream} {offset : Nat} {bytes : List UInt8}
    {fin : Bool} {i : Nat} (old : reference.acknowledged i) :
    (acknowledgeStream reference offset bytes fin).acknowledged i := by
  unfold acknowledgeStream
  split
  · exact Or.inl old
  · exact old

/-- The store and reference take the same recovery report. The UInt64
length is tied to the actual acknowledged frame's payload length. -/
theorem acknowledge_represents {c : ByteStream.Ownership.Limits} {state : State}
    {reference : Stream} (rep : Represents state reference) (valid : Valid c state)
    (offset length : UInt64) (bytes : List UInt8) (fin : Bool)
    (size : length.toNat = bytes.length)
    (sent : ∀ i, offset.toNat ≤ i → i < offset.toNat + bytes.length → reference.sent i) :
    Represents (acknowledge state offset length)
      (acknowledgeStream reference offset.toNat bytes fin) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [acknowledge_history, acknowledgement_keeps_offset] using rep.next
  · intro entry member
    obtain ⟨old, member, kept⟩ := List.mem_filterMap.mp member
    have same := footprint_acknowledgeEntry kept
    have oldContent := rep.content old member
    change Content _ entry.offset.toNat entry.span.bytes
    rw [same.1, same.2.1]
    unfold Content
    simp only [acknowledge_history]
    exact oldContent
  · intro entry member
    obtain ⟨old, member, kept⟩ := List.mem_filterMap.mp member
    have oldValid := valid.2.2.1 old member
    apply acknowledgeEntry_exact (rep.acknowledgements old member) oldValid.1 sent
    simpa only [size] using kept
  · intro notReset i inside notAck
    have prior : ¬ reference.acknowledged i := fun old => notAck (acknowledge_retains_old old)
    have wasLive : ¬ SendReset reference.send := by
      intro reset
      have still := notReset
      unfold acknowledgeStream at still
      rw [ite_eq_left sent] at still
      dsimp only at still
      split at still
      · rename_i completed
        have actualAck := completed.2.2 i (by simpa only [acknowledge_history] using inside)
        apply notAck
        simpa only [acknowledgeStream, ite_eq_left sent] using actualAck
      · exact still reset
    obtain ⟨old, member, lower, upper⟩ :=
      rep.retained wasLive i (by simpa only [acknowledge_history] using inside) prior
    cases kept : acknowledgeEntry offset.toNat (offset.toNat + length.toNat) old with
    | none =>
      have retired := retired_reference (valid.2.2.1 old member).1
        ((rep.acknowledgements old member).sound (valid.2.2.1 old member).1) sent
        (by simpa only [size] using kept) (fin := fin)
      have atIndex := retired (i - old.offset.toNat) (by omega)
      have same : old.offset.toNat + (i - old.offset.toNat) = i := by omega
      exact False.elim (notAck (same ▸ atIndex))
    | some entry =>
      have same := footprint_acknowledgeEntry kept
      refine ⟨entry, List.mem_filterMap.mpr ⟨old, member, kept⟩, ?_⟩
      simpa only [same.1, same.2.1] using And.intro lower upper

theorem finish_represents {state : State} {reference : Stream} (rep : Represents state reference) :
    Represents (finish state) { reference with sendFinal := some reference.sendBytes.length } :=
  ⟨rep.next, rep.content, rep.acknowledgements, rep.retained⟩

theorem abandon_represents {state : State} {reference : Stream} (rep : Represents state reference)
    (error : Nat) : Represents (abandon state) (resetSend reference error) := by
  refine ⟨rep.next, ?_, ?_, ?_⟩
  · simp [abandon]
  · simp [abandon]
  · intro impossible
    exact False.elim (impossible (Or.inl rfl))

/-- The first unsent byte cannot have been acknowledged. Coverage therefore
finds a live owner for it even after arbitrary partial acknowledgements. -/
theorem next_byte_retained {state : State} {reference : Stream}
    (rep : Represents state reference) (bounded : StreamBounded reference)
    (live : ¬ SendReset reference.send) (waiting : reference.emitted < reference.sendBytes.length) :
    ∃ entry ∈ state.entries, entry.offset.toNat ≤ reference.emitted ∧
      reference.emitted < entry.offset.toNat + entry.span.bytes.length := by
  apply rep.retained live _ waiting
  intro ack
  have sent := bounded.acknowledgedSent _ ack
  have earlier := bounded.sentEmitted _ sent
  omega

theorem transmit_represents {state : State} {reference next : Stream}
    {offset : Nat} {bytes : List UInt8} {fin : Bool} {effects : List Effect}
    (rep : Represents state reference)
    (step : StreamStep reference (.transmit (.stream reference.id offset bytes fin)) effects next) :
    Represents state next := by
  cases step with
  | transmit content empty unacknowledged unacknowledgedFin permission credit final range finished resend phase =>
    refine ⟨rep.next, rep.content, rep.acknowledgements, ?_⟩
    intro _ i inside notAck
    apply rep.retained ?_ i inside notAck
    rcases permission with ready | sending | sent
    all_goals simp [SendReset, *]

/-- Every first-unsent byte is backed by a live owner. Positive packet and
peer room therefore produces a concrete payload with its original bytes. -/
theorem next_piece {state : State} {reference : Stream} (rep : Represents state reference)
    (bounded : StreamBounded reference) (live : ¬ SendReset reference.send)
    (cursor budget streamLimit connectionRoom : UInt64)
    (position : cursor.toNat = reference.emitted) (peer : streamLimit.toNat = reference.peerLimit)
    (waiting : reference.emitted < reference.sendBytes.length)
    (packet : 0 < budget.toNat) (stream : reference.emitted < reference.peerLimit)
    (connection : 0 < connectionRoom.toNat) :
    ∃ entry ∈ state.entries, ∃ piece,
      newPiece entry cursor budget streamLimit connectionRoom = some piece ∧
      Content reference reference.emitted piece.bytes ∧ 0 < piece.bytes.length := by
  obtain ⟨entry, member, lower, upper⟩ := next_byte_retained rep bounded live waiting
  obtain ⟨piece, selected⟩ := newPiece_progress entry cursor budget streamLimit connectionRoom
    (by simpa only [position] using And.intro lower upper) packet
    (by simpa only [position, peer] using stream) connection
  exact ⟨entry, member, piece, selected,
    by simpa only [position] using newPiece_content (rep.content entry member) selected,
    (newPiece_bounds selected).1⟩

/-- A selected new payload takes an actual protocol stream transition.
Connection scheduling must still apply its connection-wide credit and
priority gates in MachineStep.stream. -/
theorem selected_stream_step {state : State} {reference : Stream}
    (rep : Represents state reference) (bounded : StreamBounded reference)
    (safe : StreamSafe reference) (live : reference.send = .ready ∨ reference.send = .send)
    {entry : Entry} (member : entry ∈ state.entries)
    {cursor budget streamLimit connectionRoom : UInt64} {piece : Range}
    (position : cursor.toNat = reference.emitted) (peer : streamLimit.toNat = reference.peerLimit)
    (selected : newPiece entry cursor budget streamLimit connectionRoom = some piece) :
    ∃ next, StreamStep reference (.transmit (.stream reference.id reference.emitted piece.bytes false))
      [.wire (.stream reference.id reference.emitted piece.bytes false)] next ∧
      Represents state next := by
  have content : Content reference reference.emitted piece.bytes :=
    position ▸ newPiece_content (rep.content entry member) selected
  have bounds := newPiece_bounds selected
  have credit : reference.emitted + piece.bytes.length ≤ reference.peerLimit := by
    simpa only [position, peer] using bounds.2.2.1
  have notReset : ¬ SendReset reference.send := by rcases live with h | h <;> simp [SendReset, h]
  have notSent : reference.send ≠ .dataSent := by rcases live with h | h <;> simp [h]
  have witness : ∃ next, StreamStep reference
      (.transmit (.stream reference.id reference.emitted piece.bytes false))
      [.wire (.stream reference.id reference.emitted piece.bytes false)] next := by
    refine ⟨_, StreamStep.transmit (next := .send) content ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro _; exact Nat.le_refl _
    · intro i lower upper ack
      have sent := bounded.acknowledgedSent i ack
      have before := bounded.sentEmitted i sent
      omega
    · intro impossible; cases impossible
    · rcases live with ready | sending
      · exact Or.inl ready
      · exact Or.inr (Or.inl sending)
    · exact ⟨credit, lt_of_le_of_lt content.1 bounded.sendBound.2⟩
    · intro impossible; cases impossible
    · intro size final
      rw [safe.finalLength notReset size final]
      exact content.1
    · intro impossible; cases impossible
    · intro impossible; exact False.elim (notSent impossible)
    · simp only [notSent, ite_false, Bool.false_eq_true]
      exact SendStep.data live
  obtain ⟨next, step⟩ := witness
  exact ⟨next, step, transmit_represents rep step⟩

#print axioms transmit_represents
#print axioms next_piece
#print axioms selected_stream_step

#print axioms write_represents
#print axioms acknowledge_represents
#print axioms abandon_represents
#print axioms next_byte_retained

end QuicStreamSpec.Storage

