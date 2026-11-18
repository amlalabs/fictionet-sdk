import QuicStreamsStorage

/-!
The live send store represents the reference history without retaining it.
Every byte still owed has an owner, every owned byte has its original
content and offset, and bitmap bits exactly reflect reference ACKs. The
store's entries are exactly the reference's owners (`sendOwners`), so its
admission is `StreamStep.write`'s `WriteRoom` (`write_exact`).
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
  owners : state.entries.map (fun e => (e.offset.toNat, e.span.footprint)) = sendOwners reference
  writable : (reference.send = .ready ∨ reference.send = .send) → reference.sendFinal = none →
    state.sealed = false ∧ state.exhausted = false

/-- The store's footprints are the reference's live owners'. -/
theorem Represents.owned_footprints {state : State} {reference : Stream} (rep : Represents state reference) :
    footprints state = sendFootprints reference := by
  unfold footprints sendFootprints
  rw [← rep.owners, List.map_map]
  rfl

theorem Entry.AckExact.sound {entry : Entry} {reference : Stream}
    (agrees : entry.AckExact reference)
    (size : entry.acknowledged.length = entry.span.bytes.length) : entry.AckSound reference := by
  intro i marked
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp marked
  exact (agrees i (by omega)).mp marked

theorem initial_represents (reference : Stream) (empty : reference.sendBytes = [])
    (writes : reference.writes = []) :
    Represents {} reference := by
  refine ⟨by simp [empty], ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro _ i inside _
    simp [empty] at inside
  · unfold sendOwners
    split <;> simp [writes, ownedFrom]
  · intro _ _
    exact ⟨rfl, rfl⟩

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
    (taken : write c state span = some next) (limits : reference.sendLimits = c)
    (cover : writesSize reference.writes = reference.sendBytes.length) :
    Represents next
      { reference with sendBytes := reference.sendBytes ++ span.bytes, writes := reference.writes ++ [span.footprint], writeBlockedNotified := false } := by
  obtain ⟨stepRef, offset, entries⟩ :=
    write_refines taken rep.next live unsealed limits rep.owned_footprints
  have notAckNext : ∀ i, state.next.toNat ≤ i → ¬ reference.acknowledged i := by
    intro i lo ack
    have sent := bounded.acknowledgedSent _ ack
    have high := bounded.sentEmitted _ sent
    have prefixBound := bounded.emittedBelow
    rw [rep.next] at lo
    omega
  have positive : 0 < span.bytes.length := by
    cases stepRef with
    | write _ _ _ room => exact room.1.1
  have flags : state.sealed = false ∧ state.exhausted = false := rep.writable live unsealed
  have nextFlags : next.sealed = state.sealed ∧ next.exhausted = state.exhausted := by
    unfold write at taken
    split at taken
    · contradiction
    · cases offered : ByteStream.Ownership.offer c (footprints state) span.footprint with
      | none => simp [offered] at taken
      | some list =>
        simp only [offered] at taken
        split at taken
        · cases taken; exact ⟨rfl, rfl⟩
        · contradiction
  refine ⟨offset, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [entries, List.map_append, rep.owners]
    have notReset : ¬ SendReset reference.send := by
      rcases live with h | h <;> simp [SendReset, h]
    unfold sendOwners
    simp only [notReset, ite_false]
    rw [ownedFrom_append, cover]
    have owed : Owed { reference with sendBytes := reference.sendBytes ++ span.bytes, writes := reference.writes ++ [span.footprint], writeBlockedNotified := false }
        reference.sendBytes.length span.footprint :=
      ⟨reference.sendBytes.length, by omega, by simp [ByteStream.Transfer.Range.footprint]; omega,
        notAckNext _ (by rw [rep.next])⟩
    simp only [Nat.zero_add]
    split
    · congr 1
      · exact ownedFrom_congr (s := reference) (t := { reference with sendBytes := reference.sendBytes ++ span.bytes, writes := reference.writes ++ [span.footprint], writeBlockedNotified := false }) rfl 0 _
      · simp [rep.next, ByteStream.Transfer.Range.footprint]
    · rename_i no
      exact absurd (by simpa using owed) no
  · intro _ _
    rw [nextFlags.1, nextFlags.2]
    exact flags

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

open scoped Classical in
/-- An entry is retired by a recovery report exactly when its write stops
being owed. -/
theorem retired_iff_owed {entry : Entry} {reference : Stream} {offset : Nat}
    {bytes : List UInt8} {fin : Bool} (agrees : entry.AckExact reference)
    (sizeEq : entry.acknowledged.length = entry.span.bytes.length)
    (sent : ∀ i, offset ≤ i → i < offset + bytes.length → reference.sent i) :
    acknowledgeEntry offset (offset + bytes.length) entry = none ↔
      ¬ Owed (acknowledgeStream reference offset bytes fin) entry.offset.toNat entry.span.footprint := by
  constructor
  · intro retired
    rintro ⟨i, lo, hi, notAck⟩
    have index : i - entry.offset.toNat < entry.acknowledged.length := by
      simp [ByteStream.Transfer.Range.footprint] at hi
      omega
    have present := List.getElem?_eq_getElem index
    have covered := retired_acknowledged present retired
    have same : entry.offset.toNat + (i - entry.offset.toNat) = i := by omega
    apply notAck
    simp only [acknowledgeStream, ite_eq_left sent]
    rcases covered with old | current
    · left
      have := (agrees (i - entry.offset.toNat) (by omega)).mp (by rw [present, old])
      rwa [same] at this
    · right; rw [same] at current; exact current
  · intro notOwed
    apply acknowledged_retires
    intro i old present
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp present
    have acked : (acknowledgeStream reference offset bytes fin).acknowledged (entry.offset.toNat + i) := by
      by_contra no
      exact notOwed ⟨entry.offset.toNat + i, by omega,
        by simp [ByteStream.Transfer.Range.footprint]; omega, no⟩
    simp only [acknowledgeStream, ite_eq_left sent] at acked
    rcases acked with prior | current
    · left
      have := (agrees i (by omega)).mpr prior
      rw [present] at this
      exact Option.some.inj this
    · exact .inr current

open scoped Classical in
/-- The store's owners after a recovery report are the reference's. -/
theorem acknowledge_owners {c : ByteStream.Ownership.Limits} {state : State}
    {reference : Stream} (rep : Represents state reference) (valid : Valid c state)
    (offset length : UInt64) (bytes : List UInt8) (fin : Bool)
    (size : length.toNat = bytes.length)
    (sent : ∀ i, offset.toNat ≤ i → i < offset.toNat + bytes.length → reference.sent i)
    (cover : writesSize reference.writes = reference.sendBytes.length) :
    (acknowledge state offset length).entries.map (fun e => (e.offset.toNat, e.span.footprint)) =
      sendOwners (acknowledgeStream reference offset.toNat bytes fin) := by
  let after := acknowledgeStream reference offset.toNat bytes fin
  have mono : ∀ i, reference.acknowledged i → after.acknowledged i :=
    fun i old => acknowledge_retains_old old
  have fields := acknowledgeStream_fields reference offset.toNat bytes fin
  have writesSame : after.writes = reference.writes := fields.1
  -- The store side: filtering the entries by "still owed".
  have storeSide : (acknowledge state offset length).entries.map
      (fun e => (e.offset.toNat, e.span.footprint)) =
      (state.entries.map (fun e => (e.offset.toNat, e.span.footprint))).filter
        (fun p => decide (Owed after p.1 p.2)) := by
    simp only [acknowledge, size]
    have each : ∀ e ∈ state.entries,
        (acknowledgeEntry offset.toNat (offset.toNat + bytes.length) e = none ↔
          ¬ Owed after e.offset.toNat e.span.footprint) ∧
        ∀ e', acknowledgeEntry offset.toNat (offset.toNat + bytes.length) e = some e' →
          (e'.offset.toNat, e'.span.footprint) = (e.offset.toNat, e.span.footprint) := by
      intro e member
      refine ⟨retired_iff_owed (rep.acknowledgements e member) (valid.2.2.1 e member).1 sent, ?_⟩
      intro e' kept
      have same := footprint_acknowledgeEntry kept
      rw [same.1, same.2.1]
    clear rep
    generalize state.entries = es at each ⊢
    induction es with
    | nil => rfl
    | cons e rest ih =>
      have here := each e (by simp)
      have tail := ih (fun x mem => each x (List.mem_cons_of_mem _ mem))
      simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
      cases kept : acknowledgeEntry offset.toNat (offset.toNat + bytes.length) e with
      | none =>
        have notOwed := here.1.mp kept
        simp [notOwed, tail]
      | some e' =>
        have owed : Owed after e.offset.toNat e.span.footprint := by
          by_contra no
          rw [← here.1] at no
          rw [no] at kept
          cases kept
        simp [owed, here.2 e' kept, tail]
  rw [storeSide, rep.owners]
  by_cases reset : SendReset reference.send
  · -- A reset store holds nothing; the reference holds nothing either, also
    -- after Reset Sent moves to Data Recvd, since every byte is acknowledged.
    have empty : sendOwners reference = [] := by unfold sendOwners; simp [reset]
    rw [empty]
    show [] = sendOwners after
    unfold sendOwners
    split
    · rfl
    · rename_i notReset
      refine (ownedFrom_none _ _ _ ?_).symm
      intro i _ hi
      rw [writesSame, cover] at hi
      have moved : after.send ≠ reference.send := fun e => notReset (e ▸ reset)
      exact acknowledgeStream_moved moved i (by simpa using hi)
  · have liveAfter : ¬ SendReset after.send := by
      rcases fields.2.2.2 with same | moved
      · show ¬ SendReset (acknowledgeStream reference offset.toNat bytes fin).send
        rw [same]; exact reset
      · show ¬ SendReset (acknowledgeStream reference offset.toNat bytes fin).send
        rw [moved]; simp [SendReset]
    rw [sendOwners_live reset, sendOwners_live liveAfter, writesSame, ownedFrom_filter mono]

/-- The store and reference take the same recovery report. The UInt64
length is tied to the actual acknowledged frame's payload length. -/
theorem acknowledge_represents {c : ByteStream.Ownership.Limits} {state : State}
    {reference : Stream} (rep : Represents state reference) (valid : Valid c state)
    (offset length : UInt64) (bytes : List UInt8) (fin : Bool)
    (size : length.toNat = bytes.length)
    (sent : ∀ i, offset.toNat ≤ i → i < offset.toNat + bytes.length → reference.sent i)
    (cover : writesSize reference.writes = reference.sendBytes.length) :
    Represents (acknowledge state offset length)
      (acknowledgeStream reference offset.toNat bytes fin) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact acknowledge_owners rep valid offset length bytes fin size sent cover
  · intro live final
    have fields := acknowledgeStream_fields reference offset.toNat bytes fin
    have before : reference.send = .ready ∨ reference.send = .send := by
      rcases fields.2.2.2 with same | moved
      · rwa [same] at live
      · rw [moved] at live; rcases live with h | h <;> cases h
    have finalBefore : reference.sendFinal = none := by rw [← fields.2.2.1]; exact final
    exact rep.writable before finalBefore

theorem finish_represents {state : State} {reference : Stream} (rep : Represents state reference) :
    Represents (finish state) { reference with sendFinal := some reference.sendBytes.length } :=
  ⟨rep.next, rep.content, rep.acknowledgements, rep.retained,
    by refine rep.owners.trans ?_; symm; apply sendOwners_congr <;> rfl,
    fun _ final => by simp at final⟩

theorem abandon_represents {state : State} {reference : Stream} (rep : Represents state reference)
    (error : Nat) : Represents (abandon state) (resetSend reference error) := by
  refine ⟨rep.next, ?_, ?_, ?_, ?_, ?_⟩
  · simp [abandon]
  · simp [abandon]
  · intro impossible
    exact False.elim (impossible (Or.inl rfl))
  · simp [abandon, sendOwners, resetSend, SendReset]
  · intro live
    rcases live with h | h <;> simp [resetSend] at h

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
    rename_i nextState
    have oldLive : ¬ SendReset reference.send := by
      rcases permission with ready | sending | sent
      all_goals simp [SendReset, *]
    have newLive : ¬ SendReset nextState := by
      split at phase
      · rw [phase]; simp [SendReset]
      · cases fin <;> simp only [Bool.false_eq_true, ite_false, ite_true] at phase <;>
          (generalize reference.send = current at phase; cases phase; simp [SendReset])
    refine ⟨rep.next, rep.content, rep.acknowledgements, ?_, ?_, ?_⟩
    · intro _ i inside notAck
      exact rep.retained oldLive i inside notAck
    · rw [rep.owners]
      unfold sendOwners
      simp only [oldLive, newLive, ite_false]
      apply ownedFrom_congr
      rfl
    · intro live final
      apply rep.writable _ final
      split at phase
      · rw [phase] at live; rcases live with h | h <;> cases h
      · rename_i notSent
        rcases permission with ready | sending | sent
        · exact .inl ready
        · exact .inr sending
        · exact absurd sent notSent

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

/-- RFC 9000 section 21.7: the store takes a write exactly when the reference
does: below the 2^62 offset ceiling and with `WriteRoom` over the reference's
live owners. Neither side truncates, merges or partly accepts. -/
theorem write_exact {c : ByteStream.Ownership.Limits} {state : State} {reference : Stream}
    {span : Range} (rep : Represents state reference) (limits : reference.sendLimits = c)
    (live : reference.send = .ready ∨ reference.send = .send) (open_ : reference.sendFinal = none) :
    (∃ next, write c state span = some next) ↔
      reference.sendBytes.length + span.bytes.length < bound ∧ WriteRoom reference span.footprint := by
  have flags := rep.writable live open_
  have fp := rep.owned_footprints
  constructor
  · rintro ⟨next, taken⟩
    obtain ⟨step, -, -⟩ := write_refines taken rep.next live open_ limits fp
    cases step with
    | write _ _ range room => exact ⟨range, room⟩
  · rintro ⟨range, room⟩
    have offered : ByteStream.Ownership.offer c (footprints state) span.footprint =
        some (footprints state ++ [span.footprint]) := by
      rw [fp, ← limits]
      unfold WriteRoom at room
      simp [ByteStream.Ownership.offer, room.1, room.2.1, room.2.2]
    have below : state.next.toNat + span.bytes.length < bound := by rw [rep.next]; exact range
    unfold write
    simp only [flags.1, flags.2, Bool.false_eq_true, or_self, ite_false, offered, below, ite_true]
    exact ⟨_, rfl⟩

#print axioms write_exact
#print axioms transmit_represents
#print axioms next_piece
#print axioms selected_stream_step

#print axioms write_represents
#print axioms acknowledge_represents
#print axioms abandon_represents
#print axioms next_byte_retained

end QuicStreamSpec.Storage

