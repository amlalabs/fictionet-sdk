import QuicStreamsStorageRefinement

/-!
Recovery identifies sent ranges that need repair. Selection clips those
ranges at an acknowledged byte and at the packet budget. Already charged
offsets do not require fresh stream or connection credit.
-/

namespace QuicStreamSpec.Storage

def unacknowledgedPrefix : List Bool → Nat
  | false :: rest => 1 + unacknowledgedPrefix rest
  | _ => 0

theorem unacknowledgedPrefix_le (bits : List Bool) :
    unacknowledgedPrefix bits ≤ bits.length := by
  induction bits with
  | nil => simp [unacknowledgedPrefix]
  | cons bit rest ih => cases bit <;> simp [unacknowledgedPrefix]; omega

theorem unacknowledgedPrefix_get {bits : List Bool} {i : Nat}
    (inside : i < unacknowledgedPrefix bits) : bits[i]? = some false := by
  induction bits generalizing i with
  | nil => simp [unacknowledgedPrefix] at inside
  | cons bit rest ih =>
    cases bit with
    | true => simp [unacknowledgedPrefix] at inside
    | false =>
      cases i with
      | zero => rfl
      | succ i =>
        exact ih (by simp only [unacknowledgedPrefix] at inside; omega)

theorem unacknowledgedPrefix_positive {bits : List Bool}
    (first : bits[0]? = some false) : 0 < unacknowledgedPrefix bits := by
  cases bits with
  | nil => cases first
  | cons bit rest => cases first; simp [unacknowledgedPrefix]

/-- cursor and endOffset name a recovery range that was actually sent.
The recovery proof, rather than a peer-supplied frame, justifies that fact.
The selector never consults remaining connection credit. -/
def retryPiece (entry : Entry) (cursor budget endOffset : UInt64) : Option Range :=
  match newPiece entry cursor budget endOffset budget with
  | none => none
  | some available =>
    let count := min available.bytes.length
      (unacknowledgedPrefix (entry.acknowledged.drop (cursor.toNat - entry.offset.toNat)))
    if count = 0 then none
    else some ⟨available.bytes.take count, available.backing⟩

theorem retryPiece_shape {entry : Entry} {cursor budget endOffset : UInt64} {piece : Range}
    (selected : retryPiece entry cursor budget endOffset = some piece) :
    ∃ available, newPiece entry cursor budget endOffset budget = some available ∧
      piece.bytes = available.bytes.take
        (min available.bytes.length
          (unacknowledgedPrefix (entry.acknowledged.drop (cursor.toNat - entry.offset.toNat)))) ∧
      piece.backing = available.backing ∧ 0 < piece.bytes.length := by
  unfold retryPiece at selected
  cases found : newPiece entry cursor budget endOffset budget with
  | none => simp [found] at selected
  | some available =>
    simp only [found] at selected
    split at selected
    · contradiction
    · rename_i nonzero
      cases selected
      refine ⟨available, rfl, rfl, rfl, ?_⟩
      simp only [List.length_take]
      omega

theorem retryPiece_bounds {entry : Entry} {cursor budget endOffset : UInt64} {piece : Range}
    (selected : retryPiece entry cursor budget endOffset = some piece) :
    0 < piece.bytes.length ∧ piece.bytes.length ≤ budget.toNat ∧
      cursor.toNat + piece.bytes.length ≤ endOffset.toNat ∧
      piece.backing = entry.span.backing ∧ entry.offset.toNat ≤ cursor.toNat ∧
      cursor.toNat + piece.bytes.length ≤ entry.offset.toNat + entry.span.bytes.length := by
  obtain ⟨available, found, bytes, backing, positive⟩ := retryPiece_shape selected
  have bounds := newPiece_bounds found
  have smaller : piece.bytes.length ≤ available.bytes.length := by
    rw [bytes]; simp only [List.length_take]; omega
  exact ⟨positive, smaller.trans bounds.2.1, by omega,
    backing.trans bounds.2.2.2.2.1, bounds.2.2.2.2.2.1, by omega⟩

theorem retryPiece_unacknowledged {entry : Entry} {cursor budget endOffset : UInt64} {piece : Range}
    (selected : retryPiece entry cursor budget endOffset = some piece) :
    ∀ i, i < piece.bytes.length →
      entry.acknowledged[cursor.toNat - entry.offset.toNat + i]? = some false := by
  obtain ⟨available, _, bytes, _, _⟩ := retryPiece_shape selected
  intro i inside
  rw [bytes] at inside
  simp only [List.length_take] at inside
  have found := unacknowledgedPrefix_get (bits :=
    entry.acknowledged.drop (cursor.toNat - entry.offset.toNat)) (i := i) (by omega)
  simpa only [List.getElem?_drop] using found

theorem retryPiece_content {entry : Entry} {reference : Stream}
    (content : Content reference entry.offset.toNat entry.span.bytes)
    {cursor budget endOffset : UInt64} {piece : Range}
    (selected : retryPiece entry cursor budget endOffset = some piece) :
    Content reference cursor.toNat piece.bytes := by
  obtain ⟨available, found, bytes, _, _⟩ := retryPiece_shape selected
  have original := newPiece_content content found
  constructor
  · have limit := original.1
    rw [bytes]
    simp only [List.length_take]
    omega
  · intro i byte present
    rw [bytes] at present
    have index := (List.getElem?_eq_some_iff.mp present).choose
    simp only [List.length_take] at index
    rw [List.getElem?_take_of_lt (by omega)] at present
    exact original.2 i byte present

theorem retryPiece_progress (entry : Entry) (cursor budget endOffset : UInt64)
    (inside : entry.offset.toNat ≤ cursor.toNat ∧
      cursor.toNat < entry.offset.toNat + entry.span.bytes.length)
    (packet : 0 < budget.toNat) (remaining : cursor.toNat < endOffset.toNat)
    (unacknowledged : entry.acknowledged[cursor.toNat - entry.offset.toNat]? = some false) :
    ∃ piece, retryPiece entry cursor budget endOffset = some piece := by
  obtain ⟨available, found⟩ := newPiece_progress entry cursor budget endOffset budget
    inside packet remaining packet
  have positive := (newPiece_bounds found).1
  have first : (entry.acknowledged.drop (cursor.toNat - entry.offset.toNat))[0]? = some false := by
    simpa only [List.getElem?_drop, Nat.add_zero] using unacknowledged
  have run := unacknowledgedPrefix_positive first
  unfold retryPiece
  simp only [found]
  rw [ite_eq_right (by omega : ¬ min available.bytes.length
    (unacknowledgedPrefix (entry.acknowledged.drop (cursor.toNat - entry.offset.toNat))) = 0)]
  exact ⟨_, rfl⟩

#print axioms retryPiece_bounds
#print axioms retryPiece_unacknowledged
#print axioms retryPiece_content
#print axioms retryPiece_progress

/-- Recovery cannot need an unacknowledged byte whose owner was retired. -/
theorem repair_owner {c : ByteStream.Ownership.Limits} {state : State} {reference : Stream}
    (rep : Represents state reference) (valid : Valid c state) (bounded : StreamBounded reference)
    (live : ¬ SendReset reference.send) (cursor : UInt64)
    (sent : reference.sent cursor.toNat) (unacknowledged : ¬ reference.acknowledged cursor.toNat) :
    ∃ entry ∈ state.entries,
      entry.offset.toNat ≤ cursor.toNat ∧
      cursor.toNat < entry.offset.toNat + entry.span.bytes.length ∧
      entry.acknowledged[cursor.toNat - entry.offset.toNat]? = some false := by
  have inside := lt_of_lt_of_le (bounded.sentEmitted _ sent) bounded.emittedBelow
  obtain ⟨entry, member, lower, upper⟩ := rep.retained live _ inside unacknowledged
  refine ⟨entry, member, lower, upper, ?_⟩
  have index : cursor.toNat - entry.offset.toNat < entry.span.bytes.length := by omega
  have exactBits := rep.acknowledgements entry member _ index
  have position : entry.offset.toNat + (cursor.toNat - entry.offset.toNat) = cursor.toNat := by omega
  rw [position] at exactBits
  have size := (valid.2.2.1 entry member).1
  have bitIndex : cursor.toNat - entry.offset.toNat < entry.acknowledged.length := by omega
  have present := List.getElem?_eq_getElem bitIndex
  cases bit : entry.acknowledged[cursor.toNat - entry.offset.toNat] with
  | false => simpa only [bit] using present
  | true =>
    have marked : entry.acknowledged[cursor.toNat - entry.offset.toNat]? = some true := by
      simpa only [bit] using present
    exact False.elim (unacknowledged (exactBits.mp marked))

/-- A nonempty repair uses original bytes and only unacknowledged sent
offsets. FIN is handled separately, since it has no payload owner. -/
theorem selected_retry_stream_step {state : State} {reference : Stream}
    (rep : Represents state reference) (bounded : StreamBounded reference)
    (safe : StreamSafe reference)
    (live : reference.send = .ready ∨ reference.send = .send ∨ reference.send = .dataSent)
    {entry : Entry} (member : entry ∈ state.entries)
    {cursor budget endOffset : UInt64} {piece : Range}
    (selected : retryPiece entry cursor budget endOffset = some piece)
    (sent : ∀ i, cursor.toNat ≤ i → i < endOffset.toNat → reference.sent i) :
    ∃ next, StreamStep reference (.transmit (.stream reference.id cursor.toNat piece.bytes false))
      [.wire (.stream reference.id cursor.toNat piece.bytes false)] next ∧
      Represents state next ∧ next.emitted = reference.emitted ∧ charge next = charge reference := by
  have bounds := retryPiece_bounds selected
  have content := retryPiece_content (rep.content entry member) selected
  have allSent : ∀ i, cursor.toNat ≤ i → i < cursor.toNat + piece.bytes.length → reference.sent i := by
    intro i lower upper
    exact sent i lower (lt_of_lt_of_le upper bounds.2.2.1)
  have lastSent := allSent (cursor.toNat + piece.bytes.length - 1) (by omega) (by omega)
  have before := bounded.sentEmitted _ lastSent
  have endBound : cursor.toNat + piece.bytes.length ≤ reference.emitted := by omega
  have notReset : ¬ SendReset reference.send := by
    rcases live with h | h | h <;> simp [SendReset, h]
  have unacknowledged : ∀ i, cursor.toNat ≤ i → i < cursor.toNat + piece.bytes.length →
      ¬ reference.acknowledged i := by
    intro i lower upper ack
    have inside : i - cursor.toNat < piece.bytes.length := by omega
    have bit := retryPiece_unacknowledged selected _ inside
    have entryIndex : i - entry.offset.toNat < entry.span.bytes.length := by omega
    have position : entry.offset.toNat + (i - entry.offset.toNat) = i := by omega
    have marked := (rep.acknowledgements entry member _ entryIndex).mpr (by simpa only [position] using ack)
    have index : cursor.toNat - entry.offset.toNat + (i - cursor.toNat) = i - entry.offset.toNat := by omega
    rw [index, marked] at bit
    cases bit
  have witness : ∃ next, StreamStep reference
      (.transmit (.stream reference.id cursor.toNat piece.bytes false))
      [.wire (.stream reference.id cursor.toNat piece.bytes false)] next := by
    refine ⟨_, StreamStep.transmit
      (next := if reference.send = .dataSent then .dataSent else .send)
      content ?_ unacknowledged ?_ live ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro empty; have positive := bounds.1; simp [empty] at positive
    · intro impossible; cases impossible
    · exact ⟨endBound.trans bounded.sendBound.1,
        lt_of_le_of_lt content.1 bounded.sendBound.2⟩
    · intro impossible; cases impossible
    · intro size final
      rw [safe.finalLength notReset size final]
      exact content.1
    · intro impossible; cases impossible
    · intro _
      exact allSent
    · split
      · rfl
      · rename_i unfinished
        simp only [Bool.false_eq_true, ite_false]
        exact SendStep.data (live.elim Or.inl (fun h => h.elim Or.inr (fun h => False.elim (unfinished h))))
  obtain ⟨next, transition⟩ := witness
  refine ⟨next, transition, transmit_represents rep transition, ?_⟩
  cases transition with
  | transmit _ _ _ _ _ _ _ _ _ _ phase =>
    have emittedSame := Nat.max_eq_left endBound
    refine ⟨emittedSame, ?_⟩
    by_cases finished : reference.send = .dataSent
    · simp only [finished, ite_true] at phase
      simp [charge, SendReset, phase, finished, emittedSame]
    · simp only [finished, ite_false, Bool.false_eq_true] at phase
      have target : ∀ a b, SendStep a .data b → b = .send := by
        intro a b step
        cases step
        rfl
      have nextPhase := target _ _ phase
      simp only [charge, notReset, ite_false]
      simp [SendReset, emittedSame, nextPhase]

/-- No new byte is introduced, so neither connection credit nor the
priority rule for new data can block an otherwise valid retransmission. -/
theorem retry_connection_step {m : Machine} {reference next : Stream}
    {offset : Nat} {bytes : List UInt8} {fin : Bool}
    (connection : m.closed = false) (member : m.streams reference.id = some reference)
    (transition : StreamStep reference (.transmit (.stream reference.id offset bytes fin))
      [.wire (.stream reference.id offset bytes fin)] next)
    (sent : ∀ i, offset ≤ i → i < offset + bytes.length → reference.sent i)
    (sameEmitted : next.emitted = reference.emitted) (sameCharge : charge next = charge reference)
    (sentLimit : emitted m ≤ m.peerMaxData) (chargeLimit : claimed m ≤ m.peerMaxData) :
    MachineStep m (.transmit (.stream reference.id offset bytes fin))
      [.wire (.stream reference.id offset bytes fin)] (replace m reference.id next) ∧
      emitted (replace m reference.id next) = emitted m ∧
      claimed (replace m reference.id next) = claimed m := by
  have emittedSame : emitted (replace m reference.id next) = emitted m :=
    total_replace_same member sameEmitted
  have chargeSame : claimed (replace m reference.id next) = claimed m :=
    total_replace_same member sameCharge
  refine ⟨.stream connection member transition ?_ ?_ ?_, emittedSame, chargeSame⟩
  · intro start data fin equal fresh
    cases equal
    obtain ⟨i, lower, upper, notSent⟩ := fresh
    exact False.elim (notSent (sent i lower upper))
  · simpa only [emittedSame] using sentLimit
  · simpa only [chargeSame] using chargeLimit

#print axioms repair_owner
#print axioms selected_retry_stream_step
#print axioms retry_connection_step

/-- A full connection window cannot prevent repairing previously sent
information. Recovery supplies an actual sent interval and an unacknowledged
cursor within it; storage supplies its original owner and packet-sized cut. -/
theorem repair_connection {c : ByteStream.Ownership.Limits} {state : State}
    {m : Machine} {reference : Stream}
    (rep : Represents state reference) (valid : Valid c state)
    (bounded : StreamBounded reference) (flow : FlowControl m)
    (connection : m.closed = false) (member : m.streams reference.id = some reference)
    (live : reference.send = .ready ∨ reference.send = .send ∨ reference.send = .dataSent)
    (cursor budget endOffset : UInt64)
    (packet : 0 < budget.toNat) (remaining : cursor.toNat < endOffset.toNat)
    (sent : ∀ i, cursor.toNat ≤ i → i < endOffset.toNat → reference.sent i)
    (unacknowledged : ¬ reference.acknowledged cursor.toNat) :
    ∃ entry ∈ state.entries, ∃ piece next,
      retryPiece entry cursor budget endOffset = some piece ∧
      MachineStep m (.transmit (.stream reference.id cursor.toNat piece.bytes false))
        [.wire (.stream reference.id cursor.toNat piece.bytes false)] (replace m reference.id next) ∧
      Represents state next ∧ emitted (replace m reference.id next) = emitted m ∧
      claimed (replace m reference.id next) = claimed m := by
  have notReset : ¬ SendReset reference.send := by
    rcases live with h | h | h <;> simp [SendReset, h]
  obtain ⟨entry, retained, lower, upper, bit⟩ :=
    repair_owner rep valid bounded notReset cursor (sent _ (Nat.le_refl _) remaining) unacknowledged
  obtain ⟨piece, selected⟩ := retryPiece_progress entry cursor budget endOffset
    ⟨lower, upper⟩ packet remaining bit
  obtain ⟨next, step, represents, sameEmitted, sameCharge⟩ :=
    selected_retry_stream_step rep bounded (flow.streams _ _ member) live retained selected sent
  have bound := (retryPiece_bounds selected).2.2.1
  have taken := retry_connection_step connection member step
    (fun i lower upper => sent i lower (lt_of_lt_of_le upper bound))
    sameEmitted sameCharge flow.emittedLimit flow.claimedLimit
  exact ⟨entry, retained, piece, next, selected, taken.1, represents, taken.2⟩

/-- FIN still needs repair after the last data owner has been acknowledged
and reclaimed. Its final offset is already charged; no payload buffer or
new flow credit is needed. -/
theorem repair_fin {state : State} {m : Machine} {reference : Stream}
    (rep : Represents state reference) (flow : FlowControl m)
    (connection : m.closed = false) (member : m.streams reference.id = some reference)
    (finished : reference.send = .dataSent) (unacknowledged : reference.finAcknowledged = false) :
    ∃ next, MachineStep m (.transmit (.stream reference.id reference.sendBytes.length [] true))
      [.wire (.stream reference.id reference.sendBytes.length [] true)] (replace m reference.id next) ∧
      Represents state next ∧ emitted (replace m reference.id next) = emitted m ∧
      claimed (replace m reference.id next) = claimed m := by
  have safe := flow.streams _ _ member
  have final := safe.dataSentFinal finished
  have offset : reference.sendBytes.length = reference.emitted := by
    have earlier := safe.emittedBelow
    by_cases empty : reference.sendBytes.length = 0
    · omega
    · have sent := final.2 (reference.sendBytes.length - 1) (by omega)
      have earlier := safe.sentEmitted _ sent
      omega
  have witness : ∃ next, StreamStep reference
      (.transmit (.stream reference.id reference.sendBytes.length [] true))
      [.wire (.stream reference.id reference.sendBytes.length [] true)] next := by
    refine ⟨_, StreamStep.transmit (next := .dataSent) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact ⟨by simp, by simp⟩
    · intro _; omega
    · intro i lower upper
      simp only [List.length_nil, Nat.add_zero] at upper
      omega
    · intro _; exact unacknowledged
    · exact Or.inr (Or.inr finished)
    · simpa only [List.length_nil, Nat.add_zero, offset] using
        And.intro safe.sendBound.1 (lt_of_le_of_lt safe.emittedBelow safe.sendBound.2)
    · intro _
      simpa only [List.length_nil, Nat.add_zero] using And.intro final.1 (Eq.refl reference.sendBytes.length)
    · intro size known
      rw [final.1] at known
      cases known
      simp
    · intro _ i inside
      exact Or.inl (final.2 i inside)
    · intro _ i lower upper
      simp only [List.length_nil, Nat.add_zero] at upper
      omega
    · simp [finished]
  obtain ⟨next, step⟩ := witness
  have represented := transmit_represents rep step
  have same : next.emitted = reference.emitted ∧ charge next = charge reference := by
    cases step with
    | transmit _ _ _ _ _ _ _ _ _ _ phase =>
      simp only [finished, ite_true] at phase
      simp [charge, SendReset, phase, finished, offset]
  have taken := retry_connection_step connection member step
    (by intro i lower upper; simp only [List.length_nil, Nat.add_zero] at upper; omega)
    same.1 same.2 flow.emittedLimit flow.claimedLimit
  exact ⟨next, taken.1, represented, taken.2⟩

#print axioms repair_connection
#print axioms repair_fin

end QuicStreamSpec.Storage

