import QuicStreamsRetransmission

/-!
Connection-wide accounting for the owned sender. Local admission never
reserves peer credit. A new-data packet consumes its actual payload length;
repair packets consume none, as proved in QuicStreamsRetransmission.
-/

namespace QuicStreamSpec.Storage

open scoped Classical

theorem total_replace_add {m : Machine} {reference next : Stream} {f : Stream → Nat} {delta : Nat}
    (member : m.streams reference.id = some reference) (name : reference.id < bound)
    (increased : f next = f reference + delta) :
    total (replace m reference.id next) f = total m f + delta := by
  have pointwise (i : Nat) :
      (((replace m reference.id next).streams i).map f).getD 0 =
        ((m.streams i).map f).getD 0 + if i = reference.id then delta else 0 := by
    by_cases equal : i = reference.id
    · subst i
      simp [replace, member, increased]
    · simp [replace, Function.update, equal]
  unfold total
  simp_rw [pointwise]
  rw [Finset.sum_add_distrib]
  simp [replace, name, Nat.add_comm, Nat.add_left_comm]

/-- Reset final sizes can charge more than emitted STREAM data, never less. -/
theorem emitted_le_claimed {m : Machine} (flow : FlowControl m) : emitted m ≤ claimed m := by
  have per (s : Stream) (safe : StreamSafe s) : s.emitted ≤ charge s := by
    unfold charge
    split
    · rename_i reset
      obtain ⟨size, final, bound⟩ := safe.resetFinal reset
      simpa only [final, Option.getD_some] using bound
    · exact Nat.le_refl _
  unfold emitted claimed total
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro i _
    cases member : m.streams i with
    | none => simp
    | some s => exact per s (flow.streams _ _ member)
  · obtain ⟨ss, safe, totals⟩ := flow.retired
    rw [totals, totals]
    exact List.sum_le_sum (fun s hs => per s (safe s hs))

/-- A new payload starts exactly at the previous high offset. The stream
transition advances both the emitted offset and its connection charge by
the selected length, regardless of application write boundaries. -/
theorem new_data_charge {reference next : Stream} {bytes : List UInt8}
    (live : reference.send = .ready ∨ reference.send = .send)
    (step : StreamStep reference (.transmit (.stream reference.id reference.emitted bytes false))
      [.wire (.stream reference.id reference.emitted bytes false)] next) :
    next.emitted = reference.emitted + bytes.length ∧
      charge next = charge reference + bytes.length := by
  have unfinished : reference.send ≠ .dataSent := by rcases live with h | h <;> simp [h]
  have notReset : ¬ SendReset reference.send := by rcases live with h | h <;> simp [SendReset, h]
  cases step with
  | transmit _ _ _ _ _ _ _ _ _ _ phase =>
    simp only [unfinished, ite_false, Bool.false_eq_true] at phase
    have target : ∀ a b, SendStep a .data b → b = .send := by
      intro a b step
      cases step
      rfl
    have nextPhase := target _ _ phase
    have emitted := Nat.max_eq_right (Nat.le_add_right reference.emitted bytes.length)
    refine ⟨emitted, ?_⟩
    simp only [charge, notReset, ite_false]
    simp [SendReset, nextPhase]


/-- Sending can remove repair work but cannot manufacture more. -/
theorem transmit_lost_before {reference next : Stream} {offset : Nat}
    {bytes : List UInt8} {fin : Bool}
    (step : StreamStep reference (.transmit (.stream reference.id offset bytes fin))
      [.wire (.stream reference.id offset bytes fin)] next) :
    HasLost next → HasLost reference := by
  cases step
  intro lost
  rcases lost with ⟨i, lost, unacknowledged⟩ | ⟨lostFin, unacknowledgedFin⟩
  · exact Or.inl ⟨i, lost.1, unacknowledged⟩
  · have kept : reference.finLost = true ∧ (!fin) = true := by simpa only [Bool.and_eq_true] using lostFin
    exact Or.inr ⟨kept.1, unacknowledgedFin⟩

/-- A scheduler may start new bytes when its stream has no repair pending
and the application's priority puts it ahead of other streams needing
repair. Ordinary ties give repair precedence. -/
theorem new_data_priority {m : Machine} {reference next : Stream} {bytes : List UInt8}
    (step : StreamStep reference (.transmit (.stream reference.id reference.emitted bytes false))
      [.wire (.stream reference.id reference.emitted bytes false)] next)
    (clear : ¬ HasLost reference)
    (ahead : ∀ id other, m.streams id = some other →
      (other.send = .send ∨ other.send = .dataSent) → HasLost other →
      reference.priority < other.priority) :
    TransmissionPriority m reference next
      (.transmit (.stream reference.id reference.emitted bytes false)) := by
  intro offset data fin equal _
  cases equal
  intro id other found live lost
  by_cases same : id = reference.id
  · subst id
    have equal : next = other := by simpa [replace] using found
    subst other
    exact False.elim (clear (transmit_lost_before step lost))
  · apply ahead id other _ live lost
    simpa [replace, Function.update, same] using found
/-- Packet selection's connection allowance is bounded by actual MAX_DATA
room. The accounting proof discharges both connection gates, including
credit consumed by reset final sizes. The scheduler gives repair precedence
except for a higher application priority. -/
theorem new_data_connection {state : State} {m : Machine} {reference : Stream}
    (rep : Represents state reference) (bounded : StreamBounded reference) (flow : FlowControl m)
    (connection : m.closed = false) (member : m.streams reference.id = some reference)
    (name : reference.id < bound) (live : reference.send = .ready ∨ reference.send = .send)
    (clear : ¬ HasLost reference)
    (ahead : ∀ id other, m.streams id = some other →
      (other.send = .send ∨ other.send = .dataSent) → HasLost other →
      reference.priority < other.priority)
    {entry : Entry} (retained : entry ∈ state.entries)
    {cursor budget streamLimit connectionRoom : UInt64} {piece : Range}
    (position : cursor.toNat = reference.emitted) (peer : streamLimit.toNat = reference.peerLimit)
    (room : connectionRoom.toNat ≤ m.peerMaxData - claimed m)
    (selected : newPiece entry cursor budget streamLimit connectionRoom = some piece) :
    ∃ next,
      Represents state next ∧
      emitted (replace m reference.id next) = emitted m + piece.bytes.length ∧
      claimed (replace m reference.id next) = claimed m + piece.bytes.length ∧
      MachineStep m (.transmit (.stream reference.id reference.emitted piece.bytes false))
          [.wire (.stream reference.id reference.emitted piece.bytes false)]
          (replace m reference.id next) := by
  obtain ⟨next, step, represented⟩ := selected_stream_step rep bounded
    (flow.streams _ _ member) live retained position peer selected
  have charged := new_data_charge live step
  have emittedSum : emitted (replace m reference.id next) = emitted m + piece.bytes.length :=
    total_replace_add member name charged.1
  have chargedSum : claimed (replace m reference.id next) = claimed m + piece.bytes.length :=
    total_replace_add member name charged.2
  have length := (newPiece_bounds selected).2.2.2.1
  have before := flow.claimedLimit
  have ordering := emitted_le_claimed flow
  have after : claimed m + piece.bytes.length ≤ m.peerMaxData := by omega
  refine ⟨next, represented, emittedSum, chargedSum,
    .stream connection member step (new_data_priority step clear ahead) ?_ ?_⟩
  · rw [emittedSum]
    omega
  · rw [chargedSum]
    exact after

#print axioms total_replace_add
#print axioms emitted_le_claimed
#print axioms new_data_charge
#print axioms new_data_connection

/-- Saturating subtraction on machine counters. An exhausted or invalid
counter pair cannot wrap into a large allowance. -/
def remainingCredit (limit used : UInt64) : UInt64 :=
  if used ≤ limit then limit - used else 0

theorem remainingCredit_exact (limit used : UInt64) :
    (remainingCredit limit used).toNat = limit.toNat - used.toNat := by
  unfold remainingCredit
  split
  · rename_i ordered
    exact UInt64.toNat_sub_of_le limit used ordered
  · rename_i reversed
    have greater : limit.toNat < used.toNat := by
      simp only [UInt64.le_iff_toNat_le] at reversed
      omega
    simp only [UInt64.toNat_zero]
    omega

/-- The mathematical offset is converted only under the RFC's exclusive
2^62 bound, well inside the machine counter range. -/
theorem offset_machine {offset : Nat} (bounded : offset < bound) :
    (UInt64.ofNat offset).toNat = offset := by
  apply UInt64.toNat_ofNat_of_lt'
  unfold bound at bounded
  change offset < 18446744073709551616
  omega

/-- An owned queued byte with positive packet and peer room has a real
connection send step when the scheduler's repair priority permits it.
The two live UInt64 connection counters are related to protocol accounting
explicitly; subtraction uses the machine operation proved above. -/
theorem ready_connection {state : State} {m : Machine} {reference : Stream}
    (rep : Represents state reference) (bounded : StreamBounded reference) (flow : FlowControl m)
    (connection : m.closed = false) (member : m.streams reference.id = some reference)
    (name : reference.id < bound) (live : reference.send = .ready ∨ reference.send = .send)
    (clear : ¬ HasLost reference)
    (ahead : ∀ id other, m.streams id = some other →
      (other.send = .send ∨ other.send = .dataSent) → HasLost other →
      reference.priority < other.priority)
    (limit used budget : UInt64)
    (limitExact : limit.toNat = m.peerMaxData) (usedExact : used.toNat = claimed m)
    (waiting : reference.emitted < reference.sendBytes.length)
    (packet : 0 < budget.toNat) (stream : reference.emitted < reference.peerLimit)
    (available : used < limit) :
    ∃ entry ∈ state.entries, ∃ piece next,
      newPiece entry (UInt64.ofNat reference.emitted) budget
        (UInt64.ofNat reference.peerLimit) (remainingCredit limit used) = some piece ∧
      0 < piece.bytes.length ∧ Represents state next ∧
      MachineStep m (.transmit (.stream reference.id reference.emitted piece.bytes false))
        [.wire (.stream reference.id reference.emitted piece.bytes false)] (replace m reference.id next) := by
  have position := offset_machine (lt_of_le_of_lt bounded.emittedBelow bounded.sendBound.2)
  have peer := offset_machine bounded.peerLimitBound
  have room : (remainingCredit limit used).toNat ≤ m.peerMaxData - claimed m := by
    rw [remainingCredit_exact, limitExact, usedExact]
  have roomPositive : 0 < (remainingCredit limit used).toNat := by
    rw [remainingCredit_exact]
    change used.toNat < limit.toNat at available
    omega
  have notReset : ¬ SendReset reference.send := by
    rcases live with h | h <;> simp [SendReset, h]
  obtain ⟨entry, retained, piece, selected, _, nonempty⟩ :=
    next_piece rep bounded notReset (UInt64.ofNat reference.emitted) budget
      (UInt64.ofNat reference.peerLimit) (remainingCredit limit used)
      position peer waiting packet stream roomPositive
  obtain ⟨next, represented, _, _, taken⟩ :=
    new_data_connection rep bounded flow connection member name live clear ahead
      retained position peer room selected
  exact ⟨entry, retained, piece, next, selected, nonempty, represented, taken⟩

#print axioms remainingCredit_exact
#print axioms offset_machine
#print axioms ready_connection

end QuicStreamSpec.Storage

