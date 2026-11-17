import QuicStreamsOwned

/-!
Ordered stream delivery transfers an owned range directly, with no read
request or credit counter. The reference receive function is history;
bounded reassembly storage and allocation provenance remain obligations
of its implementation. The common stream projection is only for ordered
delivery. The optional unordered interface retains its offset explicitly.
-/

namespace QuicStreamSpec.OwnedReceive

open scoped Classical

noncomputable section

abbrev Range := ByteStream.Service.Range

inductive Routed where
  | stream (id : Nat) (event : ByteStream.Service.Event)
  | session (event : Event)
  | connection (failure : ByteStream.Service.Failure)
  deriving DecidableEq

def project (ordered : Bool) : Event → Routed
  | .data id offset span =>
      if ordered then .stream id (.data span) else .session (.data id offset span)
  | .«end» id => .stream id (.ended .normal)
  | .reset id true error => .stream id (.writeFailed ⟨UInt64.ofNat error⟩)
  | .reset id false error => .stream id (.readFailed ⟨UInt64.ofNat error⟩)
  | .closed id => .stream id .closed
  | .connectionClosed why => .connection ⟨UInt64.ofNat ((why.map errorCode).getD 0)⟩
  | event => .session event

def advance (s : Stream) (span : Range) : Stream :=
  { s with
    read := s.read + span.bytes.length
    readableNotified := false
    deliveredCount := s.deliveredCount + span.bytes.length
    delivered := fun i => s.delivered i ∨ s.read ≤ i ∧ i < s.read + span.bytes.length }

theorem ordered_step {s : Stream} {span : Range}
    (live : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
      s.receive = .resetReceived) (ordered : s.ordered = true)
    (accepting : s.stopped = false) (nonempty : span.bytes ≠ [])
    (content : ∀ i b, span.bytes[i]? = some b → s.receiveBytes (s.read + i) = some b)
    (range : s.read + span.bytes.length ≤ s.high) :
    StreamStep s (.deliver s.id span) [.deliver (.data s.id s.read span)] (advance s span) :=
  .deliver live ordered accepting nonempty content range

/-- The real connection gate admits a receive transfer without consuming
send credit. The neighboring common service accepts the identical owner
when Room and the agreed footprint limits hold. -/
theorem owned_delivery_taken {m : Machine} {s : Stream} (span : Range)
    (connection : m.closed = false) (member : m.streams s.id = some s)
    (live : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived ∨
      s.receive = .resetReceived) (ordered : s.ordered = true)
    (accepting : s.stopped = false)
    (content : ∀ i b, span.bytes[i]? = some b → s.receiveBytes (s.read + i) = some b)
    (range : s.read + span.bytes.length ≤ s.high)
    (sent : emitted m ≤ m.peerMaxData) (charged : claimed m ≤ m.peerMaxData)
    {limits : ByteStream.Service.Config} {provider : ByteStream.Service.State}
    (fits : span.footprint.Fits limits.recv)
    (room : ByteStream.Service.roomReceive limits provider) :
    MachineStep m (.deliver s.id span) [.deliver (.data s.id s.read span)]
        (replace m s.id (advance s span)) ∧
      project s.ordered (.data s.id s.read span) = .stream s.id (.data span) ∧
      (ByteStream.Service.call limits provider (.receive (.data span))).1 = .received true ∧
      emitted (replace m s.id (advance s span)) = emitted m ∧
      claimed (replace m s.id (advance s span)) = claimed m := by
  have nonempty : span.bytes ≠ [] := List.length_pos_iff.mp fits.1
  have emittedSame : emitted (replace m s.id (advance s span)) = emitted m :=
    total_replace_same member rfl
  have chargeSame : claimed (replace m s.id (advance s span)) = claimed m :=
    total_replace_same member rfl
  refine ⟨.stream connection member
      (ordered_step live ordered accepting nonempty content range) ?_ ?_ ?_,
    by simp [project, ordered], ByteStream.Service.roomReceive_accepts room fits,
    emittedSame, chargeSame⟩
  · intro offset bytes fin impossible
    cases impossible
  · simpa only [emittedSame] using sent
  · simpa only [chargeSame] using charged

theorem ordered_output_exact {s t : Stream} {id : Nat} {span : Range} {effects : List Effect}
    (step : StreamStep s (.deliver id span) effects t) :
    effects = [.deliver (.data s.id s.read span)] ∧
      project s.ordered (.data s.id s.read span) = .stream s.id (.data span) ∧
      t.read = s.read + span.bytes.length ∧ s.read < t.read ∧
      t.receiveWindow = s.receiveWindow ∧ t.receiveLimit = s.receiveLimit ∧
      (∀ i b, span.bytes[i]? = some b → s.receiveBytes (s.read + i) = some b) := by
  cases step with
  | deliver live ordered accepting nonempty content range =>
    have positive := List.length_pos_iff.mpr nonempty
    exact ⟨rfl, by simp [project, ordered], rfl, by simp only; omega, rfl, rfl, content⟩

/-- Availability itself supplies an actual nonempty transfer. There is
no preceding read-credit operation. This does not schedule the receiver
or assert that it has room for the returned owner. -/
theorem available_step {s : Stream} {byte : UInt8}
    (live : s.receive = .receive ∨ s.receive = .sizeKnown ∨ s.receive = .dataReceived)
    (ordered : s.ordered = true) (accepting : s.stopped = false)
    (available : s.receiveBytes s.read = some byte) (range : s.read < s.high)
    (backing : Nat) :
    StreamStep s (.deliver s.id ⟨[byte], backing⟩)
      [.deliver (.data s.id s.read ⟨[byte], backing⟩)] (advance s ⟨[byte], backing⟩) := by
  apply ordered_step (live.elim Or.inl (fun h => Or.inr (h.elim Or.inl (Or.inr ∘ Or.inl))))
    ordered accepting (by simp)
  · intro i b found
    have bound : i < [byte].length := List.getElem?_eq_some_iff.mp found |>.1
    have zero : i = 0 := by simp only [List.length_singleton] at bound; omega
    subst i
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    simpa [found] using available
  · simp only [List.length_singleton]
    omega

/-- A reset or transport closure is not clean stream completion, including
CONNECTION_CLOSE with the NO_ERROR code. -/
theorem reset_is_failure (ordered : Bool) (id error : Nat) :
    project ordered (.reset id false error) =
      .stream id (.readFailed ⟨UInt64.ofNat error⟩) ∧
    project ordered (.reset id true error) =
      .stream id (.writeFailed ⟨UInt64.ofNat error⟩) := ⟨rfl, rfl⟩

theorem error_code_exact {error : Nat} (bounded : error < bound) :
    (UInt64.ofNat error).toNat = error := by
  apply UInt64.toNat_ofNat_of_lt'
  change error < 18446744073709551616
  unfold bound at bounded
  omega

theorem unordered_keeps_offset (id offset : Nat) (span : Range) :
    project false (.data id offset span) = .session (.data id offset span) := rfl

theorem normal_end_complete {s t : Stream} {id : Nat} {effects : List Effect}
    (step : StreamStep s (.endRead id) effects t) :
    s.receive = .dataReceived ∧ s.finalSize = some s.read ∧
      effects = [.deliver (.«end» s.id)] ∧
      project s.ordered (.«end» s.id) = .stream s.id (.ended .normal) := by
  cases step with
  | endRead phase complete => exact ⟨phase, complete, rfl, rfl⟩

inductive Pulls : Stream → List Range → Stream → Prop where
  | done (s : Stream) : Pulls s [] s
  | more {s next final : Stream} {span : Range} {rest : List Range} :
      StreamStep s (.deliver s.id span) [.deliver (.data s.id s.read span)] next →
      Pulls next rest final → Pulls s (span :: rest) final

/-- Across successive real pulls, the read offset advances by exactly
the concatenated payload length, independently of range boundaries. -/
theorem pulls_position {s t : Stream} {spans : List Range} (pulls : Pulls s spans t) :
    t.read = s.read + (spans.flatMap (·.bytes)).length := by
  induction pulls with
  | done => simp
  | more step rest ih =>
    have position := (ordered_output_exact step).2.2.1
    simp only [List.flatMap_cons, List.length_append]
    omega

#print axioms owned_delivery_taken
#print axioms ordered_output_exact
#print axioms available_step
#print axioms error_code_exact
#print axioms normal_end_complete
#print axioms pulls_position

end

end QuicStreamSpec.OwnedReceive
