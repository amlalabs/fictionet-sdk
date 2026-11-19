module
public import QuicStreamsRows
@[expose] public section

namespace QuicStreamSpec.RowsWitness

open scoped Classical
noncomputable section

/-- RFC 9000 sections 4.1, 4.6 and 18.2: a server reserves two peer
unidirectional rows, with enough stream and connection receive credit. -/
def parameters : Parameters := ⟨16, 16, 16, 16, 0, 2, fun _ => 2⟩

/-- RFC 9000 sections 7.4 and 18.2: the witness starts as a server. -/
def start : Machine := init true parameters parameters

/-- RFC 9000 section 4.5: this receiver reports inconsistent final sizes. -/
def choice : Choice := ⟨false, false, false, false, false, none, true, .encoding⟩

/-- RFC 9000 sections 4.6 and 18.2: the initial advertised credit fits. -/
theorem parameters_valid : parameters.Valid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro k _
  change (if k < 2 then 0 else 2) ≤ 2
  split <;> decide

/-- RFC 9000 section 7.4: the initial server has a valid configuration. -/
theorem initial : Initial start := by
  refine ⟨true, parameters, parameters, 1000, 65536, 65536,
    ⟨16, 65536, 16384, 65536⟩, parameters_valid, parameters_valid, by decide, ?_, rfl⟩
  exact ⟨by decide, by decide, by decide, by decide,
    show 0 < 16 ∧ 0 < 16384 ∧ 16384 ≤ 65536 by decide⟩

/-- RFC 9000 section 4.5: the receiver's choices are permitted. -/
theorem choice_valid : choice.Valid := fun _ h => by cases h

/-- RFC 9000 sections 3.2 and 4.5: the first stream receives its data and FIN. -/
def firstStream (bytes : List UInt8) : Stream := dataStream choice (QuicStreamSpec.initial start 2) 0 bytes true

/-- RFC 9000 sections 2.1 and 3.2: the peer opens stream two with data and FIN. -/
def firstMachine (bytes : List UInt8) : Machine := replace (openThrough start 2) 2 (firstStream bytes)

/-- RFC 9000 sections 3.2 and 4.5: the second stream receives its data and FIN. -/
def secondStream (bytes : List UInt8) : Stream := dataStream choice (QuicStreamSpec.initial start 6) 0 bytes true

/-- RFC 9000 sections 2.1 and 3.2: the peer also opens stream six. -/
def history (a b : List UInt8) : Machine := replace (openThrough (firstMachine a) 6) 6 (secondStream b)

/-- RFC 9000 sections 4.1 and 4.5: these machines have only the two named rows. -/
theorem total_two {m : Machine} (only : ∀ i, i ≠ 2 → i ≠ 6 → m.streams i = none)
    (f : Stream → Nat) : total m f =
      ((m.streams 2).map f).getD 0 + ((m.streams 6).map f).getD 0 + m.retiredTotal f := by
  have sums : (∑ i ∈ Finset.range bound, ((m.streams i).map f).getD 0) =
      ((m.streams 2).map f).getD 0 + ((m.streams 6).map f).getD 0 := by
    calc
      _ = ∑ i ∈ ({2, 6} : Finset Nat), ((m.streams i).map f).getD 0 := by
        symm
        apply Finset.sum_subset
        · intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl <;> norm_num [bound]
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [only i hi.1 hi.2]
      _ = _ := by simp
  exact congrArg (· + m.retiredTotal f) sums

/-- RFC 9000 sections 2.1 and 3.2: implicit opening creates no other row. -/
theorem first_only (a : List UInt8) :
    ∀ i, i ≠ 2 → i ≠ 6 → (firstMachine a).streams i = none := by
  intro i ne _
  simp [firstMachine, replace, ne, openThrough, start, init, Admission.Unused]
  omega

/-- RFC 9000 sections 2.1 and 3.2: both rows remain present in either history. -/
theorem history_table (a b : List UInt8) :
    (history a b).streams 2 = some (firstStream a) ∧
    (history a b).streams 6 = some (secondStream b) ∧
    ∀ i, i ≠ 2 → i ≠ 6 → (history a b).streams i = none := by
  refine ⟨by simp [history, replace, openThrough, firstMachine], by simp [history, replace], ?_⟩
  intro i ne2 ne6
  simp only [history, replace, Function.update_of_ne ne6, openThrough, first_only a i ne2 ne6]
  rw [ite_eq_right]
  rintro ⟨kind, lower, upper⟩
  change 1 ≤ i / 4 at lower
  omega

/-- RFC 9000 sections 4.1 and 4.5: connection accounting sums the two final sizes. -/
theorem history_received (a b : List UInt8) : received (history a b) = a.length + b.length := by
  obtain ⟨two, six, only⟩ := history_table a b
  unfold received
  rw [total_two only, two, six]
  simp [firstStream, secondStream, dataStream, QuicStreamSpec.initial, history,
    replace, openThrough, firstMachine, start, init]

/-- RFC 9000 sections 3.2 and 4.5: receiving FIN fixes a previously unknown final size. -/
theorem first_input (a : List UInt8) (size : a.length ≤ 7) :
    input choice start (.stream 2 0 a true) = (firstMachine a, opened start 2) := by
  have range : a.length < bound := by unfold bound; omega
  have data : receiveData choice (QuicStreamSpec.initial start 2) 0 a true = .ok (firstStream a) := by
    simp [receiveData, choice, ConsistentSize, QuicStreamSpec.initial, firstStream,
      initialReceiveLimit, start, init, Local, parameters, Nat.not_le.mpr range,
      show ¬ a.length > 16 by omega]
  have fits : received (firstMachine a) ≤ (openThrough start 2).receiveMaxData := by
    change received (firstMachine a) ≤ 16
    unfold received
    rw [total_two (first_only a)]
    simp [firstMachine, replace, openThrough, firstStream, dataStream,
      QuicStreamSpec.initial, start, init]
    omega
  have frame : receiveFrame choice start (.stream 2 0 a true) =
      .ok (firstMachine a, opened start 2) := by
    have prepared : prepare start 2 false =
        .ok (openThrough start 2, QuicStreamSpec.initial start 2, opened start 2) := rfl
    have active : ¬ RetiredName start 2 false := by simp [RetiredName, start, init]
    simp only [receiveFrame, Nat.zero_add, ite_eq_right (Nat.not_le.mpr range),
      ite_eq_right active, prepared, data, commit]
    exact ite_eq_left fits
  simp only [input, show start.closed = false from rfl, Bool.false_eq_true, ite_false, frame]

/-- RFC 9000 sections 2.1, 3.2 and 4.5: the second FIN adds its own final size. -/
theorem second_input (a b : List UInt8) (firstSize : a.length ≤ 7) (secondSize : b.length ≤ 7) :
    input choice (firstMachine a) (.stream 6 0 b true) =
      (history a b, opened (firstMachine a) 6) := by
  have range : b.length < bound := by unfold bound; omega
  have data : receiveData choice (QuicStreamSpec.initial start 6) 0 b true = .ok (secondStream b) := by
    simp [receiveData, choice, ConsistentSize, QuicStreamSpec.initial, secondStream,
      initialReceiveLimit, start, init, Local, parameters, Nat.not_le.mpr range,
      show ¬ b.length > 16 by omega]
  have fits : received (history a b) ≤ (openThrough (firstMachine a) 6).receiveMaxData := by
    change received (history a b) ≤ 16
    rw [history_received]; omega
  have prepared : prepare (firstMachine a) 6 false =
      .ok (openThrough (firstMachine a) 6, QuicStreamSpec.initial start 6,
        opened (firstMachine a) 6) := rfl
  have frame : receiveFrame choice (firstMachine a) (.stream 6 0 b true) =
      .ok (history a b, opened (firstMachine a) 6) := by
    have active : ¬ RetiredName (firstMachine a) 6 false := by
      simp [RetiredName, firstMachine, replace, openThrough, start, init, Admission.advance]
    simp only [receiveFrame, Nat.zero_add, ite_eq_right (Nat.not_le.mpr range),
      ite_eq_right active, prepared, data, commit]
    exact ite_eq_left fits
  simp only [input, show (firstMachine a).closed = false from rfl, Bool.false_eq_true,
    ite_false, frame]

/-- RFC 9000 sections 2.1 and 3.2: both received frames are real engine steps. -/
theorem history_reachable (a b : List UInt8) (firstSize : a.length ≤ 7) (secondSize : b.length ≤ 7) :
    Reachable (history a b) := by
  have one := Reachable.step (.start initial)
    (MachineStep.receive (c := choice) (f := .stream 2 0 a true) choice_valid)
  rw [first_input a firstSize] at one
  have two := Reachable.step one
    (MachineStep.receive (c := choice) (f := .stream 6 0 b true) choice_valid)
  rw [second_input a b firstSize secondSize] at two
  exact two

/-- RFC 9000 sections 2.2 and 3.2: the first stream contains the supplied bytes. -/
theorem first_bytes (a : List UInt8) (i : Nat) : (firstStream a).receiveBytes i = a[i]? := by
  simp [firstStream, dataStream, QuicStreamSpec.initial, start, init, Local,
    insertBytes, ByteStream.Sparse.store, ByteStream.OffsetData.get]

/-- RFC 9000 section 3.2: complete data and FIN enter Data Recvd. -/
theorem first_phase (a : List UInt8) : (firstStream a).receive = .dataReceived := by
  have complete : Complete (firstStream a).receiveBytes a.length := by
    intro i hi
    exact ⟨a[i], by rw [first_bytes]; exact List.getElem?_eq_getElem hi⟩
  simpa [firstStream, dataStream, QuicStreamSpec.initial, start, init, Local, dataPhase] using
    (ite_eq_left complete :
      (if Complete (firstStream a).receiveBytes a.length then ReceiveState.dataReceived else .sizeKnown) = .dataReceived)

/-- RFC 9000 sections 2.2 and 3.2: the application reads all of stream two. -/
def readStream (a : List UInt8) : Stream :=
  { firstStream a with
    read := a.length, readableNotified := false, deliveredCount := a.length,
    delivered := fun i => (firstStream a).delivered i ∨ 0 ≤ i ∧ i < a.length }

/-- RFC 9000 section 3.2: the application has taken the final notification. -/
def endedStream (a : List UInt8) : Stream := { readStream a with receive := .dataRead }

/-- RFC 9000 sections 2.2 and 3.2: the reached history after delivering data. -/
def readMachine (a b : List UInt8) : Machine := replace (history a b) 2 (readStream a)

/-- RFC 9000 section 3.2: the reached history after delivering the end. -/
def endedMachine (a b : List UInt8) : Machine := replace (readMachine a b) 2 (endedStream a)

/-- RFC 9000 sections 3.4 and 4.5: deletion retains the first stream's totals. -/
def retiredMachine (a b : List UInt8) : Machine :=
  { endedMachine a b with
    streams := Function.update (endedMachine a b).streams 2 none
    retiredTotal := fun f => (endedMachine a b).retiredTotal f + f (endedStream a) }

/-- RFC 9000 sections 4.1 and 4.5: all witness streams have no sending charge. -/
theorem history_send_credit (a b : List UInt8) (t : Stream)
    (emittedZero : t.emitted = 0) (chargeZero : charge t = 0) :
    emitted (replace (history a b) 2 t) ≤ (history a b).peerMaxData ∧
    claimed (replace (history a b) 2 t) ≤ (history a b).peerMaxData := by
  obtain ⟨_, six, only⟩ := history_table a b
  have rest : ∀ i, i ≠ 2 → i ≠ 6 → (replace (history a b) 2 t).streams i = none := by
    intro i ne2 ne6
    simpa only [replace, Function.update_of_ne ne2] using only i ne2 ne6
  unfold emitted claimed
  rw [total_two rest, total_two rest]
  have two : (replace (history a b) 2 t).streams 2 = some t := by simp [replace]
  have six' : (replace (history a b) 2 t).streams 6 = some (secondStream b) := by
    simpa [replace] using six
  rw [two, six']
  simp only [Option.map_some, Option.getD_some, emittedZero, chargeZero]
  have secondCharge : charge (secondStream b) = 0 := by
    simp [secondStream, dataStream, QuicStreamSpec.initial, charge, SendReset, start, init, Local]
  rw [secondCharge]
  change 0 + 0 + 0 ≤ _ ∧ 0 + 0 + 0 ≤ _
  exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- RFC 9000 sections 2.2 and 3.2: reading the first stream uses actual local steps. -/
theorem read_steps (a b : List UInt8) (nonempty : a ≠ []) :
    MachineStep (history a b) (.deliver 2 ⟨a, 0⟩) [.deliver (.data 2 0 ⟨a, 0⟩)] (readMachine a b) ∧
    MachineStep (readMachine a b) (.endRead 2) [.deliver (.«end» 2)] (endedMachine a b) := by
  have delivery := StreamStep.deliver (s := firstStream a) (span := ⟨a, 0⟩)
      (.inr (.inr (.inl (first_phase a)))) rfl rfl nonempty
      (fun i byte h => by simpa only [show (firstStream a).read = 0 from rfl,
        Nat.zero_add, first_bytes] using h) (by simp [firstStream, dataStream, QuicStreamSpec.initial])
  have delivered : StreamStep (firstStream a) (.deliver 2 ⟨a, 0⟩)
      [.deliver (.data 2 0 ⟨a, 0⟩)] (readStream a) := by
    simpa only [readStream, show (firstStream a).read = 0 from rfl,
      show (firstStream a).deliveredCount = 0 from rfl,
      show (firstStream a).id = 2 from rfl, Nat.zero_add] using delivery
  have ending : StreamStep (readStream a) (.endRead 2) [.deliver (.«end» 2)] (endedStream a) :=
    .endRead (first_phase a) (by simp [readStream, firstStream, dataStream])
  have credits := history_send_credit a b (readStream a) rfl (by
    simp [readStream, firstStream, dataStream, QuicStreamSpec.initial, charge, SendReset, start, init, Local])
  have finalCredits := history_send_credit a b (endedStream a) rfl (by
    simp [endedStream, readStream, firstStream, dataStream, QuicStreamSpec.initial,
      charge, SendReset, start, init, Local])
  have same : replace (readMachine a b) 2 (endedStream a) = replace (history a b) 2 (endedStream a) := by
    simp only [readMachine, replace, Function.update_idem]
  refine ⟨.stream rfl (history_table a b).1 delivered (fun _ _ _ h => by cases h) credits.1 credits.2,
    .stream rfl (by simp [readMachine, replace, show (readStream a).id = 2 from rfl])
      ending (fun _ _ _ h => by cases h) ?_ ?_⟩
  · change emitted (replace (readMachine a b) 2 (endedStream a)) ≤ _
    rw [same]
    exact finalCredits.1
  · change claimed (replace (readMachine a b) 2 (endedStream a)) ≤ _
    rw [same]
    exact finalCredits.2

/-- RFC 9000 sections 3.4 and 4.5: both terminal directions permit row deletion. -/
theorem retirement_step (a b : List UInt8) :
    MachineStep (endedMachine a b) (.retire 2) [.deliver (.closed 2)] (retiredMachine a b) :=
  .retire rfl (by simp [endedMachine, replace]) (Or.inl rfl) (Or.inr (Or.inl rfl))

/-- RFC 9000 sections 3.2, 3.4 and 4.5: reading and retirement are reached states. -/
theorem retired_reachable (a b : List UInt8) (firstSize : a.length ≤ 7)
    (secondSize : b.length ≤ 7) (nonempty : a ≠ []) : Reachable (retiredMachine a b) := by
  obtain ⟨read, ended⟩ := read_steps a b nonempty
  exact .step (.step (.step (history_reachable a b firstSize secondSize) read) ended) (retirement_step a b)

/-- RFC 9000 sections 2.1 and 4.5: the deleted row's name remains used. -/
theorem retired_name (a b : List UInt8) : RetiredName (retiredMachine a b) 2 false := by
  simp [RetiredName, retiredMachine, endedMachine, readMachine, history, replace,
    openThrough, firstMachine, start, init, Local, Admission.advance, bound]

/-- RFC 9000 section 4.5: a late FIN cannot recreate the retired row. -/
theorem retired_late_fin (a b : List UInt8) :
    receiveFrame choice (retiredMachine a b) (.stream 2 3 [] true) = .ok (retiredMachine a b, []) :=
  retired_stream_ignored _ _ _ _ _ _ (retired_name a b) (by decide)

/-- RFC 9000 section 4.5: the first history has a final size of three on stream two. -/
def three : List UInt8 := [1, 2, 3]

/-- RFC 9000 section 4.5: the other final size is seven. -/
def seven : List UInt8 := [1, 2, 3, 4, 5, 6, 7]

/-- RFC 9000 sections 2.1 and 19.8: the live first stream is the frame target. -/
theorem history_prepare (a b : List UInt8) : prepare (history a b) 2 false =
    .ok (history a b, firstStream a, []) := by
  have peer : Local (history a b) 2 = false := rfl
  simp [prepare, (history_table a b).1, peer, bound]

/-- RFC 9000 sections 2.1 and 3.4: a present row has not been deleted. -/
theorem history_not_retired (a b : List UInt8) : ¬ RetiredName (history a b) 2 false := by
  rintro ⟨_, _, _, empty⟩
  rw [(history_table a b).1] at empty
  cases empty

/-- RFC 9000 sections 3.2 and 4.5: while live, the three-byte stream accepts the duplicate FIN. -/
theorem three_seven_live_fin :
    ∃ n, receiveFrame choice (history three seven) (.stream 2 3 [] true) = .ok (n, []) := by
  have data : receiveData choice (firstStream three) 3 [] true =
      .ok (dataStream choice (firstStream three) 3 [] true) := by
    simp [receiveData, choice, ConsistentSize, firstStream, dataStream,
      QuicStreamSpec.initial, initialReceiveLimit, start, init, Local, parameters, three, bound]
  have same : received (replace (history three seven) 2
      (dataStream choice (firstStream three) 3 [] true)) = received (history three seven) :=
    received_replace (history_table three seven).1 rfl
  have fits : received (replace (history three seven) 2
      (dataStream choice (firstStream three) 3 [] true)) ≤ (history three seven).receiveMaxData := by
    rw [same, history_received]; decide
  refine ⟨replace (history three seven) 2 (dataStream choice (firstStream three) 3 [] true), ?_⟩
  simp only [receiveFrame, show ¬ 3 + ([] : List UInt8).length ≥ bound by decide,
    ite_false, ite_eq_right (history_not_retired three seven), history_prepare, data, commit]
  exact ite_eq_left fits

/-- RFC 9000 section 4.5: while live, the seven-byte stream rejects FIN at three. -/
theorem seven_three_live_fin :
    receiveFrame choice (history seven three) (.stream 2 3 [] true) = .error .finalSize := by
  simp [receiveFrame, history_not_retired, history_prepare, receiveData, choice, ConsistentSize, firstStream, dataStream,
    QuicStreamSpec.initial, three, seven, bound, commit]

/-- RFC 9000 sections 3.2, 3.4, 4.1 and 4.5: both orders reach ten charged
bytes; the live FIN distinguishes them, and retirement makes it harmless. -/
theorem histories :
    Reachable (history three seven) ∧ Reachable (history seven three) ∧
    received (history three seven) = 10 ∧ received (history seven three) = 10 ∧
    (∃ n, receiveFrame choice (history three seven) (.stream 2 3 [] true) = .ok (n, [])) ∧
    receiveFrame choice (history seven three) (.stream 2 3 [] true) = .error .finalSize ∧
    Reachable (retiredMachine three seven) ∧ Reachable (retiredMachine seven three) ∧
    received (retiredMachine three seven) = 10 ∧ received (retiredMachine seven three) = 10 ∧
    receiveFrame choice (retiredMachine three seven) (.stream 2 3 [] true) =
      .ok (retiredMachine three seven, []) ∧
    receiveFrame choice (retiredMachine seven three) (.stream 2 3 [] true) =
      .ok (retiredMachine seven three, []) := by
  have r37 := history_reachable three seven (by decide) (by decide)
  have r73 := history_reachable seven three (by decide) (by decide)
  have count (a b : List UInt8) (r : Reachable (history a b)) (nonempty : a ≠ []) :
      received (retiredMachine a b) = received (history a b) := by
    obtain ⟨read, ended⟩ := read_steps a b nonempty
    rw [retire_keeps_received (.step (.step r read) ended) (retirement_step a b)]
    change received (replace (readMachine a b) 2 (endedStream a)) = _
    rw [received_replace (m := readMachine a b) (s := readStream a) (t := endedStream a)
      (by simp [readMachine, replace]) rfl]
    change received (replace (history a b) 2 (readStream a)) = _
    exact received_replace (history_table a b).1 rfl
  exact ⟨r37, r73, by rw [history_received]; decide, by rw [history_received]; decide,
    three_seven_live_fin, seven_three_live_fin,
    retired_reachable three seven (by decide) (by decide) (by decide),
    retired_reachable seven three (by decide) (by decide) (by decide),
    by rw [count three seven r37 (by decide), history_received]; decide,
    by rw [count seven three r73 (by decide), history_received]; decide,
    retired_late_fin three seven, retired_late_fin seven three⟩

#print axioms histories

end
end QuicStreamSpec.RowsWitness
