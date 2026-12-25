import StackProofs.Top.Glue.PollNetTraceWriteProducerIndex

/-! # Each accepted datagram that was sent has its one written frame

The steps of the trace's one list are beside the raw calls of the device. The step that sent a
datagram is known by its index, so the frame is too: equal datagrams have different steps and
different frames. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The frame at `frame` among those written holds the datagram that ended as the `k`-th. The step at `index`
sent it (`PublicSentAt`). Its unit is the one at `unit` among all units IP was given in these steps, so many were
given by the steps before. The producer at `frame`, so many calls wrote in the steps before, is that step's one
call of `wrap`: it was given the request and the octets of this datagram, and it wrote the frame, where the octets
stand behind the headers of Link and IP with zeros after them. -/
def PublicDatagramWritten (p : PublicProfile) (rows : List (PublicStepRow p)) (device : List (PublicDeviceCall p.D))
    (initial final : PublicModel p) (index unit frame k id : Nat) (wire : List U8) : Prop :=
  PublicSentAt p rows initial final index k id wire ∧
    unit = (ipCallsUnits (ipCallsOf ((rows.take index).map (·.step)))).length ∧
    frame = (stepsWriting ((rows.take index).map (·.step))).length ∧
    ∃ (row : PublicStepRow p) (turn : p.TransportTurn) (calls : List (IpCallAt p.R p.MB)) (call : IpCallAt p.R p.MB)
      (request : fictionet_interface_datagrams.IpSend U32 Unit) (now : time.Instant) (write : DeviceTransmitFrame p.D)
      (front : List U8) (padding : Nat),
      rows[index]? = some row ∧ row.step = ⟨.udp turn, calls⟩ ∧ ipCallsWriting calls = [call] ∧
        (ipCallsUnits (ipCallsOf (rows.map (·.step))))[unit]? = some (request, wire) ∧
        final.transportUnits[initial.transportUnits.length + unit]? = some (request, wire) ∧
        (stepsWriting (rows.map (·.step)))[frame]? = some (.udp turn, call) ∧
        ipCallUnit call = some (request, wire) ∧ (deviceWrites device)[frame]? = some (now, write) ∧
        WroteBy p now (.udp turn, call) write ∧
        write.operation.emitted.val = front ++ wire ++ List.replicate padding 0#u8

/-- Each accepted datagram that ended as sent has one frame on the device, and each frame that a step of UDP wrote
is that of one such datagram. Later ends have later frames, so two equal datagrams have two frames. A datagram that
was refused, or is still queued or owed a report, has no end as sent, and so no frame: which of these it is, the
ledger says (`UdpAcceptedOutcomes`). -/
def PublicProfile.SentDatagramsWritten (p : PublicProfile) {before after : p.State} (calls : PublicTrace p before after)
    (rows : List (PublicStepRow p)) (initial final : PublicModel p) (seen : List (PublicObservation p)) :
    Prop :=
  ∃ entries device, calls.Walked (rows.map (·.step)) entries device ∧
    seen.filterMap (fun
      | .transmitted write => some (write.operation.len.val, write.operation.emitted.val)
      | _ => none) =
      (deviceWrites device).map (fun frame => (frame.2.operation.len.val, frame.2.operation.emitted.val)) ∧
    ∃ place unit frame : Nat → Nat,
      (∀ {k id wire}, PublicSentSince initial final k id wire →
        PublicDatagramWritten p rows device initial final (place k) (unit k) (frame k) k id wire) ∧
      (∀ {k k' id id' wire wire'}, PublicSentSince initial final k id wire →
        PublicSentSince initial final k' id' wire' → k < k' →
          place k < place k' ∧ unit k < unit k' ∧ frame k < frame k') ∧
      ∀ {i : Nat} {turn : p.TransportTurn} {call : IpCallAt p.R p.MB},
        (stepsWriting (rows.map (·.step)))[i]? = some (.udp turn, call) →
        ∃ k id wire, PublicSentSince initial final k id wire ∧ frame k = i

variable {before after : p.State} {calls : PublicTrace p before after} {steps : List (IpStepMade p.R p.MB p.TransportTurn)}
variable {initial final : PublicModel p} {seen : List (PublicObservation p)}

/-- The steps walked are the trace's own list. -/
theorem PublicTrace.Walked.ipSteps {entries : List (PublicDeviceEntry p.D)} {device : List (PublicDeviceCall p.D)}
    (walked : calls.Walked steps entries device) : calls.IpSteps steps := by
  induction walked with
  | nil => rfl
  | cons made _ _ ih => exact ⟨_, _, made, ih, rfl⟩

/-- The frames among the calls of a device are those the observations show as transmitted. -/
private theorem transmitted_frames {device : List (PublicDeviceCall p.D)}
    (shown : device.filterMap PublicDeviceCall.frame = PublicObservation.physical seen) :
    seen.filterMap (fun
      | .transmitted write => some (write.operation.len.val, write.operation.emitted.val)
      | _ => none) =
      (deviceWrites device).map fun frame => (frame.2.operation.len.val, frame.2.operation.emitted.val) := by
  have same := congrArg (List.filterMap fun
    | PublicPhysicalFrame.written write => some (write.operation.len.val, write.operation.emitted.val)
    | _ => none) shown
  rw [PublicObservation.physical, List.filterMap_filterMap, List.filterMap_filterMap] at same
  rw [deviceWrites, List.map_filterMap]
  refine Eq.trans ?_ (same.symm.trans ?_)
  · refine List.filterMap_congr fun o _ => ?_
    cases o <;> rfl
  · refine List.filterMap_congr fun call _ => ?_
    cases call with
    | received _ limit frame =>
      by_cases long : limit.val < frame.length <;> simp [PublicDeviceCall.frame, long]
    | _ => rfl

/-- **Clause 13.** Each datagram that ended as sent in the trace has its one frame on the device, and each frame
of UDP is that of one of them. -/
theorem SentDatagramsWritten.of_ordered {Holds : p.State → PublicModel p → List (PublicObservation p) → Prop}
    {recorded : List (List (PublicDeviceEntry p.D))} {device : List (PublicDeviceCall p.D)}
    (ordered : PublicOrderedReplay p Holds calls initial final seen recorded device) {rows : List (PublicStepRow p)}
    (listed : calls.IpSteps (rows.map (·.step))) (ends : PublicEndsMade p rows initial final) :
    p.SentDatagramsWritten calls rows initial final seen := by
  obtain ⟨steps, entries, raw, walked⟩ := public_trace_walked calls
  obtain rfl := walked.ipSteps.one listed
  refine ⟨entries, raw, walked, ?_, ?_⟩
  · refine (transmitted_frames ordered.device.shown).trans ?_
    have same := congrArg (List.map fun frame : time.Instant × Nat × List U8 => frame.2) (ordered.walked walked).2
    rw [writtenFrames, writtenFrames, List.map_map, List.map_map] at same
    exact same
  have most := walked.single
  have paired := walked.writes
  have at_ {index : Nat} {row : PublicStepRow p} (here : rows[index]? = some row) :
      (rows.map (·.step))[index]? = some row.step := by rw [List.getElem?_map, here]; rfl
  obtain ⟨place, sent, later, all⟩ := ends.sent
  have step {k id : Nat} {wire : List U8} (here : PublicSentSince initial final k id wire) :
      ∃ row turn calls call request, rows[place k]? = some row ∧ row.step = ⟨.udp turn, calls⟩ ∧
        ipCallsWriting row.step.calls = [call] ∧ ipCallUnit call = some (request, wire) ∧
        ipCallsUnits row.step.calls = [(request, wire)] := by
    obtain ⟨row, there, ⟨turn, calls, _, request, is_, _, _, unit, _⟩, _⟩ := sent here
    have unit : ipCallsUnits row.step.calls = [(request, wire)] := by rw [is_]; exact unit
    obtain ⟨call, one, gave⟩ := unit_call (most _ (List.mem_of_getElem? (at_ there))) (by rw [unit]; exact .head _)
    exact ⟨row, turn, calls, call, request, there, is_, one, gave, unit⟩
  refine ⟨place, fun k => (ipCallsUnits (ipCallsOf ((rows.take (place k)).map (·.step)))).length,
    fun k => (stepsWriting ((rows.take (place k)).map (·.step))).length, fun here => ?_, fun here here' lt => ?_,
    fun {i turn call} here => ?_⟩
  · obtain ⟨row, turn, calls, call, request, there, is_, one, gave, unit⟩ := step here
    have index := writing_index (at_ there) one
    have units := units_index (at_ there) unit
    rw [← List.map_take] at index units
    rw [is_] at one index
    obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp index
    have inside' := List.Forall₂.length_eq paired ▸ inside
    have wrote := List.Forall₂.get paired inside inside'
    simp only [List.get_eq_getElem, read] at wrote
    obtain ⟨unit', front, padding, gave', frame⟩ := wrote.udp_frame
    obtain rfl := Option.some.inj (gave.symm.trans gave')
    exact ⟨sent here, rfl, rfl, row, turn, calls, call, request, _, _, front, padding, there, is_, one, units,
      by rw [ends.units, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; exact units,
      index, gave, List.getElem?_eq_getElem inside', wrote, frame⟩
  · obtain ⟨_, _, _, _, _, there, _, one, _, unit⟩ := step here
    have lt := later here here' lt
    refine ⟨lt, ?_, ?_⟩
    · have := units_later (at_ there) unit lt
      rwa [← List.map_take, ← List.map_take] at this
    · have := writing_later (at_ there) one lt
      rwa [← List.map_take, ← List.map_take] at this
  · obtain ⟨index, step, there, is_, one, count⟩ := writing_place most here
    rw [List.getElem?_map] at there
    obtain ⟨row, stands, rfl⟩ := Option.map_eq_some_iff.mp there
    obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp here
    have inside' := List.Forall₂.length_eq paired ▸ inside
    have wrote := List.Forall₂.get paired inside inside'
    simp only [List.get_eq_getElem, read] at wrote
    obtain ⟨unit, _, _, gave, _⟩ := wrote.udp_frame
    dsimp only at is_ one
    obtain ⟨k, id, sent_, is_⟩ := all (calls := row.step.calls) stands (by rw [← is_]) unit (by
      rw [← ipCallsUnits_writing, one, ipCallsUnits, List.filterMap_cons, gave]; exact .head _)
    exact ⟨k, id, unit.2, sent_, by dsimp only; rw [is_, List.map_take, count]⟩

/-- The replay alone gives it, with the trace's own list of steps. -/
theorem PublicOrderedReplay.sent_written {Holds : p.State → PublicModel p → List (PublicObservation p) → Prop}
    {recorded : List (List (PublicDeviceEntry p.D))} {device : List (PublicDeviceCall p.D)}
    (ordered : PublicOrderedReplay p Holds calls initial final seen recorded device) :
    ∃ rows, calls.IpSteps (rows.map (·.step)) ∧ PublicStepsMade p rows initial seen final ∧
      p.SentDatagramsWritten calls rows initial final seen := by
  obtain ⟨rows, listed, made⟩ := ordered.replay.ipSteps
  exact ⟨rows, listed, made, SentDatagramsWritten.of_ordered ordered listed made.ends⟩

#print axioms SentDatagramsWritten.of_ordered
#print axioms PublicOrderedReplay.sent_written

end StackGlue.Poll
