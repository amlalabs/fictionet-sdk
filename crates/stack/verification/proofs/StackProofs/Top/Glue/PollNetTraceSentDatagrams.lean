import StackProofs.Top.Glue.PollNetTraceStepRowAt
import StackProofs.Top.Glue.PollNetTraceWriteProducerIndex

/-! # Each accepted datagram that was sent has its one written frame, or stayed inside the host

The steps of the trace's one list are beside the raw calls of the device. The step that sent a
datagram is known by its index, so the frame is too: equal datagrams have different steps and
different frames. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The datagram that ended as the `k`-th was given to IP by `call`. The step at `index` sent it (`PublicSentAt`), and `call`
is the one call of that step with a packet: it was given the request and the octets of this datagram. Its unit is
the one at `unit` among all units IP was given in these steps, so many were given by the steps before. -/
structure PublicDatagramGiven (p : PublicProfile) (rows : List (PublicStepRow p)) (initial final : PublicModel p)
    (index unit k id : Nat) (wire : List U8) (turn : p.TransportTurn) (call : IpCallAt p.ip)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop where
  sentAt : PublicSentAt p rows initial final index k id wire
  before : unit = (ipCallsUnits (ipCallsOf ((rows.take index).map (·.step)))).length
  step : ∃ (row : PublicStepRow p) (calls : List (IpCallAt p.ip)), rows[index]? = some row ∧
    row.step = ⟨.udp turn, calls⟩ ∧ ipCallsWriting calls = [call]
  listed : (ipCallsUnits (ipCallsOf (rows.map (·.step))))[unit]? = some (request, wire)
  recorded : final.transportUnits[initial.transportUnits.length + unit]? = some (request, wire)
  gave : ipCallUnit call = some (request, wire)

/-- The frame at `frame` among those written holds that datagram. So many calls wrote a frame in the steps before, and
`call` wrote this one, where the octets behind the datagram's IP options stand after the headers of Link and IP, and zeros after
them. The options are in IP's header, where IP may have recorded a time (RFC 791 3.1). -/
def PublicDatagramWritten (p : PublicProfile) (rows : List (PublicStepRow p)) (device : List (PublicDeviceCall p.D))
    (initial final : PublicModel p) (index unit frame k id : Nat) (wire : List U8) : Prop :=
  frame = (stepsWriting ((rows.take index).map (·.step))).length ∧
    ∃ (turn : p.TransportTurn) (call : IpCallAt p.ip) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
      (now : fictionet_core.Time) (write : DeviceTransmitFrame p.D) (front : List U8) (padding : Nat),
      PublicDatagramGiven p rows initial final index unit k id wire turn call request ∧
        (stepsWriting (rows.map (·.step)))[frame]? = some (.udp turn, call) ∧
        (deviceWrites device)[frame]? = some (now, write) ∧ WroteBy p now (.udp turn, call) write ∧
        write.operation.emitted.val = front ++ wire.drop request.options.len.val ++ List.replicate padding 0#u8

/-- That datagram is in no frame: IP made the packet `written` of it, its options in the header, and sent that very packet to the
host itself. -/
def PublicDatagramCrossed (p : PublicProfile) (rows : List (PublicStepRow p)) (initial final : PublicModel p)
    (index unit k id : Nat) (wire : List U8) : Prop :=
  ∃ (turn : p.TransportTurn) (call : IpCallAt p.ip) (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (room written : Slice U8), PublicDatagramGiven p rows initial final index unit k id wire turn call request ∧
      call.op = .crosses request room written ∧ ∃ events, final.ipLog = initial.ipLog ++ events ∧
        WentInside events turn.iface.stack.last_now request wire written.val

/-- Each accepted datagram that ended as sent has one frame on the device or went inside the host, and each frame that a
step of UDP wrote is that of one such datagram. Later ends have later units, and later frames where they have one, so two
equal datagrams have two. A datagram that was refused, or is still queued or owed a report, has no end as sent, and so
neither: which of these it is, the ledger says (`UdpAcceptedOutcomes`). -/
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
        PublicDatagramWritten p rows device initial final (place k) (unit k) (frame k) k id wire ∨
          PublicDatagramCrossed p rows initial final (place k) (unit k) k id wire) ∧
      (∀ {k k' id id' wire wire'}, PublicSentSince initial final k id wire →
        PublicSentSince initial final k' id' wire' → k < k' → place k < place k' ∧ unit k < unit k' ∧
          (PublicDatagramWritten p rows device initial final (place k) (unit k) (frame k) k id wire → frame k < frame k')) ∧
      ∀ {i : Nat} {turn : p.TransportTurn} {call : IpCallAt p.ip},
        (stepsWriting (rows.map (·.step)))[i]? = some (.udp turn, call) →
        ∃ k id wire, PublicSentSince initial final k id wire ∧
          PublicDatagramWritten p rows device initial final (place k) (unit k) i k id wire

variable {before after : p.State} {calls : PublicTrace p before after}
  {steps : List (IpStepMade p.ip p.TransportTurn)}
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

/-- **Clause 13.** Each datagram that ended as sent in the trace has its one frame on the device or went inside the host,
and each frame of UDP is that of one of them. -/
theorem SentDatagramsWritten.of_ordered {Holds : p.State → PublicModel p → List (PublicObservation p) → Prop}
    {recorded : List (List (PublicDeviceEntry p.D))} {device : List (PublicDeviceCall p.D)}
    (ordered : PublicOrderedReplay p Holds calls initial final seen recorded device) {rows : List (PublicStepRow p)}
    (listed : calls.IpSteps (rows.map (·.step))) (made : PublicStepsMade p rows initial seen final) :
    p.SentDatagramsWritten calls rows initial final seen := by
  obtain ⟨steps, entries, raw, walked⟩ := public_trace_walked calls
  obtain rfl := walked.ipSteps.one listed
  refine ⟨entries, raw, walked, ?_, ?_⟩
  · refine (transmitted_frames ordered.device.shown).trans ?_
    have same := congrArg (List.map fun frame : fictionet_core.Time × Nat × List U8 => frame.2) (ordered.walked walked).2
    rw [writtenFrames, writtenFrames, List.map_map, List.map_map] at same
    exact same
  have most := walked.single
  have paired := walked.writes
  have at_ {index : Nat} {row : PublicStepRow p} (here : rows[index]? = some row) :
      (rows.map (·.step))[index]? = some row.step := by rw [List.getElem?_map, here]; rfl
  have ends := made.ends
  obtain ⟨place, sent, later, all⟩ := ends.sent
  have given {k id : Nat} {wire : List U8} (here : PublicSentSince initial final k id wire) :
      ∃ row turn call request, rows[place k]? = some row ∧ row.step.kind = .udp turn ∧
        ipCallsWriting row.step.calls = [call] ∧ ipCallsUnits row.step.calls = [(request, wire)] ∧
        PublicDatagramGiven p rows initial final (place k)
          (ipCallsUnits (ipCallsOf ((rows.take (place k)).map (·.step)))).length k id wire turn call request := by
    obtain ⟨row, there, ⟨turn, calls, _, request, is_, _, _, unit, _⟩, _⟩ := sent here
    have unit : ipCallsUnits row.step.calls = [(request, wire)] := by rw [is_]; exact unit
    obtain ⟨call, one, gave⟩ := unit_call (most _ (List.mem_of_getElem? (at_ there))) (by rw [unit]; exact .head _)
    have units := units_index (at_ there) unit
    rw [← List.map_take] at units
    exact ⟨row, turn, call, request, there, by rw [is_], one, unit, sent here, rfl, ⟨row, calls, there, is_, by rw [← one, is_]⟩,
      units, by rw [ends.units, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]; exact units, gave⟩
  have written {k id : Nat} {wire : List U8} (here : PublicSentSince initial final k id wire) {row : PublicStepRow p}
      {call : IpCallAt p.ip} (there : rows[place k]? = some row) (one : ipCallsFraming row.step.calls = [call]) :
      PublicDatagramWritten p rows raw initial final (place k)
        (ipCallsUnits (ipCallsOf ((rows.take (place k)).map (·.step)))).length
        (stepsWriting ((rows.take (place k)).map (·.step))).length k id wire := by
    obtain ⟨_, turn, call', request, there', kind, single, _, gives⟩ := given here
    cases there.symm.trans there'
    have same : call' = call := by
      have among : call ∈ ipCallsFraming row.step.calls := by rw [one]; exact .head _
      have among := (List.mem_filter.mp among).1
      rw [single] at among; exact (List.mem_singleton.mp among).symm
    subst same
    have index := writing_index (at_ there) one
    rw [← List.map_take, kind] at index
    obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp index
    have inside' := List.Forall₂.length_eq paired ▸ inside
    have wrote := List.Forall₂.get paired inside inside'
    simp only [List.get_eq_getElem, read] at wrote
    obtain ⟨unit', front, padding, gave, frame⟩ := wrote.udp_frame
    obtain rfl := Option.some.inj (gives.gave.symm.trans gave)
    exact ⟨rfl, turn, _, request, _, _, front, padding, gives, index, List.getElem?_eq_getElem inside', wrote, frame⟩
  refine ⟨place, fun k => (ipCallsUnits (ipCallsOf ((rows.take (place k)).map (·.step)))).length,
    fun k => (stepsWriting ((rows.take (place k)).map (·.step))).length, fun here => ?_, fun here here' lt => ?_,
    fun {i turn call} here => ?_⟩
  · obtain ⟨row, turn, call, request, there, kind, one, _, gives⟩ := given here
    cases frames : call.op.frames with
    | true => exact .inl (written here there (ipCallsFraming_one one frames))
    | false =>
      obtain ⟨room, written, op⟩ := ipCallUnit_unframed frames gives.gave
      obtain ⟨_, _, _, split, first, during, -, stands⟩ := made.models.row_at (List.mem_of_getElem? there)
      have among := (List.mem_filter.mp (one ▸ List.mem_singleton_self call : call ∈ ipCallsWriting row.step.calls)).1
      obtain ⟨events, grown, went⟩ := stands.inside turn (by rw [kind]; rfl) call among op gives.gave
      obtain rfl := List.append_cancel_left (grown.symm.trans during.ipLog)
      refine .inr ⟨turn, call, request, room, written, gives, op, _, made.models.follows.ipLog, went.mono fun _ at_ => ?_⟩
      rw [split, PublicObservation.ipSteps, List.filterMap_append, List.filterMap_append]
      exact List.mem_append_right _ (List.mem_append_left _ at_)
  · obtain ⟨_, _, _, _, there, _, _, unit, _⟩ := given here
    have lt := later here here' lt
    refine ⟨lt, ?_, fun ⟨_, _, _, _, _, _, _, _, gives, _, _, wrote, _⟩ => ?_⟩
    · have := units_later (at_ there) unit lt
      rwa [← List.map_take, ← List.map_take] at this
    · obtain ⟨_, _, there, is_, one⟩ := gives.step
      have := writing_later (at_ there) (by rw [is_]; exact ipCallsFraming_one one wrote.1) lt
      rwa [← List.map_take, ← List.map_take] at this
  · obtain ⟨index, step, there, is_, one, count⟩ := writing_place most here
    rw [List.getElem?_map] at there
    obtain ⟨row, stands, rfl⟩ := Option.map_eq_some_iff.mp there
    obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp here
    have inside' := List.Forall₂.length_eq paired ▸ inside
    have wrote := List.Forall₂.get paired inside inside'
    simp only [List.get_eq_getElem, read] at wrote
    obtain ⟨unit, _, _, gave, _⟩ := wrote.udp_frame
    have among : call ∈ row.step.calls := (List.mem_filter.mp (List.mem_filter.mp (one ▸ List.mem_cons_self ..)).1).1
    obtain ⟨k, id, sent_, rfl⟩ := all (calls := row.step.calls) stands (congrArg (IpStepMade.mk · row.step.calls) is_) unit
      (List.mem_filterMap.mpr ⟨call, among, gave⟩)
    exact ⟨k, id, unit.2, sent_, by rw [count, ← List.map_take]; exact written sent_ stands one⟩

#print axioms SentDatagramsWritten.of_ordered
end StackGlue.Poll
