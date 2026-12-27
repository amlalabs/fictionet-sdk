import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.Frames
import StackProofs.Top.Accept.RecordsOf

/-! # The whole-stack statement, the frames of a call, for the step of the run

The clause is `CallShows.frames` (Acceptance/WholeStack.lean): the frames Link counts in what the
call added are the frames the step read, but for those past the receive limit, and then the frames
it wrote. Here for a call of the trace: `step` is the step of its run (`RunStepOf`), and what the
call added is what the stack's step for it showed (`recordsSeen seen items`, with `seen` the
list of `PublicCall.Ordered`, which the trace theorem gives for every call from a reached state).

`run_lists` says what the frames of the run's step are: those the device events of `seen` show, the
ones read first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

private def readOf : PublicPhysicalFrame p.D → Option (List U8)
  | .read frame | .tooLong frame => some frame.val
  | .written _ => none

private def writtenOf : PublicPhysicalFrame p.D → Option (List U8)
  | .written write => some write.operation.emitted.val
  | _ => none

private def eventRead : PublicDeviceEvent p.D → Option (List U8)
  | .received frame => some frame.val
  | .transmitted _ => none

private def eventWritten : PublicDeviceEvent p.D → Option (List U8)
  | .transmitted write => some write.operation.emitted.val
  | .received _ => none

private theorem readIn_frames (calls : List (PublicDeviceCall p.D)) :
    readIn calls = (calls.filterMap PublicDeviceCall.frame).filterMap readOf := by
  unfold readIn
  rw [List.filterMap_filterMap]
  congr 1
  funext call
  cases call with
  | received now limit frame =>
    by_cases long : limit.val < frame.length
    · simp only [PublicDeviceCall.frame, long, ite_true, Option.bind_some, readOf]
    · simp only [PublicDeviceCall.frame, long, ite_false, Option.bind_some, readOf]
  | _ => rfl

private theorem wroteIn_frames (calls : List (PublicDeviceCall p.D)) :
    wroteIn calls = (calls.filterMap PublicDeviceCall.frame).filterMap writtenOf := by
  unfold wroteIn
  rw [List.filterMap_filterMap]
  congr 1
  funext call
  cases call with
  | received now limit frame =>
    by_cases long : limit.val < frame.length
    · simp only [PublicDeviceCall.frame, long, ite_true, Option.bind_some, writtenOf]
    · simp only [PublicDeviceCall.frame, long, ite_false, Option.bind_some, writtenOf]
  | _ => rfl

private theorem physical_read (seen : List (PublicObservation p)) :
    (PublicObservation.physical seen).filterMap readOf = (PublicObservation.device seen).filterMap eventRead := by
  unfold PublicObservation.physical PublicObservation.device
  rw [List.filterMap_filterMap, List.filterMap_filterMap]
  congr 1
  funext o
  cases o <;> rfl

private theorem physical_written (seen : List (PublicObservation p)) :
    (PublicObservation.physical seen).filterMap writtenOf =
      (PublicObservation.device seen).filterMap eventWritten := by
  unfold PublicObservation.physical PublicObservation.device
  rw [List.filterMap_filterMap, List.filterMap_filterMap]
  congr 1
  funext o
  cases o <;> rfl

private theorem read_split (rx : List (Slice U8)) (tx : List (DeviceTransmitFrame p.D)) :
    (rx.map PublicDeviceEvent.received ++ tx.map PublicDeviceEvent.transmitted).filterMap eventRead =
      rx.map (·.val) := by
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
  have none_ : tx.filterMap (eventRead (p := p) ∘ PublicDeviceEvent.transmitted) = [] :=
    List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
  have all : rx.filterMap (eventRead (p := p) ∘ PublicDeviceEvent.received) = rx.map (·.val) := by
    rw [← List.filterMap_eq_map]; rfl
  rw [none_, all, List.append_nil]

private theorem written_split (rx : List (Slice U8)) (tx : List (DeviceTransmitFrame p.D)) :
    (rx.map PublicDeviceEvent.received ++ tx.map PublicDeviceEvent.transmitted).filterMap eventWritten =
      tx.map (·.operation.emitted.val) := by
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
  have none_ : rx.filterMap (eventWritten (p := p) ∘ PublicDeviceEvent.received) = [] :=
    List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
  have all : tx.filterMap (eventWritten (p := p) ∘ PublicDeviceEvent.transmitted) =
      tx.map (·.operation.emitted.val) := by
    rw [← List.filterMap_eq_map]; rfl
  rw [none_, all, List.nil_append]

/-- The device events of a call are the frames it took, then the frames it wrote. -/
theorem device_read_then_written {before after : p.State} {call : PublicCall p before after}
    {events : List (PublicDeviceEvent p.D)} (shown : call.DeviceCalls events) :
    ∃ (rx : List (Slice U8)) (tx : List (DeviceTransmitFrame p.D)),
      events = rx.map .received ++ tx.map .transmitted := by
  cases call with
  | poll =>
    obtain ⟨_, frames, writes, _, _, _, rfl⟩ := shown
    exact ⟨frames, writes, rfl⟩
  | pollEgress =>
    obtain ⟨_, _, writes, _, _, rfl⟩ := shown
    exact ⟨[], writes, rfl⟩
  | pollIngressSingle =>
    obtain ⟨_, _, _, _, _, _, frame, _, rfl⟩ := shown
    exact ⟨frame.toList, [], (List.append_nil _).symm⟩
  | _ =>
    obtain rfl : events = [] := shown
    exact ⟨[], [], rfl⟩

/-- The frames of the step of the run are those the device events of the stack's step show. -/
theorem run_lists {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    (ordered : call.Ordered m next seen entries calls) {step : Step} (ran : RunStepOf call step)
    {rx : List (Slice U8)} {tx : List (DeviceTransmitFrame p.D)}
    (order : PublicObservation.device seen = rx.map .received ++ tx.map .transmitted) :
    step.read = rx.map (·.val) ∧ step.wrote = tx.map (·.operation.emitted.val) := by
  obtain ⟨-, entries', calls', order', native', read, wrote, -⟩ := ran
  obtain rfl := order'.unique ordered.order
  obtain ⟨sameRead, sameWrote, -⟩ := deviceLists_unique native' ordered.native
  constructor
  · rw [read, sameRead, readIn_frames, ordered.receipt.shown, physical_read, order, read_split]
  · rw [wrote, sameWrote, wroteIn_frames, ordered.receipt.shown, physical_written, order, written_split]

/-- **`CallShows.frames`** for a call of the trace: the step of its run, and the records the
stack's step for the call added. -/
theorem run_frames {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    (ordered : call.Ordered m next seen entries calls) {g : Program}
    (limit : g.limit = before.ifaceState.stack.link.receive_limit) {step : Step} (ran : RunStepOf call step)
    (items : List UdpItem) :
    framesPassed (recordsSeen seen items).linkEvents =
      (step.read.filter (·.length ≤ g.limit.val)).map .came ++ step.wrote.map .went := by
  obtain ⟨rx, tx, order⟩ := device_read_then_written ordered.valid.device
  obtain ⟨read, wrote⟩ := run_lists ordered ran order
  rw [read, wrote]
  exact frames_at_limit (rx := rx) ordered.valid limit order

#print axioms run_lists
#print axioms run_frames

end StackAccept
