import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNetTraceReplay

/-! # The whole-stack statement, `CallShows.frames`: the frames on record are the ones the device gave and took

The clause (Acceptance/WholeStack.lean) says of the Link events of one call: the frames that passed are
the frames read that are no longer than the receive limit, then the frames written. The trace
theorem of the stack has, for each call (`PublicCall.Valid`): Link counts the frames the device events
show, a frame read is within the limit and one past it is not. This file joins the two, for the Link
events the call showed (`links seen`), the frames `rx` its run took from the device and the writes
`tx` it made, in the order `PublicCall.DeviceCalls` gives them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- A frame Link counted, as the text names it. -/
def asPassed : LinkDeviceFrame → Option Passed
  | .received frame => some (.came frame)
  | .transmitted frame => some (.went frame)
  | .refused => none

/-- The text reads the frames off the events of Link as the trace theorem does. -/
theorem framesPassed_eq (events : List LinkEv) : framesPassed events = (linkDeviceFrames events).filterMap asPassed := by
  unfold framesPassed linkDeviceFrames
  rw [List.filterMap_filterMap]
  congr 1
  funext event
  cases event with
  | down d => cases d <;> rfl
  | _ => rfl

/-- What Link counts of a device event at the receive limit `limit`. -/
def keptAt {D : Type} (limit : Nat) : PublicDeviceEvent D → Option LinkDeviceFrame
  | .received frame => if frame.val.length ≤ limit then some (.received frame.val) else none
  | .transmitted write => some (.transmitted write.operation.emitted.val)

open PublicObservation in
/-- The frames Link counts are the device events but for the frames past the limit. -/
theorem deviceLinkFrames_keptAt {p : PublicProfile} {limit : Nat} : ∀ (seen : List (PublicObservation p)),
    (∀ frame ∈ framesRead seen, frame.length ≤ limit) →
    (∀ frame ∈ framesOverLimit seen, limit < frame.length) →
    deviceLinkFrames seen = (device seen).filterMap (keptAt limit)
  | [], _, _ => rfl
  | o :: rest, read, over => by
    have ih := deviceLinkFrames_keptAt (limit := limit) rest
      (fun frame h => read frame (by
        unfold framesRead at h ⊢; rw [List.filterMap_cons]; split <;> simp [h]))
      (fun frame h => over frame (by
        unfold framesOverLimit at h ⊢; rw [List.filterMap_cons]; split <;> simp [h]))
    cases o with
    | received f =>
      have short : f.val.length ≤ limit := read f (by simp [framesRead])
      simp [deviceLinkFrames, device, keptAt, short] at ih ⊢; exact ih
    | overLimit f =>
      have long : ¬ f.val.length ≤ limit := Nat.not_le.mpr (over f (by simp [framesOverLimit]))
      simp [deviceLinkFrames, device, keptAt, long] at ih ⊢; exact ih
    | transmitted w => simp [deviceLinkFrames, device, keptAt] at ih ⊢; exact ih
    | _ => simp [deviceLinkFrames, device] at ih ⊢; exact ih

theorem kept_received {D : Type} (limit : Nat) (rx : List (Slice U8)) :
    ((rx.map (PublicDeviceEvent.received (D := D))).filterMap (keptAt limit)).filterMap asPassed =
      ((rx.map (·.val)).filter (·.length ≤ limit)).map Passed.came := by
  induction rx with
  | nil => rfl
  | cons f rest ih =>
    by_cases short : f.val.length ≤ limit <;> simpa [keptAt, asPassed, short] using ih

theorem kept_transmitted {D : Type} (limit : Nat) (tx : List (DeviceTransmitFrame D)) :
    ((tx.map PublicDeviceEvent.transmitted).filterMap (keptAt limit)).filterMap asPassed =
      (tx.map (·.operation.emitted.val)).map Passed.went := by
  induction tx with
  | nil => rfl
  | cons w rest ih => simpa [keptAt, asPassed] using ih

/-- The device events of a call are frames taken, then frames written. -/
theorem device_in_order {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {events : List (PublicDeviceEvent p.D)} (calls : call.DeviceCalls events) :
    ∃ (rx : List (Slice U8)) (tx : List (DeviceTransmitFrame p.D)),
      events = rx.map .received ++ tx.map .transmitted := by
  unfold PublicCall.DeviceCalls at calls
  split at calls
  · obtain ⟨_, frames, writes, _, _, _, shown⟩ := calls
    exact ⟨frames, writes, shown⟩
  · obtain ⟨_, _, writes, _, _, shown⟩ := calls
    exact ⟨[], writes, by simpa using shown⟩
  · obtain ⟨_, _, _, _, _, _, frame, _, shown⟩ := calls
    exact ⟨frame.toList, [], by simpa using shown⟩
  · exact ⟨[], [], by simpa using calls⟩

/-- The frames that passed in one call are the frames its run took from the device that are within
the receive limit the call began with, then the frames it wrote. -/
theorem frames_shown {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {start next : PublicModel p} {seen : List (PublicObservation p)} (valid : call.Valid p start next seen)
    {rx : List (Slice U8)} {tx : List (DeviceTransmitFrame p.D)}
    (order : PublicObservation.device seen = rx.map .received ++ tx.map .transmitted) :
    framesPassed (PublicObservation.links seen) =
      ((rx.map (·.val)).filter (·.length ≤ before.ifaceState.stack.link.receive_limit.val)).map .came ++
        (tx.map (·.operation.emitted.val)).map .went := by
  rw [framesPassed_eq, valid.frames, deviceLinkFrames_keptAt seen valid.read valid.overLimit, order,
    List.filterMap_append, List.filterMap_append, kept_received, kept_transmitted]

/-- The same at the receive limit the program knows before the call: the clause as the text has it,
for the Link events the call showed. -/
theorem frames_at_limit {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {start next : PublicModel p} {seen : List (PublicObservation p)} (valid : call.Valid p start next seen)
    {g : Program} (limit : g.limit = before.ifaceState.stack.link.receive_limit)
    {rx : List (Slice U8)} {tx : List (DeviceTransmitFrame p.D)}
    (order : PublicObservation.device seen = rx.map .received ++ tx.map .transmitted) :
    framesPassed (PublicObservation.links seen) =
      ((rx.map (·.val)).filter (·.length ≤ g.limit.val)).map .came ++
        (tx.map (·.operation.emitted.val)).map .went := by
  rw [limit]
  exact frames_shown valid order

#print axioms frames_at_limit

end StackAccept
