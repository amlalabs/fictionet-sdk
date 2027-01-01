import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep

/-! # Device calls that are all asks for room

`PublicDeviceCall.AsksOnly calls` says every call of the list is an ask for room: one the
device refused, or one it met, with the send. So the list has no receive, with a frame or
without. A native step makes such calls only. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type} {driver : device.Device D} {now : fictionet_core.Time}

/-- Every call among these is an ask for room: refused, or met and sent. -/
def PublicDeviceCall.AsksOnly (calls : List (PublicDeviceCall D)) : Prop :=
  ∀ call ∈ calls, (∃ now len, call = .noRoom now len) ∨ ∃ now write, call = .wrote now write

theorem PublicDeviceCall.AsksOnly.nil : PublicDeviceCall.AsksOnly ([] : List (PublicDeviceCall D)) :=
  fun _ here => (nomatch here)

theorem PublicDeviceCall.AsksOnly.append {one two : List (PublicDeviceCall D)}
    (first : PublicDeviceCall.AsksOnly one) (second : PublicDeviceCall.AsksOnly two) :
    PublicDeviceCall.AsksOnly (one ++ two) :=
  fun call here => (List.mem_append.mp here).elim (first call) (second call)

/-- A native step asks for room at most once, and takes no frame. -/
theorem PublicStepOrder.asksOnly {bareTransport : Bool} {dev next : D} {went : iface.Went}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (step : PublicStepOrder driver now bareTransport dev went entries calls next) :
    PublicDeviceCall.AsksOnly calls := by
  cases step with
  | idle | inside | later => exact .nil
  | full => exact fun _ here => .inl ⟨_, _, List.mem_singleton.mp here⟩
  | sent => exact fun _ here => .inr ⟨_, _, List.mem_singleton.mp here⟩

#print axioms PublicStepOrder.asksOnly

end StackGlue.Poll
