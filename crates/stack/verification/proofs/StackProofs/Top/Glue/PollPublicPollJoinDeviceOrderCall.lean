import StackProofs.Top.Glue.PollNetTraceDeviceReplayCall
import StackProofs.Top.Glue.PollRefusedCalls

/-! # The device calls of one public call, in order

`PublicCall.DeviceOrder` runs the native code of the call again, over the recording device,
from the same state and an empty list: it answers the same, and leaves the same state, with
`entries` for its list. The native code has one answer, so a call has one such list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The same network, on the recording device. -/
abbrev PublicProfile.recording (p : PublicProfile) : PublicProfile :=
  { p with D := p.D × List (PublicDeviceEntry p.D), driver := recordingDevice p.driver }

/-- The same state, with this list beside the device. -/
abbrev PublicProfile.withEntries {p : PublicProfile} (state : p.State) (entries : List (PublicDeviceEntry p.D)) :
    p.recording.State := ⟨state.ifaceState, (state.dev, entries), state.sockets⟩

/-- `entries` are the device calls the native code of this call made: all of them, in
order. A call that takes no device made none. -/
def PublicCall.DeviceOrder {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (entries : List (PublicDeviceEntry p.D)) : Prop :=
  match call with
  | .poll timestamp answer next _ =>
      iface.InterfaceOf.poll p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp before.ifaceState timestamp (before.dev, [])
        before.sockets = ok (answer, (PublicProfile.withEntries next entries).toTuple)
  | .pollEgress timestamp answer next _ =>
      iface.egress.InterfaceOf.poll_egress p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp before.ifaceState timestamp
        (before.dev, []) before.sockets = ok (answer, (PublicProfile.withEntries next entries).toTuple)
  | .pollIngressSingle timestamp answer next _ =>
      iface.ingress.InterfaceOf.poll_ingress_single p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp before.ifaceState timestamp
        (before.dev, []) before.sockets = ok (answer, (PublicProfile.withEntries next entries).toTuple)
  | _ => entries = []

/-- No attempt can be added and none left out. -/
theorem PublicCall.DeviceOrder.unique {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
    {one two : List (PublicDeviceEntry p.D)} (first : call.DeviceOrder one) (second : call.DeviceOrder two) :
    one = two := by
  cases call with
  | poll | pollEgress | pollIngressSingle =>
    exact congrArg (fun r => r.2.2.1.2) (Library.ok_inj (first.symm.trans second))
  | _ => exact first.trans second.symm

/-- The device refused a frame in this call: one of its calls found no room. -/
def PublicCall.Refused {p : PublicProfile} {before after : p.State} (call : PublicCall p before after) : Prop :=
  ∃ entries calls, call.DeviceOrder entries ∧ PublicDeviceOrder p.driver before.dev entries calls after.dev ∧
    ¬ PublicDeviceCall.NoneRefused calls

/-- What a public call showed, with every device call of its native run. -/
structure PublicCall.Ordered {p : PublicProfile} {before after : p.State} (call : PublicCall p before after)
    (start next : PublicModel p) (seen : List (PublicObservation p)) (entries : List (PublicDeviceEntry p.D))
    (calls : List (PublicDeviceCall p.D)) : Prop where
  valid : call.Valid p start next seen
  /-- The entries are those of the native code of this call. -/
  order : call.DeviceOrder entries
  /-- Each is a native call on the device the one before left, from the device of the caller
  to the one returned, and `calls` are the same taken together. -/
  native : PublicDeviceOrder p.driver before.dev entries calls after.dev
  /-- Each at the clamped time of the caller, and the frames are those of `seen`, in order. -/
  receipt : call.DeviceReceipt seen calls

#print axioms PublicCall.DeviceOrder.unique

end StackGlue.Poll
