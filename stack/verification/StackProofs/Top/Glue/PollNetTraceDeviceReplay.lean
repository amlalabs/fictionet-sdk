import StackProofs.Top.Glue.PollNetTraceDeviceReplayCall
import StackProofs.Top.Glue.PollNetTraceDeviceReplayBareIp

/-! # The device calls of a whole trace

`PublicDeviceReplay` follows the same trace, models and observations as `PublicReplay`,
with the device calls of each public call beside them. It holds for every `PublicReplay`.
Its whole list runs from the device at the start of the trace to the one at its end, and
shows every frame that crossed: those read, those past the receive limit, and those
written, on Ethernet and on bare IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `Holds` is what is kept of the state, the model and the observations of each call. -/
inductive PublicDeviceReplay (p : PublicProfile)
    (Holds : p.State → PublicModel p → List (PublicObservation p) → Prop) :
    {before after : p.State} → PublicTrace p before after → PublicModel p → PublicModel p →
    List (PublicObservation p) → List (PublicDeviceCall p.D) → Prop where
  | nil (state : p.State) (model : PublicModel p) : PublicDeviceReplay p Holds (.nil state) model model [] []
  | cons {before middle after : p.State} {call : PublicCall p before middle} {rest : PublicTrace p middle after}
      {start next final : PublicModel p} {head tail : List (PublicObservation p)}
      {calls more : List (PublicDeviceCall p.D)} (step : call.Valid p start next head)
      (receipt : call.DeviceReceipt head calls) (holds : Holds middle next head)
      (continued : PublicDeviceReplay p Holds rest next final tail more) :
      PublicDeviceReplay p Holds (.cons call rest) start final (head ++ tail) (calls ++ more)

variable {p : PublicProfile} {Holds : p.State → PublicModel p → List (PublicObservation p) → Prop}
variable {initial final : p.State} {trace : PublicTrace p initial final} {start last : PublicModel p}
variable {seen : List (PublicObservation p)} {calls : List (PublicDeviceCall p.D)}

theorem PublicDeviceReplay.replay (device : PublicDeviceReplay p Holds trace start last seen calls) :
    PublicReplay p trace start last seen := by
  induction device with
  | nil state model => exact .nil state model
  | cons step _ _ _ ih => exact .cons step ih

/-- Every replay has its device calls. -/
theorem PublicReplay.device (replay : PublicReplay p trace start last seen) :
    ∃ calls, PublicDeviceReplay p (fun _ _ _ => True) trace start last seen calls := by
  induction replay with
  | nil state model => exact ⟨[], .nil state model⟩
  | cons step _ ih =>
    obtain ⟨calls, receipt⟩ := step.deviceReceipt
    obtain ⟨more, rest⟩ := ih
    exact ⟨_, .cons step receipt trivial rest⟩

/-- One run of the device over the whole trace. -/
theorem PublicDeviceReplay.run (device : PublicDeviceReplay p Holds trace start last seen calls) :
    PublicDeviceRun p.driver initial.dev calls final.dev := by
  induction device with
  | nil state _ => exact .done state.dev
  | cons _ receipt _ _ ih => exact receipt.run.append ih

theorem PublicDeviceReplay.shown (device : PublicDeviceReplay p Holds trace start last seen calls) :
    calls.filterMap PublicDeviceCall.frame = PublicObservation.physical seen := by
  induction device with
  | nil => rfl
  | cons _ receipt _ _ ih => rw [List.filterMap_append, receipt.shown, ih, PublicObservation.physical_append]

theorem PublicDeviceReplay.writesExplained {medium : fictionet_layer_link.Medium}
    (device : PublicDeviceReplay p Holds trace start last seen calls)
    (each : ∀ state model seen, Holds state model seen → PublicObservation.WritesExplained medium seen) :
    PublicObservation.WritesExplained medium seen := by
  induction device with
  | nil => exact ⟨fun _ no => (nomatch no), rfl⟩
  | cons _ _ holds _ ih => exact (each _ _ _ holds).append ih

/-- Laws for the calls that also say that the model has every write. -/
theorem public_trace_device_replays
    (laws : ∀ {before after : p.State} (call : PublicCall p before after) {model : PublicModel p},
      PublicReached p before model → ∃ next seen, call.Valid p model next seen ∧ PublicReached p after next ∧
        PublicObservation.WritesExplained model.base.medium seen)
    (trace : PublicTrace p initial final) (reached : PublicReached p initial start) :
    ∃ last seen calls, PublicDeviceReplay p (fun state model seen => PublicReached p state model ∧
        PublicObservation.WritesExplained start.base.medium seen) trace start last seen calls ∧
      PublicReached p final last := by
  suffices ∀ medium, start.base.medium = medium → ∃ last seen calls,
      PublicDeviceReplay p (fun state model seen => PublicReached p state model ∧
        PublicObservation.WritesExplained medium seen) trace start last seen calls ∧ PublicReached p final last from
    this _ rfl
  intro medium same
  induction trace generalizing start with
  | nil state => exact ⟨start, [], [], .nil state start, reached⟩
  | cons call _ ih =>
    obtain ⟨next, head, valid, there, explained⟩ := laws call reached
    obtain ⟨calls, receipt⟩ := valid.deviceReceipt
    obtain ⟨last, tail, more, rest, done⟩ := ih there (by rw [valid.follows.base]; exact same)
    exact ⟨last, _, _, .cons valid receipt ⟨there, same ▸ explained⟩ rest, done⟩

/-- What a whole trace says of the device. -/
structure PublicProfile.DeviceCallsValid (p : PublicProfile) (initial final : p.State) (start : PublicModel p)
    (seen : List (PublicObservation p)) (calls : List (PublicDeviceCall p.D)) : Prop where
  run : PublicDeviceRun p.driver initial.dev calls final.dev
  shown : calls.filterMap PublicDeviceCall.frame = PublicObservation.physical seen
  /-- The frames in Link's history are those read and every one written. -/
  frames : linkDeviceFrames (PublicObservation.links seen) = PublicObservation.modelFrames seen
  bypass : ∀ op, .transmitted (.fromIp op) ∈ seen → start.base.medium = .Ip
  /-- On bare IP the frames written are the datagrams IP wrote. -/
  bareIp : start.base.medium = .Ip → PublicObservation.writtenOctets seen = ipUnits (PublicObservation.ips seen)

/-- The device clause for the headline. -/
theorem PublicReplay.deviceCallsValid (replay : PublicReplay p trace start last seen)
    (from_ : PublicReached p initial start) (to_ : PublicReached p final last)
    (explained : PublicObservation.WritesExplained start.base.medium seen) :
    ∃ calls, PublicDeviceReplay p (fun _ _ _ => True) trace start last seen calls ∧
      p.DeviceCallsValid initial final start seen calls := by
  obtain ⟨calls, device⟩ := replay.device
  exact ⟨calls, device, device.run, device.shown, explained.frames, explained.bypass,
    replay.follows.bare_ip_writes from_ to_ explained⟩

#print axioms PublicDeviceReplay.replay
#print axioms PublicReplay.device
#print axioms PublicDeviceReplay.run
#print axioms PublicDeviceReplay.shown
#print axioms PublicDeviceReplay.writesExplained
#print axioms public_trace_device_replays
#print axioms PublicReplay.deviceCallsValid

end StackGlue.Poll
