import StackProofs.Top.Glue.PollNetTraceDeviceReplayRun

/-! # The device calls of one public call

They are read from what `PublicCall.Valid` already holds. Nothing more is asked. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The time a call gives the device: the caller's, as the interface clamped it. Only
`poll`, `poll_egress` and `poll_ingress_single` take a device. -/
def PublicCall.DeviceTime {before after : p.State} (call : PublicCall p before after) (now : time.Instant) : Prop :=
  match call with
  | .poll timestamp .. | .pollEgress timestamp .. | .pollIngressSingle timestamp .. =>
      ∃ timed, iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (now, timed)
  | _ => False

/-- The device calls of one public call, from the device before it to the one it returned. -/
structure PublicCall.DeviceReceipt {before after : p.State} (call : PublicCall p before after)
    (seen : List (PublicObservation p)) (calls : List (PublicDeviceCall p.D)) : Prop where
  run : PublicDeviceRun p.driver before.dev calls after.dev
  /-- Every frame that crossed is shown, in the order it crossed, the long ones as such. -/
  shown : calls.filterMap PublicDeviceCall.frame = PublicObservation.physical seen
  time : ∀ device ∈ calls, call.DeviceTime device.now
  limit : ∀ now limit frame, .received now limit frame ∈ calls → limit = before.ifaceState.stack.link.receive_limit

/-- A call that takes no device asks nothing of it and returns the same one. -/
theorem PublicCall.DeviceReceipt.untouched {before after : p.State} {call : PublicCall p before after}
    {seen : List (PublicObservation p)} {calls : List (PublicDeviceCall p.D)} (receipt : call.DeviceReceipt seen calls)
    (none_ : ∀ now, ¬ call.DeviceTime now) : calls = [] ∧ after.dev = before.dev := by
  cases calls with
  | nil => exact ⟨rfl, receipt.run.none_asked⟩
  | cons first _ => exact (none_ _ (receipt.time first (.head _))).elim

/-- What an event of the device is as a frame that crossed, at this receive limit. -/
private def eventFrame (limit : Usize) : PublicDeviceEvent p.D → PublicPhysicalFrame p.D
  | .received frame => if limit.val < frame.length then .tooLong frame else .read frame
  | .transmitted write => .written write

private theorem physical_of_events {before after : p.State} {call : PublicCall p before after}
    {start next : PublicModel p} {seen : List (PublicObservation p)} (valid : call.Valid p start next seen) :
    PublicObservation.physical seen =
      (PublicObservation.device seen).map (eventFrame before.ifaceState.stack.link.receive_limit) := by
  have read := valid.read
  have over := valid.overLimit
  clear valid
  unfold PublicObservation.physical PublicObservation.device
  unfold PublicObservation.framesRead at read
  unfold PublicObservation.framesOverLimit at over
  induction seen with
  | nil => rfl
  | cons first rest ih =>
    have tail := ih (fun frame here => read frame (by
        obtain ⟨o, mem, is⟩ := List.mem_filterMap.mp here
        exact List.mem_filterMap.mpr ⟨o, .tail _ mem, is⟩))
      (fun frame here => over frame (by
        obtain ⟨o, mem, is⟩ := List.mem_filterMap.mp here
        exact List.mem_filterMap.mpr ⟨o, .tail _ mem, is⟩))
    cases first with
    | received f =>
      have fits := read f (List.mem_filterMap.mpr ⟨_, .head _, rfl⟩)
      simp only [List.filterMap_cons, List.map_cons, tail, eventFrame, Nat.not_lt.mpr fits, ↓reduceIte]
    | overLimit f =>
      have long := over f (List.mem_filterMap.mpr ⟨_, .head _, rfl⟩)
      simp only [List.filterMap_cons, List.map_cons, tail, eventFrame, long, ↓reduceIte]
    | transmitted w => simp only [List.filterMap_cons, List.map_cons, tail, eventFrame]
    | _ => simpa only [List.filterMap_cons] using tail

theorem PublicCall.Valid.deviceReceipt {before after : p.State} {call : PublicCall p before after}
    {start next : PublicModel p} {seen : List (PublicObservation p)} (valid : call.Valid p start next seen) :
    ∃ calls, call.DeviceReceipt seen calls := by
  have device := valid.device
  cases call with
  | poll timestamp answer _ ran =>
    obtain ⟨input, frames, writes, prepared, rx, tx, events⟩ := device
    obtain ⟨tick, timed, _, _, advance, _, _, path⟩ := pollBeforeEgress_first_socket_phase p.driver p.tcp p.udp prepared
    have time : input.now = tick := by cases path <;> rfl
    obtain ⟨calls, run, shown, times, none_⟩ := tx.run
    refine ⟨frames.map (.received input.now before.ifaceState.stack.link.receive_limit) ++ [.nothing input.now] ++ calls,
      (rx.run _).append run, ?_, ?_, ?_⟩
    · rw [List.filterMap_append, List.filterMap_append, shown, physical_of_events valid, events,
        List.map_append]
      simp only [List.filterMap_map, List.map_map]
      rw [show (PublicDeviceCall.frame ∘ PublicDeviceCall.received input.now
          before.ifaceState.stack.link.receive_limit : Slice U8 → Option (PublicPhysicalFrame p.D)) =
          some ∘ (eventFrame before.ifaceState.stack.link.receive_limit ∘ .received) from rfl,
        List.filterMap_eq_map, show [PublicDeviceCall.nothing (D := p.D) input.now].filterMap PublicDeviceCall.frame = []
          from rfl, List.append_nil]
      rfl
    · intro call here
      refine ⟨timed, ?_⟩
      have : call.now = input.now := by
        rcases List.mem_append.mp here with here | here
        · rcases List.mem_append.mp here with here | here
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; rfl
          · rw [List.mem_singleton.mp here]; rfl
        · exact times call here
      rw [this, time]; exact advance
    · intro now limit frame here
      rcases List.mem_append.mp here with here | here
      · rcases List.mem_append.mp here with here | here
        · obtain ⟨_, _, same⟩ := List.mem_map.mp here
          cases same; rfl
        · cases List.mem_singleton.mp here
      · exact (none_ _ _ _ here).elim
  | pollEgress timestamp answer _ ran =>
    obtain ⟨eff, timed, writes, advance, tx, events⟩ := device
    obtain ⟨calls, run, shown, times, none_⟩ := tx.run
    refine ⟨calls, run, ?_, fun call here => ⟨timed, by rw [times call here]; exact advance⟩,
      fun _ _ _ here => (none_ _ _ _ here).elim⟩
    rw [shown, physical_of_events valid, events, List.map_map]
    rfl
  | pollIngressSingle timestamp answer _ ran =>
    obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, native, events⟩ := device
    have same := native.device
    have received := native.receive
    cases received with
    | empty receive =>
      rw [same] at receive
      refine ⟨[.nothing eff], .nothing receive (.done _), ?_, ?_, ?_⟩
      · rw [physical_of_events valid, events]; rfl
      · intro call here
        rw [List.mem_singleton.mp here]; exact ⟨timed, native.advance⟩
      · intro _ _ _ here; cases List.mem_singleton.mp here
    | frame receive _ _ _ _ release _ _ _ =>
      rw [same] at receive
      refine ⟨[.received eff before.ifaceState.stack.link.receive_limit _], .received receive release (.done _), ?_, ?_, ?_⟩
      · rw [physical_of_events valid, events]; rfl
      · intro call here
        rw [List.mem_singleton.mp here]; exact ⟨timed, native.advance⟩
      · intro _ _ _ here
        cases List.mem_singleton.mp here; rfl
  | setHardwareAddr _ _ _ _ _ ran =>
    have same : after.dev = before.dev := by cases ran <;> rfl
    exact ⟨[], by rw [same]; exact .done _,
      by rw [physical_of_events valid, show PublicObservation.device seen = [] from device]; rfl,
      fun _ no => (nomatch no), fun _ _ _ no => (nomatch no)⟩
  | _ =>
    exact ⟨[], .done _, by rw [physical_of_events valid, show PublicObservation.device seen = [] from device]; rfl,
      fun _ no => (nomatch no), fun _ _ _ no => (nomatch no)⟩

#print axioms PublicCall.DeviceReceipt.untouched
#print axioms PublicCall.Valid.deviceReceipt

end StackGlue.Poll
