import StackProofs.Top.Glue.PollNetTraceDeviceReplayRun

/-! # On bare IP each frame written is the datagram IP wrote

A transport on bare IP writes IP's datagram to the device itself, and the native Link is
not called: such a write is `fromIp`. In the model IP hands every datagram to Link, and
a bare IP Link puts it on the medium as it is. So the model's Link history has one frame
for each unit of IP, whichever way the native code wrote it.

`modelFrames` counts both kinds of write, and `WritesExplained` says that Link's history
has them all, and that only bare IP has writes of the second kind. Then on bare IP the
frames written are IP's units, the same octets in the same order.

`PublicCall.Valid.frames` counts both kinds too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-- The octets of the units IP gave down, in order. -/
def ipUnits (events : List IpEv) : List (List U8) :=
  (downs events).filterMap fun | .unit _ octets => some octets | _ => none

namespace PublicObservation

variable {p : PublicProfile}

/-- The octets written through the native Link. -/
def linkedOctets (seen : List (PublicObservation p)) : List (List U8) :=
  seen.filterMap fun | .transmitted (.throughLink op) => some op.emitted.val | _ => none

/-- The frames read and every frame written, through the native Link or past it. -/
def modelFrames (seen : List (PublicObservation p)) : List LinkDeviceFrame :=
  seen.filterMap fun
    | .received f => some (.received f.val)
    | .transmitted w => some (.transmitted w.operation.emitted.val)
    | _ => none

@[simp] theorem modelFrames_append (a b : List (PublicObservation p)) :
    modelFrames (a ++ b) = modelFrames a ++ modelFrames b := List.filterMap_append

/-- No frame is written that the model does not have. -/
structure WritesExplained (medium : fictionet_layer_link.Medium) (seen : List (PublicObservation p)) : Prop where
  /-- Only a transport on bare IP writes past the native Link. -/
  bypass : ∀ op, .transmitted (.fromIp op) ∈ seen → medium = .Ip
  frames : linkDeviceFrames (links seen) = modelFrames seen

theorem WritesExplained.append {medium : fictionet_layer_link.Medium} {a b : List (PublicObservation p)}
    (first : WritesExplained medium a) (next : WritesExplained medium b) : WritesExplained medium (a ++ b) where
  bypass op here := (List.mem_append.mp here).elim (first.bypass op) (next.bypass op)
  frames := by rw [links_append, linkDeviceFrames_append, first.frames, next.frames, modelFrames_append]

end PublicObservation

/-- The frames an event of Link put on the medium. -/
private def wire (d : _root_.Link.Calls.Down) : Option _root_.Link.Bytes :=
  match d with | .frame octets => some octets | _ => none

/-- The datagrams an event of Link took from IP. -/
private def asked (w : _root_.Link.Calls.Above) : Option _root_.Link.Bytes :=
  match w with | .send frame => some frame.bytes | _ => none

/-- On bare IP an event puts on the medium exactly the datagrams it took. -/
private theorem event_passes {cfg : _root_.Link.Calls.Config} (bare : cfg.bareIp = true) {cs cs' : LinkConfigState}
    {event : LinkConfigEv} (step : LinkConfigStep cfg cs event cs') :
    ((linkConfigRfc cfg).down event).filterMap wire = ((linkConfigRfc cfg).above event).filterMap asked := by
  have bare' : (effectiveConfig cfg cs).bareIp = true := bare
  cases event with
  | normal event =>
    have step := step.1
    cases event with
    | station inner =>
      obtain ⟨_, _, _, _, _, _, taken | ethernet⟩ := step
      · subst taken; rfl
      · rw [bare'] at ethernet; cases ethernet
    | na | ns | dadNs | rs | send6 =>
      have ethernet := step.2.1
      rw [bare'] at ethernet
      cases ethernet
    | _ => rfl
  | _ => rfl

private theorem log_passes {cfg : _root_.Link.Calls.Config} (bare : cfg.bareIp = true) {log : List LinkConfigEv}
    (allowed : (linkConfigRfc cfg).Allowed log) :
    ((linkConfigRfc cfg).madeDown log).filterMap wire =
      (log.flatMap (linkConfigRfc cfg).above).filterMap asked := by
  obtain ⟨_, runs⟩ := allowed
  unfold Machines.Rfc.madeDown
  induction runs with
  | nil _ => rfl
  | snoc _ step ih =>
    simp only [List.flatMap_append, List.filterMap_append, ih, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [event_passes bare step]

private theorem downs_read {items : List (Item fictionet_interface_frames.Device fictionet_interface_frames.Device)}
    {made : List _root_.Link.Calls.Down} (read : List.Forall₂ _root_.Link.Calls.linkReading.down items made) :
    (items.filterMap fun | .unit _ octets => some octets | _ => none).map (·.map _root_.Link.ofWire) =
      made.filterMap wire := by
  induction read with
  | nil => rfl
  | @cons item out _ _ one _ ih =>
    cases item with
    | unit request octets =>
      obtain rfl : out = .frame (octets.map _root_.Link.ofWire) := one
      simp only [List.filterMap_cons, List.map_cons, ih, wire]
    | refusal why => exact one.elim
    | request asks =>
      obtain rfl : out = .deviceRequest := one
      simp only [List.filterMap_cons, ih, wire]

private theorem aboves_read (done events : List PollLinkEv) :
    ((aboves events).filterMap fun | .unit _ octets => some octets | _ => none).map (·.map _root_.Link.ofWire) =
      (tookAbove _root_.Link.Calls.linkReading done events).filterMap asked := by
  induction events generalizing done with
  | nil => rfl
  | cons event rest ih =>
    have tail := ih (done ++ [event])
    simp only [tookAbove, List.filterMap_append, ← tail]
    cases event with
    | above item =>
      cases item with
      | call query => rcases query with (_ | _) | (_ | _) | _ | _ | _ <;> rfl
      | _ => rfl
    | _ => rfl

/-- In any history of a bare IP Link, the frames written are the units taken from above. -/
theorem bareIp_written_are_units {cfg : _root_.Link.Calls.Config} {log : List LinkConfigEv} {events : List PollLinkEv}
    (bare : cfg.bareIp = true) (kept : Kept (linkConfigRfc cfg) _root_.Link.Calls.linkReading log events) :
    ((downs events).filterMap fun | .unit _ octets => some octets | _ => none) =
      (aboves events).filterMap fun | .unit _ octets => some octets | _ => none := by
  refine List.map_injective_iff.mpr (List.map_injective_iff.mpr fun _ _ h => LinkNdHostRfc.ofWire_inj h) ?_
  rw [downs_read kept.down, log_passes bare kept.allowed, kept.above, aboves_read []]

variable {p : PublicProfile}

/-- The octets of the frames written, of a Link history. -/
private def writtenOf : LinkDeviceFrame → Option (List U8)
  | .transmitted octets => some octets
  | .received _ | .refused => none

/-- A bare IP relation is one of a configuration that says so. -/
private theorem bare_of_reached {state : p.State} {m : PublicModel p} (at_ : PublicReached p state m)
    (medium : m.base.medium = .Ip) : m.base.linkCfg.bareIp = true := by
  have rel : ∃ link, m.base.link.Rel₁ link m.linkLog m.linkEvents := by
    rcases at_.lower.lower with staged | still
    · exact ⟨_, m.base.linkClock.at_target staged.link⟩
    · exact ⟨_, still.link⟩
  obtain ⟨link, rel⟩ := rel
  rw [m.base.linkRel, medium] at rel
  obtain ⟨⟨_, body⟩, -⟩ := rel
  exact body.inv.bareIp_true

/-- At a reached state on bare IP: the frames of Link's history are the units of IP's. -/
private theorem reached_units {state : p.State} {m : PublicModel p} (at_ : PublicReached p state m)
    (medium : m.base.medium = .Ip) : (linkDeviceFrames m.linkEvents).filterMap writtenOf = ipUnits m.ipEvents := by
  have kept := at_.crossed.lower.lower
  rw [m.base.linkRfc] at kept
  have same := bareIp_written_are_units (bare_of_reached at_ medium) kept
  rw [at_.crossed.lower.linked.down] at same
  unfold linkDeviceFrames ipUnits
  rw [List.filterMap_filterMap]
  rw [List.filterMap_map] at same
  refine Eq.trans ?_ (same.trans (List.filterMap_congr fun item _ => by cases item <;> rfl))
  unfold downs
  rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun event _ => ?_
  cases event with
  | down item => cases item <;> rfl
  | _ => rfl

/-- What Link's history gained between two reached states on bare IP is what IP's did. -/
private theorem gained_units {before after : p.State} {start next : PublicModel p}
    {seen : List (PublicObservation p)} (follows : start.Follows seen next) (from_ : PublicReached p before start)
    (to_ : PublicReached p after next) (bare : start.base.medium = .Ip) :
    (linkDeviceFrames (PublicObservation.links seen)).filterMap writtenOf = ipUnits (PublicObservation.ips seen) := by
  have whole := reached_units to_ (by rw [follows.base]; exact bare)
  have first := reached_units from_ bare
  rw [follows.linkEvents, follows.ipEvents, linkDeviceFrames_append, List.filterMap_append] at whole
  unfold ipUnits at whole first ⊢
  rw [downs_append, List.filterMap_append, first] at whole
  exact List.append_cancel_left whole

/-- On bare IP the frames written are IP's units, in order, however the native code wrote
them. -/
theorem PublicModel.Follows.bare_ip_writes {before after : p.State} {start next : PublicModel p}
    {seen : List (PublicObservation p)} (follows : start.Follows seen next) (from_ : PublicReached p before start)
    (to_ : PublicReached p after next) (explained : PublicObservation.WritesExplained start.base.medium seen)
    (bare : start.base.medium = .Ip) :
    PublicObservation.writtenOctets seen = ipUnits (PublicObservation.ips seen) := by
  rw [← gained_units follows from_ to_ bare, explained.frames]
  unfold PublicObservation.writtenOctets PublicObservation.modelFrames
  rw [List.filterMap_filterMap]
  exact List.filterMap_congr fun o _ => by cases o <;> rfl

/-- The same write by write: the one at place `i` is IP's unit at place `i`, with the
request IP made for it. -/
theorem PublicModel.Follows.bare_ip_write {before after : p.State} {start next : PublicModel p}
    {seen : List (PublicObservation p)} (follows : start.Follows seen next) (from_ : PublicReached p before start)
    (to_ : PublicReached p after next) (explained : PublicObservation.WritesExplained start.base.medium seen)
    (bare : start.base.medium = .Ip) {i : Nat} {octets : List U8}
    (here : (PublicObservation.writtenOctets seen)[i]? = some octets) :
    ∃ request, Ev.down (.unit request octets) ∈ PublicObservation.ips seen ∧
      (ipUnits (PublicObservation.ips seen))[i]? = some octets := by
  rw [follows.bare_ip_writes from_ to_ explained bare] at here
  obtain ⟨item, down, is⟩ := List.mem_filterMap.mp (List.mem_of_getElem? here)
  obtain ⟨event, mem, same⟩ := List.mem_filterMap.mp down
  cases item with
  | unit request wire =>
    obtain rfl := Option.some.inj is
    cases event with
    | down d => obtain rfl := Option.some.inj same; exact ⟨request, mem, here⟩
    | _ => cases same
  | _ => cases is

#print axioms bareIp_written_are_units
#print axioms PublicModel.Follows.bare_ip_writes
#print axioms PublicModel.Follows.bare_ip_write

end StackGlue.Poll
