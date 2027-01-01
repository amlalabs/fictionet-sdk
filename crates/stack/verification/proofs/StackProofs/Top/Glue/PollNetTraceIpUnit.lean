import StackProofs.Top.Glue.PollNetTraceIpOp
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollNativeIpOp
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit

/-! # The units that the transports gave to IP

They are read in two ways: off the model's history of IP, and off a list of native calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open Machines Machines.Calls IpLayerTop
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {p : PublicProfile}

/-- What a transport gives IP to send: the request and the transport's octets. -/
abbrev PublicTransportUnit := fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × List U8

/-- Every unit the transports gave IP, in order. -/
def PublicModel.transportUnits (m : PublicModel p) : List PublicTransportUnit :=
  writtenUnitsAbove (unlesson ipLessonCall ipLessonAnswer m.ipEvents)

/-- No transport asked IP to send anything between `m` and `next`, whether it was sent or refused. -/
def PublicUnasked (m next : PublicModel p) : Prop :=
  ∃ more, next.ipEvents = m.ipEvents ++ more ∧ NoUnitAbove more

theorem PublicUnasked.same {m next : PublicModel p} (events : next.ipEvents = m.ipEvents) : PublicUnasked m next :=
  ⟨[], events.trans (List.append_nil _).symm, .nil⟩

theorem PublicUnasked.trans {a b c : PublicModel p} (first : PublicUnasked a b) (later : PublicUnasked b c) :
    PublicUnasked a c := by
  obtain ⟨_, events, none_⟩ := first
  obtain ⟨_, events', none'⟩ := later
  exact ⟨_, by rw [events', events, List.append_assoc], none_.append none'⟩

/-- So no transport gave IP a unit. -/
theorem PublicUnasked.units {m next : PublicModel p} (unasked : PublicUnasked m next) :
    next.transportUnits = m.transportUnits := by
  obtain ⟨more, events, none_⟩ := unasked
  have written : writtenUnitsAbove (unlesson ipLessonCall ipLessonAnswer more) = [] := none_.unlesson.written
  unfold PublicModel.transportUnits
  rw [events, unlesson_append]
  unfold writtenUnitsAbove at written ⊢
  rw [aboves_append, List.filterMap_append, written, List.append_nil]

/-- The calls of IP that come with a packet written. -/
def IpOp.writes : IpOp → Bool
  | .wrap .. | .emit .. | .lowerProgress | .crosses .. => true
  | _ => false

/-- Those whose packet is in a frame. One that stays inside the host is in none. -/
def IpOp.frames : IpOp → Bool
  | .crosses .. => false
  | op => op.writes

def ipCallsWriting (calls : List (IpCallAt im)) : List (IpCallAt im) := calls.filter (·.op.writes)

/-- Only calls that write send one. -/
theorem ipCallsSent_writing (calls : List (IpCallAt im)) : ipCallsSent (ipCallsWriting calls) = ipCallsSent calls := by
  rw [ipCallsWriting, ipCallsSent, List.filterMap_filter]
  refine List.filterMap_congr fun call _ => ?_
  obtain ⟨op, _, _, _⟩ := call
  cases op <;> rfl

/-- Those among them that wrote a frame, in order. -/
def ipCallsFraming (calls : List (IpCallAt im)) : List (IpCallAt im) := (ipCallsWriting calls).filter (·.op.frames)

theorem IpOp.writes_of_frames {op : IpOp} (frames : op.frames = true) : op.writes = true := by
  cases op <;> first | exact frames | cases frames

theorem ipCallsFraming_one {calls : List (IpCallAt im)} {call : IpCallAt im} (one : ipCallsWriting calls = [call])
    (frames : call.op.frames = true) : ipCallsFraming calls = [call] := by
  rw [ipCallsFraming, one, List.filter_cons, ite_eq_left frames]; rfl

/-- A call that wrote a frame, alone. -/
theorem ipCallsFraming_alone {call : IpCallAt im} (frames : call.op.frames = true) : ipCallsWriting [call] = [call] := by
  rw [ipCallsWriting, List.filter_cons, ite_eq_left (IpOp.writes_of_frames frames)]; rfl

theorem ipCallsWriting_append (a b : List (IpCallAt im)) :
    ipCallsWriting (a ++ b) = ipCallsWriting a ++ ipCallsWriting b := List.filter_append ..

/-- The unit a call was given: its request, and the octets behind the header that IP gives for that request at that
very call. One that stays inside the host has its own header, and no frame is written for it. -/
def ipCallUnit (call : IpCallAt im) : Option (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × List U8) :=
  match call.op with
  | .wrap request room _ =>
    match ((ipTakes im).LayerInst.header call.before request).match with
    | .ok (.Now head, _) => some (request, room.val.drop head.len.val)
    | _ => none
  | .crosses request room _ =>
    match (fictionet_layer_ip.Ip.header_inside (StackEffect.Tx.ipMem im) call.before request).match with
    | .ok (.Now head) => some (request, room.val.drop head.len.val)
    | _ => none
  | _ => none

/-- The units the calls gave to IP, in order. -/
def ipCallsUnits {im : IpMemory} (calls : List (IpCallAt im)) :
    List (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading × List U8) := calls.filterMap ipCallUnit

theorem ipCallsUnits_append {im : IpMemory} (a b : List (IpCallAt im)) :
    ipCallsUnits (a ++ b) = ipCallsUnits a ++ ipCallsUnits b := List.filterMap_append ..

/-- Only a call that writes gives a unit. -/
private theorem unit_writes {im : IpMemory} {call : IpCallAt im} (quiet : call.op.writes = false) :
    ipCallUnit call = none := by
  obtain ⟨op, _, _, _⟩ := call
  cases op <;> first | rfl | cases quiet

theorem mem_ipCallsFraming {im : IpMemory} {call : IpCallAt im} {calls : List (IpCallAt im)} (among : call ∈ calls)
    (frames : call.op.frames = true) : call ∈ ipCallsFraming calls :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨among, IpOp.writes_of_frames frames⟩, frames⟩

/-- A unit that is in no frame stayed inside the host. -/
theorem ipCallUnit_unframed {im : IpMemory} {call : IpCallAt im}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {octets : List U8} (inside : call.op.frames = false)
    (gave : ipCallUnit call = some (request, octets)) : ∃ room written, call.op = .crosses request room written := by
  obtain ⟨op, _, _, _⟩ := call
  cases op with
  | crosses request room written =>
    dsimp only [ipCallUnit] at gave
    split at gave <;> cases gave
    exact ⟨room, written, rfl⟩
  | wrap => cases inside
  | _ => cases gave

theorem ipCallsUnits_writing {im : IpMemory} (calls : List (IpCallAt im)) :
    ipCallsUnits (ipCallsWriting calls) = ipCallsUnits calls := by
  induction calls with
  | nil => rfl
  | cons call rest ih =>
    rw [ipCallsWriting, List.filter_cons]
    cases writes : call.op.writes with
    | true =>
      rw [ite_eq_left rfl, ipCallsUnits, List.filterMap_cons, ipCallsUnits, List.filterMap_cons]
      have same : (List.filter (fun call => call.op.writes) rest).filterMap ipCallUnit = rest.filterMap ipCallUnit := ih
      rw [same]
    | false =>
      rw [ite_eq_right Bool.false_ne_true, ipCallsUnits, ipCallsUnits, List.filterMap_cons, unit_writes writes]
      exact ih

end StackGlue.Poll
