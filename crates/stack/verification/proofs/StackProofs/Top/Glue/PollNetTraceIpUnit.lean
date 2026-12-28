import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollNativeIpOp
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit

/-! # The units that the transports gave to IP

They are read in two ways: off the model's history of IP, and off a list of native calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes)
open Machines Machines.Calls IpLayerTop
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {p : PublicProfile}

/-- What a transport gives IP to send: the request and the transport's octets. -/
abbrev PublicTransportUnit := fictionet_interface_datagrams.IpSend U32 Unit × List U8

/-- Every unit the transports gave IP, in order: the list that
`PublicCrossed.udp_sent_positions` reads. -/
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
  have written : writtenUnitsAbove (unlesson ipLessonCall ipLessonAnswer more) = [] := NoUnitAbove.written
    ⟨fun asked octets here => none_.1 asked octets (List.mem_of_mem_filter here),
      fun asked here => none_.2 asked (List.mem_of_mem_filter here)⟩
  unfold PublicModel.transportUnits
  rw [events, unlesson_append]
  unfold writtenUnitsAbove at written ⊢
  rw [aboves_append, List.filterMap_append, written, List.append_nil]

/-- The calls of IP that come with a frame written. -/
def IpOp.writes : IpOp → Bool
  | .wrap .. | .emit .. | .lowerProgress => true
  | _ => false

def ipCallsWriting (calls : List (IpCallAt R MB)) : List (IpCallAt R MB) := calls.filter (·.op.writes)

theorem ipCallsWriting_append (a b : List (IpCallAt R MB)) :
    ipCallsWriting (a ++ b) = ipCallsWriting a ++ ipCallsWriting b := List.filter_append ..

/-- The unit a `wrap` was given: its request, and the octets behind the header that IP gives
for that request at that very call. -/
def ipCallUnit (call : IpCallAt R MB) : Option (fictionet_interface_datagrams.IpSend U32 Unit × List U8) :=
  match call.op with
  | .wrap request room _ =>
    match ((ipTakes R MB).LayerInst.header call.before request).match with
    | .ok (.Now head, _) => some (request, room.val.drop head.len.val)
    | _ => none
  | _ => none

/-- The units the calls gave to IP, in order. -/
def ipCallsUnits {R MB : Usize} (calls : List (IpCallAt R MB)) :
    List (fictionet_interface_datagrams.IpSend U32 Unit × List U8) := calls.filterMap ipCallUnit

theorem ipCallsUnits_append {R MB : Usize} (a b : List (IpCallAt R MB)) :
    ipCallsUnits (a ++ b) = ipCallsUnits a ++ ipCallsUnits b := List.filterMap_append ..

/-- Only a call that writes gives a unit. -/
private theorem unit_writes {R MB : Usize} {call : IpCallAt R MB} (quiet : call.op.writes = false) :
    ipCallUnit call = none := by
  obtain ⟨op, _, _, _⟩ := call
  cases op <;> first | rfl | cases quiet

theorem ipCallsUnits_writing {R MB : Usize} (calls : List (IpCallAt R MB)) :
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
