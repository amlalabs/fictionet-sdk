import StackProofs.Top.Glue.PollNetTraceSaw

/-! # The step a call's native code made is one, and a made-up one is not it

For the calls `PublicCall.Saw` states so far (PollNetTraceSaw.lean) that are not polls. Of a poll `Saw`
says what kind of step it is, not which one.

IN PLAIN WORDS. Two steps that both are the one the native code of a call made, from the same model,
show the same and reach the same model, but for one thing: where the call made a host call on TCP,
the steps added to TCP's own log (`tcpLog`) may differ (`Saw.one_but_log`). If the two logs are the
same, the two steps are the same (`Saw.one_of_log`). For a call that calls no layer, and for a call
on the TCP table that made no host call, the step is one outright (`Saw.of_free`, `Saw.of_no_call`).

NOT PROVED: that TCP's log is one after a host call. It needs a fact of the TCP layer that names the
step of each host call from the run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
  {m a b : PublicModel p} {seen seen' : List (PublicObservation p)}

/-- A call that calls no layer made no host call on TCP. -/
theorem PublicCall.layerFree_no_tcp (free : call.layerFree = true) (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    ¬ call.TcpCallsOf calls := by
  cases call <;> first | exact id | exact nomatch free

/-- A call that calls no layer does not poll. -/
theorem PublicCall.layerFree_no_poll (free : call.layerFree = true) : call.isPoll = false := by
  cases call <;> first | rfl | exact nomatch free

/-- A call on the TCP table does not poll. -/
theorem PublicCall.TcpCallsOf.no_poll {calls : List (TcpSettleCall × TcpSettleAnswer)} (named : call.TcpCallsOf calls) :
    call.isPoll = false := by
  cases call <;> first | rfl | exact named.elim

/-- What a step the native code made is: one that showed nothing and left the model, of a call that
made no host call on TCP, or the host calls of a call on the TCP table. -/
theorem PublicCall.Saw.cases (noPoll : call.isPoll = false) (saw : call.Saw m a seen) :
    (a = m ∧ seen = [] ∧ ∀ calls, ¬ call.TcpCallsOf calls) ∨
    ∃ calls steps, call.TcpCallsOf calls ∧ (calls = [] → steps = []) ∧ a = m.tcpRan steps calls ∧
      seen = tcpRanSeen steps calls := by
  cases saw with
  | nothing _ free _ => exact .inl ⟨rfl, rfl, PublicCall.layerFree_no_tcp free⟩
  | receiveLimit _ _ _ _ => exact .inl ⟨rfl, rfl, fun _ named => named⟩
  | tcp _ calls named steps quiet _ => exact .inr ⟨calls, steps, named, quiet, rfl, rfl⟩
  | poll _ polls => rw [noPoll] at polls; cases polls

/-- What was seen, but the steps of TCP's own log. -/
def butTcpSteps (seen : List (PublicObservation p)) : List (PublicObservation p) :=
  seen.filter fun | .tcpStep _ => false | _ => true

private theorem but_steps (steps : List TcpLayerTopJoin.TcpSettleEv) :
    butTcpSteps (p := p) (steps.map .tcpStep) = [] := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem butTcpSteps_tcpRanSeen (steps steps' : List TcpLayerTopJoin.TcpSettleEv)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    butTcpSteps (p := p) (tcpRanSeen steps calls) = butTcpSteps (tcpRanSeen steps' calls) := by
  unfold tcpRanSeen butTcpSteps
  rw [List.filter_append, List.filter_append]
  exact congrArg (· ++ _) ((but_steps steps).trans (but_steps steps').symm)

/-- Two steps that are the one a call's native code made show the same and reach the same model, but
for the steps of TCP's own log. -/
theorem PublicCall.Saw.one_but_log (noPoll : call.isPoll = false) (x : call.Saw m a seen) (y : call.Saw m b seen') :
    butTcpSteps seen = butTcpSteps seen' ∧ ({ a with tcpLog := [] } : PublicModel p) = { b with tcpLog := [] } := by
  rcases x.cases noPoll with ⟨rfl, rfl, none_⟩ | ⟨calls, steps, named, _, rfl, rfl⟩ <;>
    rcases y.cases noPoll with ⟨rfl, rfl, none'⟩ | ⟨calls', steps', named', _, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (none_ _ named').elim
  · exact (none' _ named).elim
  · obtain rfl := named.unique named'
    exact ⟨butTcpSteps_tcpRanSeen _ _ _, rfl⟩

/-- With the same log of TCP after them, they are the same step. -/
theorem PublicCall.Saw.one_of_log (noPoll : call.isPoll = false) (x : call.Saw m a seen) (y : call.Saw m b seen') (log : a.tcpLog = b.tcpLog) :
    seen = seen' ∧ a = b := by
  rcases x.cases noPoll with ⟨rfl, rfl, none_⟩ | ⟨calls, steps, named, _, rfl, rfl⟩ <;>
    rcases y.cases noPoll with ⟨rfl, rfl, none'⟩ | ⟨calls', steps', named', _, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (none_ _ named').elim
  · exact (none' _ named).elim
  · obtain rfl := named.unique named'
    obtain rfl : steps = steps' := List.append_cancel_left log
    exact ⟨rfl, rfl⟩

/-- A call that calls no layer saw nothing and left the model. -/
theorem PublicCall.Saw.of_free (free : call.layerFree = true) (saw : call.Saw m a seen) : seen = [] ∧ a = m := by
  rcases saw.cases (PublicCall.layerFree_no_poll free) with ⟨rfl, rfl, _⟩ | ⟨calls, _, named, _⟩
  · exact ⟨rfl, rfl⟩
  · exact (PublicCall.layerFree_no_tcp free calls named).elim

/-- A call on the TCP table that made no host call saw nothing and left the model. -/
theorem PublicCall.Saw.of_no_call (none_ : call.TcpCallsOf []) (saw : call.Saw m a seen) : seen = [] ∧ a = m := by
  rcases saw.cases none_.no_poll with ⟨rfl, rfl, _⟩ | ⟨calls, steps, named, quiet, rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · obtain rfl := named.unique none_
    obtain rfl := quiet rfl
    exact ⟨rfl, by simp [PublicModel.tcpRan, tcpHostEvents]⟩

/-- The model with a settlement that cleared nothing added to TCP's log and events. -/
abbrev withSettledNothing (m : PublicModel p) (slot : Usize) : PublicModel p :=
  { m with
    tcpLog := m.tcpLog ++ [.settleNoop slot.val]
    tcpEvents := m.tcpEvents ++ [.above (.call (.inr (.inl slot))), .up (.answer (.inr (.inl false)))] }

/-- What such a settlement would show. -/
def seenSettledNothing (slot : Usize) : List (PublicObservation p) :=
  [.tcpStep (.settleNoop slot.val), .tcp (.above (.call (.inr (.inl slot)))),
    .tcp (.up (.answer (.inr (.inl false))))]

/-- `add_tcp` did not settle a row: a step with such a settlement is not the one its code made. -/
theorem addTcp_not_settled {answer : core.result.Result sockets.TcpHandle sockets.Full} {next : p.Sockets}
    (ran : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (answer, next)) (slot : Usize) :
    ¬ (PublicCall.addTcp (p := p) (before := before) answer next ran).Saw m (withSettledNothing m slot)
      (seenSettledNothing slot) :=
  fun saw => nomatch (saw.of_free rfl).1

/-- Nor any other made-up item: a call that calls no layer has no step that shows anything, be it a
Link event, an IP step or a UDP item. -/
theorem PublicCall.Saw.nothing_made_up (free : call.layerFree = true) (item : PublicObservation p)
    (rest : List (PublicObservation p)) : ¬ call.Saw m a (item :: rest) :=
  fun saw => nomatch (saw.of_free free).1

#print axioms PublicCall.Saw.one_but_log
#print axioms PublicCall.Saw.one_of_log
#print axioms PublicCall.Saw.of_no_call
#print axioms addTcp_not_settled
#print axioms PublicCall.Saw.nothing_made_up

end StackGlue.Poll
