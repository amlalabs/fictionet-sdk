import StackProofs.Top.Glue.PollNetTraceSaw

/-! # The step a call's native code made is one, and a made-up one is not it

For the calls `PublicCall.Saw` states so far (PollNetTraceSaw.lean) that are not polls. Of a poll `Saw`
says what kind of step it is, not which one.

A settings call (`PublicCall.SettingOf`) has one step outright: `Saw.one_but_log` and `Saw.one_of_log` hold
for it with the two steps equal (`SettingOf.unique`).

IN PLAIN WORDS. Two steps that both are the one the native code of a call made, from the same model,
show the same and reach the same model, but for one thing: where the call made a host call on TCP,
the steps added to TCP's own log (`tcpLog`) may differ (`Saw.one_but_log`). A call on the UDP table
has one record (`PublicCall.UdpCallsOf.unique`), so its step is one outright. If the two logs are the
same, the two steps are the same (`Saw.one_of_log`). For a call that calls no layer, and for a call
on the TCP table that made no host call, the step is one outright (`Saw.of_free`, `Saw.of_no_call`).

`Saw.one_but_log` SAYS LESS than `Saw.one` did (that one said the two steps are equal, and was stated
only while `Saw` had no call that calls a layer).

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

/-- A call that calls no layer added no record on the UDP table. -/
theorem PublicCall.layerFree_no_udp (free : call.layerFree = true) (model : PublicModel p) (record : UdpRecord) :
    ¬ call.UdpCallsOf model record := by
  cases call <;> first | exact id | exact nomatch free

/-- A call on the TCP table is not one on the UDP table. -/
theorem PublicCall.TcpCallsOf.not_udp {calls : List (TcpSettleCall × TcpSettleAnswer)} (named : call.TcpCallsOf calls)
    (model : PublicModel p) (record : UdpRecord) : ¬ call.UdpCallsOf model record := by
  cases call <;> first | exact (named : False).elim | exact id

/-- A call that calls no layer is no settings call. -/
theorem PublicCall.layerFree_no_setting (free : call.layerFree = true) (next : PublicModel p)
    (seen : List (PublicObservation p)) : ¬ call.SettingOf m next seen := by
  cases call <;> first | exact id | exact nomatch free

/-- A settings call made no host call on TCP. -/
theorem PublicCall.SettingOf.no_tcp (named : call.SettingOf m a seen) (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    ¬ call.TcpCallsOf calls := by
  cases call <;> first | exact named.elim | exact id

/-- A settings call added no record on the UDP table. -/
theorem PublicCall.SettingOf.no_udp (named : call.SettingOf m a seen) (model : PublicModel p) (record : UdpRecord) :
    ¬ call.UdpCallsOf model record := by
  cases call <;> first | exact (named : False).elim | exact id

/-- A call on the UDP table does not poll. -/
theorem PublicCall.UdpCallsOf.no_poll {model : PublicModel p} {record : UdpRecord} (named : call.UdpCallsOf model record) :
    call.isPoll = false := by
  cases call <;> first | rfl | exact (named : False).elim

/-- A settings call does not poll. -/
theorem PublicCall.SettingOf.no_poll (named : call.SettingOf m a seen) : call.isPoll = false := by
  cases call <;> first | rfl | exact (named : False).elim

/-- What a step the native code made is: one that showed nothing and left the model, of a call that
made no host call on TCP, added no record on the UDP table and is no settings call; or the host calls
of a call on the TCP table; or the record of a call on the UDP table; or the step of a settings call. -/
theorem PublicCall.Saw.cases (noPoll : call.isPoll = false) (saw : call.Saw m a seen) :
    (a = m ∧ seen = [] ∧ (∀ calls, ¬ call.TcpCallsOf calls) ∧ (∀ record, ¬ call.UdpCallsOf m record) ∧
      ∀ next shown, ¬ call.SettingOf m next shown) ∨
    (∃ calls steps, call.TcpCallsOf calls ∧ (calls = [] → steps = []) ∧ a = m.tcpRan steps calls ∧
      seen = tcpRanSeen steps calls) ∨
    (∃ record, call.UdpCallsOf m record ∧ a = record.next m ∧ seen = record.seen) ∨
    call.SettingOf m a seen := by
  cases saw with
  | nothing _ free _ =>
    exact .inl ⟨rfl, rfl, PublicCall.layerFree_no_tcp free, PublicCall.layerFree_no_udp free m,
      PublicCall.layerFree_no_setting free⟩
  | receiveLimit _ _ _ _ => exact .inl ⟨rfl, rfl, fun _ named => named, fun _ named => named, fun _ _ named => named⟩
  | tcp _ calls named steps quiet _ _ => exact .inr (.inl ⟨calls, steps, named, quiet, rfl, rfl⟩)
  | udp _ _ record named => exact .inr (.inr (.inl ⟨record, named, rfl, rfl⟩))
  | setting _ _ _ _ named => exact .inr (.inr (.inr named))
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
  rcases x.cases noPoll with ⟨rfl, rfl, none_, noUdp, unset⟩ | ⟨calls, steps, named, _, rfl, rfl⟩ |
      ⟨record, named, rfl, rfl⟩ | set <;>
    rcases y.cases noPoll with ⟨rfl, rfl, none', noUdp', unset'⟩ | ⟨calls', steps', named', _, rfl, rfl⟩ |
      ⟨record', named', rfl, rfl⟩ | set'
  · exact ⟨rfl, rfl⟩
  · exact (none_ _ named').elim
  · exact (noUdp _ named').elim
  · exact (unset _ _ set').elim
  · exact (none' _ named).elim
  · obtain rfl := named.unique named'
    exact ⟨butTcpSteps_tcpRanSeen _ _ _, rfl⟩
  · exact (named.not_udp _ _ named').elim
  · exact (set'.no_tcp _ named).elim
  · exact (noUdp' _ named).elim
  · exact (named'.not_udp _ _ named).elim
  · obtain rfl := named.unique named'
    exact ⟨rfl, rfl⟩
  · exact (set'.no_udp _ _ named).elim
  · exact (unset' _ _ set).elim
  · exact (set.no_tcp _ named').elim
  · exact (set.no_udp _ _ named').elim
  · obtain ⟨rfl, rfl⟩ := set.unique set'
    exact ⟨rfl, rfl⟩

/-- With the same log of TCP after them, they are the same step. -/
theorem PublicCall.Saw.one_of_log (noPoll : call.isPoll = false) (x : call.Saw m a seen) (y : call.Saw m b seen') (log : a.tcpLog = b.tcpLog) :
    seen = seen' ∧ a = b := by
  rcases x.cases noPoll with ⟨rfl, rfl, none_, noUdp, unset⟩ | ⟨calls, steps, named, _, rfl, rfl⟩ |
      ⟨record, named, rfl, rfl⟩ | set <;>
    rcases y.cases noPoll with ⟨rfl, rfl, none', noUdp', unset'⟩ | ⟨calls', steps', named', _, rfl, rfl⟩ |
      ⟨record', named', rfl, rfl⟩ | set'
  · exact ⟨rfl, rfl⟩
  · exact (none_ _ named').elim
  · exact (noUdp _ named').elim
  · exact (unset _ _ set').elim
  · exact (none' _ named).elim
  · obtain rfl := named.unique named'
    obtain rfl : steps = steps' := List.append_cancel_left log
    exact ⟨rfl, rfl⟩
  · exact (named.not_udp _ _ named').elim
  · exact (set'.no_tcp _ named).elim
  · exact (noUdp' _ named).elim
  · exact (named'.not_udp _ _ named).elim
  · obtain rfl := named.unique named'
    exact ⟨rfl, rfl⟩
  · exact (set'.no_udp _ _ named).elim
  · exact (unset' _ _ set).elim
  · exact (set.no_tcp _ named').elim
  · exact (set.no_udp _ _ named').elim
  · exact set.unique set'

/-- A call that calls no layer saw nothing and left the model. -/
theorem PublicCall.Saw.of_free (free : call.layerFree = true) (saw : call.Saw m a seen) : seen = [] ∧ a = m := by
  rcases saw.cases (PublicCall.layerFree_no_poll free) with ⟨rfl, rfl, _⟩ | ⟨calls, _, named, _⟩ | ⟨record, named, _⟩ | set
  · exact ⟨rfl, rfl⟩
  · exact (PublicCall.layerFree_no_tcp free calls named).elim
  · exact (PublicCall.layerFree_no_udp free m record named).elim
  · exact (PublicCall.layerFree_no_setting free _ _ set).elim

/-- `setReceiveLimit` saw nothing and left the model. -/
theorem PublicCall.Saw.of_receiveLimit {limit : Usize} {next : Stack p.R p.MB}
    {ran : Stack.set_receive_limit before.ifaceState.stack limit = ok next}
    (saw : (PublicCall.setReceiveLimit (p := p) (before := before) limit next ran).Saw m a seen) :
    seen = [] ∧ a = m := by
  rcases saw.cases rfl with ⟨rfl, rfl, _⟩ | ⟨_, _, named, _⟩ | ⟨_, named, _⟩ | set
  · exact ⟨rfl, rfl⟩
  · exact named.elim
  · exact (named : False).elim
  · exact set.elim

/-- A call on the TCP table that made no host call saw nothing and left the model. -/
theorem PublicCall.Saw.of_no_call (none_ : call.TcpCallsOf []) (saw : call.Saw m a seen) : seen = [] ∧ a = m := by
  rcases saw.cases none_.no_poll with ⟨rfl, rfl, _⟩ | ⟨calls, steps, named, quiet, rfl, rfl⟩ | ⟨_, named, _⟩ | set
  · exact ⟨rfl, rfl⟩
  · obtain rfl := named.unique none_
    obtain rfl := quiet rfl
    exact ⟨rfl, by simp [PublicModel.tcpRan, tcpHostEvents]⟩
  · exact (none_.not_udp _ _ named).elim
  · exact (set.no_tcp _ none_).elim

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

#print axioms PublicCall.Saw.cases
#print axioms PublicCall.Saw.one_but_log
#print axioms PublicCall.Saw.one_of_log
#print axioms PublicCall.Saw.of_no_call
#print axioms PublicCall.Saw.of_receiveLimit
#print axioms addTcp_not_settled
#print axioms PublicCall.Saw.nothing_made_up

end StackGlue.Poll
