import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollPublicPollJoinReportsKept
import StackProofs.Top.Glue.PollNetTraceSaw

/-! # What a step the native code of a call made can be

`PublicCall.Saw.cases`: the five kinds of step of a call in which the layers hand nothing up. A call that calls no layer,
`setReceiveLimit`, and a call on the TCP table that made no host call showed nothing and left the model
(`Saw.of_free`, `Saw.of_no_call`).

NOT PROVED: that the step is one. Where a call made a host call on TCP, the steps added to TCP's own log
(`tcpLog`) are free in `Saw`; so are UDP's own events of a bind and of a queued datagram, the step of a
poll, and what PollNetTraceSettingCalls.lean lists for `learnNeighbour4`, `setAnyIp` and a list of
addresses that is taken. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m a : PublicModel p}
  {seen : List (PublicObservation p)}

/-- A call that calls no layer made no host call on TCP. -/
theorem PublicCall.layerFree_no_tcp (free : call.layerFree = true) (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    ¬ call.TcpCallsOf calls := by
  cases call <;> first | exact id | exact nomatch free

/-- Nor do the layers hand anything up in it. -/
theorem PublicCall.layerFree_hands_nothing_up (free : call.layerFree = true) : call.handsUp = false := by
  cases call <;> first | rfl | exact nomatch free

/-- Nor do they in a call on the TCP table. -/
theorem PublicCall.TcpCallsOf.hands_nothing_up {calls : List (TcpSettleCall × TcpSettleAnswer)} (named : call.TcpCallsOf calls) :
    call.handsUp = false := by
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

/-- A call that calls no layer bound nothing and queued nothing. -/
theorem PublicCall.layerFree_no_made (free : call.layerFree = true) : ¬ call.UdpMadeOf m a seen := by
  cases call <;> first | exact id | exact nomatch free

/-- Nor did a call on the TCP table. -/
theorem PublicCall.TcpCallsOf.not_made {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (named : call.TcpCallsOf calls) :
    ¬ call.UdpMadeOf m a seen := by
  cases call <;> first | exact (named : False).elim | exact id

/-- In a call on the UDP table the layers hand nothing up. -/
theorem PublicCall.UdpCallsOf.hands_nothing_up {model : PublicModel p} {record : UdpRecord}
    (named : call.UdpCallsOf model record) :
    call.handsUp = false := by
  cases call <;> first | rfl | exact (named : False).elim

/-- Nor do they in a settings call. -/
theorem PublicCall.SettingOf.hands_nothing_up (named : call.SettingOf m a seen) : call.handsUp = false := by
  cases call <;> first | rfl | exact (named : False).elim | exact named.1

/-- What a step the native code made is: one that showed nothing and left the model, of a call that
made no host call on TCP, added no record on the UDP table and is no settings call; or the host calls
of a call on the TCP table; or the record of a call on the UDP table; or the step of a
settings call; or the step of a bind the layer heard or of a datagram that was queued. -/
theorem PublicCall.Saw.cases (still : call.handsUp = false) (saw : call.Saw m a seen) :
    (a = m ∧ seen = [] ∧ (∀ calls, ¬ call.TcpCallsOf calls) ∧ (∀ record, ¬ call.UdpCallsOf m record) ∧
      ∀ next shown, ¬ call.SettingOf m next shown) ∨
    (∃ calls steps, call.TcpCallsOf calls ∧ (calls = [] → steps = []) ∧ TcpTop.CallsOnRecord m.tcpLog calls steps ∧
      a = m.tcpRan steps calls ∧ seen = tcpRanSeen steps calls) ∨
    (∃ record, call.UdpCallsOf m record ∧ a = record.next m ∧ seen = record.seen) ∨
    call.SettingOf m a seen ∨ call.UdpMadeOf m a seen := by
  cases saw with
  | nothing _ free _ =>
    exact .inl ⟨rfl, rfl, PublicCall.layerFree_no_tcp free, PublicCall.layerFree_no_udp free m,
      PublicCall.layerFree_no_setting free⟩
  | receiveLimit _ _ _ _ => exact .inl ⟨rfl, rfl, fun _ named => named, fun _ named => named, fun _ _ named => named⟩
  | tcp _ calls named steps quiet _ onRecord => exact .inr (.inl ⟨calls, steps, named, quiet, onRecord, rfl, rfl⟩)
  | udp _ _ record named => exact .inr (.inr (.inl ⟨record, named, rfl, rfl⟩))
  | setting _ _ _ _ named => exact .inr (.inr (.inr (.inl named)))
  | made _ _ _ _ named => exact .inr (.inr (.inr (.inr named)))
  | poll _ polls => rw [PublicCall.handsUp_of_poll polls] at still; cases still
  | taken => cases still

/-- The step of `learnNeighbour4`, `setAnyIp` or a refused `setIpAddrs` is one `SettingOf` names. -/
theorem PublicCall.Saw.of_setting (several : call.oneSetting = false) (still : call.handsUp = false) (saw : call.Saw m a seen) :
    call.SettingOf m a seen := by
  cases saw with
  | setting _ _ _ _ named => exact named
  | nothing _ free => cases call <;> cases several <;> cases free
  | receiveLimit => cases several
  | poll _ polls => cases call <;> cases several <;> cases polls
  | taken => cases still
  | tcp _ _ named => cases call <;> cases several <;> exact (named : False).elim
  | udp _ _ _ named => cases call <;> cases several <;> exact (named : False).elim
  | made _ _ _ _ named => cases call <;> cases several <;> exact (named : False).elim

/-- The step of a poll is quiet for Link and IP, told by its answer, and on the clock the stack has after it. When it
sends, no timer of Link is late by its record. -/
theorem PublicCall.Saw.poll_kept (polls : call.isPoll = true) (saw : call.Saw m a seen) :
    PublicPollKept before after seen m call.Tells ∧
      PublicOnClock after m a (pollClock after) ∧
        (call.sendsFrames = true → LinkRestsOnRecord call.Refused after a) := by
  have no (still : call.handsUp = false) : False := nomatch still.symm.trans (PublicCall.handsUp_of_poll polls)
  cases saw with
  | poll _ _ _ _ _ kept timed rests => exact ⟨kept, timed, rests⟩
  | nothing _ free => exact (no (PublicCall.layerFree_hands_nothing_up free)).elim
  | receiveLimit | taken => cases polls
  | tcp _ _ named => exact (no named.hands_nothing_up).elim
  | udp _ _ _ named => exact (no named.hands_nothing_up).elim
  | made _ _ _ _ named => exact (no named.hands_nothing_up).elim
  | setting _ _ _ _ named => exact (no named.hands_nothing_up).elim

/-- The step of `setIpAddrs`: what the interface did with the list, and, when it took it, what the sockets and IP heard. -/
theorem PublicCall.Saw.addresses {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool} {next : p.Iface}
    {told : p.Sockets} {ran} (saw : (PublicCall.setIpAddrs (p := p) (before := before) cidrs answer next told ran).Saw m a seen) :
    ∃ given mid taking telling, iface.InterfaceOf.give_ip_addrs p.link.mem p.ip.mem before.ifaceState cidrs = ok (answer, given) ∧
      AddressesGiven before.ifaceState cidrs answer given m mid taking ∧ seen = taking ++ telling ∧
      ((answer = false ∧ next = given ∧ told = before.sockets ∧ a = mid ∧ telling = []) ∨
        (answer = true ∧ PublicTold (before.withIface given) ((before.withIface next).withSockets told) mid a telling)) := by
  cases answer with
  | false =>
    obtain ⟨_, gives, ⟨-, rfl, rfl⟩ | ⟨no, -⟩⟩ := StackEffect.set_ip_addrs_ran ran
    · exact ⟨_, a, seen, [], gives, (saw.of_setting rfl rfl).2, (List.append_nil _).symm, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · cases no
  | true =>
    cases saw with
    | taken _ _ gives gave tells => exact ⟨_, _, _, _, gives, gave, rfl, .inr ⟨rfl, tells⟩⟩
    | nothing _ free => cases free
    | poll _ polls => cases polls
    | tcp _ _ named | udp _ _ _ named | made _ _ _ _ named => exact (named : False).elim
    | setting _ _ _ _ named => cases named.1

theorem PublicCall.Saw.of_poll (polls : call.isPoll = true) (saw : call.Saw m a seen) :
    PublicPollQuiet before after seen m.udp.log.sends call.Tells ∧
      PublicOnClock after m a (pollClock after) :=
  let ⟨kept, timed, _⟩ := saw.poll_kept polls
  ⟨kept.toPublicPollQuiet, timed⟩

/-- A poll whose answer tells nothing took no record for TCP, and no transport handed anything up in it. -/
theorem PublicCall.Saw.unheard (polls : call.isPoll = true) (saw : call.Saw m a seen) (untold : ¬ call.Tells) :
    PublicUnheard seen :=
  by_contra fun loud => untold ((saw.of_poll polls).1.heard (.inr loud))

/-- A call that calls no layer saw nothing and left the model. -/
theorem PublicCall.Saw.of_free (free : call.layerFree = true) (saw : call.Saw m a seen) : seen = [] ∧ a = m := by
  rcases saw.cases (PublicCall.layerFree_hands_nothing_up free) with ⟨rfl, rfl, _⟩ | ⟨calls, _, named, _⟩ | ⟨record, named, _⟩
    | set | made
  · exact ⟨rfl, rfl⟩
  · exact (PublicCall.layerFree_no_tcp free calls named).elim
  · exact (PublicCall.layerFree_no_udp free m record named).elim
  · exact (PublicCall.layerFree_no_setting free _ _ set).elim
  · exact (PublicCall.layerFree_no_made free made).elim

/-- A call on the TCP table that made no host call saw nothing and left the model. -/
theorem PublicCall.Saw.of_no_call (none_ : call.TcpCallsOf []) (saw : call.Saw m a seen) : seen = [] ∧ a = m := by
  rcases saw.cases none_.hands_nothing_up with ⟨rfl, rfl, _⟩ | ⟨calls, steps, named, quiet, -, rfl, rfl⟩ | ⟨_, named, _⟩ | set |
    made
  · exact ⟨rfl, rfl⟩
  · obtain rfl := named.unique none_
    obtain rfl := quiet rfl
    exact ⟨rfl, by simp [PublicModel.tcpRan, TcpTop.callEvents]⟩
  · exact (none_.not_udp _ _ named).elim
  · exact (set.no_tcp _ none_).elim
  · exact (none_.not_made made).elim

/-- The step of a call on the TCP table is its host calls. -/
theorem PublicCall.Saw.of_tcp {calls : List (TcpSettleCall × TcpSettleAnswer)} (saw : call.Saw m a seen)
    (has : call.TcpCallsOf calls) :
    ∃ steps, (calls = [] → steps = []) ∧ TcpTop.CallsOnRecord m.tcpLog calls steps ∧ a = m.tcpRan steps calls ∧
      seen = tcpRanSeen steps calls := by
  rcases saw.cases has.hands_nothing_up with ⟨_, _, none_, _⟩ | ⟨_, steps, has', made⟩ | ⟨_, udp, _⟩ | set | made
  · exact (none_ _ has).elim
  · obtain rfl := has'.unique has
    exact ⟨steps, made⟩
  · exact (has.not_udp _ _ udp).elim
  · exact (set.no_tcp _ has).elim
  · exact (has.not_made made).elim

#print axioms PublicCall.Saw.cases
#print axioms PublicCall.Saw.of_no_call
end StackGlue.Poll
