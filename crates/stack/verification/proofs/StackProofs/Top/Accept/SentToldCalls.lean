import StackProofs.Top.Accept.ReadsTcpStatusRow
import StackProofs.Top.Accept.SentTold
import StackProofs.Top.Glue.PollPublicNetAcceptCases
import TcpLayer.Top.Calls.SentNames

/-! # `SentTold` over one public call

`SentTold.of_call`: what stands of the octets TCP's log holds goes on over every public call, from what the
call told the program (`Tells`) and from the step its native code made (`PublicCall.Saw`). A call on TCP's
sockets made host calls, each with its answer behind it; any other call, a poll too, has no call of the user
on TCP's record.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (LayerEvSettle TcpSettleCall TcpSettleAnswer)
open TcpProtoSpec.HostCalls (tcpNameId tcpNameId_inj tcpOcts)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {o : Offsets} {s : Settings} {n : Nat} {g told : Program} {r r' more : Records}
  {step : Step} {items : List UdpItem}

/-- An `accept` that keeps the row its listener holds was for a socket the program has. -/
theorem ProgramOf.accept_known (program : ProgramOf o s before g r) (call : PublicCall p before after) :
    AcceptKnown g (shownBy call) := by
  intro listener kept h is row
  cases call with
  | accept _ minted _ _ _ ran =>
    cases is
    obtain ⟨st, status⟩ : ∃ st, sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st) := by
      cases accept_run ran with
      | unarmed none_ => rw [row] at none_; cases none_
      | pending row' status | relisten row' status => cases row.symm.trans row'; exact ⟨_, status⟩
    obtain ⟨_, entry, place⟩ := tcpStatus_at status
    exact (program.tcps h).mpr ⟨entry, tcpNamed_of_at (minted h row) place⟩
  | _ => cases is

/-- A call that is not on TCP's sockets has no call of the user on TCP's record. -/
theorem Tells.no_userCalls (tells : Tells o s r' more g told step) (other : onTcp step.call = false) :
    userCalls more.tcpEvents = [] := by
  have tells := tells.1
  generalize step.call = c at other tells
  unfold TellsTcp at tells
  split at tells <;> first | exact tells | cases other

/-- A call on TCP's sockets adds host calls to TCP's record, each with its answer, and TCP's log has their SENDs. -/
private theorem _root_.StackGlue.Poll.PublicCall.Saw.tcp_calls (saw : call.Saw m next seen) :
    (∃ calls, PublicObservation.tcps seen = tcpHostEvents calls ∧ ∀ nm, sentLogged (PublicObservation.tcpSteps seen) nm =
      (calls.flatMap (TcpTop.sentBy (tcpNameId nm))).flatten) ∨ onTcp (shownBy call) = false := by
  cases saw with
  | nothing | receiveLimit => exact .inl ⟨[], rfl, fun _ => rfl⟩
  | taken => exact .inr rfl
  | tcp _ calls _ steps _ _ onRecord =>
    exact .inl ⟨calls, tcpRanSeen_tcps steps calls, fun nm => by
      rw [sentLogged, tcpRanSeen_tcpSteps, onRecord.sent]⟩
  | poll _ polls => cases call <;> first | exact .inr rfl | cases polls
  | udp _ _ _ named | made _ _ _ _ named | setting _ _ _ _ named =>
    cases call <;> first | exact .inr rfl | exact (named : False).elim

/-- Of host calls that all have an answer, the SENDs that TCP took are those the user has on record. -/
private theorem sentBy_calls {calls : List (TcpSettleCall × TcpSettleAnswer)} (nm : TcpName)
    (answered : ∀ q, UserCall.unanswered q ∉ userCalls (tcpHostEvents calls)) :
    (calls.flatMap (TcpTop.sentBy (tcpNameId nm))).flatten = tcpOcts (sentIn nm (userCalls (tcpHostEvents calls))) := by
  induction calls with
  | nil => rfl
  | cons head rest ih =>
    rw [List.flatMap_cons, List.flatten_append]
    obtain ⟨⟨call, data⟩ | q, answer⟩ := head
    · obtain ⟨said, out⟩ | q := answer
      · rw [ih fun q here => answered q (List.mem_cons_of_mem _ here)]
        change _ = tcpOcts (sentIn nm (userCallOf call data said out :: userCalls (tcpHostEvents rest)))
        cases call <;> cases said <;> try rfl
        rename_i who _ _
        by_cases same : who = nm
        · simp [TcpTop.sentBy, userCallOf, sentIn, same, tcpOcts]
        · have other : tcpNameId who ≠ tcpNameId nm := fun is => same (tcpNameId_inj is)
          simp [TcpTop.sentBy, userCallOf, sentIn, same, other]
      · exact (answered call List.mem_cons_self).elim
    · exact ih answered

/-- **`SentTold` goes on over every public call.** -/
theorem SentTold.of_call (sent : SentTold r.tcpLog r.tcpEvents) (stands : StandsWith o s n before m g r)
    (answered : ∀ q, UserCall.unanswered q ∉ userCalls r.tcpEvents) (saw : call.Saw m next seen)
    (valid : call.Valid p m next seen) (reached : PublicReached p after next) (shown : StepOf call step)
    (tells : Tells o s r' (recordsSeen seen items) g told step) :
    SentTold (r.and (recordsSeen seen items)).tcpLog (r.and (recordsSeen seen items)).tcpEvents := by
  have rel := stands.reached.tcp.1
  have rel' := reached.tcp.1
  rw [valid.follows.base, valid.follows.tcpLog, valid.follows.tcpEvents] at rel'
  rw [← stands.records.tcpLog, ← stands.records.tcpEvents] at rel rel'
  obtain ⟨moves, -⟩ := tells.toldGave (by rw [shown.said]; exact stands.program.accept_known call)
  refine sent.step moves answered (fun nm => ?_) fun nm out named => TcpTop.TcpRel.unsent_of_named rel rel' named
  change sentLogged (PublicObservation.tcpSteps seen) nm = tcpOcts (sentIn nm (userCalls (PublicObservation.tcps seen)))
  rcases saw.tcp_calls with ⟨calls, is, entries⟩ | other
  · rw [entries, is, sentBy_calls nm (is ▸ moves.answered)]
  · have none_ := tells.no_userCalls (by rw [shown.said]; exact other)
    rw [sentLogged, TcpTop.no_send_entry rel rel' (fun _ here => userCalls_ne_nil here none_),
      show userCalls (PublicObservation.tcps seen) = [] from none_]
    rfl

#print axioms SentTold.of_call

end StackAccept
