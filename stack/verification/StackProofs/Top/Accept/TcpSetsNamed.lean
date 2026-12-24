import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Glue.PollNetTraceSawOne
import StackProofs.Top.Glue.PollTcpHostRanShut
import StackProofs.Top.Glue.PollTcpSetsNamed

/-! # The SETs on record are on connections TCP's log names

`SetsNamed` is kept by every call (`SetsNamed.step`). A name an OPEN gives is above every name of the log, so
nothing was set on it before (`StandsWith.opened_unset`, TcpRecordAfter.lean). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {call : PublicCall p before after}

/-- Every SET on record is on a connection TCP's log names. -/
def SetsNamed (r : Records) : Prop :=
  ∀ nm setting data, .above (.call (.inl (.Set nm setting, data))) ∈ r.tcpEvents →
    tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog))

private theorem no_call_of_userCalls {events : List LayerEvSettle} (none_ : userCalls events = [])
    (call : TcpHostCall × Slice U8) : .above (.call (.inl call)) ∉ events := by
  fun_induction userCalls events <;> simp_all

/-- **Every call keeps it.** Only a call on the TCP table has calls of TCP's user on record. -/
theorem SetsNamed.step {o : Offsets} {s : Settings} {n : Nat} {r : Records} {step : Step} {items : List UdpItem}
    {g told : Program} (sets : SetsNamed r) (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (saw : call.Saw m next seen) (reached' : PublicReached p after next)
    (records : RecordsOf n next (r.and (recordsSeen seen items))) (shown : StepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) :
    SetsNamed (r.and (recordsSeen seen items)) := by
  intro nm setting data mem
  rcases List.mem_append.mp mem with old | new
  · exact named_append (sets nm setting data old)
  have told_ := tells.1
  rw [shown.said] at told_
  cases saw with
  | nothing | receiveLimit => cases new
  | tcp _ calls named steps =>
    rw [show (recordsSeen (tcpRanSeen (p := p) steps calls) items).tcpEvents = tcpHostEvents calls from
      congrArg Records.tcpEvents (recordsSeen_tcpRanSeen steps calls)] at new
    obtain ⟨⟨_, _⟩, asked, is⟩ := List.mem_flatMap.mp new
    rcases List.mem_pair.mp is with is | is <;> cases is
    rw [records.tcpLog]
    exact reached.set_named kept reached' named asked
  | poll _ polls =>
    refine (no_call_of_userCalls ?_ _ new).elim
    cases call <;> first | exact nomatch polls | exact told_
  | udp _ _ _ named | setting _ _ _ _ named | made _ _ _ _ named =>
    refine (no_call_of_userCalls ?_ _ new).elim
    cases call <;> first | exact (named : False).elim | exact told_

#print axioms SetsNamed.step

end StackAccept
