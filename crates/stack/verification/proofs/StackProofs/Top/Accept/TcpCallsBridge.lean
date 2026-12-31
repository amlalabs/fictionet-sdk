import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.ProgramOfFrame
import StackProofs.Top.Accept.UserCalls
import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollTcpTableRanPull

/-! # Relating TCP host calls to `userCalls`, `reportsOn` and `OpensOnce`

When `Saw.tcp` names the host calls `calls` of a TCP table call, `recordsSeen (tcpRanSeen steps calls) []`
adds `steps` to `tcpLog` and `tcpHostEvents calls` to `tcpEvents`, leaving every other record unchanged.
This file bridges `tcpHostEvents calls` to:
* `userCalls (tcpHostEvents calls)` (and the tie from `OpensOnce` to the `Named nm` call in `calls`),
* `reportsOn nm (tcpHostEvents calls)`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

theorem udps_tcpRanSeen (steps : List TcpLayerTopJoin.TcpSettleEv)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    PublicObservation.udps (tcpRanSeen (p := p) steps calls) = [] := by
  simp [tcpRanSeen, PublicObservation.udps, List.filterMap_map]

theorem recordsSeen_tcpRanSeen (steps : List TcpLayerTopJoin.TcpSettleEv)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := by
  simp [recordsSeen, tcpRanSeen, PublicObservation.linkSteps, PublicObservation.links,
    PublicObservation.ipSteps, PublicObservation.ips, PublicObservation.tcpSteps,
    PublicObservation.tcps, PublicObservation.udpSteps, PublicObservation.udpEnds,
    List.filterMap_map]

theorem userCalls_tcpHostEvents_nil : userCalls (tcpHostEvents []) = [] := rfl

theorem userCalls_tcpHostEvents_cons_inl (call : TcpHostCall) (data : Slice U8)
    (answer : fictionet_interface_streams.tcp.TcpHostAnswer) (out : List U8)
    (rest : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (tcpHostEvents ((.inl (call, data), .inl (answer, out)) :: rest)) =
      userCallOf call data answer out :: userCalls (tcpHostEvents rest) := rfl

theorem userCalls_tcpHostEvents_cons_inr (q : Usize × Option TcpProtoSpec.HostCalls.RowPlaces ⊕ Unit) (a : TcpSettleAnswer)
    (rest : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (tcpHostEvents ((.inr q, a) :: rest)) = userCalls (tcpHostEvents rest) := rfl

/-- Without a call of TCP's user on record, none crossed. -/
theorem no_call_of_userCalls {events : List LayerEvSettle} (none_ : userCalls events = [])
    (call : TcpHostCall × Slice U8) : .above (.call (.inl call)) ∉ events := by
  fun_induction userCalls events <;> grind

/-- The host calls of a call begin with no answer, whatever was on record before. -/
theorem userCalls_append_tcpHostEvents (prior : List LayerEvSettle)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (prior ++ tcpHostEvents calls) = userCalls prior ++ userCalls (tcpHostEvents calls) :=
  userCalls_append_of_start (by cases calls <;> rintro _ ⟨⟩) prior

theorem userCalls_tcpHostEvents_append (a b : List (TcpSettleCall × TcpSettleAnswer)) :
    userCalls (tcpHostEvents (a ++ b)) = userCalls (tcpHostEvents a) ++ userCalls (tcpHostEvents b) := by
  rw [← userCalls_append_tcpHostEvents, tcpHostEvents, List.flatMap_append]; rfl

/-- Any `.opened c₂ n₂` present in `calls` is the unique one `OpensOnce` names. -/
theorem OpensOnce.eq_of_mem {calls : List UserCall} {old : Option TcpName}
    {c₁ c₂ : TcpHostCall} {n₁ n₂ : TcpName}
    (once : OpensOnce calls old c₁ n₁) (mem : UserCall.opened c₂ n₂ ∈ calls) : c₁ = c₂ ∧ n₁ = n₂ := by
  obtain ⟨b, a, rfl, around⟩ := once
  rcases List.mem_append.mp mem with m | m
  · exact False.elim (around _ (List.mem_append_left _ m))
  · rcases List.mem_cons.mp m with h | m
    · cases h; exact ⟨rfl, rfl⟩
    · exact False.elim (around _ (List.mem_append_right _ m))

/-- An OPEN that was answered with a name is on record. -/
theorem mem_userCalls_open {pre post : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {nm : TcpName}
    (opening : TcpLayerTopJoin.opensCall call = true) : UserCall.opened call nm ∈
      userCalls (tcpHostEvents (pre ++ [(.inl (call, tcpNoOctets), .inl (.Named nm, []))] ++ post)) := by
  rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_cons_inl]
  cases call <;> first | (simp [userCallOf]; done) | cases opening

/-- A host call that was answered is a call of the user on record. -/
theorem mem_userCalls_answered {calls : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {data : Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} {out : List U8}
    (here : (.inl (call, data), .inl (answer, out)) ∈ calls) :
    userCallOf call data answer out ∈ userCalls (tcpHostEvents calls) := by
  obtain ⟨_, _, rfl⟩ := List.append_of_mem here
  rw [userCalls_tcpHostEvents_append, userCalls_tcpHostEvents_cons_inl]
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem reportsOn_tcpHostEvents_nil (nm : TcpName) : reportsOn nm (tcpHostEvents []) = [] := rfl

theorem reportsOn_tcpHostEvents_append (nm : TcpName) (a b : List (TcpSettleCall × TcpSettleAnswer)) :
    reportsOn nm (tcpHostEvents (a ++ b)) =
      reportsOn nm (tcpHostEvents a) ++ reportsOn nm (tcpHostEvents b) := by
  simp [reportsOn, tcpHostEvents, List.filterMap_append]

#print axioms mem_userCalls_open

end StackAccept
