import StackProofs.Top.Accept.AtRestStreamKept
import StackProofs.Top.Accept.DialsKeptBefore
import StackProofs.Top.Glue.PollNetTraceSaw

/-! # What a public call put on TCP's record

`CallRecorded.of_saw`: the native code of every public call put on record the SENDs that TCP took, in order, and a new
name for each OPEN. A call on the TCP table has them from its host calls (`CallsOnRecord.sent`); every other call made no
host call of TCP's user, and TCP puts no SEND on record without one (`TcpTop.no_send_entry`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The SENDs among the host calls, as the user's calls and as TCP's record has them. -/
theorem sentIn_ran (nm : Nat) (calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) :
    (sentIn nm (userCalls (tcpHostEvents calls))).map tcpOcts = calls.flatMap (TcpTop.sentBy nm) := by
  induction calls with
  | nil => rfl
  | cons ran rest ih =>
    obtain ⟨question, answer⟩ := ran
    rw [List.flatMap_cons, ← ih, tcpHostEvents, List.flatMap_cons]
    rcases question with ⟨call, data⟩ | question <;> rcases answer with ⟨answer, out⟩ | answer <;>
      (try cases call) <;> (try cases answer) <;>
      simp only [List.cons_append, List.nil_append, userCalls, userCallOf, sentIn, List.filterMap_cons, TcpTop.sentBy,
        tcpHostEvents]
    rename_i who _ _
    by_cases is : tcpNameId who = nm
    · simp only [if_pos is, List.map_cons, List.cons_append, List.nil_append]
    · simp only [if_neg is, List.nil_append]

variable {p : PublicProfile} {state state' : p.State} {call : PublicCall p state state'} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {o : Offsets} {s : Settings} {n : Nat} {g told : Program}
  {r : Records} {step : Step}

/-- A call that is not on the TCP table made no call of TCP's user. -/
theorem silent_off_table (saw : call.Saw m next seen) (is : StepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) :
    userCalls (PublicObservation.tcps seen) = [] ∨ ∃ calls,
      CallsOnRecord calls (PublicObservation.tcpSteps seen) ∧ PublicObservation.tcps seen = tcpHostEvents calls := by
  have quiet := tells.1
  rw [is.said] at quiet
  cases saw with
  | nothing | receiveLimit => exact .inl rfl
  | tcp _ calls _ steps _ onRecord =>
    exact .inr ⟨calls, (tcpRanSeen_steps steps calls).symm ▸ onRecord, tcpRanSeen_tcps steps calls⟩
  | poll _ polls => cases call <;> first | exact nomatch polls | exact .inl quiet
  | udp _ _ _ named | made _ _ _ _ named | setting _ _ _ _ named =>
    cases call <;> first | exact named.elim | exact .inl quiet

/-- **What a call put on TCP's record.** -/
theorem CallRecorded.of_saw (reached : PublicReached p state m) (there : PublicReached p state' next)
    (follows : m.Follows seen next) (records : RecordsOf n m r) (saw : call.Saw m next seen) (is : StepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) :
    CallRecorded r (recordsSeen seen items) := by
  have rel := there.tcp
  unfold PublicTcpReached at rel
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at rel
  refine ⟨fun nm => ?_, fun call nm opened => ?_⟩
  · change TcpTop.sendsOf (subLog nm (toHostLog (project (PublicObservation.tcpSteps seen)))) =
      (sentIn nm (userCalls (PublicObservation.tcps seen))).map tcpOcts
    rcases silent_off_table saw is tells with silent | ⟨calls, onRecord, ran⟩
    · rw [silent, TcpTop.no_send_entry reached.tcp.1 rel.1 (fun _ here => userCalls_ne_nil here silent)]
      rfl
    · rw [ran, onRecord.sent, sentIn_ran]
  · obtain ⟨_, named⟩ := named_of_opened opened
    obtain ⟨x, inside, -⟩ := TcpTop.nameGiven_of_answer reached.tcp.1 rel.1 (List.mem_filterMap.mpr ⟨_, named, rfl⟩)
    exact ⟨fresh_name reached there follows records opened, List.ne_nil_of_mem inside⟩

end StackAccept
