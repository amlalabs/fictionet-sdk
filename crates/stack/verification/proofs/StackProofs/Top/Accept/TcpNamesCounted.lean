import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TellsOne
import StackProofs.Top.Glue.PollNetTraceSaw
import TcpLayer.Top.Calls.NamesOnRecord
import TcpLayer.Top.Calls.OpenedNames

/-! # The names TCP gave are those of the OPENs on record

`NamesCounted` is kept by every call (`NamesCounted.step`). So once TCP's host has given its last name,
`NamesUsed` holds (`NamesCounted.used`): no OPEN gets one again.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer LayerEvSettle)
open TcpTop (TcpRel namedAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}
  {call : PublicCall p before after} {o : Offsets} {s : Settings} {n : Nat} {r : Records}
  {items : List UdpItem} {g told : Program}

/-- Each answer with a name is that of an OPEN on record. -/
def NamesCounted (r : Records) : Prop :=
  r.tcpEvents.countP namedAnswer ≤ (userCalls r.tcpEvents).countP UserCall.gotName

/-- What crosses later takes back no name. -/
theorem gotNames_append (a b : List LayerEvSettle) :
    (userCalls a).countP UserCall.gotName ≤ (userCalls (a ++ b)).countP UserCall.gotName := by
  induction a using userCalls.induct with
  | case1 _ _ _ _ _ ih => simpa only [List.cons_append, userCalls, List.countP_cons] using Nat.add_le_add_right ih _
  | case2 call data rest none_ ih =>
    rw [userCalls.eq_2 _ _ _ none_, List.countP_cons_of_neg Bool.false_ne_true]
    cases rest with
    | nil => exact Nat.zero_le _
    | cons x rest =>
      rw [List.cons_append, List.cons_append, userCalls.eq_2 _ _ _ fun _ _ _ is => by
        cases is; exact none_ _ _ _ rfl, List.countP_cons_of_neg Bool.false_ne_true]
      exact ih
  | case3 _ _ _ none_ ih =>
    rwa [List.cons_append, userCalls.eq_3 _ _ (by simp_all) (by simp_all), userCalls.eq_3 _ _ (by simp_all) none_]
  | case4 => exact Nat.zero_le _

theorem NamesUsed.and (used : NamesUsed r) (more : Records) : NamesUsed (r.and more) :=
  Nat.le_trans used (gotNames_append _ _)

private theorem names_of_calls {calls : List (TcpSettleCall × TcpSettleAnswer)} (opened : TcpTop.NamedByOpens calls) :
    (TcpTop.callEvents calls).countP namedAnswer ≤ (userCalls (TcpTop.callEvents calls)).countP UserCall.gotName := by
  induction calls with
  | nil => exact Nat.le_refl _
  | cons c calls ih =>
    have ih := ih fun _ _ _ later => opened _ _ _ (List.mem_cons_of_mem _ later)
    obtain ⟨question, answer⟩ := c
    change (.above (.call question) :: .up (.answer answer) :: TcpTop.callEvents calls).countP namedAnswer ≤ _
    rw [List.countP_cons_of_neg Bool.false_ne_true]
    by_cases named : namedAnswer (.up (.answer answer)) = true
    · obtain ⟨nm, out, rfl⟩ : ∃ nm out, answer = .inl (.Named nm, out) := by
        unfold namedAnswer at named; split at named <;> grind
      obtain ⟨call, data, rfl, opens⟩ := opened _ _ _ (List.mem_cons_self ..)
      rw [userCalls_callEvents_cons_inl, List.countP_cons_of_pos named, List.countP_cons_of_pos]
      · exact Nat.succ_le_succ ih
      · cases call <;> first | rfl | cases opens
    · rw [List.countP_cons_of_neg named]
      refine ih.trans ?_
      rcases question with ⟨_, _⟩ | _
      · rcases answer with ⟨_, _⟩ | _ <;> exact (List.sublist_cons_self _ _).countP_le
      · exact Nat.le_refl _

/-- **Every call keeps it.** Only a call on the TCP table has calls of TCP's user on record. -/
theorem NamesCounted.step {step : Step} (counted : NamesCounted r) (reached : PublicReached p before m)
    (records : RecordsOf n m r) (saw : call.Saw m next seen) (follows : m.Follows seen next)
    (reached' : PublicReached p after next) (records' : RecordsOf n next (r.and (recordsSeen seen items)))
    (shown : StepOf call step)
    (tells : TellsOne o s r (recordsSeen seen items) g told step) :
    NamesCounted (r.and (recordsSeen seen items)) := by
  have quiet (none_ : userCalls (recordsSeen seen items).tcpEvents = []) :
      NamesCounted (r.and (recordsSeen seen items)) := by
    have rel := reached.tcp.1
    have rel' := reached'.tcp.1
    rw [← records.tcpLog, ← records.tcpEvents] at rel
    rw [follows.base, ← records'.tcpLog, ← records'.tcpEvents] at rel'
    have unnamed : (recordsSeen seen items).tcpEvents.countP namedAnswer = 0 :=
        List.countP_eq_zero.mpr fun e mem is => by
      unfold namedAnswer at is
      split at is
      · exact TcpRel.unnamed_of_no_call rel rel' (no_call_of_userCalls none_) _ mem
      · cases is
    refine Nat.le_trans ?_ (gotNames_append _ _)
    rw [show (r.and (recordsSeen seen items)).tcpEvents = r.tcpEvents ++ (recordsSeen seen items).tcpEvents from rfl,
      List.countP_append, unnamed]
    exact counted
  have told_ := tells.1
  rw [shown.said] at told_
  cases saw with
  | nothing | receiveLimit => exact quiet rfl
  | tcp _ calls _ steps _ _ _ _ _ ran =>
    have is : (recordsSeen (tcpRanSeen (p := p) steps calls) items).tcpEvents = TcpTop.callEvents calls :=
      congrArg Records.tcpEvents (recordsSeen_tcpRanSeen steps calls)
    unfold NamesCounted
    rw [show (r.and (recordsSeen (tcpRanSeen steps calls) items)).tcpEvents = r.tcpEvents ++ TcpTop.callEvents calls from
      congrArg (r.tcpEvents ++ ·) is, userCalls_append_callEvents, List.countP_append, List.countP_append]
    exact Nat.add_le_add counted (names_of_calls ran.1.named_by_opens)
  | poll _ polls => exact quiet (by cases call <;> first | exact told_ | cases polls)
  | taken => exact quiet told_
  | udp _ _ _ named | setting _ _ _ _ named | made _ _ _ _ named =>
    exact quiet (by cases call <;> first | exact told_ | exact (named : False).elim)

theorem NamesCounted.used (counted : NamesCounted r) (reached : PublicReached p before m) (records : RecordsOf n m r)
    (last : before.sockets.tcp.host.generation = core.num.U64.MAX) : NamesUsed r := by
  have rel := TcpRel.generation_le reached.tcp.1
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  change before.sockets.tcp.host.generation.val ≤ _ at rel
  rw [← records.tcpEvents, last, top] at rel
  exact rel.trans counted

#print axioms NamesCounted.step
#print axioms NamesCounted.used

end StackAccept
