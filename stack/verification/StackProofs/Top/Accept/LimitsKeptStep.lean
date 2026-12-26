import StackProofs.Top.Accept.DialOver
import StackProofs.Top.Accept.DialsBefore
import StackProofs.Top.Accept.LimitsKept
import StackProofs.Top.Accept.LimitsTold
import StackProofs.Top.Accept.QuietSends
import StackProofs.Top.Accept.TcpRunsKept
import StackProofs.Top.Glue.PollTcpSetsNamed

/-! # Every call keeps the time limits and the keep-alives of the dials

A poll calls nothing of TCP. After TCP logged the end of a dial nothing changes: the ledger reads that the connection is
over (`StandsWith.over_iff_closes`). Before it, TCP took every SET on the dial, since a connection that refused one has
on record what ended it (`CallsOnRecord.refused`). So the last limit on record is the one of the last SET
(`given_goes_on`), and that is the one of the options (`ProgramOf.runs`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g told : Program} {r : Records} {step : Step}

section Given

variable {A : Type} {pick : TcpTop.Given → Option A} {kind : fictionet_interface_streams.tcp.TcpSetting → Option Nat}
  {asked : Nat → A} {nm : fictionet_interface_streams.tcp.TcpName} {made : List (TcpSettleCall × TcpSettleAnswer)}

/-- The last setting of a kind that TCP took is the one of the last SET, when TCP refused none. -/
private theorem given_of_calls (sends : ∀ octets, pick (.octets octets) = none)
    (reads : ∀ setting, (TcpTop.givenOf (tcpSettingAsk setting)).bind pick = (kind setting).map asked)
    (taken : ∀ c ∈ made, ∀ setting data why out, c ≠ (.inl (.Set nm setting, data), .inl (.Refused why, out)))
    (ms : Nat) : ((made.flatMap (TcpTop.givenBy (tcpNameId nm))).filterMap pick).getLast?.getD (asked ms) =
      asked (settingNow (userCalls (tcpHostEvents made)) nm kind ms) := by
  induction made generalizing ms with
  | nil => rfl
  | cons c rest ih =>
    have one : ((TcpTop.givenBy (tcpNameId nm) c).filterMap pick).getLast?.getD (asked ms) =
        asked (settingNow (userCalls (tcpHostEvents [c])) nm kind ms) := by
      have taken := taken c List.mem_cons_self
      obtain ⟨⟨call, data⟩ | _, ⟨answer, out⟩ | _⟩ := c <;> try rfl
      rw [userCalls_tcpHostEvents_cons_inl]
      cases call <;> cases answer <;> try rfl
      · rename_i who setting
        by_cases same : who = nm
        · subst same
          have reads := reads setting
          cases given : TcpTop.givenOf (tcpSettingAsk setting) <;> cases is : kind setting <;>
            simp_all [TcpTop.givenBy, tcpReading, settingNow, userCallOf, userCalls, tcpHostEvents]
        · simp [TcpTop.givenBy, tcpReading, settingNow, userCallOf, userCalls, tcpHostEvents, same,
            fun is => same (tcpNameId_inj is)]
      · rename_i who setting why
        have other : who ≠ nm := fun is => taken setting data why out (is ▸ rfl)
        cases why <;> simp [TcpTop.givenBy, settingNow, userCallOf, userCalls, tcpHostEvents, other]
      · simp only [TcpTop.givenBy, tcpReading, TcpTop.givenOf]
        split <;> simp [sends, settingNow, userCallOf, userCalls, tcpHostEvents]
    rw [← List.singleton_append, userCalls_tcpHostEvents_append, settingNow_append,
      ← ih (fun c there => taken c (List.mem_cons_of_mem _ there)), ← one, List.flatMap_append, List.flatMap_singleton,
      List.filterMap_append, List.getLast?_append]
    cases ((rest.flatMap (TcpTop.givenBy (tcpNameId nm))).filterMap pick).getLast? <;> simp

/-- So the record goes on as the calls do. -/
private theorem given_goes_on (sends : ∀ octets, pick (.octets octets) = none)
    (reads : ∀ setting, (TcpTop.givenOf (tcpSettingAsk setting)).bind pick = (kind setting).map asked)
    (taken : ∀ c ∈ made, ∀ setting data why out, c ≠ (.inl (.Set nm setting, data), .inl (.Refused why, out)))
    {ms : Nat} {old new : List TcpTop.Given} {events : List TcpLayerTopJoin.LayerEvSettle}
    (past : (old.filterMap pick).getLast?.getD (asked ms) = asked (settingNow (userCalls events) nm kind ms))
    (added : new = made.flatMap (TcpTop.givenBy (tcpNameId nm))) :
    ((old ++ new).filterMap pick).getLast?.getD (asked ms) =
      asked (settingNow (userCalls (events ++ tcpHostEvents made)) nm kind ms) := by
  rw [userCalls_append_tcpHostEvents, settingNow_append, ← given_of_calls sends reads taken, ← past, ← added,
    List.filterMap_append, List.getLast?_append]
  cases (new.filterMap pick).getLast? <;> rfl

end Given

/-- The host calls of a call that is no poll, on TCP's record. No OPEN of them comes after a SET. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.madeCalls (saw : call.Saw m next seen) (noPoll : call.isPoll = false)
    (kept : PublicTcpTableKept p before.sockets.tcp) :
    ∃ made, PublicObservation.tcps seen = tcpHostEvents made ∧
      CallsOnRecord m.tcpLog made (PublicObservation.tcpSteps seen) ∧ SetsLast made := by
  have none_ (steps : PublicObservation.tcpSteps seen = []) (events : PublicObservation.tcps seen = []) :
      ∃ made, PublicObservation.tcps seen = tcpHostEvents made ∧
        CallsOnRecord m.tcpLog made (PublicObservation.tcpSteps seen) ∧ SetsLast made :=
    ⟨[], events, steps ▸ .nil, .nil⟩
  have whole := saw
  cases saw with
  | nothing | receiveLimit => exact none_ rfl rfl
  | poll _ polls => cases noPoll.symm.trans polls
  | tcp _ made named steps _ _ onRecord =>
    exact ⟨made, congrArg Records.tcpEvents (recordsSeen_tcpRanSeen steps made), by rwa [tcpRanSeen_tcpSteps],
      named.sets_last kept⟩
  | udp _ _ _ named | made _ _ _ _ named =>
    have quiet := whole.udp_noTcp (by cases call <;> first | rfl | exact (named : False).elim)
    exact none_ quiet.1 quiet.2
  | setting _ _ _ _ named =>
    have quiet := quiet_of_saw (by cases call <;> first | rfl | exact (named : False).elim) whole
    exact none_ quiet.tcpSteps quiet.tcps

theorem CallRan.limitsKept (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (limits : LimitsKept g r)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n after next
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))) :
    LimitsKept (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro d dialled unheard
  have with_ := c.stood.with_
  have over := stands.over_iff_closes dialled unheard
  have quiet : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev := fun x there =>
    unheard x (by rw [recordOf_and]; exact List.mem_append_left _ there)
  have fresh {asked} (opened : .opened asked d.nm ∈ userCalls (recordsSeen seen items).tcpEvents) :
      recordOf r (tcpNameId d.nm) = [] :=
    fresh_name with_.reached c.there c.ordered.valid.follows with_.records opened
  have found := tells.timeouts (fun d there => (with_.dials.each d there).nm) dialled
  by_cases closed : ∃ x ∈ recordOf r (tcpNameId d.nm), TcpTop.Closes x.ev
  · have closes : ∃ x ∈ recordOf (r.and (recordsSeen seen items)) (tcpNameId d.nm), TcpTop.Closes x.ev :=
      closed.imp fun x there => ⟨by rw [recordOf_and]; exact List.mem_append_left _ there.1, there.2⟩
    obtain ⟨was, same⟩ : d ∈ g.dials ∧ told.timeout d.handle = g.timeout d.handle := by
      rcases found with ⟨was, same, -⟩ | ⟨was, same, -⟩ | ⟨-, _, opened⟩
      · exact ⟨was, same⟩
      · exact ⟨was, same (over.mpr closes)⟩
      · rw [fresh opened] at closed
        exact (List.not_mem_nil closed.choose_spec.1).elim
    have none_ {P : Prop} (opens : ∀ x ∈ recordOf (r.and (recordsSeen seen items)) (tcpNameId d.nm), ¬ TcpTop.Closes x.ev) :
        P := let ⟨x, there, is⟩ := closes; (opens x there is).elim
    refine ⟨?_, none_, none_⟩
    rw [recordOf_and, untilClosed_append_closed closed]
    exact (limits d was quiet).onRecord.trans (congrArg (fun limit => limitAsked (limitOf limit)) same.symm)
  have opens : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Closes x.ev := fun x there is => closed ⟨x, there, is⟩
  cases polled : call.isPoll with
  | true =>
    obtain ⟨uncalled, rfl⟩ : userCalls (recordsSeen seen items).tcpEvents = [] ∧ told = g := by
      obtain ⟨tt, -, ti⟩ := tells
      rw [c.ran.shown.said] at tt ti
      cases call <;> first | exact ⟨tt, ti rfl⟩ | cases polled
    have old := limits d dialled quiet
    have none_ : TcpTop.givenOn (recordOf (recordsSeen seen items) (tcpNameId d.nm)) = [] :=
      TcpTop.no_given_entry (tcpRel_of_reached with_.reached with_.records with_.holds)
        (tcpRel_of_reached c.there c.records c.holds) (no_call_of_userCalls uncalled) _
    refine ⟨?_, fun _ => old.option opens, fun _ => ?_⟩
    · have none_ : TcpTop.limitsOf (untilClosed (recordOf (recordsSeen seen items) (tcpNameId d.nm))) = [] :=
        List.filterMap_eq_nil_iff.mpr fun given inside => by
          have := ((List.takeWhile_sublist _).filterMap _).subset inside
          rw [TcpTop.givenOn] at none_
          rw [none_] at this; cases this
      rw [recordOf_and, untilClosed_append_open opens, TcpTop.limitsOf_append, none_, List.append_nil]
      exact untilClosed_open opens ▸ old.onRecord
    · rw [recordOf_and, TcpTop.probesOf_append, TcpTop.probesOf, TcpTop.probesOf, none_]
      simpa [TcpTop.probesOf] using old.probes opens
  | false =>
    have opens' : ∀ x ∈ recordOf (r.and (recordsSeen seen items)) (tcpNameId d.nm), ¬ TcpTop.Closes x.ev := by
      intro x there closes
      obtain ⟨_, _, is⟩ := closes.closed
      obtain rfl := stands.closed_by_timeout dialled unheard there is
      rw [recordOf_and] at there
      rcases List.mem_append.mp there with old | now
      · exact opens x old closes
      obtain ⟨y, _, there, aborted⟩ := (c.saw.onlyAborts polled).aborted (Uniq.mem_subLog now) (by rw [is]; rfl)
      refine stands.notLeft d dialled y ?_ (aborted ▸ .inr (.inr (.inl rfl)))
      rw [recordOf_and]
      exact List.mem_append_right _ (TcpTop.mem_subLog_of_entry there)
    have settled : told.timeout d.handle = (told.options d.handle).timeout := by
      rcases found with ⟨was, same, options⟩ | ⟨-, -, settled⟩ | ⟨settled, -⟩
      · rw [same, options]; exact (limits d was quiet).option opens
      · exact settled fun is => let ⟨x, there, is⟩ := over.mp is; opens' x there is
      · exact settled
    obtain ⟨made, events, onRecord, last⟩ := c.saw.madeCalls polled with_.table
    have came := (tells.dials.2.2.2 d dialled).imp_right fun ⟨_, _, _, _, opened⟩ => opened
    have taken : ∀ c ∈ made, ∀ setting data why out,
        c ≠ (.inl (.Set d.nm setting, data), .inl (.Refused why, out)) := by
      rintro _ there setting data why out rfl
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem there
      obtain ⟨x, there, stopped⟩ := onRecord.refused pre post _ _ _ _ _ rfl (by
        rcases came with was | opened
        · obtain ⟨_, _, _, _, opened⟩ := with_.syns.opened was
          exact .inl (with_.records.tcpLog ▸ mem_names_of_conn_mem opened)
        · obtain ⟨_, _, opened⟩ := call_of_opened (events ▸ opened)
          rcases List.mem_append.mp opened with first | later
          · exact .inr ⟨_, _, first⟩
          · have later := (List.mem_cons.mp later).resolve_left nofun
            exact (Bool.false_ne_true ((List.pairwise_cons.mp (List.pairwise_append.mp last).2.1).1 _ later
              ⟨_, _, _, rfl⟩ _ _ rfl).symm).elim)
      rw [← with_.records.tcpLog] at there
      rcases stopped with heard | closes | ⟨_, is⟩
      · exact unheard x there heard
      · exact opens' x there closes
      · exact stands.notLeft d dialled x there (is ▸ .inr (.inl rfl))
    have unset (opened : ∃ asked, .opened asked d.nm ∈ userCalls (recordsSeen seen items).tcpEvents) :
        recordOf r (tcpNameId d.nm) = [] ∧ NoSetOn d.nm (userCalls r.tcpEvents) :=
      have none_ := fresh opened.choose_spec
      ⟨none_, noSetOn_userCalls fun setting data there => subLog_ne_nil _ (with_.sets d.nm setting data there) none_⟩
    have runs := stands.program.runs _ _ (stands.dials.each d dialled).nm
    have added := onRecord.given (tcpNameId d.nm)
    have joined : (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow).options
        d.handle = told.options d.handle := rfl
    rw [joined, show (r.and (recordsSeen seen items)).tcpEvents = r.tcpEvents ++ PublicObservation.tcps seen from rfl,
      events] at runs
    refine ⟨?_, fun _ => settled, fun _ => ?_⟩
    · rw [untilClosed_open opens', recordOf_and, TcpTop.limitsOf, TcpTop.givenOn_append]
      change _ = limitAsked (limitOf (told.timeout d.handle))
      rw [settled]
      refine (given_goes_on (asked := limitAsked) (ms := U64.max) (fun _ => rfl) (fun setting => ?_) taken ?_ added).trans
        (congrArg limitAsked runs.userTimeout)
      · cases setting <;> try rfl
        simp only [tcpSettingAsk]; split <;> rfl
      · rcases came with was | ⟨asked, opened⟩
        · have old := limits d was quiet
          rw [(with_.program.runs _ _ (with_.dials.each d was).nm).userTimeout, ← old.option opens]
          exact untilClosed_open opens ▸ old.onRecord
        · obtain ⟨none_, unset⟩ := unset ⟨asked, opened⟩
          rw [none_, unset.settingNow]; rfl
    · rw [recordOf_and, TcpTop.probesOf, TcpTop.givenOn_append]
      refine (given_goes_on (asked := probesAsked) (ms := U64.max) (fun _ => rfl) (fun setting => ?_) taken ?_ added).trans
        (congrArg probesAsked runs.keepAlive)
      · cases setting <;> try rfl
        simp only [tcpSettingAsk]; split <;> simp_all [TcpTop.givenOf, probesAsked]
      · rcases came with was | ⟨asked, opened⟩
        · rw [(with_.program.runs _ _ (with_.dials.each d was).nm).keepAlive]
          exact (limits d was quiet).probes opens
        · obtain ⟨none_, unset⟩ := unset ⟨asked, opened⟩
          rw [none_, unset.settingNow]; rfl


end StackAccept
