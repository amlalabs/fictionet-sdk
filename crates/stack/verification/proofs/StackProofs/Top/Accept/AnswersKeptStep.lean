import StackProofs.Top.Accept.AnsweredPoll
import StackProofs.Top.Accept.AnswersTold
import StackProofs.Top.Accept.DialsAnsweredStep
import StackProofs.Top.Accept.GotGave
import StackProofs.Top.Accept.LimitPassed
import StackProofs.Top.Accept.LimitsKeptStep

/-! # Every call keeps what the record of an answered dial has

An answer that the program knew before stays the only one, since no frame came in the call, and a SET takes the program's
answer away (`Tells.set_unknown`). An answer that came now came in a poll (`StandsWith.answer_heard`), when neither a time
limit nor keep-alives were set for the dial (`AnswerCame`, `LimitKept`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpTop (AnsweredOnly OnlySends)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g told : Program} {r : Records} {step : Step} {d : Dial}

/-- Where no SET on a connection is among the host calls, its record was given nothing but octets to send. -/
private theorem only_sends {nm : fictionet_interface_streams.tcp.TcpName}
    {made : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)}
    (none_ : ∀ setting, .set nm setting ∉ userCalls (tcpHostEvents made)) :
    ∀ given ∈ made.flatMap (TcpTop.givenBy (tcpNameId nm)), ∃ octets, given = .octets octets := by
  intro given inside
  obtain ⟨⟨call, answer⟩, there, by_⟩ := List.mem_flatMap.mp inside
  obtain ⟨call, data⟩ | _ := call <;> obtain ⟨answer, out⟩ | _ := answer <;> try cases by_
  cases answer <;> try cases by_
  cases call with
  | Set who setting =>
    have asked := mem_userCalls_answered there
    by_cases same : who = nm
    · exact (none_ setting (same ▸ asked)).elim
    · simp only [TcpTop.givenBy, tcpReading] at by_
      split at by_
      · exact (same (tcpNameId_inj ‹_›)).elim
      · cases by_
  | _ => simp_all [TcpTop.givenBy, tcpReading, TcpTop.givenOf]

/-- **A call gives the record of an answered dial nothing but octets to send.** -/
private theorem CallRan.sends (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (dialled : d ∈ g.dials) {window : Nat} (answered : told.answered d.handle = some window) :
    OnlySends (recordOf (recordsSeen seen items) (tcpNameId d.nm)) := by
  have with_ := c.stood.with_
  cases up : call.handsUp with
  | true =>
    rw [OnlySends, c.handing_up_gives_nothing up]
    nofun
  | false =>
    obtain ⟨made, events, onRecord, -⟩ := c.saw.madeCalls up with_.reached with_.table
    rw [OnlySends, recordOf, show (recordsSeen seen items).tcpLog = PublicObservation.tcpSteps seen from rfl,
      onRecord.given]
    refine only_sends fun setting set => ?_
    rcases tells.set_unknown (events ▸ set : _ ∈ userCalls (recordsSeen seen items).tcpEvents) with ⟨_, opened⟩ | ⟨h, named, gone⟩
    · obtain ⟨_, _, _, _, opened'⟩ := with_.syns.opened dialled
      exact subLog_ne_nil _ (mem_names_of_conn_mem opened')
        (fresh_name with_.reached c.there c.ordered.valid.follows with_.records opened)
    · obtain rfl := with_.program.names_apart c.stood.cause.ledger.gone _ _ _ named (with_.dials.each d dialled).nm
      cases gone.symm.trans answered

/-- The record of a dial that heard nothing and is not over, when the options of its socket ask for no limit and no
keep-alives. -/
private theorem Stood.alone {state : p.State} (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials)
    (timeout : (g.options d.handle).timeout = none) (keepAlive : (g.options d.handle).keep_alive = none)
    (unheard : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev)
    (opens : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Closes x.ev) :
    AnsweredOnly (recordOf r (tcpNameId d.nm)) := by
  have kept := stood.limits d dialled unheard
  obtain ⟨_, _, _, _, opened⟩ := stood.with_.syns.opened dialled
  refine ⟨⟨_, [], (List.append_nil _).symm, fun x there => ⟨unheard x there, opens x there⟩, ?_, ?_, nofun⟩,
    fun x there heard => (unheard x there heard).elim, ?_⟩
  · have limit := kept.onRecord
    rw [untilClosed_open opens, kept.option opens, timeout] at limit
    exact limit.trans (by simp [limitAsked, limitOf])
  · have probes := kept.probes opens
    rw [keepAlive] at probes
    exact probes.trans (by simp [probesAsked, millisOf])
  · exact TcpTop.Shaped.finless
      (TcpTop.dial_shaped (tcpRel_of_reached stood.with_.reached stood.with_.records stood.with_.holds) opened) unheard

theorem CallRan.answersKept (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n after next
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)))
    (clock : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) :
    AnswersKept s after.ifaceState.stack.last_now.val
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro d dialled outside window answered single
  have with_ := c.stood.with_
  have later : before.ifaceState.stack.last_now.val ≤ after.ifaceState.stack.last_now.val :=
    last_now_grows with_.reached call
  have apart := stands.syns.not_handed stands.opens stands.holds with_.reached c.there c.saw c.ordered.valid.follows c.ran.shown
    dialled (stands.dated d dialled) (List.Subset.refl _) c.there c.ordered.valid.follows stands.records.ipLog outside
  obtain ⟨_, _, _, _, onLog⟩ := stands.records.tcpLog ▸ stands.syns.opened dialled
  have heard := heard_in_call (items := items) with_.reached c.ordered c.there with_.settings.limit c.ran onLog apart
  have known := answered
  simp only [Program.after] at known
  split at known
  · rename_i came
    obtain ⟨d', dialled', same, came⟩ := came
    obtain rfl : d' = d :=
      List.inj_on_of_nodup_map (tells.dialsKept (with_.dials.and _)).once dialled' dialled same
    have ⟨_, _, _, _, timeout, keepAlive, none_, _, _, _, _, _, _, read, _⟩ := came
    have finished := c.ran.shown.finishes (by simp [read])
    obtain rfl := tells.of_finished c.ran.shown finished
    have quiet : ∀ x ∈ recordOf r (tcpNameId d'.nm), ¬ TcpTop.Heard x.ev := by
      have few := with_.heard d' dialled' outside.before
      have all := List.drop_eq_nil_iff.mp none_
      simpa using List.countP_eq_zero.mp (Nat.le_zero.mp
        (Nat.le_of_add_le_add_right ((few.trans all).trans (Nat.zero_add _).ge)))
    by_cases closed : ∃ x ∈ recordOf r (tcpNameId d'.nm), TcpTop.Closes x.ev
    · exact .inl (limit_passed c.stood later dialled' ((with_.over_iff_closes dialled' quiet).mpr closed) quiet)
    have alone := c.stood.alone dialled' timeout keepAlive quiet fun x there is => closed ⟨x, there, is⟩
    obtain ⟨_, _, _, _, _, went, held⟩ := stands.answered.known d' dialled outside _ answered single
    rw [recordOf, with_.records.tcpLog] at alone
    have uncalled : userCalls (recordsSeen seen items).tcpEvents = [] := by
      have tt := tells.1
      rw [c.ran.shown.said] at tt
      cases call <;> first | exact tt | cases finished
    rcases with_.answer_heard finished c.ran dialled' came outside.before apart c.stood.tcp_clock alone c.there c.ordered.valid
      (no_call_of_userCalls uncalled) clock (stands.dial_on dialled went single.le outside) held with
          ⟨x, there, e, is, starts, late⟩ | alone
    · refine .inl fun clock early => .inl ?_
      have first := c.stood.timed d' dialled' x (by rwa [recordOf, with_.records.tcpLog]) e is starts
      unfold msOf at first early
      omega
    · exact .inr (by rwa [recordOf, stands.records.tcpLog])
  · obtain ⟨old, knew⟩ := tells.answered dialled known
    obtain ⟨got, -⟩ := tells.dials
    have kept := with_.dials.each d old
    obtain ⟨_, _, _, _, _, _, -, first, -⟩ := kept.answered _ knew
    simp only [Program.after] at single
    rw [got, List.drop_append_of_le_length kept.got, List.length_append, first, List.length_cons, List.length_map] at single
    refine (c.stood.answers d old outside.before _ knew (by rw [first, List.length_cons]; omega)).imp
      (·.later later (tells.known_timeout known)) fun alone => ?_
    obtain ⟨_, _, _, _, opened⟩ := with_.syns.opened old
    have still := alone.still (tcpRel_of_reached c.there c.records c.holds) (mem_names_of_conn_mem opened)
      (c.sends tells old known)
      (by simpa [recordOf] using List.countP_eq_zero.mp (Nat.le_zero.mp (heard.trans (by omega))))
    exact still

end StackAccept
