import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollPublicPollJoinStackClock
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollPublicPollJoinStackLimit
import StackProofs.Top.Glue.PollPublicPollJoinStackMaintenanceBook
import StackProofs.Top.Glue.PollPublicPollJoinIpSpec
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead
import StackProofs.Top.Glue.PollPublicMaintenanceLower
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes
import StackProofs.Top.Glue.PollEntryLinkNoticeReachability
import StackProofs.Top.Glue.PollUdpAnyIpCopied

/-! # The pull of a public `poll_maintenance`

Link hands IP each record it owes. A lookup of IPv6 that failed there is in IP's history
as handed up; no socket hears of it, so no transport's history has it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

theorem ColdWildcardLowerAt.clock {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
    {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {six : StartSix} {ctor : FictionetSpec.Ip.Host.Whole.State → Prop}
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁} {stack : Stack R MB} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor stack target ll lh il ih) :
    stack.ip.host.now.val ≤ callTime stack.last_now :=
  live.elim ColdWildcardStagedLower.clock ColdWildcardIngressLower.clock

/-- What Link handed up for the records is what IP took, and the transports saw nothing:
a discarded lookup is neither a record nor a request. -/
theorem MaintenanceIpEvents.alone {records : List MaintenanceRecord} {events : List IpEv}
    (seen : MaintenanceIpEvents records events) : LowerAlone (maintenanceLinkEvents records) events := by
  induction seen with
  | done => exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | @record item rest event events kind _ ih =>
    obtain ⟨⟨up, down⟩, quietUp, quietAbove⟩ := ih
    have link : maintenanceLinkEvents (item :: rest) =
        (.up (.record item.notice) : PollLinkEv) :: maintenanceLinkEvents rest := rfl
    rw [link]
    rcases kind with rfl | rfl <;> cases item.discarded <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp_all [Took.told, lessonEv]

private theorem no_frame {events : List IpEv} (quiet : IpEvDeltaNoUnit events) :
    (downs events).filterMap ipUnitFrame = [] := by
  induction events with
  | nil => rfl
  | cons ev rest ih =>
    have tail := ih fun e here => quiet e (.tail _ here)
    have first := (quiet ev (.head _)).2
    cases ev with
    | down item =>
      cases item with
      | unit rd bs => exact (first ⟨rd, bs, rfl⟩).elim
      | _ => exact tail
    | _ => exact tail

/-- `poll_maintenance_now` with no transport: the pull alone. -/
theorem public_maintenance_pull_ran {p : PublicProfile} {before : p.State} {changed : Bool} {after : Stack p.R p.MB}
    {none_ : NoTransports}
    (run : Stack.poll_maintenance_now NoTransports.Insts.Fictionet_stackUpper before.ifaceState.stack () =
      ok (changed, after, none_)) :
    PublicQuietStep p PublicNoneSent before (before.withStack after) := by
  intro m at_
  have routes := stack_poll_maintenance_now_keeps_installed_routes _ run
  unfold Stack.poll_maintenance_now at run
  obtain ⟨⟨linked, lower, _⟩, pull, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨moved, _⟩, sync, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj run)
  obtain ⟨records, pulled⟩ := maintenancePull_iff.mp ⟨linked, pull⟩
  obtain ⟨pulledFree, pullLimit⟩ := pulled.unlimited
  obtain ⟨syncFree, syncLimit⟩ := sync6_unlimited sync
  let start : p.Iface :=
    { before.ifaceState with changed := false, stack := unlimitedStack before.ifaceState.stack }
  have native : iface.InterfaceOf.poll_maintenance p.tcp p.udp start start.now before.sockets =
      ok ({ start with stack := unlimitedStack after }, clockedSockets before.sockets start.stack.last_now) :=
    public_maintenance_iff.mpr ⟨start, start, records, unlimitedStack lower, moved,
      ⟨.same rfl, .none rfl, pulledFree, syncFree, rfl⟩, rfl⟩
  have hands : HandsOff (fun link h => ∃ l, m.base.link.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))) := by
    rw [m.base.linkRel]
    exact configuredLinkRelForMedium_hands_six_notice_mtu m.base.medium m.base.linkMtu
  have call := callNow_eq_of_le_max_instant_ms at_.lower.maxTime
  have linkTime : start.stack.link.now.val ≤ callTime start.stack.last_now :=
    Nat.le_min.mpr ⟨at_.lower.ready.linkClock, Nat.le_sub_one_of_lt (at_.lower.ready.linkClock.trans_lt call.1)⟩
  obtain ⟨_, _, taken, _, _, target, le, ie, ihe, stages, reached, events, frames, quiet, medium, linkLate, sources,
    maxTime, timeRead⟩ := public_maintenance_lower hands m.base.ipMtu at_.lower.lower linkTime
      (at_.lower.sourcesValid.of_cache_eq rfl rfl) at_.lower.maxTime at_.lower.timeRead native
  have ready : LowerStackReady after := by
    have top : callTime after.last_now ≤ after.last_now.val := Nat.min_le_left _ _
    refine ⟨?_, linkLate.trans top, reached.clock.trans top⟩
    have pulledDue : lower.link_due.val = min lower.link.due.val lower.link.arp_due.val := by
      cases pulled with
      | idle => exact at_.lower.ready.linkDue
      | @drained _ link _ _ _ =>
        change (if link.due < link.arp_due then link.due else link.arp_due).val = min link.due.val link.arp_due.val
        split
        · rename_i less
          have : link.due.val < link.arp_due.val := less
          omega
        · rename_i more
          have : ¬ link.due.val < link.arp_due.val := more
          omega
    obtain ⟨_, _, _, _, kept, copied⟩ := maintenance_sync_generation sync
    cases moved with
    | false => rw [kept rfl]; exact pulledDue
    | true =>
      obtain ⟨link, _, _, _, due, _⟩ := copied_preserves_layers (copied rfl)
      rw [link, due]; exact pulledDue
  have marked : StackConfigGenMarked after.config_gen := by
    obtain ⟨_, _, _, _, kept, copied⟩ := maintenance_sync_generation sync
    cases moved with
    | false => rw [kept rfl]; cases pulled <;> exact at_.lower.marked
    | true => exact stack_copied_config_gen_marked (copied rfl)
  have sameIp : after.ip = lower.ip := by
    obtain ⟨_, _, _, _, kept, copied⟩ := maintenance_sync_generation sync
    cases moved with
    | false => rw [kept rfl]
    | true => exact (copied_preserves_layers (copied rfl)).2.1
  have silent : ipOwedOutputs ie = [] := by
    have late : Kept (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
        (m.ipLog ++ ie) (m.ipEvents ++ ihe) := by
      obtain ⟨_, _, _, _, _, _, st⟩ := reached.ip
      exact st.kept
    exact (IpLogShows.of_kept at_.lower.ipKept late).no_unit (no_frame quiet)
  obtain ⟨point, goesOn, owed⟩ : PublicOwedOutputs m after.ip (m.ipLog ++ ie) := by
    have start_ : PublicOwedOutputs m before.ifaceState.stack.ip m.ipLog := ⟨m.owed, .refl _, at_.lower.owed⟩
    rw [sameIp]
    exact publicOwedOutputs_iff.mpr ((pulled.owed (publicOwedOutputs_iff.mp start_)).log silent)
  have sources' : StackUdpSourcesValid after := sources.of_cache_eq rfl rfl
  have anyIpCopied : (addressListsOf after.addresses).any_ip = after.ip.host.config.any_ip := by
    obtain ⟨_, _, _, _, kept, copied⟩ := maintenance_sync_generation sync
    cases moved with
    | true => rw [stack_copied_any_ip (copied rfl), sameIp]
    | false =>
      have addresses : lower.addresses = before.ifaceState.stack.addresses := by cases pulled <;> rfl
      refine (congrArg (fun s : Stack p.R p.MB => (addressListsOf s.addresses).any_ip) (kept rfl)).trans ?_
      rw [addresses]; exact at_.lower.anyIpCopied.trans routes.anyIp.symm
  have lower' : PublicLowerReached p { before.ifaceState with stack := after }
      (m.lowerWent m.applied target le (maintenanceLinkEvents taken) ie ihe point) :=
    ⟨reached, ready, sources', anyIpCopied,
      medium.trans at_.lower.medium, marked, at_.lower.deviceMtu, maxTime,
      timeRead, at_.lower.installed.of_same routes, owed⟩
  exact .lower_alone goesOn at_ lower' events.alone frames (syncLimit.trans pullLimit)
    ⟨(ipOwedOutputs_append _ _).trans (by rw [silent, List.append_nil]), events.alone.units rfl⟩

#print axioms MaintenanceIpEvents.alone
#print axioms public_maintenance_pull_ran

end StackGlue.Poll
