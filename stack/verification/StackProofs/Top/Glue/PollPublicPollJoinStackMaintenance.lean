import StackProofs.Top.Glue.PollAppliedHeldQuiet
import StackProofs.Top.Glue.PollLinkAddressesKept
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollPublicPollJoinStackClock
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollPublicPollJoinStackLimit
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead
import StackProofs.Top.Glue.PollPublicMaintenanceLower
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes
import StackProofs.Top.Glue.PollEntryLinkNoticeReachability
import StackProofs.Top.Glue.PollUdpAnyIpCopied
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.PollPublicPollJoinLinkArp
import StackProofs.Top.Glue.PollNetTraceStepQuietLink
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted

/-! # The pull of a public `poll_maintenance`

Link hands IP each record it owes. A lookup of IPv6 that failed there is in IP's history
as handed up; no socket hears of it, so no transport's history has it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop
open LinkLayerForm (LinkConfigEv LinkArpRecord linkConfigRfc)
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

/-- The drain from aligned Link and IP histories, tracking normal Link and quiet IP tails, on the clock of the call. -/
private theorem maintenance_drain_quiet {p : PublicProfile} {m : PublicModel p}
    {now : U64} {link last : StackEffect.DrainLink} {ip final : StackEffect.DrainIp p.R p.MB}
    {records : List MaintenanceRecord} (run : MaintenanceDrain now link ip records last final)
    (hands : HandsOff (fun link h => ∃ l, m.base.link.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))))
    {ll : List LinkLayerForm.LinkConfigEv} {lh : List PollLinkEv}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    (linkLive : LinkNormalFrom m.base.link.Rel₁ m.linkLog link ll lh)
    (arp : LinkArpAt m.base link ll)
    (ipLive : IpQuietFrom (IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart)
      m.ipLog ip il ih)
    (clock : ip.host.now.val ≤ callTime now) :
    ∃ le ie ihe, LinkNormalFrom m.base.link.Rel₁ m.linkLog last (ll ++ le) (lh ++ maintenanceLinkEvents records) ∧
      IpQuietFrom (IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart)
        m.ipLog final (il ++ ie) (ih ++ ihe) ∧
      MaintenanceIpEvents records ihe ∧ final.host.now.val ≤ callTime now ∧
      LinkArpAt m.base last (ll ++ le) ∧
      Stamped m.linkRules ll now (ll ++ le) ∧ Stamped m.ipRules il now (il ++ ie) := by
  induction run generalizing ll lh il ih with
  | stop pull =>
    obtain ⟨es, reached, stamp, normal, kept⟩ := m.base.pulled_with_arp_record linkLive.1 arp pull
    exact ⟨es, [], [], ⟨reached, linkLive.2.append normal⟩, by simpa using ipLive,
      .done, clock, kept, stamp, by rw [List.append_nil]; exact .refl _ _⟩
  | @record _ _ _ _ _ _ _ item rest pull arrive failed _ next =>
    obtain ⟨es, reached, stamp, normal, carried⟩ := m.base.pulled_with_arp_record linkLive.1 arp pull
    have admissible := hands _ _ item.notice ⟨ll ++ es, reached⟩ (by simp [Machines.Calls.pulled])
    obtain ⟨ie, event, kind, ipNext, ipFirst, bound⟩ :=
      maintenance_ip_record_quiet ipLive m.base.ipMtu clock admissible arrive failed
    obtain ⟨le, ie', ihe, linkLast, ipLast, events, lastClock, record, linkRest, ipRest⟩ :=
      next ⟨reached, linkLive.2.append normal⟩ carried ipNext bound
    refine ⟨es ++ le, ie ++ ie', _, ?_, ?_, .record kind events, lastClock, ?_, ?_, ?_⟩
    · simpa only [maintenanceLinkEvents, List.flatMap_cons, List.append_assoc] using linkLast
    · simpa only [List.append_assoc, List.cons_append] using ipLast
    · simpa only [List.append_assoc] using record
    · rw [← List.append_assoc]; exact .trans stamp linkRest
    · rw [← List.append_assoc]; exact ipFirst.trans ipRest

/-- The lower pull from the reached histories: what Link logs is normal, what IP logs is quiet, and both are on the
clock of the call. -/
private theorem maintenance_pull_quiet {p : PublicProfile} {m : PublicModel p}
    {before : p.Iface} {after : Stack p.R p.MB} {records : List MaintenanceRecord}
    (run : MaintenancePull (unlimitedStack before.stack) records after)
    (hands : HandsOff (fun link h => ∃ l, m.base.link.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk m.base.mtu))))
    (at_ : PublicLowerReached p before m) :
    ∃ target le ie ihe,
      ColdWildcardLowerAt m.base.link m.base.linkClock m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart
        after target (m.linkLog ++ le) (m.linkEvents ++ maintenanceLinkEvents records)
        (m.ipLog ++ ie) (m.ipEvents ++ ihe) ∧
      MaintenanceIpEvents records ihe ∧
      (∀ e ∈ le, LinkEvNormal e) ∧ (∀ e ∈ ie, IpEvQuiet e) ∧
      Stamped m.linkRules m.linkLog before.stack.last_now (m.linkLog ++ le) ∧
      Stamped m.ipRules m.ipLog before.stack.last_now (m.ipLog ++ ie) ∧
      ∀ _eth : m.base.medium = .Ethernet, ∀ tick : U64,
        (linkConfigRfc m.base.linkCfg).latest (m.linkLog ++ le) = tick.val →
        LinkArpRecord m.base.linkCfg { after.link with now := tick } (m.linkLog ++ le) := by
  have live := at_.lower
  obtain ⟨cap, called⟩ := callNow_eq_of_le_max_instant_ms at_.maxTime
  have record {s : StackDriven.LinkState} {es : List LinkConfigEv} {h : List PollLinkEv}
      (related : m.base.link.Rel₁ s (m.linkLog ++ es) h) (current : LinkArpAt m.base s (m.linkLog ++ es))
      (eth : m.base.medium = .Ethernet) (tick : U64)
      (latest : (linkConfigRfc m.base.linkCfg).latest (m.linkLog ++ es) = tick.val) :
      LinkArpRecord m.base.linkCfg { s with now := tick } (m.linkLog ++ es) := by
    rw [m.base.linkRel, eth] at related
    have exactTime := UScalar.eq_of_val_eq (latest.symm.trans (configuredLinkRel_latest related))
    cases exactTime
    exact (current eth).2
  cases run with
  | idle =>
    exact ⟨m.linkTarget, [], [], [], by simpa [maintenanceLinkEvents] using live, .done,
      (fun _ h => nomatch h), (fun _ h => nomatch h), by rw [List.append_nil]; exact .refl _ _,
      (by rw [List.append_nil]; exact .refl _ _),
      fun eth tick latest => by simpa only [List.append_nil] using at_.arp eth tick (by simpa using latest)⟩
  | @drained _ link ip _ drain =>
    rcases live with staged | aligned
    · rcases m.base.linkClock.pull_bridge staged.link staged.targetTime with idle | first
      · cases drain with
        | stop pull0 =>
          have kept := (Library.ok_pair_inj (pull0.symm.trans idle)).2
          subst kept
          refine ⟨m.linkTarget, [], [], [], .inl ?_, .done, (fun _ h => nomatch h), (fun _ h => nomatch h),
            (by rw [List.append_nil]; exact .refl _ _), (by rw [List.append_nil]; exact .refl _ _),
            fun eth tick latest => by simpa only [List.append_nil] using at_.arp eth tick (by simpa using latest)⟩
          simp only [maintenanceLinkEvents, List.flatMap_nil, List.append_nil]
          exact ⟨staged.link, staged.targetTime, staged.ip, staged.clock⟩
        | record pull0 => cases (Library.ok_pair_inj (pull0.symm.trans idle)).1
      · have shifted : MaintenanceDrain before.stack.last_now
            (m.base.linkClock.atTarget (unlimitedStack before.stack).link m.linkTarget) before.stack.ip records link ip := by
          cases drain with
          | stop pull0 => exact .stop (first.symm.trans pull0)
          | record pull0 arrive failed next => exact .record (first.symm.trans pull0) arrive failed next
        have related := m.base.linkClock.at_target staged.link
        have stamp := m.base.linkClock.atTarget_clock staged.link
        have early : m.linkTarget.val ≤ (callNow before.stack.last_now).val := staged.targetTime
        rw [called] at early
        have startArp : LinkArpAt m.base (m.base.linkClock.atTarget (unlimitedStack before.stack).link m.linkTarget)
            m.linkLog := fun eth =>
          ⟨by rw [stamp]; exact early.trans_lt cap,
            at_.arp.at_link eth (by rw [stamp]; exact m.base.ethernet_atTarget eth _ _) related⟩
        obtain ⟨le, ie, ihe, linkLast, ipLast, events, clock, recordLast, linkStamps, ipStamps⟩ :=
          maintenance_drain_quiet shifted hands ⟨related, .refl⟩ startArp
            ⟨staged.ip, .refl⟩ staged.clock
        exact ⟨m.linkTarget, le, ie, ihe, .inr ⟨linkLast.1, ipLast.1, clock⟩, events,
          linkLast.2.extract, ipLast.2.extract, linkStamps, ipStamps, record linkLast.1 recordLast⟩
    · have startArp : LinkArpAt m.base (unlimitedStack before.stack).link m.linkLog := fun eth =>
        ⟨at_.ready.linkClock.trans_lt cap, at_.arp.at_link eth
          (by cases (unlimitedStack before.stack).link; rfl) aligned.link⟩
      obtain ⟨le, ie, ihe, linkLast, ipLast, events, clock, recordLast, linkStamps, ipStamps⟩ :=
        maintenance_drain_quiet drain hands ⟨aligned.link, .refl⟩ startArp ⟨aligned.ip, .refl⟩ aligned.clock
      exact ⟨m.linkTarget, le, ie, ihe, .inr ⟨linkLast.1, ipLast.1, clock⟩, events,
        linkLast.2.extract, ipLast.2.extract, linkStamps, ipStamps, record linkLast.1 recordLast⟩

/-- `poll_maintenance_now` with no transport: the pull alone. -/
theorem public_maintenance_pull_ran {p : PublicProfile} {before : p.State} {changed : Bool} {after : Stack p.R p.MB}
    {none_ : NoTransports}
    (run : Stack.poll_maintenance_now NoTransports.Insts.Fictionet_stackUpper before.ifaceState.stack () =
      ok (changed, after, none_)) :
    PublicQuietStep p PublicNoneSent before (before.withStack after) := by
  intro m at_
  have routes := stack_poll_maintenance_now_keeps_installed_routes _ run
  have called := maintenance_now_keeps_link linkCalled_keeps.toLinkSends run at_.lower.called
  have addrs4 := maintenance_now_keeps_link (held4_keeps _).toLinkSends run rfl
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
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, medium, linkLate, sources,
    maxTime, timeRead⟩ := public_maintenance_lower hands m.base.ipMtu at_.lower.lower linkTime
      (at_.lower.sourcesValid.of_cache_eq rfl rfl) at_.lower.maxTime at_.lower.timeRead native
  obtain ⟨target, le, ie, ihe, reachedLower, events, linkNormal, ipQuiet, linkStamped, ipStamped, arp⟩ :=
    maintenance_pull_quiet (before := before.ifaceState) pulledFree hands at_.lower
  have reached := reachedLower.sync6 syncFree
  have frames : linkDeviceFrames (maintenanceLinkEvents records) = [] := maintenanceLinkEvents_no_frames records
  have quiet : IpEvDeltaNoUnit ihe := events.no_unit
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
  obtain ⟨sameLink, sameIp⟩ : after.link = lower.link ∧ after.ip = lower.ip := by
    obtain ⟨_, _, _, _, kept, copied⟩ := maintenance_sync_generation sync
    cases moved with
    | false => rw [kept rfl]; exact ⟨rfl, rfl⟩
    | true =>
      obtain ⟨link, ip, _⟩ := copied_preserves_layers (copied rfl)
      exact ⟨link, ip⟩
  have silent : ipOwedOutputs ie = [] := by
    have late : Kept (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
        (m.ipLog ++ ie) (m.ipEvents ++ ihe) := by
      obtain ⟨_, _, _, _, _, _, st⟩ := reached.ip
      exact st.kept
    exact (IpLogShows.of_kept at_.lower.ipKept late).no_unit (no_frame quiet)
  have sources' : StackUdpSourcesValid after := sources.of_cache_eq rfl rfl
  have anyIpCopied : (addressListsOf after.addresses).any_ip = after.ip.host.config.any_ip := by
    obtain ⟨_, _, _, _, kept, copied⟩ := maintenance_sync_generation sync
    cases moved with
    | true => rw [stack_copied_any_ip (copied rfl), sameIp]
    | false =>
      have addresses : lower.addresses = before.ifaceState.stack.addresses := by cases pulled <;> rfl
      refine (congrArg (fun s : Stack p.R p.MB => (addressListsOf s.addresses).any_ip) (kept rfl)).trans ?_
      rw [addresses]; exact at_.lower.anyIpCopied.trans routes.anyIp.symm
  have sizesCopied : PayloadsAt m.base.mtu.val after.sizes := by
    obtain ⟨_, _, _, _, kept, copied⟩ := maintenance_sync_generation sync
    cases moved with
    | true =>
      obtain ⟨ip, link⟩ := m.base.device_mtus reached
      exact stack_copied_sizes (copied rfl) (sameIp ▸ ip) (sameLink ▸ link)
    | false =>
      have sizes : lower.sizes = before.ifaceState.stack.sizes := by cases pulled <;> rfl
      rw [kept rfl, sizes]; exact at_.lower.sizesCopied
  have lower' : PublicLowerReached p { before.ifaceState with stack := after }
      (m.lowerWent m.applied target le (maintenanceLinkEvents records) ie ihe ⟨after.ip⟩) :=
    { at_.lower with
      lower := reached, ready, sources := sources', anyIpCopied, sizesCopied, medium := medium.trans at_.lower.medium, marked
      maxTime, timeRead, installed := at_.lower.installed.of_same routes, owed := ⟨rfl⟩, called
      held := .quiet (m := m) at_.lower reached addrs4 linkNormal events.alone.linked ipQuiet
      arp := by
        intro eth tick latest
        exact (arp eth tick latest).of_rows (congrArg (·.neighbours) sameLink) rfl }
  exact .lower_alone at_ lower' events.alone frames (syncLimit.trans pullLimit) rfl rfl ipQuiet linkNormal
    linkStamped ipStamped
    (fun b mem => by obtain ⟨_, _, h⟩ := List.mem_flatMap.mp mem; simp [Machines.Calls.pulled] at h)
    ⟨(ipOwedOutputs_append _ _).trans (by rw [silent, List.append_nil]), events.alone.units rfl⟩

#print axioms MaintenanceIpEvents.alone
#print axioms public_maintenance_pull_ran

end StackGlue.Poll
