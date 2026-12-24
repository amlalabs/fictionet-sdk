import StackProofs.Top.Glue.PollPublicMaintenanceFields
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedLink
import StackProofs.Top.Glue.PollNativeUnifiedIpAdmitted

/-! # Link and IP histories across a public `poll_maintenance` call -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_packets
open UdpLayerSim UdpLayerRfc Machines.Storage
open StackEffect
open IpLayerTop FictionetSpec.Ip.Host Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}

/-- What the link handed up for these records. -/
def maintenanceLinkEvents (records : List MaintenanceRecord) : List PollLinkEv :=
  records.flatMap fun item => pulled (.Up item.notice)

/-- What IP saw for these records: each record once, then the failed lookup it
gave out, when there was one. -/
inductive MaintenanceIpEvents : List MaintenanceRecord → List IpEv → Prop
  | done : MaintenanceIpEvents [] []
  | record {item : MaintenanceRecord} {rest : List MaintenanceRecord} {event : IpEv} {events : List IpEv}
      (arrived : event = .below item.notice ∨ event = .offered item.notice)
      (next : MaintenanceIpEvents rest events) :
      MaintenanceIpEvents (item :: rest)
        (event :: item.discarded.toList.map (fun token => .failedUp token.val) ++ events)

/-- The clock and the address change from a staged history. -/
private theorem maintenance_staged_configured
    {before timed configured : iface.InterfaceOf R MB} {timestamp : time.Instant}
    {target : U64} {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (initial : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor before.stack target ll lh il ih)
    (valid : StackUdpSourcesValid before.stack)
    (maxTime : before.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms before.now.micros = ok before.stack.last_now)
    (clock : MaintenanceClock before timestamp timed) (routes : MaintenanceRoutes timed configured) :
    ∃ target' le ie, ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor
        configured.stack target' (ll ++ le) lh (il ++ ie) ih ∧
      StackUdpSourcesValid configured.stack ∧
      configured.stack.link.medium = before.stack.link.medium ∧
      configured.stack.last_now = timed.stack.last_now := by
  obtain ⟨later, _, timedMax, _⟩ := clock.times maxTime timeRead
  have mono : before.stack.last_now.val ≤ timed.stack.last_now.val := by omega
  obtain ⟨_, advance⟩ := maintenanceClock_iff.mpr clock
  have stack := iface_advance_time_stack advance
  have oldCall := callNow_eq_of_le_max_instant_ms maxTime
  have recentCall := callNow_eq_of_le_max_instant_ms timedMax
  have oldClock : before.stack.ip.host.now.val ≤ before.stack.last_now.val :=
    initial.clock.trans (Nat.min_le_left _ _)
  have recentClock : timed.stack.ip.host.now.val ≤ callTime timed.stack.last_now := by
    rw [show timed.stack.ip = before.stack.ip by rw [stack]]
    exact Nat.le_min.mpr ⟨oldClock.trans mono, Nat.le_sub_one_of_lt ((oldClock.trans mono).trans_lt recentCall.1)⟩
  have recentStage : laws.Stage timed.stack.link target ll lh := by rw [stack]; exact initial.link
  have recentTarget : target.val ≤ (Machines.callNow timed.stack.last_now).val := by
    have le := initial.targetTime
    rw [recentCall.2]
    rw [oldCall.2] at le
    exact le.trans mono
  obtain ⟨valid', ie, ip'⟩ := initial.ip.first_poll_sources valid advance (maintenanceRoutes_iff.mpr routes)
  have oldMedium : timed.stack.link.medium = before.stack.link.medium := by rw [stack]
  cases routes with
  | none => exact ⟨target, [], ie, ⟨by simpa using recentStage, recentTarget, ip', recentClock⟩, valid', oldMedium, rfl⟩
  | @configured applied _ _ wrote =>
    cases applied with
    | false =>
      obtain rfl := ((stack_configure_return_fields wrote).1 rfl).symm
      exact ⟨target, [], ie, ⟨by simpa using recentStage, recentTarget, ip', recentClock⟩, valid', oldMedium, rfl⟩
    | true =>
      obtain ⟨_, link, ip, _, kept⟩ := stack_configure_factor wrote
      have targetLe : target.val ≤ timed.stack.last_now.val := by rwa [recentCall.2] at recentTarget
      obtain ⟨newTarget, le, timeOk, stage⟩ :=
        laws.configure_batch recentStage targetLe ((laws.clock_le recentStage).trans targetLe) wrote
      refine ⟨newTarget, le, ie, ⟨stage, ?_, ip', ?_⟩, valid', link.1.trans oldMedium, kept⟩
      · rw [kept, recentCall.2]
        simpa only [kept] using timeOk
      · rw [ip.2.2.2.2.1, kept]
        exact recentClock

/-- IP takes one record and then gives out its failed lookup; what it logs after `il₀` stays quiet and is on the
clock of the call. -/
theorem maintenance_ip_record_quiet
    {ip taken read : StackEffect.DrainIp R MB} {now : U64} {item : MaintenanceRecord}
    {il₀ il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : IpQuietFrom (IpNativeUnifiedRel cfg e4 g4 g6 six ctor) il₀ ip il ih)
    (ipMtu : cfg.mtu.val = mtu.val) (clock : ip.host.now.val ≤ callTime now)
    (admission : linkSixNoticeMtuOk mtu item.notice)
    (arrive : fictionet_stack.deliver_link_up_notice ip now item.notice = ok (true, taken))
    (failed : StackEffect.takeResolutionFailure taken = ok (item.discarded, read)) :
    ∃ ie event, (event = .below item.notice ∨ event = .offered item.notice) ∧
      IpQuietFrom (IpNativeUnifiedRel cfg e4 g4 g6 six ctor) il₀ read (il ++ ie)
        (ih ++ event :: item.discarded.toList.map (fun token => .failedUp token.val)) ∧
      Stamped (ipNativeRoutedRfc cfg e4 g4 g6 six) il now (il ++ ie) ∧ read.host.now.val ≤ callTime now := by
  have arrived := deliver_link_up_notice_true_to_arrive arrive
  obtain ⟨_, _, ran, _, branches⟩ := ipNativeUnifiedRel_arrive_quiet ipMtu now item.notice live clock admission
  obtain ⟨rfl, got⟩ := Prod.mk.inj (Library.ok_inj (ran.symm.trans arrived))
  rw [got] at branches
  have bound := ip_arrive_clock_le arrived (clock.trans (Nat.min_le_left _ _)) (le_refl _)
  have step : ∃ ie event, (event = .below item.notice ∨ event = .offered item.notice) ∧
      IpQuietFrom (IpNativeUnifiedRel cfg e4 g4 g6 six ctor) il₀ taken (il ++ ie) (ih ++ [event]) ∧
      Stamped (ipNativeRoutedRfc cfg e4 g4 g6 six) il now (il ++ ie) := by
    rcases branches with ⟨es, related, at_, on, _⟩ | ⟨_, _, es, _, related, at_, on⟩
    · exact ⟨es, _, .inl rfl, related (by simp), es, rfl, at_, on⟩
    · exact ⟨es, _, .inr rfl, related, es, rfl, at_, on⟩
  obtain ⟨ie, event, kind, ⟨reached, htail⟩, stamped⟩ := step
  refine ⟨ie, event, kind, ?_⟩
  obtain ⟨token, after⟩ := Prod.mk.inj (Library.ok_inj
    ((IpEffect.ip_take_failed_v6_effect (StackEffect.Tx.ipMem R MB) taken).symm.trans failed))
  subst after
  refine ⟨⟨?_, htail⟩, stamped, Nat.le_min.mpr ⟨bound, Nat.le_sub_one_of_lt reached.now_below_max⟩⟩
  rw [← token]
  obtain ⟨c, e4', e6, r4, r6, q, rel⟩ := reached
  refine ⟨c, e4', e6, r4, r6, q, { rel with inv := rel.inv.with_failed_v6 0#u64, kept := ?_ }⟩
  by_cases empty : taken.failed_v6 = 0#u64
  · simpa [empty] using rel.kept
  · have split_ : ∀ rest : List IpEv, ih ++ event :: rest = (ih ++ [event]) ++ rest := by simp
    rw [split_]
    refine ⟨rel.kept.allowed, ?_, ?_, ?_, ?_⟩
    · simpa [empty, Machines.Calls.tookBelow_append, Machines.Calls.tookBelow] using rel.kept.below
    · simpa [empty, Machines.Calls.tookAbove_append, Machines.Calls.tookAbove] using rel.kept.above
    · simpa [empty] using rel.kept.up
    · simpa [empty] using rel.kept.down

/-- IP takes one record and then gives out its failed lookup. -/
private theorem maintenance_ip_record
    {ip taken read : DrainIp R MB} {now : U64} {item : MaintenanceRecord}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : IpNativeUnifiedRel cfg e4 g4 g6 six ctor ip il ih)
    (ipMtu : cfg.mtu.val = mtu.val) (clock : ip.host.now.val ≤ callTime now)
    (admission : linkSixNoticeMtuOk mtu item.notice)
    (arrive : deliver_link_up_notice ip now item.notice = ok (true, taken))
    (failed : takeResolutionFailure taken = ok (item.discarded, read)) :
    ∃ ie event, (event = .below item.notice ∨ event = .offered item.notice) ∧
      IpNativeUnifiedRel cfg e4 g4 g6 six ctor read (il ++ ie)
        (ih ++ event :: item.discarded.toList.map (fun token => .failedUp token.val)) ∧
      read.host.now.val ≤ callTime now := by
  obtain ⟨ie, event, kind, reached, _, bound⟩ :=
    maintenance_ip_record_quiet (il₀ := il) ⟨live, .refl⟩ ipMtu clock admission arrive failed
  exact ⟨ie, event, kind, reached.1, bound⟩

/-- The drain from aligned Link and IP histories. -/
private theorem MaintenanceDrain.lower {now : U64} {link last : DrainLink} {ip final : DrainIp R MB}
    {records : List MaintenanceRecord} (run : MaintenanceDrain now link ip records last final)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (linkLive : pack.Rel₁ link ll lh) (ipLive : IpNativeUnifiedRel cfg e4 g4 g6 six ctor ip il ih)
    (clock : ip.host.now.val ≤ callTime now) :
    ∃ le ie ihe, pack.Rel₁ last (ll ++ le) (lh ++ maintenanceLinkEvents records) ∧
      IpNativeUnifiedRel cfg e4 g4 g6 six ctor final (il ++ ie) (ih ++ ihe) ∧
      MaintenanceIpEvents records ihe ∧ final.host.now.val ≤ callTime now := by
  induction run generalizing ll lh il ih with
  | stop pull =>
    obtain ⟨_, _, es, actual, reached, _⟩ := pack.m₁.pull now linkLive
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans pull))
    exact ⟨es, [], [], reached, by simpa using ipLive, .done, clock⟩
  | @record _ _ _ _ _ _ _ item rest pull arrive failed _ next =>
    obtain ⟨_, _, es, actual, reached, _⟩ := pack.m₁.pull now linkLive
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans pull))
    have admissible := hands _ _ item.notice ⟨ll ++ es, reached⟩ (by simp [Machines.Calls.pulled])
    obtain ⟨ie, event, kind, ipNext, bound⟩ := maintenance_ip_record ipLive ipMtu clock admissible arrive failed
    obtain ⟨le, ie', ihe, linkLast, ipLast, events, lastClock⟩ := next reached ipNext bound
    refine ⟨es ++ le, ie ++ ie', _, ?_, ?_, .record kind events, lastClock⟩
    · simpa only [maintenanceLinkEvents, List.flatMap_cons, List.append_assoc] using linkLast
    · simpa only [List.append_assoc, List.cons_append] using ipLast

private theorem MaintenanceDrain.clock {now : U64} {link last : DrainLink} {ip final : DrainIp R MB}
    {records : List MaintenanceRecord} (run : MaintenanceDrain now link ip records last final)
    (bound : link.now.val ≤ now.val) : last.now.val ≤ now.val := by
  induction run with
  | stop pull => exact link_pull_clock_le pull bound (le_refl _)
  | record pull _ _ _ ih => exact ih (link_pull_clock_le pull bound (le_refl _))

/-- The lower pull from a staged history. -/
private theorem MaintenancePull.lower {before after : Stack R MB} {records : List MaintenanceRecord}
    (run : MaintenancePull before records after)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val) {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor before target ll lh il ih) :
    ∃ le ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor after target
        (ll ++ le) (lh ++ maintenanceLinkEvents records) (il ++ ie) (ih ++ ihe) ∧
      MaintenanceIpEvents records ihe := by
  cases run with
  | idle => exact ⟨[], [], [], .inl (by simpa [maintenanceLinkEvents] using live), .done⟩
  | @drained _ link ip _ drain =>
    have aligned : linkPull before.link before.last_now =
          linkPull (laws.atTarget before.link target) before.last_now →
        ∃ le ie ihe, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor
            { before with link := link, ip := ip, link_due := if link.due < link.arp_due then link.due else link.arp_due }
            target (ll ++ le) (lh ++ maintenanceLinkEvents records) (il ++ ie) (ih ++ ihe) ∧
          MaintenanceIpEvents records ihe := by
      intro first
      have shifted : MaintenanceDrain before.last_now (laws.atTarget before.link target) before.ip records link ip := by
        cases drain with
        | stop pull => exact .stop (first.symm.trans pull)
        | record pull arrive failed next => exact .record (first.symm.trans pull) arrive failed next
      obtain ⟨le, ie, ihe, linkLast, ipLast, events, clock⟩ :=
        shifted.lower hands ipMtu (laws.at_target live.link) live.ip live.clock
      exact ⟨le, ie, ihe, .inr ⟨linkLast, ipLast, clock⟩, events⟩
    rcases laws.pull_bridge live.link live.targetTime with idle | first
    · cases drain with
      | stop pull =>
        have kept := (Library.ok_pair_inj (pull.symm.trans idle)).2
        subst kept
        refine ⟨[], [], [], .inl ?_, .done⟩
        simp only [maintenanceLinkEvents, List.flatMap_nil, List.append_nil]
        exact ⟨live.link, live.targetTime, live.ip, live.clock⟩
      | record pull => cases (Library.ok_pair_inj (pull.symm.trans idle)).1
    · exact aligned first

theorem maintenanceLinkEvents_no_frames (records : List MaintenanceRecord) :
    linkDeviceFrames (maintenanceLinkEvents records) = [] := by
  induction records with
  | nil => rfl
  | cons item rest ih =>
    simpa [maintenanceLinkEvents, linkDeviceFrames, linkDeviceFrame, Machines.Calls.pulled] using ih

theorem MaintenanceIpEvents.no_unit {records : List MaintenanceRecord} {events : List IpEv}
    (seen : MaintenanceIpEvents records events) : IpEvDeltaNoUnit events := by
  induction seen with
  | done => simp [IpEvDeltaNoUnit]
  | @record item _ _ _ kind _ ih =>
    refine IpEvDeltaNoUnit.append ?_ ih
    rcases kind with rfl | rfl <;> cases item.discarded <;> simp [IpEvDeltaNoUnit]

/-- The public call keeps the reached Link and IP histories at the stack it
returns, on both media. The two logs grow by the records in `records` alone, so
every discarded lookup is in IP's log, and the link gets and sends no frame. -/
theorem public_maintenance_lower
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h) (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : cfg.mtu.val = mtu.val)
    {start final : iface.InterfaceOf R MB} {timestamp : time.Instant} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (live : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (linkTime : start.stack.link.now.val ≤ callTime start.stack.last_now)
    (valid : StackUdpSourcesValid start.stack)
    (maxTime : start.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms start.now.micros = ok start.stack.last_now)
    {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.poll_maintenance tcp udp start timestamp ss = ok (final, ss')) :
    ∃ timed configured records lower changed target' le ie ihe,
      PublicMaintenanceRun start timestamp timed configured records lower changed final ∧
      ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor final.stack target'
        (ll ++ le) (lh ++ maintenanceLinkEvents records) (il ++ ie) (ih ++ ihe) ∧
      MaintenanceIpEvents records ihe ∧
      linkDeviceFrames (maintenanceLinkEvents records) = [] ∧ IpEvDeltaNoUnit ihe ∧
      final.stack.link.medium = start.stack.link.medium ∧
      final.stack.link.now.val ≤ callTime final.stack.last_now ∧
      StackUdpSourcesValid final.stack ∧ final.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      fictionet_core.clock.micros_to_ms final.now.micros = ok final.stack.last_now := by
  have call := callNow_eq_of_le_max_instant_ms maxTime
  have staged : ∃ target₀, ColdWildcardStagedLower pack laws cfg e4 g4 g6 six ctor
      start.stack target₀ ll lh il ih := by
    rcases live with staged | aligned
    · exact ⟨target, staged⟩
    · refine ⟨start.stack.link.now, laws.of_rel aligned.link, ?_, aligned.ip, aligned.clock⟩
      rw [call.2]
      exact linkTime.trans (Nat.min_le_left _ _)
  obtain ⟨target₀, staged⟩ := staged
  obtain ⟨timed, configured, records, lower, changed, stages, _⟩ := public_maintenance_iff.mp run
  obtain ⟨_, _, finalMax, finalRead⟩ := stages.times maxTime timeRead
  obtain ⟨_, _, _, clock, _, medium, link, ip, _, kept, _⟩ := stages.fields
  obtain ⟨target', le, ie, reached, valid', configuredMedium, configuredClock⟩ :=
    maintenance_staged_configured staged valid maxTime timeRead stages.clock stages.routes
  have finalCall := callNow_eq_of_le_max_instant_ms finalMax
  have lowerClock : lower.last_now = final.stack.last_now := by
    have : lower.last_now = configured.stack.last_now := by cases stages.pull <;> rfl
    rw [this, configuredClock, clock]
  have linkBound : final.stack.link.now.val ≤ final.stack.last_now.val := by
    have start_ : configured.stack.link.now.val ≤ configured.stack.last_now.val := by
      have bound := (laws.clock_le reached.link).trans reached.targetTime
      rwa [configuredClock, ← clock, finalCall.2, clock, ← configuredClock] at bound
    rw [link, clock, ← configuredClock]
    cases stages.pull with
    | idle => exact start_
    | drained _ drain => exact drain.clock start_
  obtain ⟨le', ie', ihe, lowerAt, events⟩ := stages.pull.lower hands ipMtu reached
  have lowerValid : StackUdpSourcesValid lower := by
    cases stages.pull with
    | idle => exact valid'
    | drained =>
      exact ⟨valid'.s4_not_group, valid'.s6_not_group, valid'.addrs4, valid'.addrs6_not_group⟩
  refine ⟨timed, configured, records, lower, changed, target', le ++ le', ie ++ ie', ihe, stages, ?_, events,
    maintenanceLinkEvents_no_frames records, events.no_unit, medium.trans configuredMedium, ?_,
    lowerValid.sync6 stages.sync fun copy => lowerAt.ip.stack_copied_udpSourcesValid copy, finalMax, finalRead⟩
  · simpa only [List.append_assoc] using lowerAt.sync6 stages.sync
  · exact Nat.le_min.mpr ⟨linkBound, Nat.le_sub_one_of_lt (linkBound.trans_lt finalCall.1)⟩

#print axioms public_maintenance_lower

end StackGlue.Poll
