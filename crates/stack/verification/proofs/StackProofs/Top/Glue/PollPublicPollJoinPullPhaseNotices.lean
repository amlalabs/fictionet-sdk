import LinkLayer.Top.LimitKept
import LinkLayer.Top.PullAnyLimit
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollPublicPollJoinRxJoined
import StackProofs.Top.Glue.PollPublicPollJoinUdpLawful
import StackProofs.Top.Glue.PollPublicPollJoinStackLimit
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollReportMarks
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes
import StackProofs.Top.Glue.PollConfiguredNativeEntryParts
import StackProofs.Top.Glue.PollUdpSourceCacheIngress
import StackProofs.Top.Glue.PollEntryMedium

/-! # Link's notices as a step of the model

The native loop does not read the receive limit. When Link is behind its history and its
first pull finds nothing, the loop changed nothing. Else it ran as from the Link brought
to the time of its history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open LinkLayerTop (pull_any_receive_limit pull_keeps_receive_limit receive_limit_eq set_receive_limit_back set_receive_limit_eq)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A bind whose first call returned, up to unfolding. -/
private theorem bind_ran {α β : Type} {first : Result α} {rest : α → Result β} {value : α} {answer : Result β}
    (run : first = ok value) (more : rest value = answer) : (first >>= rest) = answer := by
  rw [run, bind_tc_eq, Std.bind_ok]; exact more

/-- The loop does not read the receive limit, and leaves it. -/
theorem drain_any_limit {U : Type} {upper : Upper U} {now : U64} {link other : p.link.State} {limit : Usize}
    {ip : StackEffect.DrainIp p.ip} {before : U} {out}
    (set : fictionet_layer_link.Link.set_receive_limit p.link.mem link limit = ok other)
    (run : StackEffect.DrainRun upper now link ip before out) :
    (∃ last, fictionet_layer_link.Link.set_receive_limit p.link.mem out.1 limit = ok last ∧
      StackEffect.DrainRun upper now other ip before (last, out.2)) ∧
      out.1.receive_limit = link.receive_limit := by
  induction run generalizing other with
  | stop pull =>
    obtain ⟨_, same, set⟩ := pull_any_receive_limit set pull
    exact ⟨⟨_, set, .stop same⟩, pull_keeps_receive_limit pull⟩
  | up pull done read handed told _ ih =>
    obtain ⟨_, same, set⟩ := pull_any_receive_limit set pull
    obtain ⟨⟨_, set, rest⟩, kept⟩ := ih set
    exact ⟨⟨_, set, .up same done read handed told rest⟩, kept.trans (pull_keeps_receive_limit pull)⟩
  | taken pull told _ ih =>
    obtain ⟨_, same, set⟩ := pull_any_receive_limit set pull
    obtain ⟨⟨_, set, rest⟩, kept⟩ := ih set
    exact ⟨⟨_, set, .taken same told rest⟩, kept.trans (pull_keeps_receive_limit pull)⟩

/-- The loop on the stack with no receive limit. -/
theorem drain_link_up_unlimited {U : Type} {upper : Upper U} {start out : stackOn! p.link p.ip} {before after : U}
    (run : Stack.drain_link_up p.link.mem p.ip.mem upper start before = ok (out, after)) :
    Stack.drain_link_up p.link.mem p.ip.mem upper (unlimitedStack start) before = ok (unlimitedStack out, after) ∧
      out.link.receive_limit = start.link.receive_limit := by
  unfold Stack.drain_link_up at run ⊢
  obtain ⟨⟨link, ip, _⟩, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, deadline, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨⟨_, set, loop'⟩, limit⟩ := drain_any_limit (set_receive_limit_eq _ _ core.num.Usize.MAX) ((StackEffect.drain_link_up_loop_iff ..).1 loop)
  cases Library.ok_inj ((set_receive_limit_eq _ _ _).symm.trans set)
  have again := (StackEffect.drain_link_up_loop_iff upper (unlimitedStack start).link start.ip before start.last_now _).2 loop'
  have kept := (StackEffect.sync_link_due_frame deadline).1
  refine ⟨bind_ran again (bind_ran ?_ rfl),
    (congrArg (·.receive_limit) kept).trans limit⟩
  rw [StackEffect.sync_link_due_eq] at deadline ⊢
  simp only [LinkLayerTop.limited_due, LinkLayerTop.limited_arp_due]
  split at deadline <;> rename_i less <;> simp only [less, ↓reduceIte] <;> cases Library.ok_inj deadline <;> rfl

/-- The loop writes Link, IP and the deadline, and nothing else of the stack. -/
private theorem drain_writes {U : Type} {upper : Upper U} {start out : stackOn! p.link p.ip} {before after : U}
    (run : Stack.drain_link_up p.link.mem p.ip.mem upper start before = ok (out, after)) :
    out = { start with link := out.link, ip := out.ip, link_due := out.link_due } := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, deadline, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  rw [StackEffect.sync_link_due_eq] at deadline
  split at deadline <;> cases Library.ok_inj deadline <;> rfl

/-- Each lookup reported and each resumption leaves the UDP table's entries and rows. -/
private theorem drain_table {now : U64} {link : p.link.State} {ip : StackEffect.DrainIp p.ip}
    {before : p.Sockets} {out} (run : StackEffect.DrainRun (socketUpper p.tcp p.udp) now link ip before out) :
    UdpTableAged p.udp before.udp out.2.2.udp := by
  induction run with
  | stop => exact .refl _
  | taken _ told _ ih => exact (udpSocketUnblocked_aged p.storage.udpLayer told).trans ih
  | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
    have first := match failure, handed with
      | none, h => by cases Library.ok_inj h; exact UdpTableAged.refl _
      | some _, h => udpSocketFailedV6_aged p.storage.udpLayer h
    exact (first.trans (udpSocketUnblocked_aged p.storage.udpLayer told)).trans ih

/-- Every native pull of Link before the transports' reports. -/
theorem public_notices_ran (spec : PublicIpSpec p) {before : p.State} {drained : stackOn! p.link p.ip}
    {heard : p.Sockets} (run : PullPhaseNotices p.tcp p.udp before.ifaceState.stack before.sockets drained heard) :
    PublicSyncedStep p PublicReceived before ⟨{ before.ifaceState with stack := drained }, before.dev, heard⟩ := by
  intro m at_ synced
  have table : UdpTableAged p.udp before.sockets.udp heard.udp := by
    cases run with
    | idle => exact .refl _
    | drained _ loop => exact drain_table loop
  have native : drained = before.ifaceState.stack ∧ heard = before.sockets ∨
      Stack.drain_link_up p.link.mem p.ip.mem (socketUpper p.tcp p.udp) before.ifaceState.stack before.sockets = ok (drained, heard) := by
    cases run with
    | idle => exact .inl ⟨rfl, rfl⟩
    | drained _ loop deadline =>
      refine .inr ?_
      unfold Stack.drain_link_up
      exact bind_ran ((StackEffect.drain_link_up_loop_iff ..).2 loop) (bind_ran deadline rfl)
  rcases native with ⟨rfl, rfl⟩ | native
  · exact .still at_ ⟨synced, PublicBookStill.received .same⟩
  obtain ⟨nativeFree, limit⟩ := drain_link_up_unlimited native
  have writes := drain_writes native
  obtain ⟨ready, clock⟩ := drain_link_up_keeps_ready (socketUpper p.tcp p.udp) native at_.lower.ready
  obtain ⟨cap, callNow, callTime⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  have ipClock : (unlimitedStack before.ifaceState.stack).ip.host.now.val ≤ Machines.callTime before.ifaceState.stack.last_now := by
    rw [callTime]; exact at_.lower.ready.ipClock
  obtain ⟨link, from_, _, joined⟩ := at_.joined synced (clock := PublicAtMost p before.ifaceState.stack.last_now) ⟨ipClock, .nil⟩ initControl
    (heard := False) (takes := True)
  obtain ⟨sources, addresses, sizes, _⟩ := drain_link_up_keeps_udp_source_fields (socketUpper p.tcp p.udp) native
  let start : p.Iface := { before.ifaceState with stack := { unlimitedStack before.ifaceState.stack with link } }
  have routes := drain_link_up_keeps_installed_routes (socketUpper p.tcp p.udp) native
  have frame (synced : PublicSynced p ⟨{ before.ifaceState with stack := drained }, before.dev, heard⟩ m) :
      PublicStepFrame before ⟨{ before.ifaceState with stack := drained }, before.dev, heard⟩ m := {
      ready := ready
      sources := at_.lower.sources.of_cache_eq sources addresses
      anyIpCopied := by
        change (addressListsOf drained.addresses).any_ip = drained.ip.host.config.any_ip
        rw [addresses, routes.anyIp]; exact at_.lower.anyIpCopied
      sizesCopied := by change PayloadsAt _ drained.sizes; rw [sizes]; exact at_.lower.sizesCopied
      medium := drain_link_up_keeps_medium native
      bare := by rw [drain_link_up_keeps_medium native, writes]; exact at_.lower.bare
      marked := by change StackConfigGenMarked drained.config_gen; rw [writes]; exact at_.lower.marked
      link := (drain_link_up_keeps_link ·.pull native)
      maxTime := by change drained.last_now.val ≤ _; rw [clock]; exact at_.lower.maxTime
      timeRead := by change _ = ok drained.last_now; rw [clock]; exact at_.lower.timeRead
      installed := at_.lower.installed.of_same routes
      limit := limit
      changed := rfl
      context := rfl
      table := table.steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows
      rooms := at_.udp.rooms.aged p.storage.udpEntries table
      synced := synced }
  have whole (native' : Stack.drain_link_up p.link.mem p.ip.mem (socketUpper p.tcp p.udp) start.stack before.sockets =
      ok (unlimitedStack drained, heard)) :
      PublicPollRan p before ⟨{ before.ifaceState with stack := drained }, before.dev, heard⟩ m
        (PublicNoDevice before ⟨{ before.ifaceState with stack := drained }, before.dev, heard⟩)
        (fun next => PublicSynced p ⟨{ before.ifaceState with stack := drained }, before.dev, heard⟩ next ∧
          PublicReceived m next) := by
    have kept := drain_link_up_kept native
    have after := publicJoined_drain spec m.base.linkMtu cap (public_udp_lawful_since p)
      (s := start) (control := initControl) rfl joined native'
    exact (PublicJoinedOver.ran (before := before) (control := initControl) (H := []) (shown := []) at_ after PublicLinkSince.remains
        (·.2)
      (frame after.synced) (·.elim kept.marked (·.elim False.elim fun up => (up rfl).elim)) (.none kept)
      (fun _ no => nomatch no) (device := PublicNoDevice before _) ⟨rfl, rfl⟩ rfl (fun _ no => nomatch no)
      (.inl rfl)
      (fun _ no => nomatch no) fun _ no => nomatch no).weaken (fun _ h => h) 
        fun _ base _ ⟨same, sent, ⟨_, events, _, none_⟩, _, placed⟩ =>
          ⟨same, ⟨sent, _, events, none_⟩, base, placed trivial⟩
  rcases from_ with rfl | ⟨target, staged, reached, rfl⟩
  · exact whole nativeFree
  · rcases m.base.linkClock.pull_bridge staged reached with idle | advances
    · obtain ⟨sameLink, sameIp, sameTurn, rfl⟩ := drain_link_up_idle_keeps_layers idle nativeFree
      have link : drained.link = before.ifaceState.stack.link := by
        have back := set_receive_limit_back core.num.Usize.MAX drained.link (receive_limit_eq p.link.mem _)
        rw [limit] at back
        exact Library.ok_inj (back.symm.trans
          ((congrArg (fictionet_layer_link.Link.set_receive_limit p.link.mem · _) sameLink).trans
          (set_receive_limit_back _ _ (receive_limit_eq p.link.mem _))))
      have due : drained.link_due = before.ifaceState.stack.link_due := by
        refine UScalar.eq_of_val_eq ?_
        rw [ready.linkDue, at_.lower.ready.linkDue, link]
      have same_ : drained = before.ifaceState.stack := by
        rw [writes, link, due, show drained.ip = before.ifaceState.stack.ip from sameIp]
      subst same_
      exact .still at_ ⟨synced, PublicBookStill.received .same⟩
    · exact whole (drain_link_up_of_first_pull_eq advances nativeFree)

#print axioms public_notices_ran

end StackGlue.Poll
