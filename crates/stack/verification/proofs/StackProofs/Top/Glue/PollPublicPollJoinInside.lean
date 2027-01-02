import IpLayer.Top.Multicast.ReportsAt
import StackProofs.Effect.Tx.InsideNotDue
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollPublicPollJoinInsideOwed
import StackProofs.Top.Glue.PollPublicPollJoinInsideSendIp
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollPublicPollJoinUdpLawful
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollRoutes
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeReceive

/-! # What IP owes the host itself, settled as a step of the model

The device sees nothing of it, and Link stays as it is. The sockets hear of a packet as they hear of a record of a frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackEffect.Tx (SettlesInside)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {p : PublicProfile}

/-- A device that brings every packet back leaves the drain nothing. -/
private theorem drained_nothing {im : IpMemory} {U : Type} {above : Upper U} {s : stackOn! lm im} {n : Nat}
    {a b : StackDriven.IpState im × U}
    (drained : StackEffect.Tx.Drained above s (n + 1) a b) {away : Bool} (medium : Stack.is_ip_medium lm.mem im.mem s = ok away)
    (together : (a.1.host.config.loopback && away) = true) :
    b = a ∧ tx.Stack.first_owed_inside lm.mem im.mem { s with ip := a.1 } = ok a.1.host.icmp.len := by
  have none_ {ip : StackDriven.IpState im} {place} (together : (ip.host.config.loopback && away) = true)
      (first : tx.Stack.first_owed_inside lm.mem im.mem { s with ip } = ok place) : place = ip.host.icmp.len := by
    by_contra owed
    obtain ⟨_, same, apart⟩ := first_owed_inside_apart first owed
    rw [StackEffect.is_ip_medium_eq] at medium same
    cases Library.ok_inj (medium.symm.trans same)
    exact Bool.false_ne_true (apart.symm.trans together)
  cases drained with
  | none first => exact ⟨rfl, first⟩
  | full first owed | takes first owed => exact absurd (none_ together first) owed

section Settles

variable {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {links : p.link.State → List PollLinkEv → Prop}
  {s : p.Iface} (within : callNow s.stack.last_now = s.stack.last_now) (clock : s.stack.ip.host.now.val ≤ s.stack.last_now.val)
  (early : s.stack.last_now.val < U64.max - 1) {before : p.Sockets} {heard : Prop}
include within clock early

/-- The clock moves and the reassemblies whose time is over end, in the joined layers. -/
theorem publicJoined_ended {ticked ended}
    (ticks : fictionet_layer_ip.Host.set_now (StackEffect.Tx.ipMem p.ip) s.stack.ip.host s.stack.last_now = ok ticked)
    (ends : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem p.ip) { s.stack.ip with host := ticked } s.stack.last_now = ok ended)
    (at_ : PublicJoinedOver links m host s.stack.last_now (PublicAtMost p s.stack.last_now) heard (joinedView s before initControl)
        []) :
    PublicJoinedOver links m host s.stack.last_now (PublicAtMost p s.stack.last_now) heard
        (joinedView { s with stack := { s.stack with ip := ended } } before initControl) [] ∧
      ended.host.now = s.stack.last_now ∧ s.stack.last_now.val < ended.reasm.earliest.val ∧
      IpLayerTop.routing ended.host = IpLayerTop.routing s.stack.ip.host ∧
      ipLeft { s.stack with ip := ended } ≤ ipLeft s.stack := by
  obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨⟨_, ⟨⟨⟨_, _, _, _, _, _, atSt⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, -⟩ := id at_
  have settled {h} := publicIp_settles (m := m) (h := h) within clock ticks ends
  obtain ⟨_, _, _, run, expired⟩ := IpLayerTop.expire_routed (atSt.routedAt.set_now ticks) s.stack.last_now
    (max_eq_left ((IpLayerTop.LocalCall.ticks ticks).kept.late.trans (max_le (by rw [within]; exact clock) (by rw [within])))).symm
  cases Library.ok_inj (ends.symm.trans run)
  have most : callTime s.stack.last_now = s.stack.last_now.val := (callNow_val _).symm.trans (congrArg (·.val) within)
  have here : ended.host.now = s.stack.last_now := by
    obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨since, -⟩, -⟩, -⟩, -, -⟩ := id at_
    exact (settled since).2
  refine ⟨publicJoined_ip at_ fun ⟨since, was⟩ => ⟨(settled since).1, by rw [here, most], was.2⟩, here,
    (within ▸ expired.earliest) early, (IpLayerTop.expire_keeps_routing ends).routing.trans (IpLayerTop.set_now_keeps_routing ticks).routing, ?_⟩
  have was : IpLayerQueue.framesOwed _ s.stack.ip.host.icmp = _ := atSt.inv.owed.framesOwed
  have reports : ended.host.reports = s.stack.ip.host.reports := (congrArg (·.reports) expired.host).trans
    (IpLayerTop.reports_of_groupsRead (IpLayerTop.LocalCall.ticks ticks).kept.settled.groupsRead)
  unfold ipLeft IpLayerExpire.ipBurst
  rw [expired.at_.inv.owed.framesOwed, was, reports]
  exact Nat.add_le_add_right expired.work _

/-- What IP owes the host itself is settled in the joined layers. -/
private theorem publicJoined_settles (udpLaws : PublicUdpLawfulSince p) (linked : LinkedRecords m.linkEvents m.ipEvents)
    (related : ∀ {link h}, links link h → ∃ s l, m.base.link.Rel₁ s l (m.linkEvents ++ h)) {next : stackOn! p.link p.ip}
        {after : p.Sockets}
    (settles : SettlesInside (socketUpper p.tcp p.udp) s.stack before next after)
    (takes : ∀ {away}, Stack.is_ip_medium p.link.mem p.ip.mem s.stack = ok away → (m.base.ipCfg.loopback && away) = false → m.Apart)
    (at_ : PublicJoinedOver links m host s.stack.last_now (PublicAtMost p s.stack.last_now) (SocketsMarked after)
      (joinedView s before initControl) []) :
    IpLayerTop.routing next.ip.host = IpLayerTop.routing s.stack.ip.host ∧ InsideTakesWork s.stack next before after ∧
      ∃ holder H, PublicJoinedOver links m host s.stack.last_now (PublicAtMost p s.stack.last_now) (SocketsMarked after)
        (joinedView { s with stack := next } after { initControl with holder }) H ∧
      PublicHeard before after H ∧ HearsErrors (socketUpper p.tcp p.udp) s.stack.last_now before after ∧
          InsideSettled next ∧
      SettleLeaves s.stack next.ip := by
  cases settles with
  | none idle =>
    obtain ⟨empty, later⟩ := StackEffect.Tx.idle_of_inside_due idle
    obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨⟨_, ⟨⟨rel, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -, -⟩ := id at_
    obtain ⟨_, _, _, _, _, _, atSt⟩ := id rel
    exact ⟨rfl, .inl ⟨rfl, le_rfl⟩, _, [], at_, .none (.refl _), .same, .of_empty rel clock later (congrArg (·.val) empty),
      .of_same .same atSt.inv.owed⟩
  | @settles _ ended_ _ _ ticks ends inside =>
    obtain ⟨joined, here, later, ended, less⟩ := publicJoined_ended within clock early ticks ends at_
    obtain ⟨_, _, ⟨_, ⟨_, _, -, ⟨since, -⟩, -⟩, -⟩, -, -⟩ := id joined
    have medium := StackEffect.is_ip_medium_eq s.stack
    cases apart : m.base.ipCfg.loopback && _ with
    | false =>
      obtain ⟨_, ⟨⟨⟨_, _, _, _, _, _, atEnd⟩, -⟩, -⟩, -⟩ := id since
      obtain ⟨routed, fewer, _, more, joined, heard, hears, left⟩ :=
        publicJoined_drained udpLaws linked related rfl within medium apart (takes medium apart) inside atEnd.inv.owed.len_le here id
          (publicJoined_ip (s := { s with stack := { s.stack with ip := ended_ } }) joined
            (publicIp_opens (m := m) (older := OwesLeaving { s.stack with ip := ended_ }) fun atSt => .of_leaves atSt.inv.owed fun f
                leaves =>
              atSt.leaves_away (s := { s.stack with ip := ended_ }) ⟨_, medium, atSt.loopback_eq ▸ apart⟩ (fun _ => here) leaves))
      have slots := inside.run.keeps_ip (Kept := fun ip => IpLayerExpire.activeSlots (StackEffect.Tx.ipMem p.ip) ip =
        IpLayerExpire.activeSlots (StackEffect.Tx.ipMem p.ip) _ ∧ ip.host.reports = ended_.host.reports)
        (fun call held => ⟨held.1, (IpLayerTop.reports_of_groupsRead call.kept.settled.groupsRead).trans held.2⟩) ⟨rfl, rfl⟩
      refine ⟨routed.trans ended, fewer.elim (fun same => by cases same; exact .inl ⟨rfl, less⟩) fun fewer => .inr ?_, _, more,
        by simpa using joined, heard, hears, left.1 later, _, .ended ticks ends, left.2⟩
      have shorter := fewer.2 _ rfl
      have frames : IpLayerQueue.framesOwed (StackEffect.Tx.ipMem p.ip) ended_.host.icmp = _ := atEnd.inv.owed.framesOwed
      have messages : _ = ended_.host.icmp.len.val := atEnd.inv.owed.messages
      have least : ended_.host.icmp.len.val ≤ IpLayerQueue.framesOwed (StackEffect.Tx.ipMem p.ip) ended_.host.icmp := by
        rw [frames, ← messages]; exact List.length_filter_le _ _
      unfold ipLeft IpLayerExpire.ipBurst at less ⊢
      dsimp only [joinedView] at slots less shorter ⊢
      rw [slots.1, slots.2]
      omega
    | true =>
      obtain ⟨_, ⟨⟨rel, -⟩, -⟩, -⟩ := since
      obtain ⟨_, _, _, _, _, _, atSt⟩ := id rel
      obtain ⟨_, places⟩ := Nat.exists_eq_add_one.mpr atSt.inv.owed.count_pos
      obtain ⟨same, none_⟩ := drained_nothing (places ▸ inside) medium (atSt.loopback_eq ▸ apart)
      cases same
      exact ⟨ended, .inl ⟨rfl, less⟩, _, [], joined, .none (.refl _), .same, .of_first rel here later none_, .of_same
          (.ended ticks ends) atSt.inv.owed⟩

end Settles

/-- The host takes in what it sends itself where the stack finds that the device does not bring every packet back. -/
theorem PublicPollAt.apart {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m) {away : Bool}
    (medium : Stack.is_ip_medium p.link.mem p.ip.mem before.ifaceState.stack = ok away)
        (apart : (m.base.ipCfg.loopback && away) = false) : m.Apart := by
  rintro ⟨bare, loops⟩
  rw [StackEffect.is_ip_medium_eq, at_.lower.medium, bare] at medium
  obtain rfl : true = away := Library.ok_inj medium
  rw [loops] at apart
  cases apart

/-- So it does with a packet that turns back. -/
theorem PublicPollAt.takes_inside {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m)
    {address : fictionet_core.addresses.Address}
    (home : tx.Stack.turns_back p.link.mem p.ip.mem before.ifaceState.stack address = ok true) : m.Apart := by
  obtain ⟨_, medium, apart⟩ := turns_back_apart home
  obtain ⟨_, _, _, _, _, _, atSt⟩ := at_.lower.lower.elim (·.ip) (·.ip)
  exact at_.apart medium (atSt.loopback_eq ▸ apart)

/-- Link stays as it is when a packet stays inside the host. -/
theorem PublicPollAt.link_rests {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m)
    (ip : StackDriven.IpState p.ip) (turn : layer.Turn := before.ifaceState.stack.turn)
        (local_turns : U8 := before.ifaceState.local_turns) :
    PublicLinkLeft m before.ifaceState.stack.last_now
      { before.ifaceState with local_turns, stack := { before.ifaceState.stack with ip, turn } } [] [] where
  related := by
    simp only [List.append_nil]
    exact at_.lower.lower.elim (fun staged => ⟨_, m.base.linkClock.at_target staged.link⟩) fun aligned => ⟨_, aligned.link⟩
  lower native clock := by
    simp only [List.append_nil]
    exact at_.lower.lower.imp (fun staged => ⟨staged.link, staged.targetTime, native, clock⟩) fun aligned =>
        ⟨aligned.link, native, clock⟩
  normal := by simp
  left := by simpa only [List.append_nil] using at_.linkLeft
  arp := at_.lower.arp.frame rfl (List.append_nil _) rfl
  stamped := by rw [List.append_nil]; exact .refl _ _

/-- What the layers do not say of the step. -/
private theorem PublicPollAt.settles_facts {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m)
    {stack : stackOn! p.link p.ip} {set : p.Sockets}
    (settles : SettlesInside (socketUpper p.tcp p.udp) before.ifaceState.stack before.sockets stack set)
    (synced : PublicSynced p ⟨{ before.ifaceState with stack }, before.dev, set⟩ m) :
    PublicStepFrame before ⟨{ before.ifaceState with stack }, before.dev, set⟩ m := by
  have table := udpReceiveUpper_aged p.storage.udpLayer p.storage.udpEntries settles.heard
  have ready := (at_.lower.ready.settles settles).1
  have routes : SameSettled before.ifaceState.stack.ip stack.ip := settles.keeps_ip
    (fun call held => held.trans (.of (IpLayerTop.local_reads StackDriven.ipMem_laws call)))
    (fun ended held => held.trans (SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ended)).settled) (.refl _)
  have beside := settles.beside
  generalize stack.ip = ip at beside routes
  subst beside
  exact {
    ready
    sources := at_.lower.sources.of_cache_eq rfl rfl
    anyIpCopied := at_.lower.anyIpCopied.trans routes.anyIp.symm
    sizesCopied := at_.lower.sizesCopied
    medium := rfl
    bare := at_.lower.bare
    marked := at_.lower.marked
    link := fun _ stands => stands
    maxTime := at_.lower.maxTime
    timeRead := at_.lower.timeRead
    installed := at_.lower.installed.of_same routes
    limit := rfl
    changed := rfl
    context := rfl
    table := table.steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows
    rooms := at_.udp.rooms.aged p.storage.udpEntries table
    synced }

/-- **What IP owes the host itself, settled at the head of a phase, is a step of the model.** -/
theorem public_inside_law : PublicInsideLaw p := by
  rintro before _ ⟨call⟩ m at_ synced
  have settles := SettlesInside.of_due call
  obtain ⟨-, within, most⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  have clock := at_.lower.ready.ipClock
  obtain ⟨routed, takes, holder, H, reached, ⟨quiet, up, written, -⟩, hears, settled, leaves⟩ := publicJoined_settles
    (links := fun s h => s = before.ifaceState.stack.link ∧ h = []) within clock (by have := at_.clock_early; omega)
    (public_udp_lawful_since p) at_.crossed.lower.linked
    (by rintro _ _ ⟨-, rfl⟩; exact (at_.link_rests before.ifaceState.stack.ip).related.imp fun _ rel => ⟨_, rel⟩)
    settles at_.apart (at_.joined_over synced ⟨by rw [most]; exact clock, .nil⟩ initControl ⟨rfl, rfl⟩)
  have facts := at_.settles_facts settles reached.synced
  refine (PublicJoinedOver.ran (shown := []) (device := PublicNoDevice before _) (placed := fun next => LinkPlaced m next.linkLog)
    at_ reached ?_ (·.2) facts
    (·.elim (settles.keeps (Kept := (SocketsMarked ·.2)) inside_call_marks fun _ mark => mark) (·.elim id up)) written (by simp)
    ⟨rfl, rfl⟩ quiet.frames.symm (by simp) (.inl quiet.came) (by simp [PublicObservation.framesRead])
    (by simp [PublicObservation.framesOverLimit])).weaken (fun _ h => h)
    fun _ base _ ⟨same, sent, ⟨_, events, most⟩, _, placed⟩ =>
      ⟨same, ⟨⟨sent, _, events, most.2⟩, base, placed⟩, settled, hears, routed, takes, leaves⟩
  rintro _ ⟨-, rfl⟩
  rw [settles.beside]
  exact ⟨[], at_.link_rests _, fun _ _ log _ => .same (by rw [log, List.append_nil])⟩

#print axioms public_inside_law

end StackGlue.Poll
