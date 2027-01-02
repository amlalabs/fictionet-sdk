import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollNativeUnifiedIpAnyIp
import StackProofs.Top.Glue.PollUdpAnyIpCopied
import StackProofs.Top.Glue.PollNetTraceLinkHeld
import StackProofs.Top.Glue.StaysInsideGrown

/-! # The call that sets `any_ip`, on or off

It is one event of IP's log and one native call. The stack copies IP's addresses and the setting
again. Link, the transports and what passed between the layers stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Calls FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- `set_any_ip` ends with a copy of the settings from an IP state that stays. -/
theorem set_any_ip_copies {im : IpMemory} {before out : stackOn! lm im} {on : Bool}
    (run : Stack.set_any_ip lm.mem im.mem before on = ok out) :
    ∃ last, Stack.copied lm.mem im.mem { before with ip := last } = ok out := by
  rw [StackEffect.set_any_ip_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  exact ⟨_, run⟩

/-- The layers below, with the one event of IP. -/
theorem PublicLowerReached.any_ip_set {before : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p before m)
    {out : stackOn! p.link p.ip} {on : Bool} (run : Stack.set_any_ip p.link.mem p.ip.mem before.stack on = ok out) :
    ∃ reading : IpAnyIpReading, reading.clock ≤ before.stack.last_now ∧
      ∃ owed, IpCallsRan [⟨.setAnyIp on, before.stack.last_now, before.stack.ip, out.ip⟩] m.owed.ip owed.ip ∧
      PublicLowerReached p { before with stack := out } (m.configured m.applied m.linkTarget []
        [.evolved (.setting (.anyIp on reading))] owed) := by
  have live := at_.lower.ip
  obtain ⟨reading, now₀, next⟩ := ipNativeUnifiedRel_any_ip (before := before.stack) live run
  have kept := IpNativeUnifiedRel.any_ip_kept (before := before.stack) live run
  have inTime : reading.clock ≤ before.stack.last_now := by
    rw [now₀]; refine UScalar.le_equiv .. |>.mpr ?_
    rw [core.cmp.impls.OrdU64.max_val]; exact max_le le_rfl at_.ready.ipClock
  refine ⟨reading, inTime, ⟨out.ip⟩, by rw [at_.owed.layer]; exact .one (.setAnyIp run), ?_⟩
  obtain ⟨last, copy⟩ := set_any_ip_copies run
  obtain ⟨link, sameIp, _, clock, due, lookups, -⟩ := copied_preserves_layers copy
  have sources : StackUdpSourcesValid out :=
    IpNativeUnifiedRel.stack_copied_udpSourcesValid
      (source := { before.stack with ip := last }) (sameIp ▸ next) copy
  have copiedAny : (addressListsOf out.addresses).any_ip = out.ip.host.config.any_ip := by
    rw [stack_copied_any_ip copy, sameIp]
  have copiedSizes : PayloadsAt m.base.mtu.val out.sizes :=
    stack_copied_sizes copy (sameIp ▸ (congrArg UScalar.val next.egressMtu.device).trans m.base.ipMtu)
      (m.base.device_mtus at_.lower).2
  have marked := stack_copied_config_gen_marked copy
  have ip := kept.ip
  generalize out.ip.host.icmp = ring at ip
  have now : out.ip.host.now = before.stack.ip.host.now := by rw [ip]
  refine { at_ with
    lower := ?_, ready := ⟨?_, ?_, ?_⟩, sources, anyIpCopied := copiedAny, sizesCopied := copiedSizes, medium := ?_
    bare := by rw [link, lookups]; exact at_.bare
    marked, maxTime := ?_
    timeRead := ?_, installed := ?_, owed := ⟨rfl⟩
    called := StackStep.keeps_linkCalled (.untouched link) at_.called
    held := at_.held.same_link link (by simp only [liveAddrs4, ip]) (by simp only [givenGateways, ip])
      (configured6 := by simp only [ipConfiguredCidrs6, ip])
    arp := at_.arp.frame rfl (List.append_nil _) (congrArg (·.neighbours) link) }
  · simp only [PublicModel.configured, List.append_nil]
    rcases at_.lower with staged | aligned
    · refine .inl ⟨?_, ?_, next, ?_⟩
      · change m.base.linkClock.Stage (LinkLayerTop.limited _ out.link) _ _ _
        rw [link]; exact staged.link
      · change _ ≤ (Machines.callNow out.last_now).val
        rw [clock]; exact staged.targetTime
      · change out.ip.host.now.val ≤ Machines.callTime out.last_now
        rw [now, clock]; exact staged.clock
    · refine .inr ⟨?_, next, ?_⟩
      · change m.base.link.Rel₁ (LinkLayerTop.limited _ out.link) _ _
        rw [link]; exact aligned.link
      · change out.ip.host.now.val ≤ Machines.callTime out.last_now
        rw [now, clock]; exact aligned.clock
  · dsimp only; rw [due, link]; exact at_.ready.linkDue
  · change out.link.now ≤ _; rw [link, clock]; exact at_.ready.linkClock
  · change out.ip.host.now ≤ _; rw [now, clock]; exact at_.ready.ipClock
  · change out.link.medium = _; rw [link]; exact at_.medium
  · change out.last_now.val ≤ _; rw [clock]; exact at_.maxTime
  · change _ = ok out.last_now; rw [clock]; exact at_.timeRead
  · have installed := at_.installed
    unfold InstalledRoutesFrom at installed ⊢
    simp only [PublicModel.configured] at installed ⊢
    rw [ip]; exact installed

/-- The stack shows one event of IP, the setting with what it read, and nothing else. -/
theorem PublicReached.any_ip_set {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {out : stackOn! p.link p.ip} {on : Bool} (run : Stack.set_any_ip p.link.mem p.ip.mem before.ifaceState.stack on = ok out) :
    ∃ reading : IpAnyIpReading, reading.clock ≤ before.ifaceState.stack.last_now ∧
      PublicStepValid p before (· = []) (· = [⟨.own, [stackCall (.setAnyIp on) before.ifaceState.stack out]⟩]) m
        (m.configured m.applied m.linkTarget [] [.evolved (.setting (.anyIp on reading))] ⟨out.ip⟩)
        (configurationSeen [] [.evolved (.setting (.anyIp on reading))]) ∧
      PublicReached p (before.withStack out)
        (m.configured m.applied m.linkTarget [] [.evolved (.setting (.anyIp on reading))] ⟨out.ip⟩) := by
  obtain ⟨reading, now, ⟨layer⟩, calls, lower⟩ := reached.lower.any_ip_set run
  obtain rfl : layer = out.ip := lower.owed.layer
  refine ⟨reading, now, ?_⟩
  have silent : ipOwedOutputs [.evolved (.setting (.anyIp on reading))] = [] := rfl
  have stays := StaysInside.quiet reached.crossed.inside
    (es := [.evolved (.setting (.anyIp on reading))]) (List.forall_mem_singleton.mpr rfl)
  generalize ([.evolved (.setting (.anyIp on reading))] :
    List IpNativeRoutedEv) = ip at lower silent stays ⊢
  have linked : LinkedRecords (m.linkEvents) (m.ipEvents) := reached.crossed.lower.linked
  have joined := lower.joined linked
  obtain ⟨quiet, read, over, frames⟩ := configurationSeen_quiet (p := p) [] ip
  exact ⟨{
    follows := m.configured_follows _ _ [] ip (owed := ⟨out.ip⟩)
    device := quiet, frames := frames
    ipSteps := ⟨[⟨⟨.own, [_]⟩, m, m⟩], rfl,
      .own (m.configured_follows _ _ [] ip (owed := ⟨out.ip⟩)) (.same (List.append_nil _)) calls rfl (.same rfl) rfl List.prefix_rfl
        (configurationSeen_reads [] ip).2.2.1 (.more rfl silent)⟩
    bypass := fun _ here => by simp [configurationSeen] at here
    read := fun _ here => by rw [read] at here; cases here
    overLimit := fun _ here => by rw [over] at here; cases here },
    reached.of_link_log_append rfl rfl rfl lower reached.tcp
      { reached.udp with }
      { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
        upper := reached.crossed.upper, inside := stays }
      reached.synced⟩

#print axioms PublicLowerReached.any_ip_set
#print axioms PublicReached.any_ip_set

end StackGlue.Poll
