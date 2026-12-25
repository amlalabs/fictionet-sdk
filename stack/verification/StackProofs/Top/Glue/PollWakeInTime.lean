import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollPublicClockContextObservationsWakeReached
import StackProofs.Top.Glue.PollReturnsWake
import StackProofs.Top.Glue.PollWakeLinkBehind
import UdpLayer.Top.Wake

/-! # The wake `poll_at` and `poll_delay` read comes before the first thing due

`PublicReached.wake_in_time`: at a reached state the least of the four layers' wakes, which both
calls answer from, comes before every deadline of Link's, IP's and TCP's logs, and is 0 while UDP
holds a datagram that is not deferred.

UDP's form gives no event a time, so nothing is said of when a deferred datagram is due. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open IpLayerTop UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- `wake` is in time for each layer, at the logs of `m`. -/
structure PublicWakeInTime (p : PublicProfile) (state : p.State) (m : PublicModel p) (wake : U64) : Prop where
  link : WakeBefore m.base.link.r₁ m.linkLog wake
  ip : WakeBefore (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) m.ipLog wake
  tcp : WakeBefore (TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey
    m.base.cookieKey) m.tcpLog wake
  /-- A datagram waits that is not deferred: at once. -/
  udp : ∀ i sock, UdpLayerSim.BusyRow p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp.rows
      m.base.udpRows i sock →
    (state.sockets.udp.udp.deferred_at = core.num.U64.MAX ∨ sock.deferred = false) → wake.val = 0

/-- Link's wake, before every deadline of its log. The wake does not read the receive limit. -/
theorem PublicReached.link_wake_before (reached : PublicReached p state m) :
    ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake state.ifaceState.stack.link = ok w ∧
      WakeBefore m.base.link.r₁ m.linkLog w := by
  have at_ {link : StackDriven.LinkState} (rel : m.base.link.Rel₁ link m.linkLog m.linkEvents) :=
    m.base.link.m₁.wake rel
  change ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake (unlimitedStack state.ifaceState.stack).link = ok w ∧ _
  rcases reached.lower.lower with staged | aligned
  · by_cases there : (unlimitedStack state.ifaceState.stack).link.now = m.linkTarget
    · exact at_ (m.base.linkClock.to_rel staged.link there)
    · have stage := staged.link
      change ((configuredLinkStagedClockLaws p.R p.MB m.base.linkCfg m.base.mtu m.base.medium True).cast
        m.base.linkRel.symm).Stage _ _ _ _ at stage
      rw [LinkStagedClockLaws.cast_stage] at stage
      have clock : m.linkTarget.val < U64.max := by
        have le := staged.targetTime
        rw [Machines.callNow_val] at le
        have := (callNow_eq_of_le_max_instant_ms reached.lower.maxTime).1
        change _ ≤ min state.ifaceState.stack.last_now.val _ at le
        omega
      rw [m.base.linkRfc]
      refine link_wake_before_behind stage there clock fun rel => ?_
      rw [← m.base.linkRel] at rel
      exact m.base.linkRfc ▸ at_ rel
  · exact at_ aligned.link

/-- IP's wake, before every deadline of its log. -/
theorem PublicReached.ip_wake_before (reached : PublicReached p state m) :
    ∃ w, (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.wake state.ifaceState.stack.ip = ok w ∧
      WakeBefore (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) m.ipLog w := by
  rcases reached.lower.lower with staged | aligned
  · exact ipNativeUnifiedRel_wake_spec staged.ip
  · exact ipNativeUnifiedRel_wake_spec aligned.ip

/-- TCP's wake, before every deadline of its log. -/
theorem PublicReached.tcp_wake_before (reached : PublicReached p state m) :
    ∃ w, tcpHostWake p.tcp state.sockets = ok w ∧
      WakeBefore (TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey
        m.base.cookieKey) m.tcpLog w := by
  obtain ⟨w, run, before⟩ := TcpLayerTopJoin.tcp_meets_open_resolution_with_settle.wake reached.tcp.1
  exact ⟨w, (TcpLayerTop.wake_mtu _ m.base.mtu).symm.trans run, before⟩

/-- **The wake both calls answer from.** At a reached state whose TCP table is ready it is the
least of the four layers' wakes, `poll_at` and `poll_delay` answer from it at every timestamp, and
it is in time for each layer. -/
theorem PublicReached.wake_in_time (reached : PublicReached p state m)
    (table : TcpTableReady p.tcp state.sockets.tcp) :
    ∃ wake, PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake ∧
      (∀ asked, PublicWakeReads p.tcp p.udp state.ifaceState state.sockets asked wake) ∧
      PublicWakeInTime p state m wake := by
  obtain ⟨link, linkRun, linkBefore⟩ := reached.link_wake_before
  obtain ⟨ip, ipRun, ipBefore⟩ := reached.ip_wake_before
  obtain ⟨tcp, tcpRun, tcpBefore⟩ := reached.tcp_wake_before
  have udpCount := reached.udp.carrier.table.rowCount
  have udpRows := p.storage.udpLayer.rows
  obtain ⟨udp, udpRun⟩ := udp_wake_returns (udpRowsOkOfLawful udpRows) udpCount
  change udpLayerWake p.udp state.sockets = ok udp at udpRun
  obtain ⟨lower, lowerRun, lowerVal⟩ : ∃ w, Stack.lower_wake state.ifaceState.stack = ok w ∧
      w.val = min link.val ip.val := by
    refine ⟨if link < ip then link else ip, ?_, wake_min_val _ _⟩
    have linkRead : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake _
        state.ifaceState.stack.link = ok link := linkRun
    have ipRead : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
        (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 p.R p.MB)
        state.ifaceState.stack.ip = ok ip := ipRun
    rw [StackEffect.lower_wake_eq, linkRead, Std.bind_ok, ipRead, Std.bind_ok]
    split <;> rfl
  have ready : PublicWakeReady p.tcp p.udp state.sockets := ⟨table.resting, fun none =>
    udp_idle_wake_of_no_named_empty p.udp udpRows udpCount
      reached.udp.carrier.table.toUdpNoNamedEmpty none⟩
  obtain ⟨wake, _, selected, reads⟩ := public_wake_observed ready ⟨lower, tcp, udp, lowerRun, tcpRun, udpRun⟩
  have least : wake.val = min (min link.val ip.val) (min tcp.val udp.val) := by
    obtain ⟨_, _, _, _, l, t, u, _, _, value⟩ := selected
    rw [← Library.ok_inj (lowerRun.symm.trans l), ← Library.ok_inj (tcpRun.symm.trans t),
      ← Library.ok_inj (udpRun.symm.trans u), lowerVal] at value
    exact value
  refine ⟨wake, selected, reads, linkBefore.le (by omega), ipBefore.le (by omega), tcpBefore.le (by omega),
    fun i sock busy free => ?_⟩
  have now := UdpLayerTop.wake_ready _ (udpRowsOkOfLawful udpRows) udpCount busy free
  have zero : udp.val = 0 := by rw [Library.ok_inj (udpRun.symm.trans now)]; rfl
  omega

#print axioms PublicReached.wake_in_time

end StackGlue.Poll
