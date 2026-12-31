import NetProofs.Acceptance.WakeTimeStart
import NetProofs.Acceptance.WakeTimeWithout
import StackProofs.Top.Accept.IpLatest
import StackProofs.Top.Glue.PollWaitingFragment
import TcpLayer.Top.Wake.Far

/-! # A network that leaves out IP's timer does not meet the statement

`missingRest`: a network whose device brought it one fragment of a datagram. IP keeps it and waits
for the rest (RFC 791 3.2, RFC 1122 3.3.2), and its log has a deadline. The other layers have nothing
to wait for, so calls that leave IP out answer `None`, and the statement's clause for IP refuses that. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

private abbrev Lo := OwnedLoopbackNet

/-- Public calls reach a state where IP has a deadline and the other layers wait for nothing. -/
theorem missingRest : ∃ (initial : Lo.State) (n : NetOf Lo) (dev : Lo.D) (_ : PublicNetStart Lo initial)
    (_ : PublicTrace Lo initial (stateOf n dev)),
      (∃ m, PublicReached Lo (stateOf n dev) m ∧
        ∃ t, Deadline (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) m.ipLog t) ∧
      linkWake Lo n = ok core.num.U64.MAX ∧ tcpWake Lo n = ok core.num.U64.MAX ∧
      udpWake Lo n = ok core.num.U64.MAX := by
  obtain ⟨ss, set⟩ := standard_owned_socket_constructor_at_mtu 0#u32 zeros zeros 0#u32
  obtain ⟨fresh, next, told, make, configured, polls⟩ := looped_fragment_poll StackEffect.sampleOwned_room StackEffect.sampleIp_room keys ports ipv4Ids set
  obtain ⟨start⟩ := startOf make set
  have addressed : PublicTrace Lo ⟨fresh, loopedDevice, ss⟩ ⟨next, loopedDevice, told⟩ :=
    .cons (.setIpAddrs bareIpLoopbackCidrs true next told (by exact configured)) (.nil _)
  obtain ⟨_, m, _, _, _, _, _, _, there, _⟩ := public_net_trace_correspondence Lo start addressed
  obtain ⟨answer, ⟨core, dev, ss'⟩, ran, left⟩ := polls m there
  have calls : PublicTrace Lo ⟨fresh, loopedDevice, ss⟩ ⟨core, dev, ss'⟩ :=
    .cons (.setIpAddrs bareIpLoopbackCidrs true next told (by exact configured)) <|
    .cons (.pollIngressSingle ⟨0#i64⟩ answer ⟨core, dev, ss'⟩ (by exact ran)) (.nil _)
  obtain ⟨_, m', _, _, _, _, _, _, there, _⟩ := public_net_trace_correspondence Lo start calls
  refine ⟨_, { iface := { core }, sockets := ss' }, dev, start, calls, ?_, left.link, ?_, ?_⟩
  · obtain ⟨_, made, first⟩ := public_net_constructed_reached start
    obtain ⟨m, reached, latest⟩ := StackAccept.ip_latest_of_trace calls first (start.tcpTableKept first)
      (by rw [made.ipLog]; exact Nat.zero_le _)
    rw [left.clock] at latest
    obtain ⟨now, t, late⟩ := reached.ip_deadline (Nat.le_zero.mp (latest.trans (Nat.min_le_left _ _))) left.waits
    exact ⟨m, reached, t, now, late⟩
  · exact left.tcp.wake.trans (congrArg ok TcpLayerTop.far_eq)
  · exact udp_idle_wake_of_no_named_empty Lo.udp Lo.storage.udpLayer.rows there.udp.carrier.table.rowCount
      there.udp.carrier.table.toUdpNoNamedEmpty left.udp

theorem withoutIp_refuted : ¬ WakesMeet withoutIp := by
  intro meets
  obtain ⟨initial, n, dev, start, calls, ⟨m, reached, t, deadline⟩, link, tcp, udp⟩ := missingRest
  obtain ⟨due, delay, run, _, right⟩ := meets Lo n dev start calls m reached ⟨0#i64⟩
  have silent : withoutIp.pollAt Lo n ⟨0#i64⟩ = ok (none, n) :=
    (wakesOf_never (p := Lo) (least := fun p n => first (linkWake p n) (first (tcpWake p n) (udpWake p n)))
      (first_never link (first_never tcp udp)) ⟨0#i64⟩).1
  obtain rfl := (Prod.mk.inj (Library.ok_inj (run.symm.trans silent))).1
  obtain ⟨_, none_, _⟩ := right.ip t (ipRoutedExceptIds4_counted .. ▸ deadline)
  cases none_

end NetAccept
