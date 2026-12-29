import NetProofs.Acceptance.WakeTimeStart
import NetProofs.Acceptance.WakeTimeWithout
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Top.Glue.PollCachedGuardsCache
import StackProofs.Top.Glue.PollReturnsSetIpAddrs
import StackProofs.Top.Glue.PollTestedAddress
import StackProofs.Top.Glue.PollToldIdle
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls
import TcpLayer.Top.Wake.Far
import StackProofs.Lemmas.StandardMessages
import TcpLayer.Top.Wake.Reads

/-! # A network that leaves out Link's timers does not meet the statement

`testing`: a network over an Ethernet device, given its first IPv6 address. Link tests the address
(RFC 4862 5.4), and its log has a deadline. The other layers have nothing to wait for, so calls that
leave Link out answer `None`, and the statement's clause for Link refuses that. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- An Ethernet network with owned storage. -/
abbrev Eth : PublicProfile := .owned 7172#usize standardMessages testedDevice .Off

/-- Public calls reach a state where Link has a deadline and the other layers wait for nothing. -/
theorem testing : ∃ (initial : Eth.State) (n : NetOf Eth) (dev : Eth.D) (_ : PublicNetStart Eth initial)
    (_ : PublicTrace Eth initial (stateOf n dev)),
      (∀ m, PublicReached Eth (stateOf n dev) m → ∃ t, Deadline m.base.link.r₁ m.linkLog t) ∧
      ipWake Eth n = ok core.num.U64.MAX ∧ tcpWake Eth n = ok core.num.U64.MAX ∧
      udpWake Eth n = ok core.num.U64.MAX := by
  obtain ⟨fresh, make, zero, ethernet, linkMtu, mtu, noOwn, limit, idle⟩ := tested_interface StackEffect.sampleOwned_room keys ports ipv4Ids
  obtain ⟨ss, set⟩ := standard_owned_socket_constructor_at_mtu 0#u32 zeros zeros 0#u32
  obtain ⟨start⟩ := startOf (driver := testedDevice) make set
  obtain ⟨_, m, _, _, _, _, _, _, reached, _⟩ := public_net_trace_correspondence Eth start (.nil _)
  obtain ⟨rel, low⟩ := reached.linkConfigRel_zero zero ethernet (by rw [mtu]; decide)
  have same : (unlimitedStack fresh.stack).link = fresh.stack.link := by
    change { fresh.stack.link with receive_limit := core.num.Usize.MAX } = fresh.stack.link
    rw [← limit]
  change LinkLayerForm.LinkConfigRel _ (unlimitedStack fresh.stack).link _ _ at rel
  rw [same] at rel
  obtain ⟨answer, next, told, ran⟩ : ∃ answer next told,
      iface.InterfaceOf.set_ip_addrs Eth.link.mem Eth.tcp Eth.udp fresh testedCidrs ss = ok (answer, next, told) :=
    reached.setIpAddrs_returns (addressesSet_owned _ _ _ _) testedCidrs
  obtain ⟨none_, -, given⟩ := StackEffect.iface_new_addresses make
  obtain ⟨sent, gives, told_⟩ := StackEffect.set_ip_addrs_ran ran
  obtain ⟨rfl, tested, idle, last, medium, kept⟩ :=
    tested_set_ip_addrs gives (by rw [linkMtu]; decide) rel none_ (zero.trans low.symm) noOwn given idle
  replace last := last.trans zero
  have tells := (told_.resolve_left fun no => nomatch no.1).2
  obtain ⟨_, taken⟩ := reached.given gives
  obtain ⟨tested, idle, now, same, context⟩ := taken.told_tested tells last tested idle
  obtain ⟨tcpIdle, clock⟩ := new_tcp_idle start reached
  obtain ⟨tcpIdle, still⟩ := tell_ip_addrs_tcp_idle tells last tcpIdle
  have calls : PublicTrace Eth ⟨fresh, (), ss⟩ ⟨next, (), told⟩ :=
    .cons (.setIpAddrs testedCidrs true next told (by exact ran)) (.nil _)
  obtain ⟨_, m', _, _, _, _, _, _, there, _⟩ := public_net_trace_correspondence Eth start calls
  refine ⟨_, { iface := { core := next }, sockets := told }, (), start, calls, fun m reached => ?_, idle.wake, ?_, ?_⟩
  · obtain ⟨now, t, late⟩ := reached.link_deadline now (same.trans (medium.trans ethernet))
      (by change 1280 ≤ next.cx.device_ip_mtu.val; rw [context, kept, mtu]; decide) tested
    exact ⟨t, now, late⟩
  · have far := (tcpIdle.frame (next := tcpAtMtu told.tcp.host m'.base.mtu)
      (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)).wake_far there.tcp.1 (by
        change told.tcp.host.clock.val < _
        rw [still, clock]; have := fictionet_layer_tcp.seq.FAR_val; scalar_tac)
    exact ((TcpLayerTop.wake_mtu _ _).symm.trans far).trans (congrArg ok TcpLayerTop.far_eq)
  · exact udp_idle_wake_of_no_named_empty Eth.udp Eth.storage.udpLayer.rows there.udp.carrier.table.rowCount
      there.udp.carrier.table.toUdpNoNamedEmpty
      ((tell_ip_addrs_udp_aged Eth.storage.udpLayer Eth.storage.udpEntries tells).count.trans
        (socket_set_new_fields start.socketsNew).udpCount)

theorem withoutLink_refuted : ¬ WakesMeet withoutLink := by
  intro meets
  obtain ⟨initial, n, dev, start, calls, due_, ip, tcp, udp⟩ := testing
  obtain ⟨_, m, _, _, _, _, _, _, reached, _⟩ := public_net_trace_correspondence Eth start calls
  obtain ⟨due, delay, run, _, right⟩ := meets Eth n dev start calls m reached ⟨0#i64⟩
  have silent : withoutLink.pollAt Eth n ⟨0#i64⟩ = ok (none, n) :=
    (wakesOf_never (p := Eth) (least := fun p n => first (ipWake p n) (first (tcpWake p n) (udpWake p n)))
      (first_never ip (first_never tcp udp)) ⟨0#i64⟩).1
  obtain rfl := (Prod.mk.inj (Library.ok_inj (run.symm.trans silent))).1
  obtain ⟨t, deadline⟩ := due_ m reached
  obtain ⟨_, none_, _⟩ := right.link t deadline
  cases none_

end NetAccept
