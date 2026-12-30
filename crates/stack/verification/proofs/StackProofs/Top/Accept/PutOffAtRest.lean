import IpLayer.Top.RoutesRest
import LinkLayer.Top.OpenLookup
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.PathHeld4
import StackProofs.Top.Accept.PathHeld6
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Accept.TcpSource
import TcpLayer.Top.Wake.FarEnd
import TcpLayer.Top.Wake.PutOff

/-! # What TCP put off, in a stack at rest

Every segment that TCP put off waits for the next hop it has at the time of the rest
(`Stood.segments_wait`): no timer of the layers below went since. So a connection that is put off is held, by the records
(`put_off_held`): its remote address is of a host outside (`FarEnd`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop LinkLayerTop
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTop (localAddrOf remoteAddrOf)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : U64}

/-- **Every segment TCP put off waits at the time of the rest.** Nothing below changes by itself up to then. -/
theorem Stood.segments_wait (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) : TcpTop.PutOffOnly p.tcp.fictionet_layer_tcpmemoryMemoryInst
      state.sockets.tcp.host.clock.val
      (fun who network tos => SegmentWaits state.ifaceState.stack t who network tos ∧ StaysOut state.ifaceState.stack network)
      state.sockets.tcp.host := by
  obtain ⟨_, _, link, linkPast, ip, ipPast⟩ := (rest.lower stood.with_.reached stood.with_.table.ready).layers stood.with_.reached
  obtain ⟨-, told, timer, -⟩ := link_quiet (by rw [stood.link.called.never_deferred]; exact nofun) link
    (linkPast.elim (small.trans_eq ·.symm) id)
  have routes := RoutesRest.of_wake ip (ipPast.elim (small.trans_eq ·.symm) id)
  have ready := stood.with_.reached.lower.ready
  refine (stood.paths.waits _ stood.tcp_clock).weaker fun _ network _ ⟨since, waits⟩ => ?_
  have now_ : state.sockets.tcp.host.clock = state.ifaceState.stack.last_now := UScalar.eq_of_val_eq
    (Nat.le_antisymm stood.tcp_clock (callTime_eq_val_of_lt_max (rest.clock.trans_lt small) ▸ since))
  obtain ⟨waits, below⟩ := waits now_
  refine ⟨?_, below.out told stood.with_.reached.ipRel.1 (stood.routes_now rest small)⟩
  rw [now_] at waits
  cases network with
  | V4 =>
    intro away view hop reads held route
    rw [routes.next_hop4 reads ready.ipClock rest.clock] at route
    exact (waits away view hop reads held route).imp_left (·.later ready.linkClock timer)
  | V6 =>
    intro away view hop reads held route
    rw [routes.next_hop6 reads ready.ipClock rest.clock] at route
    exact waits away view hop reads held route

/-- `remote` is named by an active OPEN on TCP's record, or a datagram came from it. -/
def FarEnd (m : PublicModel p) (remote : AddressesRoutes.Address) : Prop :=
  (∃ id, ∃ x ∈ subLog id (toHostLog (TcpLayerTopJoin.project m.tcpLog)), ∃ port w t here b route,
      w.address = remote ∧ x.opens = some (.active port w) ∧ x.ev = .entry (.user t (.openActive here b route))) ∨
    ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ m.tcpEvents ∧
      tcpDgSource datagram.endpoints = remote ∧ unspecifiedSource remote = false

/-- Such an address is of a host outside. -/
theorem Stood.away4 (stood : Stood codeOffsets s n state m g r) {destination : U32}
    (far : FarEnd m (.v4 destination.bv)) : Away4 destination := by
  rcases far with ⟨id, x, inside, port, w, t, here, b, route, same, opens, is⟩ | ⟨_, datagram, came_, source, specified⟩
  · obtain ⟨a, address, good, -⟩ :=
      stood.with_.opens id x (stood.with_.records.tcpLog ▸ inside) port w t here b route opens is
    rw [same] at address
    cases a with
    | V4 octets =>
      obtain rfl : destination = core.num.U32.from_be_bytes octets :=
        (UScalar.eq_equiv_bv_eq _ _).mpr (AddressesRoutes.Address.v4.inj address)
      exact away4_of_good good
    | V6 => cases address
  · have far := tcp_source stood.with_.reached.crossed (List.mem_filterMap.mpr ⟨_, came_, rfl⟩)
    cases ends : datagram.endpoints with
    | V4 a =>
      rw [ends] at source far
      obtain rfl : a = destination := (UScalar.eq_equiv_bv_eq _ _).mpr (AddressesRoutes.Address.v4.inj source)
      exact ⟨by simpa [unspecifiedSource, AddressesRoutes.thisNetwork4] using specified, far⟩
    | V6 => rw [ends] at source; cases source

theorem Stood.away6 (stood : Stood codeOffsets s n state m g r) {destination : U128}
    (far : FarEnd m (.v6 destination.bv)) : Away6 destination := by
  rcases far with ⟨id, x, inside, port, w, t, here, b, route, same, opens, is⟩ | ⟨_, datagram, came_, source, specified⟩
  · obtain ⟨a, address, good, -⟩ :=
      stood.with_.opens id x (stood.with_.records.tcpLog ▸ inside) port w t here b route opens is
    rw [same] at address
    cases a with
    | V4 => cases address
    | V6 octets =>
      obtain rfl : destination = core.num.U128.from_be_bytes octets :=
        (UScalar.eq_equiv_bv_eq _ _).mpr (AddressesRoutes.Address.v6.inj address)
      exact away6_of_good good
  · have far := tcp_source stood.with_.reached.crossed (List.mem_filterMap.mpr ⟨_, came_, rfl⟩)
    cases ends : datagram.endpoints with
    | V4 => rw [ends] at source; cases source
    | V6 a =>
      rw [ends] at source far
      obtain rfl : a = destination := (UScalar.eq_equiv_bv_eq _ _).mpr (AddressesRoutes.Address.v6.inj source)
      refine ⟨fun zero => ?_, far⟩
      obtain rfl : a = 0#u128 := UScalar.eq_of_val_eq zero
      exact absurd specified (by decide)

/-- The remote end of a connection that is put off is outside, and its type of service is the one the program set. -/
theorem Stood.put_off_ends (stood : Stood codeOffsets s n state m g r) {nm : fictionet_interface_streams.tcp.TcpName}
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm))
    {network : fictionet_proto_tcp.segment.Network} {tos : U8} (remote : c.pair.remoteSocket.address = remoteAddrOf network)
    (octet : tos.val =
      4 * (TcpTop.servicesOf (subLog (tcpNameId nm) (toHostLog (TcpLayerTopJoin.project m.tcpLog)))).getLast?.getD 0) :
    tos.val = serviceNow r nm ∧ match network with
      | .V4 _ destination => Away4 destination
      | .V6 _ destination => Away6 destination := by
  obtain ⟨_, _, _, named, reads, now_, -, rfl⟩ := current
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  have all := (TcpTop.PutOffOnly.at_mtu (mtu := m.base.mtu)).mpr (stood.paths.waits _ stood.tcp_clock)
  have far : FarEnd m _ := (all.far_end stood.with_.reached.tcp.1 put reads now_).imp_left
    fun ⟨x, inside, port, t, here, b, route, opens, is⟩ => ⟨_, x, inside, port, _, t, here, b, route, rfl, opens, is⟩
  constructor
  · obtain ⟨-, own, row, slot, same, open_, -⟩ := put
    obtain rfl := tcpNameId_inj same
    rw [octet, ← stood.services ⟨own, row.generation⟩ fun over => open_ (over row slot rfl), recordOf,
      stood.with_.records.tcpLog]
  · rw [remote] at far
    cases network with
    | V4 => exact stood.away4 far
    | V6 => exact stood.away6 far

/-- A connection that is put off waits, between its own two addresses. -/
theorem Stood.connection_waits (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) {nm : fictionet_interface_streams.tcp.TcpName}
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm)) :
    ∃ network tos, c.pair.localSocket.address = localAddrOf network ∧ c.pair.remoteSocket.address = remoteAddrOf network ∧
      tos.val = serviceNow r nm ∧ StaysOut state.ifaceState.stack network ∧ match network with
        | .V4 source destination => PathWaits4 state.ifaceState.stack t source destination tos
        | .V6 source destination => PathWaits6 state.ifaceState.stack t source destination := by
  have ⟨_, _, _, named, reads, now_, _, same⟩ := current
  obtain ⟨-, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  have all := (TcpTop.PutOffOnly.at_mtu (mtu := m.base.mtu)).mpr (stood.segments_wait rest small)
  obtain ⟨network, tos, local_, remote, octet, waits, out⟩ := all.connection stood.with_.reached.tcp.1 put reads now_
  rw [same] at local_ remote
  obtain ⟨service, away⟩ := stood.put_off_ends current put remote octet
  refine ⟨network, tos, local_, remote, service, out, ?_⟩
  cases network <;> exact waits fun _ => away

/-- **What TCP put off is held.** In a stack at rest at `clock`, the path of a connection that TCP put off is held then. -/
theorem put_off_held {clock : Int} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    {nm : fictionet_interface_streams.tcp.TcpName} {c : Inc fictionet_interface_datagrams.IcmpMessage}
    (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm)) :
    Held s r False (msOf clock) (connectionPath r nm c) := by
  obtain ⟨t, is, small⟩ := time_of_ms clock
  rw [← is] at rest ⊢
  obtain ⟨network, tos, local_, remote, service, out, waits⟩ := stood.connection_waits rest small current put
  unfold connectionPath
  rw [local_, remote, ← service]
  cases network with
  | V4 => exact path_held4 stood rest small waits out
  | V6 => exact path_held6 stood rest small waits out _

/-- The ends of a connection on record are of one family. -/
theorem ends_of_one_family {nm : fictionet_interface_streams.tcp.TcpName}
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c) :
    ∃ net, TcpProtoSpec.HostForm.network c.pair = some net := by
  obtain ⟨cs, _, _, named, reads, now_, -, rfl⟩ := current
  obtain ⟨_, _, _, _, _, _, _, _, each⟩ := reads.1 _ named
  obtain ⟨net, is, -⟩ := each _ (TcpTop.open_now reads named now_).1
  exact ⟨net, is⟩

#print axioms Stood.segments_wait
#print axioms put_off_held

end StackAccept
