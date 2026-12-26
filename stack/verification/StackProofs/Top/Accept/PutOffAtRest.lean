import LinkLayer.Top.OpenLookup
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.PathHeld4
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Accept.TcpSource
import TcpLayer.Top.Wake.FarEnd

/-! # What TCP put off, in a stack at rest

Every IPv4 segment that TCP put off, at whatever time it did, waits for the next hop it has at the time of the rest
(`Stood.segments_wait`): no timer of the layers below went since. So a connection over IPv4 that is put off is held, by
the records (`Stood.connection_held4`): its remote address is of a host outside (`Stood.away4`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop LinkLayerTop
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {t : U64}

/-- At rest nothing below changes by itself up to the time of the rest. -/
private theorem lower_rests (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) : LowerRests state.ifaceState.stack t := by
  obtain ⟨_, _, link, linkPast, ip, ipPast⟩ := rest.lower_layers stood.with_.reached stood.with_.table.ready
  obtain ⟨-, -, timer, -⟩ := link_quiet (by rw [stood.link.called.never_deferred]; exact nofun) link
    (linkPast.elim (small.trans_eq ·.symm) id)
  exact ⟨timer, .of_wake ip (ipPast.elim (small.trans_eq ·.symm) id)⟩

/-- **Every segment TCP put off waits at the time of the rest.** -/
theorem Stood.segments_wait (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) : TcpTop.PutOffOnly p.tcp.fictionet_layer_tcpmemoryMemoryInst
      state.sockets.tcp.host.clock.val (SegmentWaits state.ifaceState.stack t) state.sockets.tcp.host :=
  (stood.paths.waits _ stood.tcp_clock).weaker fun _ _ _ waits =>
    waits t (stood.tcp_clock.trans rest.clock) (.inr (lower_rests stood rest small))

/-- An address that an active OPEN names, or that a datagram came from, is of a host outside. -/
private theorem Stood.away4 (stood : Stood codeOffsets s n state m g r) {destination : U32}
    {remote : AddressesRoutes.Address} (to_ : remote = .v4 destination.bv)
    (far : (∃ id, ∃ x ∈ subLog id (toHostLog (TcpLayerTopJoin.project m.tcpLog)), ∃ port w t here b route,
        w.address = remote ∧ x.opens = some (.active port w) ∧ x.ev = .entry (.user t (.openActive here b route))) ∨
      ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ m.tcpEvents ∧
        tcpDgSource datagram.endpoints = remote ∧ unspecifiedSource remote = false) : Away4 destination := by
  subst to_
  rcases far with ⟨id, x, inside, port, w, t, here, b, route, same, opens, is⟩ | ⟨_, datagram, came_, source, specified⟩
  · obtain ⟨a, address, good⟩ :=
      stood.with_.opens id x (stood.with_.records.tcpLog ▸ inside) port w t here b route opens is
    rw [same] at address
    cases a with
    | V4 octets =>
      obtain rfl : destination = core.num.U32.from_be_bytes octets :=
        (UScalar.eq_equiv_bv_eq _ _).mpr (AddressesRoutes.Address.v4.inj address)
      exact away4_of_good good
    | V6 => cases address
  · cases ends : datagram.endpoints with
    | V4 a b =>
      rw [ends] at source
      obtain rfl : a = destination := (UScalar.eq_equiv_bv_eq _ _).mpr (AddressesRoutes.Address.v4.inj source)
      have far := tcp_source stood.with_.reached.crossed (List.mem_filterMap.mpr ⟨_, came_, rfl⟩)
      rw [ends] at far
      refine ⟨?_, far⟩
      simpa [unspecifiedSource, AddressesRoutes.thisNetwork4] using specified
    | V6 => rw [ends] at source; cases source

/-- The ends of a connection on record are of one family. -/
theorem ends_of_one_family {nm : fictionet_interface_streams.tcp.TcpName}
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c) :
    ∃ net, TcpProtoSpec.HostForm.network c.pair = some net := by
  obtain ⟨cs, _, _, named, reads, now_, -, rfl⟩ := current
  obtain ⟨_, _, _, _, _, _, _, _, each⟩ := reads.1 _ named
  obtain ⟨net, is, -⟩ := each _ (TcpTop.open_now reads named now_).1
  exact ⟨net, is⟩

/-- A connection put off by TCP has a waiting path with the addresses and service of its record. -/
theorem Stood.connection_waits (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) {nm : fictionet_interface_streams.tcp.TcpName}
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm))
    : ∃ network tos, c.pair.localSocket.address = TcpLayerTop.localAddrOf network ∧
      c.pair.remoteSocket.address = TcpLayerTop.remoteAddrOf network ∧
      tos.val = serviceNow r nm ∧ SegmentWaits state.ifaceState.stack t false network tos := by
  obtain ⟨_, _, _, named, reads, now_, -, rfl⟩ := current
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  have rel := stood.with_.reached.tcp.1
  have all := (TcpTop.PutOffOnly.at_mtu (mtu := m.base.mtu)).mpr (stood.segments_wait rest small)
  obtain ⟨network, tos, local_, remote, octet, waits⟩ := all.connection rel put reads now_
  have service : tos.val = serviceNow r nm := by
    obtain ⟨-, own, row, slot, same, open_, -⟩ := put
    obtain rfl := tcpNameId_inj same
    rw [octet, ← stood.services ⟨own, row.generation⟩ fun over => open_ (over row slot rfl), recordOf,
      stood.with_.records.tcpLog]
  exact ⟨network, tos, local_, remote, service, waits⟩

/-- The IPv4 path read from a connection that is put off. -/
theorem Stood.connection_path_waits4 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) {nm : fictionet_interface_streams.tcp.TcpName}
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm))
    {source destination : U32} (from_ : c.pair.localSocket.address = .v4 source.bv)
    (to_ : c.pair.remoteSocket.address = .v4 destination.bv) : ∃ tos, PathWaits4 state.ifaceState.stack t source destination tos ∧
      connectionPath r nm c = ⟨false, natBytes 4 source.val, natBytes 4 destination.val, tos.val⟩ := by
  obtain ⟨network, tos, local_, remote, service, waits⟩ := stood.connection_waits rest small current put
  obtain ⟨_, _, _, named, reads, now_, -, rfl⟩ := current
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  have rel := stood.with_.reached.tcp.1
  have all := (TcpTop.PutOffOnly.at_mtu (mtu := m.base.mtu)).mpr (stood.segments_wait rest small)
  have away := stood.away4 to_ ((all.far_end rel put reads now_).imp_left
    fun ⟨x, inside, port, t, here, b, route, opens, is⟩ => ⟨_, x, inside, port, _, t, here, b, route, rfl, opens, is⟩)
  obtain ⟨rfl⟩ : network = .V4 source destination := by
    rw [from_] at local_
    rw [to_] at remote
    cases network <;> simp_all [TcpLayerTop.localAddrOf, TcpLayerTop.remoteAddrOf, UScalar.eq_equiv_bv_eq]
  refine ⟨tos, waits (fun _ => away), ?_⟩
  unfold connectionPath
  simp [from_, to_, service, pathOf, wireOf]

/-- **A connection over IPv4 that is put off** is held, by the records. -/
theorem Stood.connection_held4 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) {nm : fictionet_interface_streams.tcp.TcpName}
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm))
    {source destination : U32} (from_ : c.pair.localSocket.address = .v4 source.bv)
    (to_ : c.pair.remoteSocket.address = .v4 destination.bv) : Held s r False t.val (connectionPath r nm c) := by
  obtain ⟨_, waits, path⟩ := stood.connection_path_waits4 rest small current put from_ to_
  rw [path]
  exact path_held4 stood rest waits

#print axioms Stood.segments_wait
#print axioms Stood.connection_held4

end StackAccept
