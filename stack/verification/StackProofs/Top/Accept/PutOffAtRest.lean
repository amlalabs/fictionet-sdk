import LinkLayer.Top.OpenLookup
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.PathHeld4
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Wake.PutOffConnection

/-! # What TCP put off, in a stack at rest

Every IPv4 segment that TCP put off, at whatever time it did, waits for the next hop it has at the time of the rest
(`Stood.segments_wait`): no timer of the layers below went since. So a connection over IPv4 that is put off is held, by
the records (`Stood.connection_held4`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip.Host IpLayerTop LinkLayerTop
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

/-- **A connection over IPv4 that is put off**, by the records: the host does not hold its source, or it has no next hop,
or it waits for its hop. -/
theorem Stood.connection_held4 (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t.val)
    (small : t.val < U64.max) {nm : fictionet_interface_streams.tcp.TcpName}
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (current : ConnectionNow codeOffsets s r nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (tcpAtMtu state.sockets.tcp.host m.base.mtu) (tcpNameId nm))
    {source destination : U32} (from_ : c.pair.localSocket.address = .v4 source.bv)
    (to_ : c.pair.remoteSocket.address = .v4 destination.bv)
    (away : Away4 destination) :
    let path := connectionPath r nm c
    NotHeld s r path.source ∨
      IpNow s r (fun st => ¬ ∃ hop, OrderedFirstHopWithStatic (st.hostConfig s.ip) st.routes4 st.routes6 st.q.paths
        t.val path hop) ∨
      WaitsForHop s r t.val path := by
  obtain ⟨_, _, _, named, reads, now_, -, rfl⟩ := current
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  have rel := stood.with_.reached.tcp.1
  obtain ⟨network, tos, local_, remote, octet, waits⟩ :=
    ((TcpTop.PutOffOnly.at_mtu (mtu := m.base.mtu)).mpr (stood.segments_wait rest small)).connection rel put reads now_
  obtain ⟨rfl⟩ : network = .V4 source destination := by
    rw [from_] at local_
    rw [to_] at remote
    cases network <;> simp_all [TcpLayerTop.localAddrOf, TcpLayerTop.remoteAddrOf, UScalar.eq_equiv_bv_eq]
  have service : tos.val = serviceNow r nm := by
    obtain ⟨-, own, row, slot, same, open_, -⟩ := put
    obtain rfl := tcpNameId_inj same
    rw [octet, ← stood.services ⟨own, row.generation⟩ fun over => open_ (over row slot rfl), recordOf,
      stood.with_.records.tcpLog]
  have held := path_held4 stood rest (waits _ _ rfl fun _ => away)
  rw [service] at held
  unfold connectionPath
  rw [from_, to_]
  exact held

#print axioms Stood.segments_wait
#print axioms Stood.connection_held4

end StackAccept
