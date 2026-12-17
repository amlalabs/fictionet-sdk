import StackProofs.Top.Glue.PollNetTraceBootstrapPermissionPull
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressLeft
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressPrepare

/-! # `prepare` and `emit` of a datagram from 0.0.0.0

`prepare` writes nothing. Its answer says that the permission stands. The octets are the
ones of `emit` on the state `prepare` left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- `prepare` asked for an address acquisition SEND: it is the datagram `t`, first on the
chosen row, its permission stands, and `t` is the send accepted as number `id`. What
`emit` then writes is that send's datagram, and `t` alone leaves. -/
theorem UdpCarried.permission_sent {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u ready : Udp UM U P Rows Addr}
    {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : udpPrepare mem u now = ok (some unit, ready)) (acquires : unit.requested.initializing = true) :
    ∃ t id entry, .bootstrap t ∈ next.entries ∧
      BootstrapUdpPrepared mem (publicBootstraps next.entries) u ready unit t ∧
      PublicBootstrapSend accepted t id entry ∧
      ∀ {later : U64} {out wire : Slice U8} {u' : Udp UM U P Rows Addr}, out.length = unit.len.val →
        udpEmit mem ready later out = ok (u', wire) →
        (∃ addrs, SameIp unit.requested.source unit.requested.destination addrs ∧
            UdpHeadEmitted mem ready u' ⟨entry.accepted.srcPort.val, entry.accepted.to_.remote.port.val,
              octs entry.accepted.data⟩ addrs wire) ∧
          BootstrapUdpTable mem n u' (bootstrapUdpPopped t.occ.slot (publicBootstraps next.entries)) ∧
          UdpCarried mem c₀ facts₀ n u' (next.entrySent (.bootstrap t) bootstrapUdpZero wire.val)
            (accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot)) (ended ++ [(id, .sent wire.val)]) none ∧
          (accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot))[id]? = some { entry with queued := none } := by
  obtain ⟨q, tagged, st, aligned⟩ := carried.state
  obtain ⟨table, plain⟩ := st.bootstrap_table storage
  obtain ⟨⟨s1, prepared⟩, taken, table', plain', _⟩ := bootstrapUdp_prepare_some storage table plain run
  rcases taken with ⟨t, is_⟩ | ⟨no, _⟩
  swap
  · rw [acquires] at no; cases no
  have here := mem_publicBootstraps.mp is_.queued
  obtain ⟨id, entry, send⟩ := carried.bootstrap_send here
  refine ⟨t, id, entry, here, is_, send, fun {later out wire u'} size wrote => ?_⟩
  obtain ⟨⟨d, addrs, sameIp, emitted, whose⟩, after, _⟩ :=
    bootstrapUdp_emit (u := u) storage table' plain' prepared.ready size wrote
  rw [is_.chosen] at after
  obtain rfl := whose t is_
  have gone : (accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot))[id]? =
      some { entry with queued := none } := by
    rw [List.getElem?_map, send.read, Option.map_some]
    exact congrArg some (PublicUdpOrdinalEntry.source_head_cleared send.queued is_.head)
  refine ⟨⟨addrs, sameIp, ?_⟩, after, ?_, gone⟩
  · rw [← (source_holds carried.ledger.holds send.read send.queued).2]
    exact emitted
  · obtain ⟨clear, _, _, free, _, _, settled⟩ := st.prepare_front (udpRowsOkOfLawful storage.rows) run
    have asked := settled.body.entry_asked here is_.head prepared.ready is_.chosen
    obtain ⟨⟨addrs', _, emitted'⟩, state⟩ :=
      settled.emit_entry storage here is_.head is_.chosen prepared.ready asked size wrote
    have sends : (next.entrySent (.bootstrap t) bootstrapUdpZero wire.val).log.sends = next.log.sends := by
      simp [PublicSourceHistory.entrySent, PublicSourceHistory.next]; rfl
    have ⟨aligned', size', get⟩ := aligned.source_head_left
      (after := next.entrySent (.bootstrap t) bootstrapUdpZero wire.val) t.occ.slot rfl clear.symm sends
    obtain ⟨some_, datagram⟩ := source_holds carried.ledger.holds send.read send.queued
    have none_ : owing = none := by
      have slot := carried.owes.slot
      rw [prepared.noError] at slot
      cases owing with
      | none => rfl
      | some _ => cases slot
    subst none_
    have ledger := carried.ledger.left (ends := [(id, .sent wire.val)]) send.read some_ gone
      (.ended ⟨addrs', datagram ▸ emitted'.encodes⟩) size'
      (keeps_behind (fun j other e' readJ sourceJ slot pos =>
        (send.unique j other e' readJ sourceJ slot (pos.trans is_.head.symm)).symm) fun j _ => get j)
    have clear' : u'.send_error = none := by rw [emitted'.frame]; exact free
    refine ⟨ledger, ⟨by rw [clear']; rfl, fun _ no => nomatch no⟩, ?_, q, tagged, ?_, aligned'⟩
    · have logged := carried.logged.settled.left t.occ.slot
      have same_ : (next.entrySent (.bootstrap t) bootstrapUdpZero wire.val).log.lookups = next.log.lookups := by
        simp [PublicSourceHistory.entrySent, PublicSourceHistory.next]; rfl
      rw [same_]; exact logged
    · simpa [PublicSourceHistory.entrySent, PublicSourceHistory.next, PublicUdpLog.model,
        List.filterMap_append] using state

/-- The same in a reached state of the public trace. -/
theorem PublicReached.permission_sent {p : PublicProfile} {state : p.State} {model : PublicModel p}
    (reached : PublicReached p state model) {now : U64} {ready : Udp p.UM p.U p.P p.Rows p.Addr}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : udpPrepare p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp now = ok (some unit, ready))
    (acquires : unit.requested.initializing = true) :
    ∃ t id entry, .bootstrap t ∈ model.udp.entries ∧
      BootstrapUdpPrepared p.udp.fictionet_layer_udpmemoryMemoryInst (publicBootstraps model.udp.entries)
        state.sockets.udp.udp ready unit t ∧
      PublicBootstrapSend model.accepted t id entry ∧
      ∀ {later : U64} {out wire : Slice U8} {u' : Udp p.UM p.U p.P p.Rows p.Addr}, out.length = unit.len.val →
        udpEmit p.udp.fictionet_layer_udpmemoryMemoryInst ready later out = ok (u', wire) →
        (∃ addrs, SameIp unit.requested.source unit.requested.destination addrs ∧
            UdpHeadEmitted p.udp.fictionet_layer_udpmemoryMemoryInst ready u' ⟨entry.accepted.srcPort.val,
              entry.accepted.to_.remote.port.val, octs entry.accepted.data⟩ addrs wire) ∧
          BootstrapUdpTable p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpRows u'
            (bootstrapUdpPopped t.occ.slot (publicBootstraps model.udp.entries)) ∧
          UdpCarried p.udp.fictionet_layer_udpmemoryMemoryInst model.base.udpCfg model.base.udpFacts
            model.base.udpRows u' (model.udp.entrySent (.bootstrap t) bootstrapUdpZero wire.val)
            (model.accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot))
            (model.ended ++ [(id, .sent wire.val)]) none ∧
          (model.accepted.map (PublicUdpOrdinalEntry.sourceHeadLeft t.occ.slot))[id]? =
            some { entry with queued := none } := by
  obtain ⟨owing, carried⟩ := reached.udpCarried
  exact carried.permission_sent p.storage.udpLayer run acquires

#print axioms UdpCarried.permission_sent
#print axioms PublicReached.permission_sent

end StackGlue.Poll
