import StackProofs.Top.Glue.PollNetTraceBootstrapPermissionSend
import StackProofs.Top.Glue.PollPublicPollJoinUdpEmit

/-! # The history goes on by the datagram from 0.0.0.0 that was sent

`emit` after a `prepare` that asked for an address acquisition SEND: UDP's log goes on by that
SEND's selection and its octets, and one number ends, the one of that SEND. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem UdpCarried.permission_goes_on {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u ready : Udp UM U P Rows Addr}
    {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
    {owing : Option Nat} (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : udpPrepare mem u now = ok (some unit, ready)) (acquires : unit.requested.initializing = true)
    (payload : unit.requested.payload.val = unit.len.val) :
    ∃ t id entry, .bootstrap t ∈ next.entries ∧
      BootstrapUdpPrepared mem (publicBootstraps next.entries) u ready unit t ∧
      PublicBootstrapSend accepted t id entry ∧
      ∀ {later : U64} {out wire : Slice U8} {u' : Udp UM U P Rows Addr}, out.length = unit.len.val →
        udpEmit mem ready later out = ok (u', wire) →
        (∃ addrs, SameIp unit.requested.source unit.requested.destination addrs ∧
          UdpHeadEmitted mem ready u' ⟨entry.accepted.srcPort.val, entry.accepted.to_.remote.port.val,
            octs entry.accepted.data⟩ addrs wire) ∧
        ∃ after log accepted', after.ordinary = next.ordinary ∧ after.log = next.log ++ log ∧ log.sends = [] ∧
          PublicUdpCrossing next.log.sends log [.down (.unit unit.requested wire.val)] ∧
          UdpEndsRead accepted' [(id, .sent wire.val)] [.down (.unit unit.requested wire.val)] ∧
          UdpCarried mem c₀ facts₀ n u' after accepted' (ended ++ [(id, .sent wire.val)]) none ∧
          accepted'[id]? = some { entry with queued := none } ∧
          UdpLedgerKept accepted accepted' ∧ log.model = [] := by
  obtain ⟨t, id, entry, here, is_, send, writes⟩ := carried.permission_sent storage run acquires
  refine ⟨t, id, entry, here, is_, send, fun {later out wire u'} size wrote => ?_⟩
  obtain ⟨⟨addrs, sameIp, emitted⟩, _, left, gone⟩ := writes size wrote
  obtain ⟨q, tagged, st, _⟩ := carried.state
  obtain ⟨table, plain⟩ := st.bootstrap_table storage
  obtain ⟨⟨s1, prepared⟩, _⟩ := bootstrapUdp_prepare_some storage table plain run
  obtain ⟨_, _, _, _, _, _, settled⟩ := st.prepare_front (udpRowsOkOfLawful storage.rows) run
  have asked := settled.body.entry_asked here is_.head prepared.ready is_.chosen
  refine ⟨⟨addrs, sameIp, emitted⟩, next.entrySent (.bootstrap t) bootstrapUdpZero wire.val, _, _,
    by simp [PublicSourceHistory.entrySent, PublicSourceHistory.next], rfl, rfl, ?_, ?_, left, gone,
    .of_head_left (List.length_map _) gone (fun _ _ => List.getElem?_map ..) send.read fun _ =>
      is_.head ▸ PublicUdpOrdinalEntry.place_source send.queued, rfl⟩
  · have selected := (PublicUdpCrossing.nil (old := next.log.sends)).inside
      (event := .source ((PublicSourceEntry.bootstrap t).selectEvent bootstrapUdpZero)) ⟨rfl, rfl, rfl⟩
    exact selected.wrote ((PublicSourceEntry.bootstrap t).emit_wrote ready wire.val) (asked.asks prepared.ready)
      (by rw [payload, ← size]; exact udp_emit_length wrote)
  · exact .cons ⟨_, gone, .sent ((PublicSourceEntry.bootstrap t).asked_send send.sends asked prepared.ready)
      sameIp emitted.encodes⟩ .nil

#print axioms UdpCarried.permission_goes_on

end StackGlue.Poll
