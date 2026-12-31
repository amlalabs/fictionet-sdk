import UdpLayer.Top.DatagramWaits
import RfcFormUdp.ResolutionForm
import UdpLayer.Lemmas.Sim.SendWaiting
import UdpLayer.Lemmas.QueueSend
import UdpLayer.Lemmas.QueueWait
import UdpLayer.Lemmas.Sim.Bind

/-! # What the datagrams of a send queue wait for

A queued entry keeps the neighbour lookup its datagram waits for; the RFC
reading keeps a resolution with each pending packet. `SocketWaits` matches the
two, datagram by datagram. A failed entry forgets its token; the packet keeps
it until the report slot takes the result. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Udp.Host (PendingSend SendResolution)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The datagrams of the send queue `tx` wait for what `packets`, one for each
in the same order, record. -/
def SocketWaits (tx : Queue M P) (packets : List PendingSend) : Prop :=
  ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx es met pay ∧
    List.Forall₂ EntryResolution (es.map Meta.wait_v6) (packets.map PendingSend.resolution)

variable {mem}

/-- A queue with no send waits for nothing. -/
theorem SocketWaits.none_ {c : Cfg} {tx : Queue M P} (empty : ∃ es met pay, TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst c tx [] es met pay) : SocketWaits mem tx [] := by
  obtain ⟨_, met, pay, view, sends⟩ := empty
  cases sends
  exact ⟨[], met, pay, view, .nil⟩

/-- The match, on the entries a view of the queue names. -/
theorem SocketWaits.entries {tx : Queue M P} {packets : List PendingSend} (h : SocketWaits mem tx packets)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx es met pay) :
    List.Forall₂ EntryResolution (es.map Meta.wait_v6) (packets.map PendingSend.resolution) := by
  obtain ⟨_, _, _, v', matched⟩ := h
  obtain ⟨rfl, _, _⟩ := view_det v v'
  exact matched

/-- The packet of the datagram at a place. -/
theorem SocketWaits.packet {tx : Queue M P} {packets : List PendingSend} (h : SocketWaits mem tx packets)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx es met pay)
    {place : Nat} (here : place < es.length) :
    ∃ packet, packets[place]? = some packet ∧ EntryResolution es[place].wait_v6 packet.resolution := by
  have matched := h.entries v
  have there : place < packets.length := by
    have len := matched.length_eq
    rw [List.length_map, List.length_map] at len
    exact len ▸ here
  exact ⟨packets[place], List.getElem?_eq_getElem there, by
    simpa using matched.get (i := place) (by simpa using here) (by simpa using there)⟩

/-- With no failed entry no packet records a failure. -/
theorem SocketWaits.clean {tx : Queue M P} {packets : List PendingSend} (h : SocketWaits mem tx packets)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx es met pay)
    (not_failed : ∀ m ∈ es, m.wait_v6 ≠ .Failed) : ∀ packet ∈ packets, packet.resolution.isFailed = false := by
  intro packet queued
  obtain ⟨place, there, rfl⟩ := List.getElem_of_mem queued
  have len := (h.entries v).length_eq
  rw [List.length_map, List.length_map] at len
  obtain ⟨packet, is, matched⟩ := h.packet v (len ▸ there)
  obtain rfl := Option.some.inj ((List.getElem?_eq_getElem there).symm.trans is)
  exact matched.clean (not_failed _ (List.getElem_mem _))

/-- A queue whose datagrams wait for the same lookups. -/
theorem SocketWaits.congr {tx tx' : Queue M P} {packets packets' : List PendingSend} (h : SocketWaits mem tx packets)
    (waits : ∀ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx es met pay →
      ∃ es' met' pay', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx' es' met' pay' ∧
        es'.map Meta.wait_v6 = es.map Meta.wait_v6)
    (same_ : packets'.map PendingSend.resolution = packets.map PendingSend.resolution) :
    SocketWaits mem tx' packets' := by
  obtain ⟨es, met, pay, v, matched⟩ := h
  obtain ⟨es', met', pay', v', keeps⟩ := waits es met pay v
  exact ⟨es', met', pay', v', by rw [keeps, same_]; exact matched⟩

/-- A datagram taken out takes its packet with it. -/
theorem SocketWaits.removed {tx tx' : Queue M P} {packets : List PendingSend} (h : SocketWaits mem tx packets)
    {es es' : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {before : Usize}
    (v : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx es met pay)
    (out : RemoveOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx es met pay before tx' es' met' pay') :
    SocketWaits mem tx' (packets.eraseIdx before.val) := by
  have waits := congrArg (List.map UdpLayerTop.Waiting.wait_v6) out.others
  rw [← List.eraseIdx_map, List.map_map, List.map_map] at waits
  exact ⟨es', met', pay', out.view, by
    rw [show es'.map Meta.wait_v6 = (es.map Meta.wait_v6).eraseIdx before.val from waits, ← List.eraseIdx_map]
    exact UdpLayerTop.forall₂_eraseIdx (h.entries v) _⟩

/-- A datagram queued waits for nothing. -/
theorem SocketWaits.queued {tx tx' : Queue M P} {packets : List PendingSend} (h : SocketWaits mem tx packets)
    {es : List Meta} {met met' : Slice Meta} {pay pay' data : Slice U8} {loc rem : fictionet_core.addresses.Address}
    {port : U16} {entry : Entry} {at_ : Usize} {gap : Nat}
    (v : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx es met pay)
    (pushed : PushTxQueued mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst es tx'
      loc rem port entry data pay at_ gap met' pay')
    {packet : PendingSend} (fresh : packet.resolution = .ready) : SocketWaits mem tx' (packets ++ [packet]) := by
  refine ⟨_, met', pay', pushed.view, ?_⟩
  rw [List.map_append, List.map_append, List.map_map]
  exact List.rel_append (h.entries v) (.cons (fresh ▸ .ready) .nil)

/-- The datagram with `before` older ones waits for the lookup `token`. -/
theorem SocketWaits.wait (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {tx tx' : Queue M P} {packets : List PendingSend} (h : SocketWaits mem tx packets) {before : Usize} {token : U128}
    (run : Queue.set_wait mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx before (.Resolving token) = ok tx') :
    SocketWaits mem tx' (packets.modify before.val fun p => { p with resolution := .waiting token.val }) := by
  obtain ⟨es, met, pay, v, matched⟩ := h
  obtain ⟨_, met', run', _, v'⟩ := set_wait_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM v before (.Resolving token)
  obtain rfl := Library.ok_inj (run'.symm.trans run)
  refine ⟨_, met', pay, v', ?_⟩
  rw [List.forall₂_iff_get] at matched ⊢
  refine ⟨by simpa using matched.1, fun k inside there => ?_⟩
  have one := matched.2 k (by simpa using inside) (by simpa using there)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_mapIdx, List.getElem_modify] at one ⊢
  by_cases this_ : k = before.val
  · subst this_
    simpa [waitingFor] using EntryResolution.waiting token
  · simpa [this_, Ne.symm this_] using one

/-- A lookup's failure marks the datagrams that wait for it. -/
theorem SocketWaits.failed (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {tx tx' : Queue M P} {packets : List PendingSend} (h : SocketWaits mem tx packets) {token : U128}
    (run : Queue.fail_v6 mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx token = ok tx') :
    SocketWaits mem tx' (Udp.Host.recordResolutionFailure token.val packets) := by
  obtain ⟨es, met, pay, v, matched⟩ := h
  obtain ⟨_, met', run', _, v'⟩ := fail_v6_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM v token
  obtain rfl := Library.ok_inj (run'.symm.trans run)
  refine ⟨_, met', pay, v', ?_⟩
  simp only [Udp.Host.recordResolutionFailure, List.map_map, List.forall₂_map_left_iff,
    List.forall₂_map_right_iff] at matched ⊢
  exact matched.imp fun _ _ one => one.record_failure token

end UdpLayerSim
