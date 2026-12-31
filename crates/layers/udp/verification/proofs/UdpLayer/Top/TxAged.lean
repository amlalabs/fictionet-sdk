import UdpLayer.Effect.QueuePlace
import UdpLayer.Lemmas.QueueChecked
import UdpLayer.Lemmas.QueueRemove
import UdpLayer.Lemmas.QueueRevoke
import UdpLayer.Lemmas.RingPacked
import UdpLayer.Lemmas.QueueSend
import UdpLayer.Lemmas.QueueSizes
import UdpLayer.Lemmas.Sim.Bind

/-! # A send queue that takes no more datagrams

`UdpTxAged mem q q'`: from `q` to `q'` datagrams may have left the send queue, from any place, and entries may have been
written again, but none was added. The octets no datagram held stay as they were and stay free, so the room `reserve`
gave (`RoomFree`) stays with what was written in it (`RoomFree.aged`). While no datagram leaves, the queue puts the next
one where it did (`UdpTxAged.place`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- No datagram was added from `q` to `q'` (see the module doc). -/
structure UdpTxAged (q q' : Queue M P) : Prop where
  fewer : q'.len.val ≤ q.len.val
  sizes : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst →
    Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst →
    SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q q'
  each : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst →
    Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst →
    ∀ {es met pay}, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay →
    ∃ es' met' pay', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q' es' met' pay' ∧
      (met'.length = met.length ∧ pay'.length = pay.length) ∧
      (∀ k, UdpRing.Free (es.map run) k → UdpRing.Free (es'.map run) k ∧ pay'.val[k]? = pay.val[k]?) ∧
      (q'.len.val = q.len.val → es'.map run = es.map run)

/-- No queued datagram holds any of the `len` octets from `place` on. -/
def RoomFree (q : Queue M P) (place len : Usize) : Prop :=
  ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay ∧
    ∀ k, place.val ≤ k → k < place.val + len.val → UdpRing.Free (es.map run) k

variable {mem} {q q' q'' : Queue M P}

theorem UdpTxAged.refl (q : Queue M P) : UdpTxAged mem q q :=
  ⟨le_refl _, fun _ _ => .refl _, fun _ _ _ _ _ view => ⟨_, _, _, view, ⟨rfl, rfl⟩, fun _ free => ⟨free, rfl⟩, fun _ => rfl⟩⟩

theorem UdpTxAged.trans (first : UdpTxAged mem q q') (second : UdpTxAged mem q' q'') : UdpTxAged mem q q'' where
  fewer := second.fewer.trans first.fewer
  sizes metas payloads := (first.sizes metas payloads).trans (second.sizes metas payloads)
  each metas payloads _ _ _ view := by
    obtain ⟨_, _, _, view, size, holes, runs⟩ := first.each metas payloads view
    obtain ⟨_, _, _, view, size', holes', runs'⟩ := second.each metas payloads view
    refine ⟨_, _, _, view, ⟨size'.1.trans size.1, size'.2.trans size.2⟩, fun k free => ?_, fun same_ => ?_⟩
    · obtain ⟨free, here⟩ := holes k free
      obtain ⟨free, here'⟩ := holes' k free
      exact ⟨free, here'.trans here⟩
    · have := first.fewer
      have := second.fewer
      exact (runs' (by omega)).trans (runs (by omega))

/-- An empty send queue stays empty. -/
theorem UdpTxAged.empty (aged : UdpTxAged mem q q') (empty : q.len = 0#usize) : q'.len = 0#usize :=
  UScalar.eq_of_val_eq (Nat.le_zero.1 (aged.fewer.trans_eq (congrArg UScalar.val empty)))

/-- The entries are written again, each with the run it had. -/
theorem UdpTxAged.rewritten (rest : q' = { q with «meta» := q'.meta })
    (sizes : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst →
      SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q q')
    (each : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst →
      ∀ {es met pay}, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay →
      ∃ es' met', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q' es' met' pay ∧
        met'.length = met.length ∧ es'.map run = es.map run) : UdpTxAged mem q q' where
  fewer := by rw [rest]
  sizes metas _ := sizes metas
  each metas _ _ _ _ view :=
    have ⟨_, _, view, size, runs⟩ := each metas view
    ⟨_, _, _, view, ⟨size, rfl⟩, fun _ free => ⟨runs ▸ free, rfl⟩, fun _ => runs⟩

/-- A datagram, at any place, leaves the queue. -/
theorem UdpTxAged.removed {before : Usize}
    (run : Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q before = ok q') :
    UdpTxAged mem q q' := by
  by_cases here : before.val < q.len.val
  · refine ⟨remove_len _ _ _ _ run, fun metas payloads => remove_sizes metas payloads _ run, fun metas payloads es met pay view => ?_⟩
    obtain ⟨_, es', met', pay', out⟩ := remove_view _ _ _ _ metas payloads view (view.len ▸ here)
    obtain rfl := Library.ok_inj (out.call.symm.trans run)
    refine ⟨es', met', pay', out.view, ⟨out.places, out.size⟩, out.free, fun same_ => ?_⟩
    have length := congrArg List.length out.others
    rw [List.length_map, List.length_eraseIdx, List.length_map, ite_eq_left (view.len ▸ here), ← view.len, ← out.view.len] at length
    omega
  · obtain rfl := Library.ok_inj ((remove_past _ _ _ _ (Nat.le_of_not_lt here)).symm.trans run)
    exact .refl _

private theorem oldest_read {es : List Meta} {met : Slice Meta} {pay : Slice U8} {first : Meta}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q (first :: es) met pay) :
    Slice.index_usize met q.start = ok first := by
  have slot := view.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt (view.first (by simp))] at slot
  obtain ⟨_, read, is⟩ := Library.ok_of_spec (Slice.index_usize_spec met q.start (view.first (by simp)))
  rw [read, is]
  rw [List.getElem?_eq_getElem (view.first (by simp))] at slot
  exact congrArg ok (Option.some.inj slot)

/-- **While no datagram leaves,** the queue puts the next one where it did. -/
theorem UdpTxAged.place (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (aged : UdpTxAged mem q q') (same_ : q'.len = q.len) (reads : ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay) (len : Usize) :
    Queue.place mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q' len =
      Queue.place mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q len := by
  obtain ⟨es, met, pay, view⟩ := reads
  obtain ⟨es', met', pay', view', ⟨places, size⟩, -, runs⟩ := aged.each metas payloads view
  replace runs := runs (congrArg _ same_)
  have tail : q'.tail = q.tail := UScalar.eq_of_val_eq (by
    rw [← UdpRing.layout_lastEnd view'.layout, runs, UdpRing.layout_lastEnd view.layout])
  have places : Slice.len met' = Slice.len met := UScalar.eq_of_val_eq (by simpa only [slice_len_val] using places)
  have size : Slice.len pay' = Slice.len pay := UScalar.eq_of_val_eq (by simpa only [slice_len_val] using size)
  obtain ⟨_, found, _⟩ := place_view _ mem.coreconvertAsMutSelf_MetaSliceMetaInst _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst
    view len
  rw [found]
  refine queue_place_of_run (.mk (.mk view'.hpay view'.hmeta) ?_)
  cases queue_place_to_run found with
  | mk views body =>
    cases views with
    | mk pay_ref meta_ref =>
      obtain rfl := Library.ok_inj (view.hpay.symm.trans pay_ref)
      obtain rfl := Library.ok_inj (view.hmeta.symm.trans meta_ref)
      cases body with
      | full full => exact .full (by rw [same_, places, full])
      | empty_fits not_full empty fits => exact .empty_fits (by rwa [same_, places]) (by rw [same_, empty]) (by rwa [size])
      | empty_full not_full empty over => exact .empty_full (by rwa [same_, places]) (by rw [same_, empty]) (by rwa [size])
      | nonempty not_full not_empty first decision =>
        cases es with
        | nil => exact absurd (UScalar.eq_of_val_eq (by simpa using view.len)) not_empty
        | cons old es =>
          cases es' with
          | nil => cases runs
          | cons new es' =>
            obtain rfl := Library.ok_inj ((oldest_read view).symm.trans first)
            have offset : new.offset = old.offset := UScalar.eq_of_val_eq (congrArg Prod.fst (List.cons.inj runs).1)
            exact .nonempty (by rwa [same_, places]) (by rwa [same_]) (oldest_read view') (by rwa [size, tail, offset])

/-- The room `place` finds is free. -/
theorem RoomFree.of_place {es : List Meta} {met : Slice Meta} {pay : Slice U8} {place len : Usize}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay)
    (found : Queue.place mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q len = ok (some place)) :
    RoomFree mem q place len := by
  obtain ⟨_, again, placed⟩ := place_view _ mem.coreconvertAsMutSelf_MetaSliceMetaInst _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst
    view len
  obtain rfl := Library.ok_inj (again.symm.trans found)
  have apart := (UdpRing.place_layout view.layout (at' := place.val) (len := len.val) (by
    cases es with
    | nil => exact placed.placed_empty (by simpa using view.len)
    | cons first es =>
      have slot := view.slots 0 (by simp)
      rw [Nat.add_zero, Nat.mod_eq_of_lt (view.first (by simp))] at slot
      exact placed.placed_after first (by have := view.len; simp at this; omega) slot)).1
  exact ⟨es, met, pay, view, fun k low high x held => (apart x held).imp (by simp only; omega) (by simp only; omega)⟩

/-- The octets of a free room stay free, with what they hold, while no datagram is added. -/
theorem RoomFree.aged (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {place len : Usize} (room : RoomFree mem q place len) (aged : UdpTxAged mem q q') {octets : Slice U8}
    (read : mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref q.payload = ok octets) :
    RoomFree mem q' place len ∧ ∃ octets', mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref q'.payload = ok octets' ∧
      octets'.length = octets.length ∧
      (octets'.val.drop place.val).take len.val = (octets.val.drop place.val).take len.val := by
  obtain ⟨_, _, _, view, free⟩ := room
  obtain rfl := Library.ok_inj (view.hpay.symm.trans read)
  obtain ⟨es', _, pay', view', ⟨-, size⟩, holes, -⟩ := aged.each metas payloads view
  refine ⟨⟨_, _, _, view', fun k low high => (holes k (free k low high)).1⟩, pay', view'.hpay, size, List.ext_getElem? fun k => ?_⟩
  by_cases inside : k < len.val
  · rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside, List.getElem?_drop, List.getElem?_drop]
    exact (holes _ (free _ (by omega) (by omega))).2
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

end UdpLayerTop
