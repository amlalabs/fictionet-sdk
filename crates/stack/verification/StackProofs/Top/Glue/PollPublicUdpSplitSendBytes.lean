import StackProofs.Lemmas.StackStorageSliceVec
import UdpLayer.Top.SendQueue

/-! # The octets of a UDP datagram sent in two calls, and its place in the queue

`send_room` gives the caller a run of the send queue's octets. The queue does not
count the run until `send_written` appends an entry for it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {M P : Type}

/-- The octets of storage from `place` on, `len` of them. -/
def udpRunAt (octets : List U8) (place len : Nat) : List U8 := (octets.drop place).take len

/-- `after` is `before` with `written` at `place`: the entries, their count and the
tail are the same, and so is every octet outside the run. -/
structure UdpRoomFilled (refP : core.convert.AsRef P (Slice U8)) (before after : Queue M P) (place : Usize)
    (written : Slice U8) : Prop where
  queue : after = { before with payload := after.payload }
  bytes : ∃ old new : Slice U8, refP.as_ref before.payload = ok old ∧ refP.as_ref after.payload = ok new ∧
    place.val + written.length ≤ old.length ∧ new.val = old.val.setSlice! place.val written.val

/-- `after` is `before` with the entry `m` put behind the datagrams it holds, `es`
(now `waited`), and the run of `m` has the octets that lay there. -/
structure UdpQueueAppended (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (before after : Queue M P) (m : Meta) : Prop where
  view : ∀ {es : List Meta} {met : Slice Meta} {pay : Slice U8}, UdpQueue.View refM refP before es met pay →
    ∃ waited met' pay', UdpQueue.View refM refP after (waited ++ [m]) met' pay' ∧ pay'.length = pay.length ∧
      waited.map (UdpLayerTop.waitingOf pay'.val) = es.map (UdpLayerTop.waitingOf pay.val) ∧
      UdpQueue.octetsOf pay'.val m = UdpQueue.octetsOf pay.val m ∧ met'.length = met.length ∧
      (UdpRing.Packed pay.length (es.map UdpQueue.run) →
        UdpRing.Packed pay.length ((waited ++ [m]).map UdpQueue.run))

/-- The run holds what the caller left there. -/
theorem UdpRoomFilled.inside {refP : core.convert.AsRef P (Slice U8)} {before after : Queue M P} {place : Usize}
    {written new : Slice U8} (filled : UdpRoomFilled refP before after place written)
    (read : refP.as_ref after.payload = ok new) :
    place.val + written.length ≤ new.length ∧ udpRunAt new.val place.val written.length = written.val := by
  obtain ⟨old, new', _, hn, fits, bytes⟩ := filled.bytes
  obtain rfl := Library.ok_inj (read.symm.trans hn)
  refine ⟨by simp only [Slice.length, bytes, List.length_setSlice!]; exact fits, ?_⟩
  unfold udpRunAt
  rw [bytes]
  exact UdpQueue.setSlice_reads _ _ _ fits

/-- Every octet outside the run is as it was. -/
theorem UdpRoomFilled.outside {refP : core.convert.AsRef P (Slice U8)} {before after : Queue M P} {place : Usize}
    {written old new : Slice U8} (filled : UdpRoomFilled refP before after place written)
    (readOld : refP.as_ref before.payload = ok old) (readNew : refP.as_ref after.payload = ok new) :
    new.length = old.length ∧
      ∀ i, i < place.val ∨ place.val + written.length ≤ i → new.val[i]? = old.val[i]? := by
  obtain ⟨old', new', ho, hn, fits, bytes⟩ := filled.bytes
  obtain rfl := Library.ok_inj (readOld.symm.trans ho)
  obtain rfl := Library.ok_inj (readNew.symm.trans hn)
  refine ⟨by simp only [Slice.length, bytes, List.length_setSlice!], fun i hi => ?_⟩
  simp only [Slice.length] at fits hi
  have room : (old.val.take place.val).length = place.val := by simp; omega
  rw [bytes, UdpLayerRfc.setSlice_eq _ _ _ fits, List.append_assoc]
  rcases hi with lt | ge
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt lt]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), List.getElem?_drop, room]
    congr 1
    omega

/-- The place `Queue.place` found on a queue that holds `es`. -/
theorem udpPlace_placement {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)} {q : Queue M P}
    {len place : Usize} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : UdpQueue.View refM refP q es met pay)
    (found : Queue.place refM mutM refP mutP q len = ok (some place)) :
    UdpLayerRfc.Placement q len met pay place := by
  have first : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length := by
    intro h0
    refine ⟨view.start, fun m' hm' => ?_⟩
    have hne : 0 < es.length := by have := view.len; omega
    have h0' := view.slots 0 hne
    rw [Nat.add_zero, Nat.mod_eq_of_lt view.start, Option.mem_def] at *
    rw [hm', Option.some.injEq] at h0'
    have := UdpRing.layout_bounds view.layout (UdpQueue.run es[0]) (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    subst h0'; simp only [UdpQueue.run] at this; omega
  obtain ⟨o, hplace, placed⟩ := UdpLayerRfc.place_spec refM mutM refP mutP q len met pay view.hmeta view.hpay
    view.room first (UdpQueue.layout_tail view.layout)
  obtain rfl := Library.ok_inj (hplace.symm.trans found)
  exact placed

/-- The run it found shares no octet with the ones `es` hold, and may follow them. -/
theorem udpPlace_layout {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)} {q : Queue M P}
    {len place : Usize} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : UdpQueue.View refM refP q es met pay)
    (found : Queue.place refM mutM refP mutP q len = ok (some place)) :
    (∀ r ∈ es.map UdpQueue.run, UdpRing.Disjoint (place.val, len.val) r) ∧
      UdpRing.Layout pay.length (place.val + len.val) (es.map UdpQueue.run ++ [(place.val, len.val)]) := by
  have placed := udpPlace_placement view found
  apply UdpRing.place_layout view.layout
  cases es with
  | nil => exact placed.placed_empty (by have := view.len; simpa using this)
  | cons e rest =>
    have h0 := view.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt view.start] at h0
    exact placed.placed_after e (by have := view.len; simp at this; omega) h0

/-- On a queue that holds `es`, a run `Queue.place` found shares no octet with any
entry: filling it keeps every queued datagram. -/
theorem UdpRoomFilled.keeps {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {before after : Queue M P} {place len : Usize} {written : Slice U8} {es : List Meta} {met : Slice Meta}
    {pay : Slice U8} (filled : UdpRoomFilled refP before after place written) (length : written.length = len.val)
    (view : UdpQueue.View refM refP before es met pay)
    (found : Queue.place refM mutM refP mutP before len = ok (some place)) :
    ∃ pay', UdpQueue.View refM refP after es met pay' ∧
      ∀ e ∈ es, UdpQueue.octetsOf pay'.val e = UdpQueue.octetsOf pay.val e := by
  obtain ⟨old, new, ho, hn, fits, bytes⟩ := filled.bytes
  obtain rfl := Library.ok_inj (view.hpay.symm.trans ho)
  have size : new.length = pay.length := by simp only [Slice.length, bytes, List.length_setSlice!]
  obtain ⟨apart, _⟩ := udpPlace_layout view found
  refine ⟨new, ?_, fun e he => ?_⟩
  · rw [filled.queue]
    exact ⟨view.hmeta, hn, view.entries, view.len, view.room, view.start, view.slots,
      by rw [size]; exact view.layout, by rw [size]; exact view.fitsP, view.fitsM⟩
  · unfold UdpQueue.octetsOf
    rw [bytes]
    exact UdpQueue.setSlice_keeps _ _ _ _ _ fits
      (by have := apart _ (List.mem_map.2 ⟨e, he, rfl⟩); rw [← length] at this; exact this)

/-- Filling a run changes no answer of `Queue.place`. -/
theorem UdpRoomFilled.place {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {before after : Queue M P} {place : Usize} {written : Slice U8}
    (filled : UdpRoomFilled refP before after place written) (len : Usize) :
    Queue.place refM mutM refP mutP after len = Queue.place refM mutM refP mutP before len := by
  obtain ⟨old, new, ho, hn, _, bytes⟩ := filled.bytes
  have size : Slice.len new = Slice.len old := by
    apply UScalar.eq_of_val_eq
    rw [UdpLayerRfc.slice_len_val, UdpLayerRfc.slice_len_val]
    show new.val.length = old.val.length
    rw [bytes, List.length_setSlice!]
  rw [filled.queue]
  unfold Queue.place
  simp only [ho, hn, Std.bind_ok, size]

/-- `reserve` returns wherever `Queue.place` found a run on a queue that holds `es`. -/
theorem udpQueue_reserve_of_view {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} (metas : SliceLawful refM mutM) (payload : SliceLawful refP mutP)
    {q : Queue M P} {len place : Usize}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (view : UdpQueue.View refM refP q es met pay)
    (found : Queue.place refM mutM refP mutP q len = ok (some place)) (loc rem : addresses.Address) (port : U16)
    (entry : Entry) :
    ∃ after, Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (some place, after) := by
  obtain ⟨taken, after, call, _⟩ := UdpLayerTop.reserve_joins refM mutM refP mutP (UdpLayerRfc.Lawful.of_chain metas)
    (UdpLayerRfc.Lawful.of_chain payload) view loc rem port entry len
  obtain rfl := UdpLayerTop.reserve_place _ _ _ _ found call
  exact ⟨after, call⟩

/-- The entry `reserve` appends. -/
theorem udpQueue_reserve_appended {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} (metas : SliceLawful refM mutM) (payload : SliceLawful refP mutP)
    {before after : Queue M P} {loc rem : addresses.Address} {port : U16} {entry : Entry} {len place : Usize}
    (ran : Queue.reserve refM mutM refP mutP before loc rem port entry len = ok (some place, after)) :
    UdpQueueAppended refM refP before after (UdpBuild.queueMeta loc rem port place len entry) := by
  refine ⟨fun view => ?_⟩
  obtain ⟨_, _, call, _, places, joined⟩ := UdpLayerTop.reserve_joins refM mutM refP mutP (UdpLayerRfc.Lawful.of_chain metas)
    (UdpLayerRfc.Lawful.of_chain payload) view loc rem port entry len
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (call.symm.trans ran))
  obtain ⟨waited, met', pay', queued⟩ := joined place rfl
  obtain ⟨_, read, many⟩ := places _ view.hmeta
  obtain rfl := Library.ok_inj (queued.view.hmeta.symm.trans read)
  exact ⟨waited, met', pay', queued.view, queued.pay_len, queued.older, queued.newest, many, queued.packed⟩

/-- Appending an entry whose octets are already in its run is the same as `push` of
those octets. Where storage written back as it was is the same storage, as it is for
owned and borrowed memory, the queues are equal. -/
theorem udpQueue_push_of_reserve {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} (metas : SliceLawful refM mutM) (payload : SliceLawful refP mutP)
    (keeps : SliceKeeps mutP) {before after : Queue M P} {es : List Meta} {met : Slice Meta}
    {loc rem : addresses.Address} {port : U16} {entry : Entry} {place : Usize} {data pay : Slice U8}
    (view : UdpQueue.View refM refP before es met pay)
    (ran : Queue.reserve refM mutM refP mutP before loc rem port entry (Slice.len data) = ok (some place, after))
    (there : udpRunAt pay.val place.val data.length = data.val) :
    Queue.push refM mutM refP mutP before loc rem port entry data = ok (true, after) := by
  obtain ⟨_, _, mutable, push⟩ := UdpLayerTop.push_of_reserve refM mutM refP mutP (UdpLayerRfc.Lawful.of_chain metas)
    (UdpLayerRfc.Lawful.of_chain payload) view ran there
  rw [keeps _ _ _ mutable] at push
  exact push

end StackGlue.Poll
