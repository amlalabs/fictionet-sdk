import StackProofs.Lemmas.StackStorageSliceVec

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

/-- `after` is `before` with the entry `m` put behind the ones it holds. The octets
are not touched. -/
structure UdpQueueAppended (refM : core.convert.AsRef M (Slice Meta)) (before after : Queue M P) (m : Meta) :
    Prop where
  queue : after = { before with «meta» := after.meta, len := after.len, tail := after.tail }
  len : after.len.val = before.len.val + 1
  tail : after.tail.val = m.offset.val + m.len.val
  entries : ∃ old new : Slice Meta, refM.as_ref before.meta = ok old ∧ refM.as_ref after.meta = ok new ∧
    0 < old.length ∧ new.val = old.val.set ((before.start.val + before.len.val) % old.length) m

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
  have small : len.val ≤ pay.length := by
    have size := UdpLayerRfc.slice_len_val pay
    unfold Queue.place at found
    simp only [view.hpay, view.hmeta, Std.bind_ok] at found
    split at found
    · cases Library.ok_inj found
    · split at found
      · split at found
        · rename_i le; have : len.val ≤ (Slice.len pay).val := le; omega
        · cases Library.ok_inj found
      · rename_i notEmpty
        have h0 : q.len.val ≠ 0 := fun e => notEmpty (UScalar.eq_of_val_eq (by simpa using e))
        obtain ⟨inside, below⟩ := first h0
        obtain ⟨m, hm, found⟩ := Library.bind_ok_inv found
        obtain ⟨m', hm', isM⟩ := Library.ok_of_spec (Slice.index_usize_spec met q.start inside)
        obtain rfl := Library.ok_inj (hm'.symm.trans hm)
        have le := below m' (by rw [isM]; simp [List.getElem?_eq_getElem (show q.start.val < met.val.length from inside)])
        split at found
        all_goals
          obtain ⟨i, hi, found⟩ := Library.bind_ok_inv found
          have sum := Library.add_val hi
          repeat' split at found
        all_goals first
          | (cases Library.ok_inj found; done)
          | (rename_i c; have : i.val ≤ (Slice.len pay).val := c; omega)
          | (rename_i c; have : len.val < m'.offset.val := c; omega)
          | (rename_i c; have : i.val < m'.offset.val := c; omega)
  obtain ⟨o, hplace, placed⟩ := UdpLayerRfc.place_spec refM mutM refP mutP q len met pay view.hmeta view.hpay
    view.room first (UdpQueue.layout_tail view.layout) (by have := view.fitsP; omega)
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
    {mutP : core.convert.AsMut P (Slice U8)} (metas : SliceLawful refM mutM) {q : Queue M P} {len place : Usize}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (view : UdpQueue.View refM refP q es met pay)
    (found : Queue.place refM mutM refP mutP q len = ok (some place)) (loc rem : addresses.Address) (port : U16)
    (entry : Entry) :
    ∃ after, Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (some place, after) := by
  have placed := udpPlace_placement view found
  have room := placed.room
  have fits := placed.fits
  have start := view.start
  have m2 := view.fitsM
  have p2 := view.fitsP
  obtain ⟨old, back, read, mutable, _⟩ := metas q.meta
  obtain rfl := Library.ok_inj (view.hmeta.symm.trans read)
  obtain ⟨i, hi, _⟩ := Library.ok_of_spec (Usize.add_spec (x := q.start) (y := q.len) (by omega))
  obtain ⟨slot, hslot, valSlot⟩ := UdpLayerRfc.wrap_slot_spec i (Slice.len met)
    (by rw [UdpLayerRfc.slice_len_val]; exact view.entries)
  have inside : slot.val < met.length := by
    rw [valSlot, UdpLayerRfc.slice_len_val]; exact Nat.mod_lt _ view.entries
  obtain ⟨new, hnew, _⟩ := Library.ok_of_spec (Slice.update_spec met slot
    ({ «local» := loc, remote := rem, port := port, offset := place, len := len, entry := entry } : Meta) inside)
  obtain ⟨count, hcount, _⟩ := Library.ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize)
    (by show q.len.val + 1 ≤ Usize.max; omega))
  obtain ⟨tail, htail, _⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := len) (by omega))
  unfold Queue.reserve
  simp only [found, Std.bind_ok, view.hmeta, hi, hslot, mutable, uncurry_apply_pair, hnew, hcount, htail]
  exact ⟨_, rfl⟩

/-- The entry `reserve` appends. -/
theorem udpQueue_reserve_appended {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} (metas : SliceLawful refM mutM) {before after : Queue M P}
    {loc rem : addresses.Address} {port : U16} {entry : Entry} {len place : Usize}
    (ran : Queue.reserve refM mutM refP mutP before loc rem port entry len = ok (some place, after)) :
    UdpQueueAppended refM before after (UdpBuild.queueMeta loc rem port place len entry) := by
  unfold Queue.reserve at ran
  obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | none => cases (Prod.mk.inj (Library.ok_inj ran)).1
  | some found =>
    obtain ⟨old, back, readOld, mutable, keep⟩ := metas before.meta
    obtain ⟨s, hs, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj (readOld.symm.trans hs)
    obtain ⟨i, hi, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨slot, hslot, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨s1, back1⟩, hm, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mutable.symm.trans hm))
    obtain ⟨new, hupdate, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨count, hcount, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨tail, htail, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    obtain rfl := Option.some.inj h1
    have inside : slot.val < old.length := by
      by_contra past
      unfold Slice.update at hupdate
      have none_ : old.val[slot.val]? = none := List.getElem?_eq_none_iff.2 (Nat.le_of_not_lt past)
      rw [none_] at hupdate
      simp at hupdate
    obtain ⟨new', hnew, valNew⟩ := Library.ok_of_spec (Slice.update_spec old slot
      (UdpBuild.queueMeta loc rem port found len entry) inside)
    obtain rfl := Library.ok_inj (hnew.symm.trans hupdate)
    have positive : 0 < old.length := by omega
    obtain ⟨slot', hslot', valSlot⟩ := UdpLayerRfc.wrap_slot_spec i (Slice.len old)
      (by rw [UdpLayerRfc.slice_len_val]; exact positive)
    obtain rfl := Library.ok_inj (hslot'.symm.trans hslot)
    rw [UdpLayerRfc.slice_len_val, Library.add_val hi] at valSlot
    have written : new'.val = old.val.set slot'.val (UdpBuild.queueMeta loc rem port found len entry) := by
      rw [valNew, Slice.set_val_eq]
    exact ⟨rfl, Library.add_val hcount, Library.add_val htail, old, new', readOld,
      keep new' (by simp only [Slice.length, written, List.length_set]), positive, by rw [written, valSlot]⟩

/-- Appending an entry whose octets are already in its run is the same as `push` of
those octets. Where storage written back as it was is the same storage, as it is for
owned and borrowed memory, the queues are equal. -/
theorem udpQueue_push_of_reserve {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} (payload : SliceLawful refP mutP) {before after : Queue M P}
    {loc rem : addresses.Address} {port : U16} {entry : Entry} {place : Usize} {data pay : Slice U8}
    (ran : Queue.reserve refM mutM refP mutP before loc rem port entry (Slice.len data) = ok (some place, after))
    (read : refP.as_ref before.payload = ok pay) (fits : place.val + data.length ≤ pay.length)
    (there : udpRunAt pay.val place.val data.length = data.val) :
    ∃ pushed, Queue.push refM mutM refP mutP before loc rem port entry data = ok (true, pushed) ∧
      pushed = { after with payload := pushed.payload } ∧ refP.as_ref pushed.payload = ok pay ∧
      (SliceKeeps mutP → pushed = after) := by
  obtain ⟨pay0, back, hread, hmut, keep⟩ := payload before.payload
  obtain rfl := Library.ok_inj (read.symm.trans hread)
  have same_ : after.payload = before.payload := by
    unfold Queue.reserve at ran
    obtain ⟨found, _, ran⟩ := Library.bind_ok_inv ran
    cases found with
    | none => cases (Prod.mk.inj (Library.ok_inj ran)).1
    | some found =>
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      rfl
  have len : (Slice.len data).val = data.length := UdpLayerRfc.slice_len_val data
  obtain ⟨last, hlast, valLast⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := Slice.len data)
    (by have := pay.property; scalar_tac))
  obtain ⟨window, put_, hwindow, shape⟩ := UdpLayerRfc.range_mut_spec
    ({ start := place, «end» := last } : core.ops.range.Range Usize) pay
    (by show place.val ≤ last.val; omega) (by show last.val ≤ pay.length; omega)
  have windowLen : window.length = data.length := by rw [shape.length]; show last.val - place.val = _; omega
  obtain ⟨copied, hcopied, isData⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 window data windowLen)
  have unchanged : put_ data = pay := by
    apply Slice.ext
    rw [shape.write, Slice.setSlice!_val]
    have fits' : place.val + data.val.length ≤ pay.val.length := fits
    show pay.val.setSlice! place.val data.val = pay.val
    rw [UdpLayerRfc.setSlice_eq _ _ _ fits']
    have there' : (pay.val.drop place.val).take data.val.length = data.val := there
    conv_rhs => rw [← List.take_append_drop place.val pay.val,
      ← List.take_append_drop data.val.length (pay.val.drop place.val), there', List.drop_drop]
    rw [List.append_assoc]
  refine ⟨{ after with payload := back pay }, ?_, rfl, keep pay rfl, fun same => ?_⟩
  · unfold Queue.push
    simp only [ran, Std.bind_ok, uncurry_apply_pair, same_, hmut, hlast]
    rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hwindow]
    simp only [Std.bind_ok, uncurry_apply_pair, hcopied, isData, unchanged]
  · rw [same _ _ _ hmut, ← same_]

/-- The queue that held `es` holds `es ++ [m]`: the new entry is last. No octet of
storage changes. -/
theorem UdpQueueAppended.view {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)}
    {before after : Queue M P} {m : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (appended : UdpQueueAppended refM before after m) (view : UdpQueue.View refM refP before es met pay)
    (found : Queue.place refM mutM refP mutP before m.len = ok (some m.offset)) :
    ∃ met', UdpQueue.View refM refP after (es ++ [m]) met' pay := by
  obtain ⟨old, new, ho, hn, positive, written⟩ := appended.entries
  obtain rfl := Library.ok_inj (view.hmeta.symm.trans ho)
  obtain ⟨_, layout⟩ := udpPlace_layout view found
  have size : new.length = met.length := by simp only [Slice.length, written, List.length_set]
  have free := (udpPlace_placement view found).room
  have held := view.len
  rw [appended.queue]
  refine ⟨new, hn, view.hpay, by rw [size]; exact positive, by rw [List.length_append]; simp [appended.len, held],
    by rw [size, appended.len]; omega, by rw [size]; exact view.start, fun k hk => ?_, ?_, view.fitsP,
    by rw [size]; exact view.fitsM⟩
  · simp only [List.length_append, List.length_singleton] at hk
    rw [size, written, held]
    by_cases last : k = es.length
    · subst last
      rw [List.getElem?_set_self (Nat.mod_lt _ positive)]
      simp
    · have lt : k < es.length := by omega
      rw [List.getElem?_set_ne (fun e => UdpQueue.mod_ne lt (by omega) e.symm), view.slots k lt,
        List.getElem_append_left lt]
  · show UdpRing.Layout pay.length after.tail.val ((es ++ [m]).map UdpQueue.run)
    rw [appended.tail, List.map_append]
    exact layout

end StackGlue.Poll
