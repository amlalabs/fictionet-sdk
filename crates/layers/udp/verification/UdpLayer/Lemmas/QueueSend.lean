import UdpLayer.Lemmas.QueueWrap
import UdpLayer.Effect.QueueReserve

/-! # A datagram to send, appended to its queue

* `append_view`: an entry put behind the ones a queue holds, its run in a
  place found for it;
* `reserve_view`: `reserve` appends one entry whose run is left as it was,
  or, when `place` finds no room, changes nothing;
* `push_tx_view`: `push` does the same and fills the run.

Every other entry stays, in the same order and with its octets. Its run may
lie further on (`moved`): the queue moves its runs to the end of the octets
when it wraps. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- `place` on a queue that holds `es`. -/
theorem place_view {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) (len : Usize) :
    ∃ o, Queue.place refM mutM refP mutP q len = ok o ∧
      match o with
      | none => es ≠ [] ∨ pay.length < len.val
      | some at' => Placement q len met pay at' := by
  have first : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length := by
    intro h0
    refine ⟨v.start, fun m' hm' => ?_⟩
    have hne : 0 < es.length := by have := v.len; omega
    have h0' := v.slots 0 hne
    rw [Nat.add_zero, Nat.mod_eq_of_lt v.start, Option.mem_def] at *
    rw [hm', Option.some.injEq] at h0'
    have := UdpRing.layout_bounds v.layout (run es[0]) (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    subst h0'; simp only [run] at this; omega
  obtain ⟨o, found, placed⟩ := place_spec refM mutM refP mutP q len met pay v.hmeta v.hpay v.room first
    (layout_tail v.layout)
  refine ⟨o, found, ?_⟩
  cases o with
  | some at' => exact placed
  | none =>
    rcases placed with held | empty | long
    · left; intro he; subst he; have := v.len; exact held (by simpa using this)
    · have := v.entries; omega
    · exact Or.inr long

/-- A place found is where `Placed` says, for the runs the queue holds. -/
theorem placed_run {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {at' len : Usize}
    (v : View refM refP q es met pay) (placed : Placement q len met pay at') :
    UdpRing.Placed pay.length q.tail.val len.val (((es.map run).head?.map Prod.fst).getD 0) (!(es.map run).isEmpty) at'.val := by
  have held := v.len
  cases es with
  | nil => exact placed.placed_empty (by simpa using held)
  | cons e rest =>
    have h0 := v.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt v.start] at h0
    exact placed.placed_after e (by simp at held; omega) h0

/-- The run in a place found shares no octet with the ones a queue holds, and
may follow them. -/
theorem placed_layout {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {at' len : Usize}
    (v : View refM refP q es met pay) (placed : Placement q len met pay at') :
    (∀ e ∈ es, UdpRing.Disjoint (at'.val, len.val) (run e)) ∧
      UdpRing.Layout pay.length (at'.val + len.val) (es.map run ++ [(at'.val, len.val)]) := by
  have both := UdpRing.place_layout v.layout (placed_run refM refP v placed)
  exact ⟨fun e he => both.1 (run e) (List.mem_map.2 ⟨e, he, rfl⟩), both.2⟩

/-- An entry put behind the ones of a queue, its run in a place found for it. -/
theorem append_view (hM : Lawful refM mutM) {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    {at' len : Usize} (v : View refM refP q es met pay) (placed : Placement q len met pay at') (m : Meta) :
    ∃ next q' met', at' + len = ok next ∧ UdpEffect.QueuePushCommit refM mutM q at' len next m q' ∧
      q'.payload = q.payload ∧ met'.length = met.length ∧
      View refM refP q' (es ++ [{ m with offset := at', len := len }]) met' pay := by
  have fits := placed.fits
  have free := placed.room
  have held := v.len
  have twice := v.fitsP
  have twice' := v.fitsM
  have start := v.start
  have entriesVal := slice_len_val met
  obtain ⟨back, hmut, keep⟩ := lawful_of hM v.hmeta
  obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := q.len) (by omega))
  obtain ⟨slot, hslot, slotVal⟩ := wrap_slot_spec last (Slice.len met) (by rw [entriesVal]; exact v.entries)
  rw [entriesVal, lastVal, held] at slotVal
  have inside : slot.val < met.length := by rw [slotVal]; exact Nat.mod_lt _ v.entries
  obtain ⟨met', hwritten, written⟩ := ok_of_spec (Slice.update_spec met slot { m with offset := at', len := len } inside)
  have size : met'.length = met.length := by
    show met'.val.length = met.val.length
    rw [written, Slice.set_val_eq, List.length_set]
  obtain ⟨count, hcount, countVal⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize)
    (by show q.len.val + 1 ≤ Usize.max; omega))
  have countVal' : count.val = es.length + 1 := by rw [countVal, held]; rfl
  obtain ⟨next, hnext, nextVal⟩ := ok_of_spec (Usize.add_spec (x := at') (y := len) (by omega))
  have layout := (placed_layout refM refP v placed).2
  refine ⟨next, _, met', hnext, .mk (.mk v.hmeta hlast (UdpEffect.wrap_slot_to_run hslot)) (.mk hmut hwritten hcount),
    rfl, size, {
      hmeta := keep met' size, hpay := v.hpay, entries := by rw [size]; exact v.entries,
      len := by rw [List.length_append]; exact countVal', room := by rw [size]; show count.val ≤ _; omega,
      start := by rw [size]; exact start, slots := fun k hk => ?_,
      layout := by rw [List.map_append]; show UdpRing.Layout _ next.val _; rw [nextVal]; exact layout,
      fitsP := twice, fitsM := by rw [size]; exact twice' }⟩
  rw [size, written, Slice.set_val_eq]
  simp only [List.length_append, List.length_singleton] at hk
  by_cases new : k = es.length
  · subst new
    rw [← slotVal, List.getElem?_set_self inside]
    simp
  · have old : k < es.length := by omega
    rw [List.getElem?_set_ne (by rw [slotVal]; exact fun e => mod_ne old (by omega) e.symm), v.slots k old,
      List.getElem_append_left old]

/-- What `reserve` leaves when it appends an entry with its run at `at'`:
the queue holds the entries `es`, their runs `gap` octets further on, then
that one. Every entry has its octets, and the new run what lay there. -/
structure ReserveQueued (es : List Meta) (q' : Queue M P) (loc rem : fictionet_core.addresses.Address)
    (port : U16) (entry : Entry) (len : Usize) (pay : Slice U8) (at' : Usize) (gap : Nat) (met' : Slice Meta)
    (pay' : Slice U8) : Prop where
  /-- The octets are as many. -/
  pay_len : pay'.length = pay.length
  /-- The new run lies inside them. -/
  fits : at'.val + len.val ≤ pay.length
  /-- The queue holds `es` then the new entry. -/
  view : View refM refP q' (es.map (moved gap) ++ [UdpBuild.queueMeta loc rem port at' len entry]) met' pay'
  /-- Every other entry's octets are as they were. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val (moved gap e) = octetsOf pay.val e
  /-- The new run shares no octet with theirs. -/
  apart : ∀ e ∈ es, UdpRing.Disjoint (at'.val, len.val) (run (moved gap e))
  /-- The new run holds what lay there. -/
  untouched : (pay'.val.drop at'.val).take len.val = (pay.val.drop at'.val).take len.val
  /-- The runs are packed if they were. -/
  packed : UdpRing.Packed pay.length (es.map run) → UdpRing.Packed pay.length
    ((es.map (moved gap) ++ [UdpBuild.queueMeta loc rem port at' len entry]).map run)

/-- What `reserve` answers on a queue holding `es`: a place and the entry
appended (`ReserveQueued`), or no place and nothing changed, only when the
queue holds an entry or `len` octets are more than it has. -/
structure ReserveOut (q : Queue M P) (es : List Meta) (pay : Slice U8)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize)
    (place : Option Usize) (q' : Queue M P) : Prop where
  /-- The call. -/
  call : Queue.reserve refM mutM refP mutP q loc rem port entry len = ok (place, q')
  /-- Refused, nothing changed. -/
  full : place = none → q' = q ∧ (es ≠ [] ∨ pay.length < len.val)
  /-- The places for entries are as many. -/
  places : ∀ met, refM.as_ref q.meta = ok met → ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length
  /-- Appended. -/
  queued : ∀ at', place = some at' → ∃ gap met' pay',
    ReserveQueued refM refP es q' loc rem port entry len pay at' gap met' pay'

/-- `reserve` appends one entry whose run is left as it was, or, when `place`
finds no room, changes nothing. -/
theorem reserve_view (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (len : Usize) :
    ∃ place q', ReserveOut refM mutM refP mutP q es pay loc rem port entry len place q' := by
  obtain ⟨o, found, placed⟩ := place_view refM mutM refP mutP v len
  cases o with
  | none =>
    exact ⟨none, q, UdpEffect.queue_reserve_effect.2 (.full found), fun _ => ⟨rfl, placed⟩,
      fun met read => ⟨met, read, rfl⟩, fun _ h => by cases h⟩
  | some at' =>
    obtain ⟨gap, ready, met₁, pay₁, r⟩ := ready_view refM mutM refP mutP hM hP v placed
    obtain ⟨next, q', met', hnext, commit, payload, places, view⟩ := append_view refM mutM refP hM r.view r.placed
      (UdpBuild.queueMeta loc rem port at' len entry)
    refine ⟨some at', q', {
      call := UdpEffect.queue_reserve_effect.2 (.placed found r.call hnext commit)
      full := by intro h; cases h
      places := fun met read => ⟨met', view.hmeta, places.trans (r.met_len met read)⟩
      queued := ?_ }⟩
    intro other eq
    obtain rfl := Option.some.inj eq
    refine ⟨gap, met', pay₁, r.pay_len, placed.fits, view, r.keeps,
      fun e he => (placed_layout refM refP r.view r.placed).1 _ (List.mem_map.2 ⟨e, he, rfl⟩), r.untouched,
      fun packed => ?_⟩
    have layout := r.view.layout
    have found := placed_run refM refP r.view r.placed
    rw [r.pay_len] at layout found
    rw [List.map_append]
    exact UdpRing.packed_place layout (r.packed packed) found r.front

/-- What `push` leaves when it appends the send of `data` with its run at
`at'`: the queue holds the entries `es`, their runs `gap` octets further on,
then that one. Every other entry has its octets, and the new run holds
`data`. -/
structure PushTxQueued (es : List Meta) (q' : Queue M P) (loc rem : fictionet_core.addresses.Address)
    (port : U16) (entry : Entry) (data pay : Slice U8) (at' : Usize) (gap : Nat) (met' : Slice Meta)
    (pay' : Slice U8) : Prop where
  /-- The octets are as many. -/
  pay_len : pay'.length = pay.length
  /-- The queue holds `es` then the new entry. -/
  view : View refM refP q'
    (es.map (moved gap) ++ [UdpBuild.queueMeta loc rem port at' (Slice.len data) entry]) met' pay'
  /-- Every other entry's octets are as they were. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val (moved gap e) = octetsOf pay.val e
  /-- The new run holds `data`. -/
  reads : octetsOf pay'.val (UdpBuild.queueMeta loc rem port at' (Slice.len data) entry) = data.val
  /-- The runs are packed if they were. -/
  packed : UdpRing.Packed pay.length (es.map run) → UdpRing.Packed pay.length
    ((es.map (moved gap) ++ [UdpBuild.queueMeta loc rem port at' (Slice.len data) entry]).map run)

/-- What `push` answers on a queue holding `es`: appended (`true`,
`PushTxQueued`), or nothing changed (`false`), only when the queue holds an
entry or `data` does not fit its octets. -/
structure PushTxOut (q : Queue M P) (es : List Meta) (pay : Slice U8)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (data : Slice U8)
    (b : Bool) (q' : Queue M P) : Prop where
  /-- The call. -/
  call : Queue.push refM mutM refP mutP q loc rem port entry data = ok (b, q')
  /-- Refused, nothing changed. -/
  full : b = false → q' = q ∧ (es ≠ [] ∨ pay.length < data.length)
  /-- The places for entries are as many. -/
  places : ∀ met, refM.as_ref q.meta = ok met → ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length
  /-- Appended. -/
  queued : b = true → ∃ (at' : Usize) (gap : Nat) (met' : Slice Meta) (pay' : Slice U8),
    PushTxQueued refM refP es q' loc rem port entry data pay at' gap met' pay'

/-- `push` appends one entry holding `data`, or, when `place` finds no room,
changes nothing. -/
theorem push_tx_view (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (data : Slice U8) :
    ∃ b q', PushTxOut refM mutM refP mutP q es pay loc rem port entry data b q' := by
  have dataVal := slice_len_val data
  obtain ⟨place, q₁, out⟩ := reserve_view refM mutM refP mutP hM hP v loc rem port entry (Slice.len data)
  cases place with
  | none =>
    obtain ⟨rfl, why⟩ := out.full rfl
    refine ⟨false, q₁, ?_, fun _ => ⟨rfl, by rw [← dataVal]; exact why⟩, out.places,
      fun h => (by cases h)⟩
    unfold Queue.push
    simp only [out.call, Std.bind_ok, uncurry_apply_pair]
  | some at' =>
    obtain ⟨gap, met', pay₁, r⟩ := out.queued at' rfl
    have fits := r.fits
    have size := r.pay_len
    have view := r.view
    have twice := view.fitsP
    obtain ⟨back, hmut, keep⟩ := lawful_of hP view.hpay
    obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := at') (y := Slice.len data) (by omega))
    obtain ⟨window, put_, hwindow, shape⟩ := range_mut_spec
      ({ start := at', «end» := last } : core.ops.range.Range Usize) pay₁
      (by show at'.val ≤ last.val; omega) (by show last.val ≤ pay₁.length; omega)
    obtain ⟨copied, hcopied, isData⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 window data (by rw [shape.length]; show last.val - at'.val = _; omega))
    subst isData
    have value : (put_ copied).val = pay₁.val.setSlice! at'.val copied.val := by
      rw [shape.write, Slice.setSlice!_val]
    have size' : (put_ copied).length = pay₁.length := by
      show (put_ copied).val.length = pay₁.val.length
      rw [value, List.length_setSlice!]
    have inside : at'.val + copied.val.length ≤ pay₁.val.length := by
      simp only [Slice.length] at dataVal size fits ⊢; omega
    refine ⟨true, { q₁ with payload := back (put_ copied) }, ?_, fun h => (by cases h), out.places, fun _ =>
      ⟨at', gap, met', put_ copied, by omega,
        { view with hpay := keep _ size', layout := by rw [size']; exact view.layout,
                    fitsP := by rw [size']; exact twice },
        fun e he => ?_, ?_, r.packed⟩⟩
    · unfold Queue.push
      simp only [out.call, Std.bind_ok, uncurry_apply_pair, hmut, hlast,
        Slice.index_mut_SliceIndexRangeUsizeSliceInst, hwindow, hcopied]
    · rw [← r.keeps e he]
      unfold octetsOf
      rw [value]
      exact setSlice_keeps _ _ _ _ _ inside (by have := r.apart e he; rw [dataVal] at this; exact this)
    · unfold octetsOf
      rw [value]
      show ((pay₁.val.setSlice! at'.val copied.val).drop at'.val).take (Slice.len copied).val = _
      rw [dataVal]
      exact setSlice_reads _ _ _ inside

end UdpQueue
