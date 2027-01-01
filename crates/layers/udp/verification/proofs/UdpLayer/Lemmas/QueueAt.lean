import UdpLayer.Lemmas.QueueEntries

/-! # Reading a datagram of a queue

`Queue::at` reads the entry of the datagram with a number of older ones
(`at_view`), `Queue::options` and `Queue::data`
the two parts of an entry's octets (`data_view`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

universe u v

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
  {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}

/-- The entry with `before` older ones, lies at the slot the native code reads. -/
theorem entry_at (v : View refM refP q es met pay) {before : Usize} (h : before.val < es.length) :
    ∃ past slot, q.start + before = ok past ∧ wrap_slot past (Slice.len met) = ok slot ∧
      slot.val = (q.start.val + before.val) % met.length ∧ Slice.index_usize met slot = ok es[before.val] := by
  have := v.len
  have := v.room
  have := v.start
  have := v.fitsM
  have size := slice_len_val met
  obtain ⟨past, hpast, pastVal⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := before) (by omega))
  obtain ⟨slot, hslot, slotVal⟩ := wrap_slot_spec past (Slice.len met) (by omega)
  rw [size, pastVal] at slotVal
  have slotIn : slot.val < met.length := by rw [slotVal]; exact Nat.mod_lt _ (by omega)
  obtain ⟨m, hm, mVal⟩ := ok_of_spec (Slice.index_usize_spec met slot slotIn)
  refine ⟨past, slot, hpast, hslot, slotVal, hm.trans ?_⟩
  have read := v.slots before.val h
  rw [← slotVal, List.getElem?_eq_getElem slotIn, Option.some.injEq] at read
  exact congrArg ok (mVal.trans read)

/-- `at` answers the entry with `before` older ones, or none when there are no
so many. -/
theorem at_view (v : View refM refP q es met pay) (before : Usize) :
    Queue.at refM mutM refP mutP q before = ok es[before.val]? := by
  have len := v.len
  unfold Queue.at
  by_cases here : before.val < es.length
  · obtain ⟨past, slot, hpast, hslot, _, hm⟩ := entry_at refM refP v here
    have inQueue : ¬ before ≥ q.len := by scalar_tac
    simp only [inQueue, ↓reduceIte, v.hmeta, Std.bind_ok, hpast, hslot, hm, List.getElem?_eq_getElem here]
  · have past : before ≥ q.len := by scalar_tac
    simp only [past, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt here)]

/-- `at` answers none only past the datagrams queued. -/
theorem at_none {before : Usize} (run : Queue.at refM mutM refP mutP q before = ok none) : q.len ≤ before := by
  unfold Queue.at at run
  split at run
  · assumption
  · iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run

/-- `at` answers an entry only for a datagram queued. -/
theorem at_some {M : Type u} {P : Type v} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    {q : Queue M P} {before : Usize} {m : Meta} (run : Queue.at refM mutM refP mutP q before = ok (some m)) :
    before.val < q.len.val := by
  unfold Queue.at at run
  split at run
  · cases Library.ok_inj run
  · rename_i inQueue
    exact Nat.lt_of_not_le inQueue

/-- A queued datagram has as many octets as its entry says. -/
theorem octetsOf_length (v : View refM refP q es met pay) {m : Meta} (queued : m ∈ es) :
    (octetsOf pay.val m).length = m.len.val := by
  have inside : m.offset.val + m.len.val ≤ pay.val.length :=
    UdpRing.layout_bounds v.layout (run m) (List.mem_map_of_mem queued)
  rw [octetsOf, List.length_take, List.length_drop]
  omega

/-- The IP options that an entry's octets start with, which `options` reads, and the data behind them, which `data`
reads. -/
theorem data_view (v : View refM refP q es met pay) {m : Meta} (queued : m ∈ es)
    (few : (optionsOf m).val ≤ m.len.val) :
    ∃ front data, Queue.options refM mutM refP mutP q m = ok front ∧ Queue.data refM mutM refP mutP q m = ok data ∧
      front.val = (octetsOf pay.val m).take (optionsOf m).val ∧
      data.val = (octetsOf pay.val m).drop (optionsOf m).val := by
  have inside : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds v.layout (run m) (List.mem_map_of_mem queued)
  obtain ⟨data, reads, value⟩ := data_spec refM mutM refP mutP q pay m v.hpay inside few
  obtain ⟨front, lends, is⟩ := options_spec refM mutM refP mutP q pay m v.hpay inside few
  exact ⟨front, data, lends, reads, is, value⟩

end UdpQueue
