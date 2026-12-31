import UdpLayer.Lemmas.QueueMoves
import UdpLayer.Lemmas.QueueRebase
import UdpLayer.Lemmas.RingPacked

/-! # A queue made ready for the run it is to append

`Queue::wrap_runs` moves every run of a queue that has not wrapped to the end
of the octets (`wrap_view`). `Queue::reserve` calls it when the run it places
goes to the front. `ready_view` says what the queue holds then: the same
entries in the same order, each with its octets, its run further on (`moved`),
and the place found free and untouched. This is the only file that opens
`Queue.wrap_runs`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- What `wrap_runs` leaves on a queue whose active slots hold offsets within
`pay`, with `m0` at `q.start` and `m0.offset ≤ q.tail`: every active entry's
offset increases by `gap = pay.length - q.tail`, and the octets from
`m0.offset` to `q.tail` move `gap` further on. -/
structure WrapRawOut (q : Queue M P) (met : Slice Meta) (pay : Slice U8) (m0 : Meta) (gap : Nat)
    (q' : Queue M P) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  /-- The call. -/
  call : Queue.wrap_runs refM mutM refP mutP q = ok q'
  /-- The octets that were free after the tail. -/
  gap_val : q.tail.val + gap = pay.length
  /-- The entries after. -/
  hmeta : refM.as_ref q'.meta = ok met'
  /-- The octets after. -/
  hpay : refP.as_ref q'.payload = ok pay'
  /-- As many entry slots. -/
  met_len : met'.length = met.length
  /-- The start is unchanged. -/
  start : q'.start = q.start
  /-- The entry count is unchanged. -/
  len : q'.len = q.len
  /-- The tail reaches the end of the octets. -/
  tail : q'.tail.val = pay.length
  /-- The octets from `m0.offset` to the tail are `gap` further on. -/
  octets : UdpRing.MovedFrom gap q.tail.val m0.offset.val pay.val pay'.val
  /-- Every active entry is moved by `gap`. -/
  slots : ∀ j, j < q.len.val → ∀ old ∈ met.val[(q.start.val + j) % met.length]?,
    met'.val[(q.start.val + j) % met.length]? = some (moved gap old)
  /-- When no gap was free after the tail, nothing moved. -/
  unchanged : gap = 0 → met' = met ∧ pay' = pay

/-- `wrap_runs` moves the octets from `m0.offset` to `q.tail` and shifts every
active entry's offset by `pay.length - q.tail`. -/
theorem wrap_runs_raw (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {met : Slice Meta} {pay : Slice U8} {m0 : Meta}
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hent : 0 < met.length) (hlen : q.len.val ≤ met.length) (hst : q.start.val < met.length)
    (htail : q.tail.val ≤ pay.length)
    (hfitP : pay.length + pay.length ≤ Usize.max) (hfitM : met.length + met.length ≤ Usize.max)
    (hfirst_mem : met.val[q.start.val]? = some m0) (hunwrapped : m0.offset.val ≤ q.tail.val)
    (hoffs : ∀ j, j < q.len.val → ∀ m ∈ met.val[(q.start.val + j) % met.length]?, m.offset.val ≤ pay.length) :
    ∃ gap q' met' pay', WrapRawOut refM mutM refP mutP q met pay m0 gap q' met' pay' := by
  have capVal := slice_len_val pay
  have entriesVal := slice_len_val met
  obtain ⟨gap, hgap, gapVal⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len pay) (y := q.tail) (by omega))
  have gapIs : gap.val = pay.length - q.tail.val := by rw [gapVal.1, capVal]
  by_cases none_ : gap = 0#usize
  · have noGap : pay.length = q.tail.val := by
      have : gap.val = 0 := by rw [none_]; rfl
      omega
    refine ⟨0, q, met, pay, ?_, noGap.symm, hm, hp, rfl, rfl, rfl, noGap.symm,
      ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩, fun j _ old hold => by rw [moved_zero]; exact hold,
      fun _ => ⟨rfl, rfl⟩⟩
    unfold Queue.wrap_runs
    simp [hp, hgap, none_]
  have gapPos : 0 < gap.val := by
    rcases Nat.eq_zero_or_pos gap.val with h | h
    · exact absurd (UScalar.eq_of_val_eq h) none_
    · exact h
  have hfirst : Slice.index_usize met q.start = ok m0 := by
    obtain ⟨m, hmi, mVal⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
    rw [List.getElem?_eq_getElem hst, Option.some.injEq] at hfirst_mem
    rw [hmi, mVal]
    exact congrArg ok hfirst_mem
  obtain ⟨t', pay', moving, read', octets⟩ := move_up_spec refM mutM refP mutP hP gapPos hunwrapped hp
    (show q.tail.val + gap.val ≤ pay.length by omega)
  let es : List Meta := (List.range q.len.val).map fun j => met.val[(q.start.val + j) % met.length]'(Nat.mod_lt _ hent)
  have hes : es.length = q.len.val := by simp [es]
  have entry (j : Nat) (hj : j < es.length) : met.val[(q.start.val + j) % met.length]? = some es[j] := by
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hent)]
    simp [es]
  obtain ⟨next, hnext, nextVal⟩ := ok_of_spec (Usize.add_spec (x := m0.offset) (y := gap) (by omega))
  obtain ⟨metas', met', renames, metas, naming⟩ := rebase_spec refM mutM refP mutP hM
    (q := { q with payload := t' }) (first := 0#usize) («from» := m0.offset) («to» := next)
    hm hlen hst hfitM hes (fun j hj _ => entry j hj) (Nat.zero_le _) (fun j hj _ => by
      have := hoffs j (by omega) _ (entry j hj)
      omega)
  obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := q.tail) (y := gap) (by omega))
  refine ⟨gap.val, { q with «meta» := metas', payload := t', tail := last }, met', pay', ?_, by omega,
    metas, read', naming.length, rfl, rfl, by show last.val = _; omega, octets, fun j hj old hold => ?_,
    fun h0 => absurd h0 (Nat.ne_of_gt gapPos)⟩
  · unfold Queue.wrap_runs
    simp only [hp, Std.bind_ok, hgap, none_, ↓reduceIte, hm, hfirst, moving, hnext, renames, hlast]
  · have hje : j < es.length := by omega
    obtain rfl := Option.some.inj ((entry j hje).symm.trans hold)
    rw [naming.after j hje (Nat.zero_le _)]
    exact congrArg (fun o => some (placedAt o es[j])) (by omega)

/-- What `wrap_runs` leaves of a queue `q` that holds `first` and then `rest`
and has not wrapped: the queue `q'` with the same entries, their runs moved
by the octets `gap` that were free after the tail. -/
structure WrapOut (q : Queue M P) (first : Meta) (rest : List Meta) (pay : Slice U8) (gap : Nat)
    (q' : Queue M P) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  /-- The call. -/
  call : Queue.wrap_runs refM mutM refP mutP q = ok q'
  /-- The octets that were free after the tail. -/
  gap_val : q.tail.val + gap = pay.length
  /-- The queue holds the entries moved. -/
  view : View refM refP q' ((first :: rest).map (moved gap)) met' pay'
  /-- The last run ends where the octets do. -/
  tail : q'.tail.val = pay.length
  /-- As many entries fit. -/
  room : ∀ met, refM.as_ref q.meta = ok met → met'.length = met.length
  /-- The octets from the oldest run to the tail are `gap` further on. -/
  octets : UdpRing.MovedFrom gap q.tail.val first.offset.val pay.val pay'.val

/-- `wrap_runs` moves the runs of a queue that has not wrapped to the end. -/
theorem wrap_view (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {first : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q (first :: rest) met pay) (unwrapped : first.offset.val ≤ q.tail.val) :
    ∃ gap q' met' pay', WrapOut refM mutM refP mutP q first rest pay gap q' met' pay' := by
  have bounds := UdpRing.unwrapped_bounds (r := run first) (rest := rest.map run) v.layout unwrapped
  have inside : ∀ e ∈ first :: rest, e.offset.val ≤ q.tail.val := fun e he => by
    have := (bounds (run e) (List.mem_map.2 ⟨e, he, rfl⟩)).2
    simp only [run] at this
    omega
  have within := layout_tail v.layout
  have h0 := v.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt (v.first (by simp))] at h0
  obtain ⟨gap, q', met', pay', out⟩ := wrap_runs_raw refM mutM refP mutP hM hP v.hmeta v.hpay (v.entries (by simp)) v.room (v.first (by simp))
    within v.fitsP v.fitsM h0 unwrapped fun j hj m hm => by
      obtain rfl := Option.some.inj ((v.slots j (by have := v.len; omega)).symm.trans hm)
      exact (inside _ (List.getElem_mem _)).trans within
  have gapVal := out.gap_val
  have twice := v.fitsP
  have size : pay'.length = pay.length := out.octets.length
  have runs : ((first :: rest).map (moved gap)).map run =
      ((first :: rest).map run).map fun x => (x.1 + (pay.length - q.tail.val), x.2) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun e he => ?_
    have := inside e he
    show ((moved gap e).offset.val, e.len.val) = _
    rw [moved_offset (by omega), show gap = pay.length - q.tail.val by omega]
    rfl
  refine ⟨gap, q', met', pay', out.call, gapVal, ?_, out.tail,
    fun met₀ read => by rw [Library.ok_inj (read.symm.trans v.hmeta)]; exact out.met_len, out.octets⟩
  exact {
    hmeta := out.hmeta, hpay := out.hpay,
    len := by rw [List.length_map, out.len]; exact v.len, room := by rw [out.met_len, out.len]; exact v.room,
    start := by rw [out.met_len, out.start]; exact v.start,
    slots := fun j hj => by
      rw [List.length_map] at hj
      rw [out.met_len, out.start, List.getElem_map]
      exact out.slots j (by have := v.len; omega) _ (v.slots j hj),
    layout := by
      rw [size, runs, out.tail]
      exact UdpRing.moved_layout v.layout unwrapped,
    fitsP := by rw [size]; exact v.fitsP, fitsM := by rw [out.met_len]; exact v.fitsM }

/-- The queue `q'` that `reserve` appends to when it found the place `at'`
for `len` octets on `q`, which holds `es`: the runs moved first when the
place is at the front. -/
structure Readied (q : Queue M P) (es : List Meta) (pay : Slice U8) (at' len : Usize) (gap : Nat)
    (q' : Queue M P) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  /-- The step. -/
  call : (if at' < q.tail then Queue.wrap_runs refM mutM refP mutP q else ok q) = ok q'
  /-- The queue holds the same entries, their runs `gap` further on. -/
  view : View refM refP q' (es.map (moved gap)) met' pay'
  /-- The octets are as many. -/
  pay_len : pay'.length = pay.length
  /-- As many entries fit. -/
  room : ∀ met, refM.as_ref q.meta = ok met → met'.length = met.length
  /-- Each entry keeps its octets. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val (moved gap e) = octetsOf pay.val e
  /-- The place found is the place still. -/
  placed : Placement q' len met' pay' at'
  /-- It holds what it held. -/
  untouched : (pay'.val.drop at'.val).take len.val = (pay.val.drop at'.val).take len.val
  /-- The runs are packed if they were. -/
  packed : UdpRing.Packed pay.length (es.map run) → UdpRing.Packed pay.length ((es.map (moved gap)).map run)
  /-- Before a place at the front, the last run ends at the end of the octets. -/
  front : at'.val < q'.tail.val → q'.tail.val = pay.length

/-- A queue is ready for the run it is to append wherever a place was found. -/
theorem ready_view (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {at' len : Usize}
    (v : View refM refP q es met pay) (placed : Placement q len met pay at') :
    ∃ gap q' met' pay', Readied refM mutM refP mutP q es pay at' len gap q' met' pay' := by
  by_cases front : at' < q.tail
  swap
  · exact ⟨0, q, met, pay, by rw [ite_eq_right front], by rw [map_moved_zero]; exact v, rfl,
      fun met₀ read => by rw [Library.ok_inj (read.symm.trans v.hmeta)], fun e _ => by rw [moved_zero], placed, rfl,
      by rw [map_moved_zero]; exact id, fun h => absurd h front⟩
  have front' : at'.val < q.tail.val := front
  cases es with
  | nil =>
    have : q.tail.val = 0 := v.layout
    omega
  | cons first rest =>
    have held : q.len.val ≠ 0 := by have := v.len; simp at this; omega
    have h0 := v.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt (v.first (by simp))] at h0
    have wraps : UdpRing.WrapsToStart pay.length q.tail.val len.val first.offset.val true at'.val := by
      rcases placed.placed_after first held h0 with h | h | h | h
      · exact absurd h.empty (by simp)
      · have := h.at_tail; omega
      · exact h
      · have := h.at_tail; omega
    have atZero := wraps.at_zero
    have small := wraps.before_first
    obtain ⟨gap, q', met', pay', out⟩ := wrap_view refM mutM refP mutP hM hP v wraps.unwrapped
    have gapVal := out.gap_val
    have size : pay'.length = pay.length := out.octets.length
    have twice := v.fitsP
    have bounds := UdpRing.unwrapped_bounds (r := run first) (rest := rest.map run) v.layout wraps.unwrapped
    have inside : ∀ e ∈ first :: rest, first.offset.val ≤ e.offset.val ∧ e.offset.val + e.len.val ≤ q.tail.val :=
      fun e he => bounds (run e) (List.mem_map.2 ⟨e, he, rfl⟩)
    have count : q'.len.val = q.len.val := by
      have a := out.view.len
      have b := v.len
      rw [List.length_map] at a
      omega
    refine ⟨gap, q', met', pay', by rw [ite_eq_left front]; exact out.call, out.view, size, out.room, fun e he => ?_, ?_, ?_,
      fun _ => ?_, fun _ => out.tail⟩
    · have := inside e he
      show (pay'.val.drop (moved gap e).offset.val).take e.len.val = (pay.val.drop e.offset.val).take e.len.val
      rw [moved_offset (by omega)]
      exact out.octets.run this.1 this.2
    · have entries' : met'.length = met.length := out.room met v.hmeta
      refine ⟨by have := placed.fits; omega, by have := placed.room; omega, fun h => absurd (count ▸ h) held,
        fun m _ hm => ?_⟩
      have h1 := out.view.slots 0 (by simp)
      rw [Nat.add_zero, Nat.mod_eq_of_lt (out.view.first (by simp)), hm] at h1
      have isFirst : m = moved gap first := by simpa using h1
      have := (inside first List.mem_cons_self).1
      have low := wraps.unwrapped
      have past := wraps.past_end
      rw [isFirst, moved_offset (by omega), out.tail, size]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega, atZero⟩))
    · rw [atZero, List.drop_zero, List.drop_zero]
      exact out.octets.front (by omega)
    · have layout := out.view.layout
      rw [out.tail, size] at layout
      exact UdpRing.packed_of_end layout

end UdpQueue
