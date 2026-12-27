import UdpLayer.Lemmas.RingPacked
import UdpLayer.Lemmas.RingMoved

/-! # A queue made ready for the run it is to append

`Queue::wrap_runs` moves every run of a queue that has not wrapped to the end
of the octets (`wrap_view`). `Queue::reserve` calls it when the run it places
goes to the front. `ready_view` says what the queue holds then: the same
entries in the same order, each with its octets, its run further on (`moved`),
and the place found free and untouched. This is the only file that opens
`Queue.wrap_runs` and `Queue.move_octets`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- The entry `m`, its run `gap` octets further on. -/
def moved (gap : Nat) (m : Meta) : Meta :=
  { m with offset := ⟨BitVec.ofNat _ (m.offset.val + gap)⟩ }

theorem moved_offset {gap : Nat} {m : Meta} (fits : m.offset.val + gap ≤ Usize.max) :
    (moved gap m).offset.val = m.offset.val + gap := by
  show (BitVec.ofNat UScalarTy.Usize.numBits (m.offset.val + gap)).toNat = _
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  omega

@[simp] theorem moved_zero (m : Meta) : moved 0 m = m := by
  have h : (moved 0 m).offset = m.offset :=
    UScalar.eq_of_val_eq (moved_offset (by have := m.offset.hmax; scalar_tac))
  show { m with offset := (moved 0 m).offset } = m
  rw [h]

@[simp] theorem map_moved_zero (es : List Meta) : es.map (moved 0) = es := by
  rw [show moved 0 = id from funext moved_zero, List.map_id]

/-- `move_octets` from where the octets from `«end»` on have moved: the rest,
down to `head`, moves too. -/
theorem move_octets_loop_spec (hP : Lawful refP mutP) (gap head : Usize) (tail : Nat) (was : List U8)
    (some_ : 0 < gap.val) (room : tail + gap.val ≤ was.length) :
    ∀ (k : Nat) («end» : Usize) (t : P) (now : Slice U8), «end».val - head.val = k →
      head.val ≤ «end».val → «end».val ≤ tail → refP.as_ref t = ok now →
      UdpRing.MovedFrom gap.val tail «end».val was now.val →
      ∃ t' now', Queue.move_octets_loop mutP t gap head «end» = ok t' ∧ refP.as_ref t' = ok now' ∧
        UdpRing.MovedFrom gap.val tail head.val was now'.val := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro last t now hk lo hi read part
  rw [Queue.move_octets_loop]
  by_cases more : last > head
  · have more' : head.val < last.val := more
    have size : now.length = was.length := part.length
    obtain ⟨left, hleft, leftVal⟩ := ok_of_spec (Usize.sub_spec (x := last) (y := head) (by omega))
    obtain ⟨n, hn, nPos, nGap, nLeft⟩ : ∃ n : Usize, (if left < gap then ok left else ok gap) = ok n ∧
        0 < n.val ∧ n.val ≤ gap.val ∧ n.val ≤ last.val - head.val := by
      by_cases small : left < gap
      · have : left.val < gap.val := small
        exact ⟨left, by rw [ite_eq_left small], by omega, by omega, by omega⟩
      · have : ¬ left.val < gap.val := small
        exact ⟨gap, by rw [ite_eq_right small], by omega, by omega, by omega⟩
    obtain ⟨back, hmut, keep⟩ := lawful_of hP read
    obtain ⟨⟨⟨front, rest⟩, join⟩, hsplit, cut⟩ := ok_of_spec (core.slice.Slice.split_at_mut.spec now last (by omega))
    simp only [WP.uncurry'_pair] at cut
    obtain ⟨frontLen, restLen, frontVal, restVal, joined⟩ := cut
    obtain ⟨i, hi', iVal⟩ := ok_of_spec (Usize.sub_spec (x := gap) (y := n) (by omega))
    obtain ⟨window, put_, hwindow, shape⟩ := range_mut_spec
      ({ start := i, «end» := gap } : core.ops.range.Range Usize) rest
      (by show i.val ≤ gap.val; omega) (by show gap.val ≤ rest.length; omega)
    obtain ⟨i1, hi1, i1Val⟩ := ok_of_spec (Usize.sub_spec (x := last) (y := n) (by omega))
    obtain ⟨piece, hpiece, pieceVal, pieceLen⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        ({ start := i1 } : core.ops.range.RangeFrom Usize) front (by show i1.val ≤ front.length; omega))
    have windowLen : window.length = gap.val - i.val := shape.length
    obtain ⟨copied, hcopied, isPiece⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 window piece (by rw [windowLen, pieceLen]; show _ = front.length - i1.val; omega))
    subst isPiece
    have restNow : (put_ copied).length = now.length - last.val := by
      show (put_ copied).val.length = _
      rw [shape.write, Slice.setSlice!_val, List.length_setSlice!]
      exact restLen
    obtain ⟨newVal, newLen⟩ := joined front (put_ copied) frontLen restNow
    have pieceIs : copied.val = (now.val.drop (last.val - n.val)).take n.val := by
      rw [pieceVal, frontVal, List.drop_take]
      show List.take (last.val - i1.val) (List.drop i1.val now.val) = _
      rw [i1Val.1]
      congr 1
      omega
    have value : (join (front, put_ copied)).val =
        now.val.take (last.val - n.val + gap.val) ++ (now.val.drop (last.val - n.val)).take n.val ++
          now.val.drop (last.val + gap.val) := by
      have copiedLen : copied.val.length = n.val := by
        have := pieceLen
        simp only [Slice.length] at this frontLen
        rw [this, frontLen]
        show last.val - i1.val = n.val
        omega
      rw [newVal, shape.write, Slice.setSlice!_val, setSlice_eq _ _ _ (by
          simp only [Slice.length] at restLen
          rw [copiedLen, restLen]
          simp only [Slice.length] at size
          show i.val + n.val ≤ _
          omega), copiedLen, frontVal, restVal, pieceIs, List.drop_drop]
      show now.val.take last.val ++ ((now.val.drop last.val).take i.val ++ _ ++ now.val.drop (last.val + (i.val + n.val))) = _
      rw [show last.val - n.val + gap.val = last.val + i.val by omega, List.take_add,
        show last.val + (i.val + n.val) = last.val + gap.val by omega]
      simp only [List.append_assoc]
    have part' : UdpRing.MovedFrom gap.val tail i1.val was (join (front, put_ copied)).val := by
      rw [value, i1Val.1]
      exact part.step (by omega) (by omega)
    obtain ⟨t', now', run, read', all⟩ := ih (i1.val - head.val) (by omega) i1 (back (join (front, put_ copied))) _
      rfl (by omega) (by omega) (keep _ newLen) part'
    refine ⟨t', now', ?_, read', all⟩
    simp only [more, ↓reduceIte, hleft, Std.bind_ok, hn, hmut, uncurry_apply_pair, hsplit, hi',
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hwindow, hi1, core.slice.index.Slice.index, hpiece, hcopied]
    exact run
  · have done : last.val = head.val := by
      have : ¬ head.val < last.val := more
      omega
    refine ⟨t, now, by simp only [more, ↓reduceIte], read, by rw [← done]; exact part⟩

/-- What the loop of `wrap_runs` leaves from entry `seen` on: as many entries,
the slots before `seen` as they were, each queued entry from `seen` on moved. -/
structure WrapLoopOut (gap start len entries : Usize) (es : List Meta) (seen : Usize)
    (t : M) (met : Slice Meta) (t' : M) (met' : Slice Meta) : Prop where
  /-- The call. -/
  call : Queue.wrap_runs_loop refM mutM t start len gap entries seen = ok t'
  /-- The entries written. -/
  metas : refM.as_ref t' = ok met'
  /-- As many entries. -/
  length : met'.length = met.length
  /-- The slots before `seen` keep what they hold. -/
  before : ∀ j, j < seen.val → met'.val[(start.val + j) % entries.val]? =
    met.val[(start.val + j) % entries.val]?
  /-- Each queued entry from `seen` on is moved. -/
  after : ∀ j (hj : j < es.length), seen.val ≤ j →
    met'.val[(start.val + j) % entries.val]? = some (moved gap.val es[j])

/-- The loop of `wrap_runs`: from entry `seen` on, each queued entry's run is
named `gap` further on. -/
theorem wrap_loop_spec (hM : Lawful refM mutM) (gap start len entries : Usize)
    (hent : 0 < entries.val) (hlen : len.val ≤ entries.val) (hst : start.val < entries.val)
    (hfit : entries.val + entries.val ≤ Usize.max) (es : List Meta) (hes : es.length = len.val)
    (inside : ∀ e ∈ es, e.offset.val + gap.val ≤ Usize.max) :
    ∀ (k : Nat) (seen : Usize) (t : M) (met : Slice Meta), len.val - seen.val = k →
      seen.val ≤ len.val → refM.as_ref t = ok met → met.length = entries.val →
      (∀ j (hj : j < es.length), seen.val ≤ j →
        met.val[(start.val + j) % entries.val]? = some es[j]) →
      ∃ t' met', WrapLoopOut refM mutM gap start len entries es seen t met t' met' := by
  intro k
  induction k with
  | zero =>
    intro seen t met hk hle hm hml _
    refine ⟨t, met, {
      call := ?_, metas := hm, length := rfl, before := fun _ _ => rfl,
      after := fun j hj hj' => by omega }⟩
    rw [Queue.wrap_runs_loop]
    have : ¬ seen < len := by scalar_tac
    simp [this]
  | succ k ih =>
    intro seen t met hk hle hm hml hslots
    have hlt : seen.val < len.val := by omega
    have hc : seen < len := by scalar_tac
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := start) (y := seen) (by scalar_tac))
    obtain ⟨slot, hslot, hslotv⟩ := wrap_slot_spec i2 entries hent
    have hslotlt : slot.val < met.length := by
      rw [hslotv, hml]; exact Nat.mod_lt _ hent
    have hsl : slot.val = (start.val + seen.val) % entries.val := by rw [hslotv, hi2v]
    have hseen : seen.val < es.length := by omega
    have hmeq : met.val[slot.val]'hslotlt = es[seen.val] := by
      have := hslots seen.val hseen (le_refl _)
      rw [← hsl, List.getElem?_eq_getElem hslotlt, Option.some.injEq] at this
      exact this
    obtain ⟨m, hmi, hmv⟩ := ok_of_spec (Slice.index_usize_spec met slot hslotlt)
    have hm_es : m = es[seen.val] := by rw [hmv, ← hmeq]
    have fits : m.offset.val + gap.val ≤ Usize.max := inside m (hm_es ▸ List.getElem_mem hseen)
    obtain ⟨offset, hoffset, offsetVal⟩ := ok_of_spec (Usize.add_spec (x := m.offset) (y := gap) fits)
    have isMoved : { m with offset := offset } = moved gap.val m := by
      show { m with offset := offset } = { m with offset := (moved gap.val m).offset }
      rw [UScalar.eq_of_val_eq (offsetVal.trans (moved_offset fits).symm)]
    obtain ⟨seen1, hseen1, hseen1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize)
      (by scalar_tac))
    have hseen1' : seen1.val = seen.val + 1 := by rw [hseen1v]; rfl
    have hother : ∀ j, j < es.length → j ≠ seen.val →
        (start.val + j) % entries.val ≠ slot.val := by
      intro j hj hne
      rw [hsl]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact mod_ne h (by omega)
      · exact fun e => mod_ne h (by omega) e.symm
    obtain ⟨back, hmut, hback⟩ := lawful_of hM hm
    set s2 := met.set slot (moved gap.val m) with hs2
    have hs2l : s2.length = met.length := by rw [hs2]; simp
    obtain ⟨t', met', hih⟩ := ih seen1 (back s2) s2 (by omega) (by omega) (hback s2 hs2l) (by rw [hs2l, hml])
      (fun j hj hj' => by
        rw [hs2, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm (hother j hj (by omega)))]
        exact hslots j hj (by omega))
    refine ⟨t', met', {
      call := ?_, metas := hih.metas, length := by rw [hih.length, hs2l],
      before := fun j hj => ?_, after := fun j hj hj' => ?_ }⟩
    · rw [Queue.wrap_runs_loop]
      simp [hc, hi2, hslot, hm, hmi, hoffset, hmut, hseen1, Slice.index_mut_usize, isMoved]
      exact hih.call
    · rw [hih.before j (by omega), hs2, Slice.set_val_eq,
        List.getElem?_set_ne (Ne.symm (hother j (by omega) (by omega)))]
    · by_cases hjs : j = seen.val
      · subst hjs
        rw [hih.before seen.val (by omega), hs2, Slice.set_val_eq, ← hsl,
          List.getElem?_set_self (by simpa using hslotlt), ← hm_es]
      · exact hih.after j hj (by omega)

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
  have capVal := slice_len_val pay
  have entriesVal := slice_len_val met
  have within := layout_tail v.layout
  have twice := v.fitsP
  have bounds := UdpRing.unwrapped_bounds (r := run first) (rest := rest.map run) v.layout unwrapped
  obtain ⟨gap, hgap, gapVal⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len pay) (y := q.tail) (by omega))
  have gapIs : gap.val = pay.length - q.tail.val := by rw [gapVal.1, capVal]
  by_cases none_ : gap = 0#usize
  · have noGap : pay.length = q.tail.val := by
      have : gap.val = 0 := by rw [none_]; rfl
      omega
    refine ⟨0, q, met, pay, ?_, noGap.symm, by rw [map_moved_zero]; exact v, noGap.symm,
      fun met₀ read => by rw [Library.ok_inj (read.symm.trans v.hmeta)], rfl,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
    unfold Queue.wrap_runs
    simp [v.hpay, hgap, none_]
  have gapPos : 0 < gap.val := by
    rcases Nat.eq_zero_or_pos gap.val with h | h
    · exact absurd (UScalar.eq_of_val_eq h) none_
    · exact h
  have hfirst : Slice.index_usize met q.start = ok first := by
    obtain ⟨m, hm, mVal⟩ := ok_of_spec (Slice.index_usize_spec met q.start v.start)
    have h0 := v.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt v.start, List.getElem?_eq_getElem v.start, Option.some.injEq] at h0
    rw [hm, mVal]
    exact congrArg ok h0
  obtain ⟨t', pay', moving, read', octets⟩ := move_octets_loop_spec refP mutP hP gap first.offset q.tail.val pay.val
    gapPos (by show _ ≤ pay.length; omega) _ q.tail q.payload pay rfl unwrapped (le_refl _) v.hpay
    ⟨rfl, fun _ _ => rfl, fun i lo hi => by omega⟩
  have inside : ∀ e ∈ first :: rest, e.offset.val + gap.val ≤ pay.length := by
    intro e he
    have := (bounds (run e) (List.mem_map.2 ⟨e, he, rfl⟩)).2
    simp only [run] at this
    omega
  obtain ⟨metas', met', naming⟩ := wrap_loop_spec refM mutM hM gap q.start q.len (Slice.len met)
    (by rw [entriesVal]; exact v.entries) (by rw [entriesVal]; exact v.room) (by rw [entriesVal]; exact v.start)
    (by rw [entriesVal]; exact v.fitsM) (first :: rest) v.len.symm (fun e he => by have := inside e he; omega)
    _ 0#usize q.meta met rfl (Nat.zero_le _) v.hmeta entriesVal.symm
    (fun j hj _ => by rw [entriesVal]; exact v.slots j hj)
  obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := q.tail) (y := gap) (by omega))
  have lastIs : last.val = pay.length := by omega
  have size : pay'.length = pay.length := octets.length
  have count := naming.length
  have runs : ((first :: rest).map (moved gap.val)).map run =
      ((first :: rest).map run).map fun x => (x.1 + (pay.length - q.tail.val), x.2) := by
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro e he
    have := inside e he
    show ((moved gap.val e).offset.val, e.len.val) = (e.offset.val + (pay.length - q.tail.val), e.len.val)
    rw [moved_offset (by omega), gapIs]
  refine ⟨gap.val, { q with «meta» := metas', payload := t', tail := last }, met', pay', ?_, by omega, ?_, lastIs,
    fun met₀ read => by rw [Library.ok_inj (read.symm.trans v.hmeta)]; exact count, octets⟩
  · unfold Queue.wrap_runs Queue.move_octets
    simp only [v.hpay, Std.bind_ok, hgap, none_, ↓reduceIte, v.hmeta, hfirst, moving, naming.call, hlast]
  · exact {
      hmeta := naming.metas, hpay := read', entries := by rw [count]; exact v.entries,
      len := by rw [List.length_map]; exact v.len, room := by rw [count]; exact v.room,
      start := by rw [count]; exact v.start,
      slots := fun j hj => by
        rw [count, List.getElem_map, ← entriesVal]
        exact naming.after j (by simpa using hj) (Nat.zero_le _),
      layout := by
        rw [size, runs]
        show UdpRing.Layout _ last.val _
        rw [lastIs]
        exact UdpRing.moved_layout v.layout unwrapped,
      fitsP := by rw [size]; exact v.fitsP, fitsM := by rw [count]; exact v.fitsM }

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
  /-- The places for entries are as many. -/
  met_len : ∀ met, refM.as_ref q.meta = ok met → met'.length = met.length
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
      fun _ read => congrArg _ (Library.ok_inj (v.hmeta.symm.trans read)),
      fun e _ => by rw [moved_zero], placed, rfl, by rw [map_moved_zero]; exact id, fun h => absurd h front⟩
  have front' : at'.val < q.tail.val := front
  cases es with
  | nil =>
    have : q.tail.val = 0 := v.layout
    omega
  | cons first rest =>
    have held : q.len.val ≠ 0 := by have := v.len; simp at this; omega
    have h0 := v.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt v.start] at h0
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
      rw [Nat.add_zero, Nat.mod_eq_of_lt out.view.start, hm] at h1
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
      ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun j _ old hold => by rw [moved_zero]; exact hold,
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
  obtain ⟨t', pay', moving, read', octets⟩ := move_octets_loop_spec refP mutP hP gap m0.offset q.tail.val pay.val
    gapPos (by show _ ≤ pay.length; omega) _ q.tail q.payload pay rfl hunwrapped (le_refl _) hp
    ⟨rfl, fun _ _ => rfl, fun _ _ _ => by omega⟩
  let es : List Meta := (List.range q.len.val).map fun j => met.val[(q.start.val + j) % met.length]'(Nat.mod_lt _ hent)
  have hes : es.length = q.len.val := by simp [es]
  have inside : ∀ e ∈ es, e.offset.val + gap.val ≤ Usize.max := by
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hj
    have hlt := Nat.mod_lt (q.start.val + j) hent
    have := hoffs j hj _ (by rw [List.getElem?_eq_getElem hlt]; rfl)
    omega
  obtain ⟨metas', met', naming⟩ := wrap_loop_spec refM mutM hM gap q.start q.len (Slice.len met)
    (by rw [entriesVal]; exact hent) (by rw [entriesVal]; exact hlen) (by rw [entriesVal]; exact hst)
    (by rw [entriesVal]; exact hfitM) es hes inside _ 0#usize q.meta met rfl (Nat.zero_le _) hm entriesVal.symm
    (fun j hj _ => by
      have hj' : j < q.len.val := by omega
      rw [entriesVal, List.getElem?_eq_getElem (Nat.mod_lt _ hent)]
      simp [es, List.getElem_map, List.getElem_range])
  obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := q.tail) (y := gap) (by omega))
  have lastIs : last.val = pay.length := by omega
  refine ⟨gap.val, { q with «meta» := metas', payload := t', tail := last }, met', pay', ?_, by omega,
    naming.metas, read', naming.length, rfl, rfl, lastIs, octets, fun j hj old hold => ?_,
    fun h0 => absurd h0 (Nat.ne_of_gt gapPos)⟩
  · unfold Queue.wrap_runs Queue.move_octets
    simp only [hp, Std.bind_ok, hgap, none_, ↓reduceIte, hm, hfirst, moving, naming.call, hlast]
  · have hlt := Nat.mod_lt (q.start.val + j) hent
    have hje : j < es.length := by omega
    have hold' : es[j]'hje = old := by
      rw [List.getElem?_eq_getElem hlt, Option.mem_def, Option.some.injEq] at hold
      simpa [es, List.getElem_map, List.getElem_range] using hold
    have ha := naming.after j hje (Nat.zero_le _)
    rw [entriesVal, hold'] at ha
    exact ha

end UdpQueue
