import CoreProofs.Lemmas.CountedLength
import UdpLayer.Lemmas.QueueAt
import UdpLayer.Lemmas.QueueMoves
import UdpLayer.Lemmas.QueueShift
import UdpLayer.Lemmas.RingRemoved
import UdpLayer.Top.QueueRemoved

/-! # Taking a datagram out of a queue

`Queue::remove` takes out the datagram with a number of older ones: the others
stay in their order, each with its octets (`remove_view`). For one in the
middle, `Queue::close_run` first closes the hole in the octets, the older runs
moved up over it or the newer ones down (`Closed`), and moves the older entries
over its entry. This is the only file that opens the two. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerTop

set_option autoImplicit false

namespace UdpQueue

universe u v

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- The queue `q'`, its octets with no hole where those of the entry `g` between
`olds` and `news` were in `q`: the older entries will lie `gap` octets further
on, the newer ones read `news'`. Every entry is still in its place. -/
structure Closed (q : Queue M P) (olds : List Meta) (g : Meta) (news : List Meta) (met : Slice Meta) (pay : Slice U8)
    (q' : Queue M P) (gap : Nat) (news' : List Meta) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  start : q'.start = q.start
  len : q'.len = q.len
  metas : refM.as_ref q'.meta = ok met'
  octets : refP.as_ref q'.payload = ok pay'
  places : met'.length = met.length
  size : pay'.length = pay.length
  older : ∀ j (hj : j < olds.length), met'.val[(q.start.val + j) % met.length]? = some olds[j]
  newer : ∀ j (hj : j < news'.length), met'.val[(q.start.val + (olds.length + 1 + j)) % met.length]? = some news'[j]
  layout : UdpRing.Layout pay.length q'.tail.val ((olds.map (moved gap) ++ news').map run)
  packed : UdpRing.Packed pay.length ((olds ++ g :: news).map run) →
    UdpRing.Packed pay.length ((olds.map (moved gap) ++ news').map run)
  fits : ∀ m ∈ olds, m.offset.val + gap ≤ Usize.max
  others : (olds.map (moved gap) ++ news').map (waitingOf pay'.val) = (olds ++ news).map (waitingOf pay.val)
  free : ∀ k, UdpRing.Free ((olds ++ g :: news).map run) k →
    UdpRing.Free ((olds.map (moved gap) ++ news').map run) k ∧ pay'.val[k]? = pay.val[k]?

variable {refM refP} in
/-- With the hole closed, moving the older entries over the one taken out and
dropping the first place leaves a queue of the others. -/
theorem Closed.shifts (hM : Lawful refM mutM) {q : Queue M P} {olds news news' : List Meta} {g : Meta}
    {met met' : Slice Meta} {pay pay' : Slice U8} {q₁ : Queue M P} {before gap : Usize}
    (v : View refM refP q (olds ++ g :: news) met pay) (some_ : olds ≠ []) (at_ : before.val = olds.length)
    (closed : Closed refM refP q olds g news met pay q₁ gap.val news' met' pay') :
    ∃ q₂ q' met₂, Queue.move_entries refM mutM refP mutP q₁ before gap = ok q₂ ∧
      Queue.pop_front refM mutM refP mutP q₂ = ok q' ∧ met₂.length = met.length ∧
      View refM refP q' (olds.map (moved gap.val) ++ news') met₂ pay' := by
  have count : news'.length = news.length := by
    have := congrArg List.length closed.others
    simp only [List.length_map, List.length_append] at this
    omega
  have len := v.len
  rw [List.length_append, List.length_cons] at len
  have room := v.room
  have twice := v.fitsM
  have here := v.start
  have old1 := List.length_pos_iff.2 some_
  have places := closed.places
  have start := closed.start
  obtain ⟨t', met₂, moves, read, out⟩ := move_entries_spec refM mutM refP mutP hM (gap := gap) closed.metas at_
    (by omega) (by rw [start]; omega) (by omega) (by rw [start, places]; exact closed.older) closed.fits
  rw [start] at out
  have places₂ : met₂.length = met.length := out.length.trans places
  have size := slice_len_val met₂
  obtain ⟨fewer, hfewer, fewerVal⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  obtain ⟨past, hpast, pastVal⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 1#usize) (by scalar_tac))
  obtain ⟨next, hnext, nextVal⟩ := wrap_slot_spec past (Slice.len met₂) (by omega)
  have one : (1#usize).val = 1 := rfl
  have fewerIs := fewerVal.1
  have more : fewer ≠ 0#usize := by
    intro e
    rw [e] at fewerIs
    have : (0#usize).val = 0 := rfl
    omega
  have nextIs : next.val = (q.start.val + 1) % met.length := by rw [nextVal, size, places₂, pastVal, one]
  refine ⟨_, { q₁ with «meta» := t', start := next, len := fewer }, met₂, moves, ?_, places₂, {
    hmeta := read, hpay := closed.octets,
    len := by rw [List.length_append, List.length_map, count]; show fewer.val = _; omega,
    room := by show fewer.val ≤ _; omega,
    start := fun _ => by rw [places₂]; show next.val < _; rw [nextIs]; exact Nat.mod_lt _ (by omega),
    slots := fun k hk => ?_, layout := by rw [closed.size]; exact closed.layout,
    fitsP := by rw [closed.size]; exact v.fitsP, fitsM := by rw [places₂]; exact twice }⟩
  · unfold Queue.pop_front
    simp only [closed.len, start, hfewer, Std.bind_ok, more, ↓reduceIte, read, hpast, hnext]
  · rw [List.length_append, List.length_map, count] at hk
    show met₂.val[(next.val + k) % met₂.length]? = _
    rw [places₂, nextIs, Nat.mod_add_mod, show q.start.val + 1 + k = q.start.val + (k + 1) by omega]
    by_cases old : k < olds.length
    · have := out.moved k old
      rw [places] at this
      rw [this, List.getElem_append_left (by simpa using old), List.getElem_map]
    · have := out.after (k + 1) (by omega) (by omega)
      rw [places] at this
      have new := closed.newer (k - olds.length) (by omega)
      rw [show olds.length + 1 + (k - olds.length) = k + 1 by omega] at new
      rw [this, new, List.getElem_append_right (by simpa using old)]
      simp

/-- The entry `m`, whose run lies elsewhere and holds what it held. -/
private theorem moved_same {pay pay' : List U8} {ms : List Meta} {f : Meta → Meta}
    (each : ∀ m ∈ ms, waitingOf pay' (f m) = waitingOf pay m) :
    (ms.map f).map (waitingOf pay') = ms.map (waitingOf pay) := by
  rw [List.map_map]
  exact List.map_congr_left each

/-- `close_run` closes the hole, whatever lies around it, and leaves the older entries to `move_entries`. -/
private theorem close_run_closed (hM : Lawful refM mutM) (hP : Lawful refP mutP) {q : Queue M P}
    {first g : Meta} {olds news : List Meta} {met : Slice Meta} {pay : Slice U8} {before : Usize}
    (v : View refM refP q ((first :: olds) ++ g :: news) met pay) (at_ : before.val = (first :: olds).length) :
    ∃ q₁ gap news' met' pay', Closed refM refP q (first :: olds) g news met pay q₁ gap.val news' met' pay' ∧
      Queue.close_run refM mutM refP mutP q before = Queue.move_entries refM mutM refP mutP q₁ before gap := by
  have len := v.len
  rw [List.length_append, List.length_cons, List.length_cons] at len
  rw [List.length_cons] at at_
  have within := v.fitsP
  have size := slice_len_val met
  have hfirst : Slice.index_usize met q.start = ok first := by
    obtain ⟨m, hm, mVal⟩ := ok_of_spec (Slice.index_usize_spec met q.start (v.first (by simp)))
    have h0 := v.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt (v.first (by simp)), List.getElem?_eq_getElem (v.first (by simp)), Option.some.injEq] at h0
    exact hm.trans (congrArg ok (mVal.trans h0))
  obtain ⟨past, slot, hpast, hslot, _, hgone⟩ := entry_at refM refP v (before := before) (by simp; omega)
  have goneIs : ((first :: olds) ++ g :: news)[before.val]'(by simp; omega) = g := by
    rw [List.getElem_append_right (by simp; omega)]
    simp [at_]
  rw [goneIs] at hgone
  obtain ⟨later, hlater, laterVal⟩ := ok_of_spec (Usize.add_spec (x := before) (y := 1#usize) (by
    have := v.room; have := v.fitsM; scalar_tac))
  have laterIs : later.val = (first :: olds).length + 1 := by rw [laterVal, at_]; rfl
  have layout : UdpRing.Layout pay.length q.tail.val ((run first :: olds.map run) ++ run g :: news.map run) := by
    simpa using v.layout
  have olderAt : ∀ j (hj : j < (first :: olds).length),
      met.val[(q.start.val + j) % met.length]? = some (first :: olds)[j] := fun j hj => by
    rw [v.slots j (by simp at hj ⊢; omega), List.getElem_append_left hj]
  have newerAt : ∀ j (hj : j < news.length),
      met.val[(q.start.val + ((first :: olds).length + 1 + j)) % met.length]? = some news[j] := fun j hj => by
    rw [v.slots _ (by simp; omega), List.getElem_append_right (by omega)]
    simp only [show (first :: olds).length + 1 + j - (first :: olds).length = j + 1 by omega, List.getElem_cons_succ]
  have zero : (0#usize).val = 0 := rfl
  have still : ∀ m ∈ first :: olds, m.offset.val + (0#usize).val ≤ Usize.max := fun m _ => by rw [zero]; scalar_tac
  cases news with
  | nil =>
    obtain ⟨front, newest, is⟩ : ∃ front newest, first :: olds = front ++ [newest] := by
      simpa using (first :: olds).eq_nil_or_concat
    have count : olds.length + 1 = front.length + 1 := by simpa using congrArg List.length is
    obtain ⟨older, holder, olderVal⟩ := ok_of_spec (Usize.sub_spec (x := before) (y := 1#usize) (by scalar_tac))
    have olderIs : older.val = front.length := by scalar_tac
    obtain ⟨past', slot', hpast', hslot', _, hnewest⟩ := entry_at refM refP v (before := older) (by simp; omega)
    have back : past - 1#usize = ok past' := by
      have pastVal := Counted.uscalar_add_ok hpast
      have := Counted.uscalar_add_ok hpast'
      obtain ⟨x, run_, xVal⟩ := ok_of_spec (Usize.sub_spec (x := past) (y := 1#usize) (by scalar_tac))
      rw [run_, UScalar.eq_of_val_eq (show x.val = past'.val by scalar_tac)]
    have newestIs : ((first :: olds) ++ [g])[older.val]'(by simp; omega) = newest := by
      simp only [is, olderIs, List.append_assoc]
      simp
    rw [newestIs] at hnewest
    have inside := UdpRing.layout_bounds v.layout (run newest) (List.mem_map_of_mem (by rw [is]; simp))
    obtain ⟨tail, htail, tailVal⟩ := ok_of_spec (Usize.add_spec (x := newest.offset) (y := newest.len) (by
      simp only [run] at inside; omega))
    have ends : tail.val = UdpRing.lastEnd (run first :: olds.map run) := by
      rw [← List.map_cons, is, List.map_append, List.map_singleton, UdpRing.lastEnd_append, tailVal]
      rfl
    refine ⟨{ q with tail }, 0#usize, [], met, pay, {
      start := rfl, len := rfl, metas := v.hmeta, octets := v.hpay, places := rfl, size := rfl,
      older := olderAt, newer := newerAt, fits := still,
      layout := by rw [zero, map_moved_zero, List.append_nil]; exact ends ▸ UdpRing.drop_last layout,
      packed := fun packed => by
        rw [zero, map_moved_zero, List.append_nil]
        exact ((UdpRing.packed_append _ _).1 (by simpa using packed)).1,
      others := by rw [zero, map_moved_zero],
      free := fun k free => by
        rw [zero, map_moved_zero, List.append_nil]
        exact ⟨fun x hx => free x (((List.sublist_append_left (first :: olds) [g]).map run).subset hx), rfl⟩ }, ?_⟩
    unfold Queue.close_run
    simp only [v.hmeta, Std.bind_ok, hfirst, hpast, hslot, hgone, hlater, ↓reduceIte, back, hslot', hnewest, htail,
      show later = q.len from UScalar.eq_of_val_eq (by rw [laterIs, len]; rfl)]
    rfl
  | cons b more =>
    have notNewest : ¬ later = q.len := fun e => by rw [← e, laterIs] at len; simp at len
    by_cases empty : g.len = 0#usize
    · have none_ : (run g).2 = 0 := by show g.len.val = 0; rw [empty]; rfl
      obtain ⟨kept, packs⟩ : UdpRing.Layout pay.length q.tail.val (((first :: olds) ++ b :: more).map run) ∧
          (UdpRing.Packed pay.length (((first :: olds) ++ g :: b :: more).map run) →
            UdpRing.Packed pay.length (((first :: olds) ++ b :: more).map run)) := by
        by_cases up : first.offset.val ≤ g.offset.val
        · obtain ⟨-, -, -, kept, packs, -⟩ := UdpRing.close_up layout up
          rw [none_] at kept packs
          exact ⟨by simpa [Function.comp_def] using kept, by simpa [Function.comp_def] using packs⟩
        · obtain ⟨-, -, -, kept, packs, -⟩ := UdpRing.close_down layout (Nat.lt_of_not_le up)
          rw [none_] at kept packs
          exact ⟨by simpa [Function.comp_def] using kept, by simpa [Function.comp_def] using packs⟩
      refine ⟨q, 0#usize, b :: more, met, pay, {
        start := rfl, len := rfl, metas := v.hmeta, octets := v.hpay, places := rfl, size := rfl,
        older := olderAt, newer := newerAt, fits := still,
        layout := by rw [zero, map_moved_zero]; exact kept,
        packed := by rw [zero, map_moved_zero]; exact packs,
        others := by rw [zero, map_moved_zero],
        free := fun k free => by
          rw [zero, map_moved_zero]
          exact ⟨fun x hx => free x ((((List.sublist_cons_self g (b :: more)).append_left (first :: olds)).map run).subset hx),
            rfl⟩ }, ?_⟩
      unfold Queue.close_run
      simp only [v.hmeta, Std.bind_ok, hfirst, hpast, hslot, hgone, hlater, notNewest, empty, ↓reduceIte]
      rfl
    by_cases up : g.offset ≥ first.offset
    · obtain ⟨between, fits, outside, kept, packs, holes⟩ := UdpRing.close_up layout (show first.offset.val ≤ g.offset.val from up)
      have between' : ∀ m ∈ first :: olds, first.offset.val ≤ m.offset.val ∧ m.offset.val + m.len.val ≤ g.offset.val :=
        fun m hm => between (run m) (by rw [← List.map_cons]; exact List.mem_map_of_mem hm)
      obtain ⟨t', pay', step, read, octets⟩ :=
        move_up_spec refM mutM refP mutP hP (by scalar_tac) up v.hpay fits
      have fitsOlds : ∀ m ∈ first :: olds, m.offset.val + g.len.val ≤ Usize.max := fun m hm => by
        have := (between' m hm).2
        have : g.offset.val + g.len.val ≤ pay.length := fits
        omega
      have runs : ((first :: olds).map (moved g.len.val) ++ b :: more).map run =
          ((first :: olds).map run).map (fun x => (x.1 + g.len.val, x.2)) ++ (b :: more).map run := by
        rw [List.map_append, List.map_map, List.map_map]
        exact congrArg (· ++ _) (List.map_congr_left fun m hm => congrArg (·, m.len.val) (moved_offset (fitsOlds m hm)))
      refine ⟨{ q with payload := t' }, g.len, b :: more, met, pay', {
        start := rfl, len := rfl, metas := v.hmeta, octets := read, places := rfl, size := octets.length,
        older := olderAt, newer := newerAt, fits := fitsOlds,
        layout := by rw [runs]; exact kept,
        packed := fun packed => by rw [runs]; exact packs (by simpa using packed),
        others := by
          rw [List.map_append, List.map_append]
          refine congrArg₂ (· ++ ·) (moved_same fun m hm => waitingOf_placedAt ?_) (List.map_congr_left fun m hm => ?_)
          · show (pay'.val.drop (moved g.len.val m).offset.val).take m.len.val = _
            rw [moved_offset (fitsOlds m hm)]
            exact octets.run (between' m hm).1 (between' m hm).2
          · exact congrArg (Waiting.mk _ _ _ _ _ _) (octets.outside (outside (run m) (List.mem_map_of_mem hm))),
        free := fun k free => by
          obtain ⟨out, still⟩ := holes k (by simpa using free)
          exact ⟨by rw [runs]; exact still, out.elim (octets.before k) (octets.past k)⟩ }, ?_⟩
      unfold Queue.close_run
      simp only [v.hmeta, Std.bind_ok, hfirst, hpast, hslot, hgone, hlater, notNewest, empty, up, step, ↓reduceIte]
      rfl
    · obtain ⟨between, fits, outside, kept, packs, holes⟩ := UdpRing.close_down layout (show g.offset.val < first.offset.val by
        have : ¬ first.offset.val ≤ g.offset.val := up
        omega)
      have inside : q.tail.val ≤ pay.length := layout_tail v.layout
      have fits' : g.offset.val + g.len.val ≤ q.tail.val := fits
      obtain ⟨next, hnext, nextVal⟩ := ok_of_spec (Usize.add_spec (x := g.offset) (y := g.len) (by omega))
      have between' : ∀ m ∈ b :: more, next.val ≤ m.offset.val ∧ m.offset.val + m.len.val ≤ q.tail.val := fun m hm => by
        rw [nextVal]
        exact between (run m) (by rw [← List.map_cons]; exact List.mem_map_of_mem hm)
      have placed : ∀ m ∈ b :: more, (rebased next.val g.offset.val m).offset.val = m.offset.val - g.len.val := fun m hm => by
        have := between' m hm
        exact (placedAt_offset (by omega)).trans (by omega)
      obtain ⟨tail, htail, tailVal⟩ := ok_of_spec (Usize.sub_spec (x := q.tail) (y := g.len) (by omega))
      obtain ⟨t', pay', moves, read, octets⟩ := move_down_spec refM mutM refP mutP hP (q := q) (gap := g.len)
        (head := next) (tail := q.tail) (by scalar_tac) (by omega) (by omega) v.hpay inside
      obtain ⟨m', met', names, metas, out⟩ := rebase_spec refM mutM refP mutP hM (q := { q with payload := t' })
        (first := later) (es := (first :: olds) ++ g :: b :: more) («from» := next) («to» := g.offset) v.hmeta v.room (v.first (by simp))
        v.fitsM v.len.symm (fun j hj _ => v.slots j hj) (by
          show later.val ≤ q.len.val; rw [laterIs, len, List.length_cons, List.length_cons]; omega) (fun j hj low => by
          have := between' (((first :: olds) ++ g :: b :: more)[j]) (by
            rw [List.getElem_append_right (by omega), List.getElem_cons, dite_eq_right (by omega)]
            exact List.getElem_mem _)
          omega)
      have runs : ((first :: olds) ++ (b :: more).map (rebased next.val g.offset.val)).map run =
          (first :: olds).map run ++ ((b :: more).map run).map fun x => (x.1 - g.len.val, x.2) := by
        rw [List.map_append, List.map_map, List.map_map]
        exact congrArg (_ ++ ·) (List.map_congr_left fun m hm => congrArg (·, m.len.val) (placed m hm))
      refine ⟨{ q with payload := t', «meta» := m', tail }, 0#usize, (b :: more).map (rebased next.val g.offset.val), met', pay', {
        start := rfl, len := rfl, metas := metas, octets := read, places := out.length, size := octets.length, fits := still,
        older := fun j hj => (out.before j (by omega)).trans (olderAt j hj),
        newer := fun j hj => by
          rw [List.length_map] at hj
          rw [out.after _ (by simp at hj ⊢; omega) (by omega), List.getElem_append_right (by omega), List.getElem_map]
          simp only [show (first :: olds).length + 1 + j - (first :: olds).length = j + 1 by omega, List.getElem_cons_succ],
        layout := by rw [zero, map_moved_zero, runs]; show UdpRing.Layout _ tail.val _; rw [tailVal.1]; exact kept,
        packed := fun packed => by rw [zero, map_moved_zero, runs]; exact packs (by simpa using packed),
        others := by
          rw [zero, map_moved_zero, List.map_append, List.map_append]
          refine congrArg₂ (· ++ ·) (List.map_congr_left fun m hm => ?_) (moved_same fun m hm => waitingOf_placedAt ?_)
          · have away := outside (run m) (by rw [← List.map_cons]; exact List.mem_map_of_mem hm)
            exact congrArg (Waiting.mk _ _ _ _ _ _) (octets.away (by simp only [run] at away; omega))
          · show (pay'.val.drop (rebased next.val g.offset.val m).offset.val).take m.len.val = _
            rw [placed m hm]
            exact octets.run (by omega) (between' m hm).1 (between' m hm).2,
        free := fun k free => by
          obtain ⟨out, still⟩ := holes k (by simpa using free)
          rw [zero, map_moved_zero, runs]
          exact ⟨still, octets.outside k (by simp only [run] at out; omega)⟩ }, ?_⟩
      unfold Queue.close_run
      simp only [v.hmeta, Std.bind_ok, hfirst, hpast, hslot, hgone, hlater, notNewest, empty, up, hnext, moves, names, htail,
        ↓reduceIte]
      rfl

/-- `remove` of a datagram that is not the oldest one. -/
private theorem remove_middle (hM : Lawful refM mutM) (hP : Lawful refP mutP) {q : Queue M P}
    {first g : Meta} {olds news : List Meta} {met : Slice Meta} {pay : Slice U8} {before : Usize}
    (v : View refM refP q ((first :: olds) ++ g :: news) met pay) (at_ : before.val = (first :: olds).length) :
    ∃ q' es' met' pay',
      RemoveOut refM mutM refP mutP q ((first :: olds) ++ g :: news) met pay before q' es' met' pay' := by
  have len := v.len
  rw [List.length_append, List.length_cons, List.length_cons] at len
  obtain ⟨_, _, _, _, pay', closed, closes⟩ := close_run_closed refM mutM refP mutP hM hP v at_
  obtain ⟨q₂, q', met₂, shifts, pops, places, view⟩ := closed.shifts mutM mutP hM v (by simp) at_
  refine ⟨q', _, met₂, pay', ?_, view, places, closed.size, closed.others.trans ?_, closed.packed, closed.free⟩
  · rw [List.length_cons] at at_
    have inQueue : ¬ before ≥ q.len := by scalar_tac
    have notOldest : before > 0#usize := by scalar_tac
    unfold Queue.remove
    simp only [inQueue, notOldest, ↓reduceIte, closes, shifts, Std.bind_ok, pops]
  · rw [List.eraseIdx_map, at_, List.eraseIdx_append_of_length_le (by simp)]
    simp

/-- With no datagram there `remove` does nothing. -/
theorem remove_past {q : Queue M P} {before : Usize} (past : q.len ≤ before) :
    Queue.remove refM mutM refP mutP q before = ok q := by
  unfold Queue.remove
  exact ite_eq_left past

/-- `close_run` leaves as many datagrams queued. -/
private theorem close_run_len {M : Type u} {P : Type v} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    {q q' : Queue M P} {before : Usize}
    (run : Queue.close_run refM mutM refP mutP q before = ok q') : q'.len = q.len := by
  unfold Queue.close_run at run
  iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨q1, gap⟩, closed, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  show q1.len = q.len
  split at closed
  · iterate 4 obtain ⟨_, _, closed⟩ := Library.bind_ok_inv closed
    rw [← (Library.ok_pair_inj closed).1]
  · split at closed
    · rw [← (Library.ok_pair_inj closed).1]
    · rename_i some_
      have positive := Nat.pos_of_ne_zero fun none_ => some_ (UScalar.eq_of_val_eq none_)
      split at closed
      · obtain ⟨_, moves, closed⟩ := Library.bind_ok_inv closed
        rw [← (Library.ok_pair_inj closed).1]
        exact move_up_len mutP positive _ _ _ _ _ rfl moves
      · obtain ⟨_, _, closed⟩ := Library.bind_ok_inv closed
        obtain ⟨_, moves, closed⟩ := Library.bind_ok_inv closed
        obtain ⟨_, renames, closed⟩ := Library.bind_ok_inv closed
        obtain ⟨_, _, closed⟩ := Library.bind_ok_inv closed
        obtain ⟨_, _, renames⟩ := Library.bind_ok_inv renames
        obtain ⟨_, _, renames⟩ := Library.bind_ok_inv renames
        rw [← (Library.ok_pair_inj closed).1, ← Library.ok_inj renames]
        exact (move_down_len mutP positive _ _ _ _ _ rfl moves :)

/-- `remove` leaves no more datagrams queued. -/
theorem remove_len {M : Type u} {P : Type v} (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    {q q' : Queue M P} {before : Usize}
    (run : Queue.remove refM mutM refP mutP q before = ok q') : q'.len.val ≤ q.len.val := by
  unfold Queue.remove at run
  split at run
  · rw [Library.ok_inj run]
  · obtain ⟨q1, closed, run⟩ := Library.bind_ok_inv run
    have same_ : q1.len = q.len := by
      split at closed
      · exact close_run_len refM mutM refP mutP closed
      · rw [Library.ok_inj closed]
    obtain ⟨_, fewer, run⟩ := Library.bind_ok_inv run
    have value := Counted.uscalar_sub_ok fewer
    rw [same_] at value
    split at run
    · rw [← Library.ok_inj run]
      exact value ▸ Nat.le_add_right _ _
    · iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      rw [← Library.ok_inj run]
      exact value ▸ Nat.le_add_right _ _

/-- **`remove` takes out the datagram with `before` older ones**: the others
stay, each with its octets, in their order. -/
theorem remove_view (hM : Lawful refM mutM) (hP : Lawful refP mutP) {q : Queue M P} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8} {before : Usize} (v : View refM refP q es met pay)
    (here : before.val < es.length) :
    ∃ q' es' met' pay', RemoveOut refM mutM refP mutP q es met pay before q' es' met' pay' := by
  have len := v.len
  obtain ⟨olds, rest, rfl, at_⟩ : ∃ olds rest, es = olds ++ rest ∧ before.val = olds.length :=
    ⟨es.take before.val, es.drop before.val, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨g, news, rfl⟩ := List.exists_cons_of_ne_nil (l := rest) (by
    rintro rfl
    simp at here
    omega)
  cases olds with
  | cons first olds => exact remove_middle refM mutM refP mutP hM hP v at_
  | nil =>
    have nonempty : q.len ≠ 0#usize := by
      intro e
      rw [e] at len
      simp at len
    obtain ⟨q', pops, view⟩ := pop_view refM mutM refP mutP v
    have oldest : before = 0#usize := UScalar.eq_of_val_eq at_
    subst oldest
    exact ⟨q', news, met, pay, (remove_oldest refM mutM refP mutP q nonempty).trans pops, view, rfl, rfl, by simp, UdpRing.Packed.tail,
      fun _ free => ⟨fun x hx => free x (List.mem_cons_of_mem _ hx), rfl⟩⟩

end UdpQueue
