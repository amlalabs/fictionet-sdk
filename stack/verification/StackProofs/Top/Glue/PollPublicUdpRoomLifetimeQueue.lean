import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeState

/-! # Where the queue puts the datagram after other calls

A queue that only dropped datagrams since it had the place free has it free still,
unless it was emptied: an empty queue starts again at octet 0. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Layer

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
local notation "ViewOf" => UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst

theorem UdpTxAged.trans {a b c : Queue U P} (first : UdpTxAged mem a b) (second : UdpTxAged mem b c) :
    UdpTxAged mem a c := by
  induction second with
  | refl => exact first
  | popped _ ran ih => exact .popped ih ran
  | reread _ read ih => exact .reread ih read

/-- The same runs in an entry ring written again. -/
theorem UdpTxReread.view {q next : Queue U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (read : UdpTxReread mem q next) (view : ViewOf q es met pay) :
    ∃ es' met', ViewOf next es' met' pay ∧ es'.map UdpQueue.run = es.map UdpQueue.run := by
  obtain ⟨old, new, readOld, readNew, size, each⟩ := read.entries
  obtain rfl := Library.ok_inj (view.hmeta.symm.trans readOld)
  have at_ : ∀ k (hk : k < es.length), ∃ entry,
      new.val[(q.start.val + k) % met.length]? = some { es[k] with entry := entry } :=
    fun k hk => each _ _ (view.slots k hk)
  choose entry here using at_
  let es' := List.ofFn fun k : Fin es.length => ({ es[k.val] with entry := entry k.val k.isLt } : Meta)
  have length : es'.length = es.length := by simp [es']
  have runs : es'.map UdpQueue.run = es.map UdpQueue.run := by
    apply List.ext_getElem
    · simp [es']
    · intro i h₁ h₂
      simp [es', UdpQueue.run]
  refine ⟨es', new, ?_, runs⟩
  rw [read.queue]
  exact ⟨readNew, view.hpay, by rw [size]; exact view.entries, by rw [length]; exact view.len,
    by rw [size]; exact view.room, by rw [size]; exact view.start,
    fun k hk => by
      rw [size]
      have hk' : k < es.length := by rw [← length]; exact hk
      rw [here k hk']
      simp [es'],
    by rw [runs]; exact view.layout, view.fitsP, by rw [size]; exact view.fitsM⟩

/-- `Queue.pop` drops the oldest datagram, if there is one. -/
theorem udpTxPop_view {q next : Queue U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (ran : udpTxPop mem q = ok next) (view : ViewOf q es met pay) : ViewOf next (es.drop 1) met pay := by
  cases es with
  | nil =>
    have zero : q.len = 0#usize := UScalar.eq_of_val_eq (by have := view.len; simpa using this)
    have : udpTxPop mem q = ok q := by simp [udpTxPop, Queue.pop, zero]
    obtain rfl := Library.ok_inj (this.symm.trans ran)
    exact view
  | cons e rest =>
    obtain ⟨q', ran', view'⟩ := UdpQueue.pop_view _ mem.coreconvertAsMutSelf_MetaSliceMetaInst _
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    obtain rfl := Library.ok_inj (ran'.symm.trans ran)
    exact view'

/-- An aged queue keeps the storage of its octets, the same runs for the datagrams it
still holds, and no others. -/
theorem UdpTxAged.view {q q' : Queue U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (aged : UdpTxAged mem q q') (view : ViewOf q es met pay) :
    ∃ gone es' met', ViewOf q' es' met' pay ∧ q'.payload = q.payload ∧
      es'.map UdpQueue.run = (es.map UdpQueue.run).drop gone := by
  induction aged with
  | refl => exact ⟨0, es, met, view, rfl, rfl⟩
  | popped _ ran ih =>
    obtain ⟨gone, es', met', mid, same_, runs⟩ := ih
    refine ⟨gone + 1, es'.drop 1, met', udpTxPop_view ran mid, ?_, ?_⟩
    · rw [← same_]
      cases (UdpQueue.pop_effect _ _ _ _ _ _).1 ran <;> rfl
    · rw [List.map_drop, runs, List.drop_drop]
  | reread _ read ih =>
    obtain ⟨gone, es', met', mid, same_, runs⟩ := ih
    obtain ⟨es'', met'', now, runs'⟩ := read.view mid
    exact ⟨gone, es'', met'', now, by rw [read.queue]; exact same_, runs'.trans runs⟩

/-- `Queue.place` on a queue that holds a datagram, for a length its storage has. -/
theorem udpTxPlace_eval {q : Queue U P} {e : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {len : Usize}
    (view : ViewOf q (e :: es) met pay) (short : len.val ≤ pay.length) (free : q.len.val ≠ met.length) :
    udpTxPlace mem q len = ok
      (if e.offset.val ≤ q.tail.val then
        (if q.tail.val + len.val ≤ pay.length then some q.tail else if len.val < e.offset.val then some 0#usize else none)
      else if q.tail.val + len.val < e.offset.val then some q.tail else none) := by
  have tail := UdpQueue.layout_tail view.layout
  have fits := view.fitsP
  obtain ⟨end_, add, value⟩ := Library.ok_of_spec (Usize.add_spec (x := q.tail) (y := len) (by omega))
  have sizeM := UdpLayerRfc.slice_len_val met
  have sizeP := UdpLayerRfc.slice_len_val pay
  have full : q.len ≠ Slice.len met := fun h => free (by rw [h, sizeM])
  have some_ : q.len ≠ 0#usize := fun h => by have := view.len; rw [h] at this; simp at this
  have head : Slice.index_usize met q.start = ok e := by
    have h0 := view.slots 0 (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt view.start] at h0
    obtain ⟨m, run, at_⟩ := Library.ok_of_spec (Slice.index_usize_spec met q.start view.start)
    rw [run]
    rw [List.getElem?_eq_getElem view.start] at h0
    simp only [List.getElem_cons_zero, Option.some.injEq] at h0
    rw [at_]; exact congrArg ok h0
  unfold udpTxPlace Queue.place
  simp only [view.hpay, view.hmeta, Std.bind_ok, full, some_, ↓reduceIte, head, add]
  have v : end_.val = q.tail.val + len.val := value
  by_cases ge : e.offset.val ≤ q.tail.val
  · have ge' : q.tail ≥ e.offset := ge
    simp only [ge', ge, ↓reduceIte]
    by_cases fit : q.tail.val + len.val ≤ pay.length
    · have fit' : end_ ≤ Slice.len pay := by show end_.val ≤ _; omega
      simp only [fit', fit, ↓reduceIte]
    · have fit' : ¬ end_ ≤ Slice.len pay := by show ¬ end_.val ≤ (Slice.len pay).val; omega
      simp only [fit', fit, ↓reduceIte]
      by_cases wrap : len.val < e.offset.val
      · have wrap' : len < e.offset := wrap
        simp only [wrap', wrap, ↓reduceIte]
      · have wrap' : ¬ len < e.offset := wrap
        simp only [wrap', wrap, ↓reduceIte]
  · have ge' : ¬ q.tail ≥ e.offset := ge
    simp only [ge', ge, ↓reduceIte]
    by_cases fit : q.tail.val + len.val < e.offset.val
    · have fit' : end_ < e.offset := by show end_.val < _; omega
      simp only [fit', fit, ↓reduceIte]
    · have fit' : ¬ end_ < e.offset := by show ¬ end_.val < e.offset.val; omega
      simp only [fit', fit, ↓reduceIte]

/-- An empty queue puts every datagram its storage holds at octet 0. -/
theorem udpTxPlace_empty {q : Queue U P} {met : Slice Meta} {pay : Slice U8} {len : Usize}
    (view : ViewOf q [] met pay) (short : len.val ≤ pay.length) : udpTxPlace mem q len = ok (some 0#usize) := by
  have zero : q.len = 0#usize := UScalar.eq_of_val_eq (by have := view.len; simpa using this)
  have sizeM := UdpLayerRfc.slice_len_val met
  have sizeP := UdpLayerRfc.slice_len_val pay
  have full : ¬ (0#usize = Slice.len met) := fun h => by
    have entries := view.entries
    rw [← h] at sizeM
    have zero' : (0#usize : Usize).val = 0 := rfl
    omega
  unfold udpTxPlace Queue.place
  simp only [view.hpay, view.hmeta, Std.bind_ok, zero, full, ↓reduceIte]
  have fit : len ≤ Slice.len pay := by show len.val ≤ (Slice.len pay).val; omega
  rw [ite_eq_left fit]

/-- One datagram fewer leaves the place, unless it was the last. -/
theorem udpTxPlace_after_pop {q next : Queue U P} {e e' : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    {len place : Usize} (view : ViewOf q (e :: e' :: es) met pay) (later : ViewOf next (e' :: es) met pay)
    (tail : next.tail = q.tail) (short : len.val ≤ pay.length)
    (found : udpTxPlace mem q len = ok (some place)) : udpTxPlace mem next len = ok (some place) := by
  have roomy : q.len.val ≠ met.length := fun h => by
    have sizeM := UdpLayerRfc.slice_len_val met
    have : q.len = Slice.len met := UScalar.eq_of_val_eq (by rw [h, sizeM])
    unfold udpTxPlace Queue.place at found
    simp [view.hpay, view.hmeta, this] at found
  have roomy' : next.len.val ≠ met.length := by
    have := view.len; have := later.len; have := view.room; simp at *; omega
  rw [udpTxPlace_eval view short roomy] at found
  rw [udpTxPlace_eval later short roomy', tail]
  have found := Library.ok_inj found
  have bounds := UdpRing.layout_bounds view.layout
  have cap := bounds (UdpQueue.run e) (by simp)
  have cap' := bounds (UdpQueue.run e') (by simp)
  simp only [UdpQueue.run] at cap cap'
  obtain ⟨u, w, seg⟩ := view.layout
  have split := seg.split
  have tl := seg.tail
  have contig := seg.contig
  congr 1
  rcases tl with un | ⟨x, w', wr⟩
  · have whole : u = UdpQueue.run e :: UdpQueue.run e' :: es.map UdpQueue.run := by
      have h := split; rw [un.empty] at h; simpa using h.symm
    rw [whole] at contig
    have b := UdpRing.contig_bounds _ _ contig
    have l := (b (UdpQueue.run e') (by simp))
    have t := un.tail
    rw [whole] at t
    simp only [UdpQueue.run] at l t b
    have l1 := l.1; have l2 := l.2
    have ge : e.offset.val ≤ q.tail.val := by omega
    have ge' : e'.offset.val ≤ q.tail.val := by omega
    simp only [ge, ge', ↓reduceIte] at found ⊢
    split at found
    · rename_i h; simp only [h, ↓reduceIte]; exact found
    · rename_i h
      split at found
      · have : len.val < e'.offset.val := by omega
        simp only [h, this, ↓reduceIte]; exact found
      · cases found
  · have before_ := wr.before_first
    simp only [UdpQueue.run] at before_
    have lt : ¬ e.offset.val ≤ q.tail.val := by omega
    simp only [lt, ↓reduceIte] at found
    split at found
    · rename_i fit
      rw [← found]
      obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil seg.nonempty
      cases us with
      | nil =>
        rw [wr.cons] at split
        simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq] at split
        have zero := wr.at_zero
        rw [← split.2.1] at zero
        simp only [UdpQueue.run] at zero
        have ge' : e'.offset.val ≤ q.tail.val := by omega
        have : q.tail.val + len.val ≤ pay.length := by omega
        simp only [ge', this, ↓reduceIte]
      | cons b us =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at split
        have h := contig.1
        rw [← split.1, ← split.2.1] at h
        simp only [UdpQueue.run] at h
        have lt' : ¬ e'.offset.val ≤ q.tail.val := by omega
        have : q.tail.val + len.val < e'.offset.val := by omega
        simp only [lt', this, ↓reduceIte]
    · cases found

/-- The place `Queue.place` found is the place it finds in the aged queue, or 0 when
every datagram has left. -/
theorem UdpTxAged.place {q q' : Queue U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {len place : Usize}
    (aged : UdpTxAged mem q q') (view : ViewOf q es met pay) (found : udpTxPlace mem q len = ok (some place)) :
    udpTxPlace mem q' len = ok (some (if q'.len = 0#usize then 0#usize else place)) := by
  have short : len.val ≤ pay.length := by
    have := (udpPlace_placement view found).fits; omega
  have zero_iff : ∀ {p : Queue U P} {l m}, ViewOf p l m pay → (p.len = 0#usize ↔ l = []) := by
    intro p l m v
    have := v.len
    constructor
    · intro h; rw [h] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this.symm)
    · rintro rfl; exact UScalar.eq_of_val_eq (by simpa using this)
  induction aged with
  | refl =>
    cases es with
    | nil => rw [ite_eq_left ((zero_iff view).2 rfl)]; exact udpTxPlace_empty view short
    | cons e es => rw [ite_eq_right (fun h => by cases (zero_iff view).1 h)]; exact found
  | @popped mid next aged ran ih =>
    obtain ⟨_, es', met', now, _, _⟩ := aged.view view
    have later := udpTxPop_view ran now
    match es', now, later with
    | [], now, later =>
      rw [ite_eq_left ((zero_iff later).2 rfl)]; exact udpTxPlace_empty later short
    | [e], now, later =>
      rw [ite_eq_left ((zero_iff later).2 rfl)]; exact udpTxPlace_empty later short
    | e :: e' :: rest, now, later =>
      rw [ite_eq_right (fun h => by cases (zero_iff now).1 h)] at ih
      rw [ite_eq_right (fun h => by cases (zero_iff later).1 h)]
      refine udpTxPlace_after_pop now later ?_ short ih
      cases (UdpQueue.pop_effect _ _ _ _ _ _).1 ran with
      | empty => rfl
      | last _ _ zero => cases (zero_iff later).1 zero
      | next => rfl
  | @reread mid next aged read ih =>
    obtain ⟨_, es', met', now, _, _⟩ := aged.view view
    obtain ⟨es'', met'', later, runs⟩ := read.view now
    have same_ : next.len = mid.len := by rw [read.queue]
    rw [same_]
    cases es' with
    | nil =>
      obtain rfl : es'' = [] := by simpa using runs
      rw [ite_eq_left ((zero_iff now).2 rfl)]; exact udpTxPlace_empty later short
    | cons e es' =>
      cases es'' with
      | nil => simp at runs
      | cons e' es'' =>
        rw [← ih]
        have roomy : mid.len.val ≠ met'.length := fun h => by
          have sizeM := UdpLayerRfc.slice_len_val met'
          have : mid.len = Slice.len met' := UScalar.eq_of_val_eq (by rw [h, sizeM])
          unfold udpTxPlace Queue.place at ih
          simp [now.hpay, now.hmeta, this] at ih
        obtain ⟨old, new, readOld, readNew, size, _⟩ := read.entries
        obtain rfl := Library.ok_inj (now.hmeta.symm.trans readOld)
        obtain rfl := Library.ok_inj (later.hmeta.symm.trans readNew)
        rw [udpTxPlace_eval now short roomy, udpTxPlace_eval later short (by rw [same_, size]; exact roomy)]
        have tail : next.tail = mid.tail := by rw [read.queue]
        have off : e'.offset = e.offset := by
          simp only [List.map_cons, List.cons.injEq, UdpQueue.run, Prod.mk.injEq] at runs
          exact UScalar.eq_of_val_eq runs.1.1
        rw [tail, off]

end Layer

end StackGlue.Poll
