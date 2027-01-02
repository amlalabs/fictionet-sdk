import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Record.Build.Meta
import UdpLayer.Effect.QueuePop
import UdpLayer.Effect.QueueClear
import UdpLayer.Effect.Check

/-! # A translated queue as a list of entries

`View q es met pay`: the translated `Queue` `q` holds the entries `es`,
oldest first, in its ring of entries `met` and its ring of octets `pay`,
each entry's octets the run of `pay` it names (`octetsOf`), the runs in the
shape `UdpRing.Layout` describes. The queue's calls act on the list:

* `pop_view`: `pop` drops the oldest entry;
* `front_view`, `front_run_view`: `front` and `front_run` read the oldest
  entry and its octets;
* `clear_view`: `clear` leaves none. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- An entry's run: its offset and length. -/
def run (m : Meta) : Nat × Nat := (m.offset.val, m.len.val)

/-- Entries with the same runs one by one have the same runs. -/
theorem runs_same {es es' : List Meta} (same_ : List.Forall₂ (fun m m' => run m = run m') es es') : es.map run = es'.map run := by
  induction same_ with
  | nil => rfl
  | cons here _ rest => rw [List.map_cons, List.map_cons, here, rest]

/-- The octets of an entry's run. -/
def octetsOf (pay : List U8) (m : Meta) : List U8 := (pay.drop m.offset.val).take m.len.val

/-- The queue `q` holds the entries `es`, oldest first (see the module doc). -/
structure View
    (q : Queue M P) (es : List Meta) (met : Slice Meta)
    (pay : Slice U8) : Prop where
  hmeta : refM.as_ref q.meta = ok met
  hpay : refP.as_ref q.payload = ok pay
  len : q.len.val = es.length
  room : q.len.val ≤ met.length
  start : 0 < met.length → q.start.val < met.length
  slots : ∀ k (hk : k < es.length), met.val[(q.start.val + k) % met.length]? = some es[k]
  layout : UdpRing.Layout pay.length q.tail.val (es.map run)
  fitsP : pay.length + pay.length ≤ Usize.max
  fitsM : met.length + met.length ≤ Usize.max

variable {refM refP} in
/-- A queue that holds an entry has places. -/
theorem View.entries {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (some_ : 0 < es.length) : 0 < met.length := by
  have := v.len
  have := v.room
  omega

variable {refM refP} in
/-- Its oldest entry lies in one of them. -/
theorem View.first {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP q es met pay)
    (some_ : 0 < es.length) : q.start.val < met.length := v.start (v.entries some_)

theorem layout_tail {cap t : Nat} {rs : List (Nat × Nat)} (h : UdpRing.Layout cap t rs) :
    t ≤ cap := by
  cases rs with
  | nil => have : t = 0 := h; omega
  | cons r rest =>
    obtain ⟨u, w, hs⟩ := h
    obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil hs.nonempty
    have he := hs.split
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have := UdpRing.lastEnd_ge r us hs.contig
    have := hs.fits
    rcases hs.tail with hu | ⟨x, w', hy⟩
    · have ht := hu.tail
      omega
    · have := hy.before_first
      omega

theorem mod_ne {s k n M : Nat} (hk : k < n) (hn : n < M) : (s + k) % M ≠ (s + n) % M := by
  intro h
  have h1 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have h2 : s + n - (s + k) = n - k := by omega
  rw [h2, Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem drop_take_eq {α : Type} (l : List α) (o n : Nat) :
    (l.drop o).take n = (l.take (o + n)).drop o := by
  rw [List.drop_take]
  congr 1
  omega

/-- A run that shares no octet with the one written keeps its octets. -/
theorem setSlice_keeps {α : Type} (l D : List α) (a o n : Nat) (ha : a + D.length ≤ l.length)
    (hdis : UdpRing.Disjoint (a, D.length) (o, n)) :
    ((l.setSlice! a D).drop o).take n = (l.drop o).take n := by
  rw [setSlice_eq l D a ha]
  have hta : (l.take a).length = a := by simp; omega
  rcases hdis with h | h
  · -- the run lies after the written octets
    simp only at h
    obtain ⟨j, rfl⟩ : ∃ j, o = a + D.length + j := ⟨o - (a + D.length), by omega⟩
    have hpre : (l.take a ++ D).length = a + D.length := by simp [hta]
    rw [← List.drop_drop, List.drop_left' hpre, List.drop_drop]
  · -- the run lies before the written octets
    simp only at h
    rw [drop_take_eq, drop_take_eq]
    congr 1
    rw [← Nat.min_eq_left h, ← List.take_take, List.append_assoc, List.take_left' hta,
      List.take_take]

/-- The written octets are the new run's. -/
theorem setSlice_reads {α : Type} (l D : List α) (a : Nat) (ha : a + D.length ≤ l.length) :
    ((l.setSlice! a D).drop a).take D.length = D := by
  rw [setSlice_eq l D a ha]
  have hta : (l.take a).length = a := by simp; omega
  rw [List.append_assoc, List.drop_left' hta, List.take_left' rfl]

/-- `pop` drops the oldest entry. -/
theorem pop_view
    {q : Queue M P} {e : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q (e :: es) met pay) :
    ∃ q', Queue.pop refM mutM refP mutP q = ok q' ∧ View refM refP q' es met pay := by
  have entries := v.entries (by simp)
  have hst := v.start entries
  have hlen := v.len
  have hne : q.len ≠ 0#usize := by
    intro h; rw [h] at hlen; simp at hlen
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 1#usize) (by
    have := v.fitsM; scalar_tac))
  obtain ⟨i1, hi1, hi1v⟩ := wrap_slot_spec i (Slice.len met)
    (by rw [slice_len_val]; exact entries)
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by
    simp at hlen ⊢; omega))
  have hi2v' : i2.val = es.length := by rw [hi2v.1, hlen]; simp
  have hlay := UdpRing.pop_layout (r := run e) (rest := es.map run) (by simpa using v.layout)
  by_cases h0 : i2 = 0#usize
  · have hes : es = [] := by
      have : i2.val = 0 := by rw [h0]; rfl
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hes
    refine ⟨{ q with start := 0#usize, len := i2, tail := 0#usize },
      (pop_effect refM mutM refP mutP _ _).mpr (.last hne hi2 h0), {
        hmeta := v.hmeta, hpay := v.hpay,
        len := hi2v', room := ?_, start := id,
        slots := fun k hk => by simp at hk, layout := by simp [UdpRing.Layout], fitsP := v.fitsP,
        fitsM := v.fitsM }⟩
    rw [h0]; simp
  · have hes : es ≠ [] := by
      intro he; apply h0; apply UScalar.eq_of_val_eq; rw [hi2v', he]; rfl
    refine ⟨{ q with start := i1, len := i2 },
      (pop_effect refM mutM refP mutP _ _).mpr (.next hne hi2 h0 v.hmeta hi hi1),
      { hmeta := v.hmeta, hpay := v.hpay, len := hi2v',
        room := by have := v.room; simp only at *; omega, start := fun _ => ?_, slots := ?_, layout := ?_,
        fitsP := v.fitsP, fitsM := v.fitsM }⟩
    · show i1.val < met.length
      rw [hi1v, slice_len_val]; exact Nat.mod_lt _ entries
    · intro k hk
      show met.val[(i1.val + k) % met.length]? = _
      rw [hi1v, slice_len_val, hiv, Nat.mod_add_mod]
      have := v.slots (k + 1) (by simp; omega)
      rw [show q.start.val + 1#usize.val + k = q.start.val + (k + 1) by simp; omega]
      rw [this]
      simp
    · show UdpRing.Layout pay.length q.tail.val (es.map run)
      have hne' : es.map run ≠ [] := by simpa using hes
      simpa [hne'] using hlay

/-- `front` reads the oldest entry. -/
theorem front_view
    {q : Queue M P} {e : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q (e :: es) met pay) :
    Queue.front refM mutM refP mutP q = ok (some e) := by
  have hlen := v.len
  have hne : q.len ≠ 0#usize := by
    intro h; rw [h] at hlen; simp at hlen
  rw [front_spec refM mutM refP mutP q met v.hmeta hne (v.first (by simp))]
  have h0 := v.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt (v.first (by simp)), List.getElem?_eq_getElem (v.first (by simp))] at h0
  simpa using h0

/-- `front_run` reads the oldest entry's octets. -/
theorem front_run_view
    {q : Queue M P} {e : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q (e :: es) met pay) :
    ∃ r, Queue.front_run refM mutM refP mutP q = ok r ∧ r.val = octetsOf pay.val e := by
  have hlen := v.len
  have hne : q.len ≠ 0#usize := by
    intro h; rw [h] at hlen; simp at hlen
  have h0 := v.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt (v.first (by simp)), List.getElem?_eq_getElem (v.first (by simp))] at h0
  have he : met.val[q.start.val]'(v.first (by simp)) = e := by simpa using h0
  have hb : e.offset.val + e.len.val ≤ pay.length :=
    UdpRing.layout_bounds v.layout (run e) (List.mem_map.2 ⟨e, List.mem_cons_self, rfl⟩)
  unfold Queue.front_run
  obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start (v.first (by simp)))
  have hme : m = e := by rw [← he]; exact hmeq
  subst hme
  have hfp := v.fitsP
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := m.offset) (y := m.len) (by omega))
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := m.offset, «end» := i } : core.ops.range.Range Usize) pay
    (by show m.offset.val ≤ i.val; omega) (by show i.val ≤ pay.length; omega))
  refine ⟨d, ?_, ?_⟩
  · simp only [hne, ↓reduceIte, v.hmeta, bind_ok, hmv, v.hpay, hi]
    exact hd
  · rw [hdv, octetsOf, List.slice, hiv]
    show List.take (m.offset.val + m.len.val - m.offset.val) (List.drop m.offset.val pay.val) = _
    rw [Nat.add_sub_cancel_left]

/-- `clear` leaves no entry. -/
theorem clear_view
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) :
    Queue.clear refM mutM refP mutP q = ok (cleared q) ∧ View refM refP (cleared q) [] met pay :=
  ⟨clear_eq refM mutM refP mutP q, {
    hmeta := v.hmeta, hpay := v.hpay, len := rfl, room := by simp [cleared],
    start := id, slots := fun k hk => by simp at hk,
    layout := by simp [cleared, UdpRing.Layout], fitsP := v.fitsP, fitsM := v.fitsM }⟩

end UdpQueue
