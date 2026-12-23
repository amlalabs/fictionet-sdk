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

* `push_view`: `push_parts` appends one entry whose run holds the two parts,
  leaving every other entry's octets as they were, or, only when the queue
  holds an entry or the parts do not fit its octets, changes nothing;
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

/-- The octets of an entry's run. -/
def octetsOf (pay : List U8) (m : Meta) : List U8 := (pay.drop m.offset.val).take m.len.val

/-- The queue `q` holds the entries `es`, oldest first (see the module doc). -/
structure View
    (q : Queue M P) (es : List Meta) (met : Slice Meta)
    (pay : Slice U8) : Prop where
  hmeta : refM.as_ref q.meta = ok met
  hpay : refP.as_ref q.payload = ok pay
  entries : 0 < met.length
  len : q.len.val = es.length
  room : q.len.val ≤ met.length
  start : q.start.val < met.length
  slots : ∀ k (hk : k < es.length), met.val[(q.start.val + k) % met.length]? = some es[k]
  layout : UdpRing.Layout pay.length q.tail.val (es.map run)
  fitsP : pay.length + pay.length ≤ Usize.max
  fitsM : met.length + met.length ≤ Usize.max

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

/-- What `push_parts` leaves when it appends `m` with its run at `at'` of
`len` octets: the queue holds the entries `es` then that one, every other
entry's octets as they were, and the new run holds the two parts. -/
structure PushQueued (es : List Meta) (q' : Queue M P) (m : Meta) (first second pay : Slice U8)
    (at' len : Usize) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  /-- The run is as long as the two parts. -/
  len_val : len.val = first.length + second.length
  /-- The octets are as many. -/
  pay_len : pay'.length = pay.length
  /-- The queue holds `es` then the new entry. -/
  view : View refM refP q' (es ++ [{ m with offset := at', len := len }]) met' pay'
  /-- Every other entry's octets are as they were. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e
  /-- The new run holds the two parts. -/
  reads : octetsOf pay'.val { m with offset := at', len := len } = first.val ++ second.val

/-- Where `push_parts` put the new entry: its run at `offset` of `len`
octets, and the queue's entries `metas` and octets `octets` after. -/
structure PushPlace where
  /-- Where the run starts. -/
  offset : Usize
  /-- Its length. -/
  len : Usize
  /-- The entries after. -/
  metas : Slice Meta
  /-- The octets after. -/
  octets : Slice U8

/-- What `push_parts` answers on a queue holding `es`: appended (`true`,
`PushQueued`), or nothing changed (`false`), only when the queue holds an
entry or the parts do not fit its octets. -/
structure PushOut (q : Queue M P) (es : List Meta) (pay : Slice U8) (m : Meta)
    (first second : Slice U8) (b : Bool) (q' : Queue M P) : Prop where
  /-- The call. -/
  call : Queue.push_parts refM mutM refP mutP q m first second = ok (b, q')
  /-- Refused, nothing changed. -/
  full : b = false → q' = q ∧ (es ≠ [] ∨ pay.length < first.length + second.length)
  /-- Appended. -/
  queued : b = true → ∃ o : PushPlace,
    PushQueued refM refP es q' m first second pay o.offset o.len o.metas o.octets

/-- `push_parts` appends one entry holding the two parts, or, only when the
queue holds an entry or the parts do not fit its octets, changes nothing. -/
theorem push_view
    (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) (m : Meta) (first second : Slice U8) :
    ∃ b q', PushOut refM mutM refP mutP q es pay m first second b q' := by
  have hst := v.start
  have hs : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length := by
    intro h0
    refine ⟨hst, fun m' hm' => ?_⟩
    have hne : 0 < es.length := by have := v.len; omega
    have h0' := v.slots 0 hne
    rw [Nat.add_zero, Nat.mod_eq_of_lt hst, Option.mem_def] at *
    rw [hm', Option.some.injEq] at h0'
    have := UdpRing.layout_bounds v.layout (run es[0]) (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    subst h0'
    simp only [run] at this
    omega
  obtain ⟨b, q', hpo⟩ := push_parts_spec refM mutM refP mutP hM hP q m first
    second met pay v.hmeta v.hpay v.room hs (layout_tail v.layout) v.fitsM
  refine ⟨b, q', { call := hpo.call, full := fun hb => ?_, queued := fun hb => ?_ }⟩
  · obtain ⟨rfl, h⟩ := hpo.full hb
    refine ⟨rfl, ?_⟩
    rcases h with h | h | h
    · left; intro he; rw [he] at v; have := v.len; simp at this; omega
    · have := v.entries; omega
    · exact Or.inr h
  · obtain ⟨at', len, hpq'⟩ := hpo.queued hb
    have hlen := hpq'.len_val
    have hat := hpq'.fits
    have hqlt := hpq'.room
    have hpl0 := hpq'.placed_empty
    have hpl1 := hpq'.placed_after
    have hmq := hpq'.metas
    obtain ⟨pay', hpq, hpv⟩ := hpq'.payload
    have hst' := hpq'.start
    have hln := hpq'.len_succ
    have htl := hpq'.tail
    have hcap : pay'.length = pay.length := by
      simp only [Slice.length]; rw [hpv]; simp
    have hDlen : (first.val ++ second.val).length = len.val := by
      simp only [List.length_append]; simp only [Slice.length] at hlen; omega
    have hn : es.length < met.length := by have := v.len; omega
    set slot : Usize := ⟨BitVec.ofNat _ ((q.start.val + q.len.val) % met.length)⟩ with hslotdef
    have hslot : slot.val = (q.start.val + es.length) % met.length := by
      rw [hslotdef]
      show (BitVec.ofNat UScalarTy.Usize.numBits ((q.start.val + q.len.val) % met.length)).toNat = _
      rw [BitVec.toNat_ofNat, v.len]
      apply Nat.mod_eq_of_lt
      have := Nat.mod_lt (q.start.val + es.length) v.entries
      have hmx : Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      have := v.fitsM
      simp only [Slice.length] at *
      omega
    have hslotlt : slot.val < met.val.length := by
      rw [hslot]; exact Nat.mod_lt _ v.entries
    set m' : Meta := { m with offset := at', len := len } with hm'def
    have hml : (met.set slot m').length = met.length := by
      show (met.set slot m').val.length = met.val.length
      rw [Slice.set_val_eq, List.length_set]
    -- which run place chose
    have hplaced : UdpRing.Placed pay.length q.tail.val len.val
        (((es.map run).head?.map Prod.fst).getD 0) (!(es.map run).isEmpty) at'.val := by
      cases es with
      | nil => exact hpl0 (by have := v.len; simpa using this)
      | cons e es' =>
        have h0 := v.slots 0 (by simp)
        rw [Nat.add_zero, Nat.mod_eq_of_lt hst] at h0
        exact hpl1 e (by have := v.len; simp at this; omega) h0
    obtain ⟨hdis, hlay⟩ := UdpRing.place_layout v.layout hplaced
    refine ⟨{ offset := at', len := len, metas := met.set slot m', octets := pay' }, {
      len_val := hlen, pay_len := hcap,
      view := {
        hmeta := hmq, hpay := hpq, entries := ?_, len := ?_, room := ?_, start := ?_,
        slots := ?_, layout := ?_, fitsP := ?_, fitsM := ?_ }, keeps := ?_, reads := ?_ }⟩
    · rw [hml]; exact v.entries
    · rw [hln, v.len]; simp
    · rw [hln, hml, v.len]; omega
    · rw [hst', hml]; exact hst
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rw [hst', hml]
      show (met.set slot m').val[(q.start.val + k) % met.length]? = _
      rw [Slice.set_val_eq]
      by_cases hke : k = es.length
      · subst hke
        rw [← hslot, List.getElem?_set_self hslotlt]
        simp [hm'def]
      · have hk' : k < es.length := by omega
        rw [List.getElem?_set_ne (by rw [hslot]; exact fun e => mod_ne hk' hn e.symm),
          v.slots k hk', List.getElem_append_left hk']
    · rw [htl, hcap, List.map_append]
      simpa [run] using hlay
    · rw [hcap]; exact v.fitsP
    · rw [hml]; exact v.fitsM
    · intro e he
      have hd := hdis (run e) (List.mem_map.2 ⟨e, he, rfl⟩)
      unfold octetsOf
      rw [hpv]
      apply setSlice_keeps
      · rw [hDlen]; simp only [Slice.length] at hat; omega
      · rw [hDlen]; exact hd
    · unfold octetsOf
      rw [hpv]
      show ((pay.val.setSlice! at'.val (first.val ++ second.val)).drop at'.val).take len.val = _
      rw [← hDlen]
      exact setSlice_reads _ _ _ (by rw [hDlen]; simp only [Slice.length] at hat; omega)

/-- `pop` drops the oldest entry. -/
theorem pop_view
    {q : Queue M P} {e : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q (e :: es) met pay) :
    ∃ q', Queue.pop refM mutM refP mutP q = ok q' ∧ View refM refP q' es met pay := by
  have hst := v.start
  have hlen := v.len
  have hne : q.len ≠ 0#usize := by
    intro h; rw [h] at hlen; simp at hlen
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 1#usize) (by
    have := v.fitsM; scalar_tac))
  obtain ⟨i1, hi1, hi1v⟩ := wrap_slot_spec i (Slice.len met)
    (by rw [slice_len_val]; exact v.entries)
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
        hmeta := v.hmeta, hpay := v.hpay, entries := v.entries,
        len := hi2v', room := ?_, start := by simp; exact v.entries,
        slots := fun k hk => by simp at hk, layout := by simp [UdpRing.Layout], fitsP := v.fitsP,
        fitsM := v.fitsM }⟩
    rw [h0]; simp
  · have hes : es ≠ [] := by
      intro he; apply h0; apply UScalar.eq_of_val_eq; rw [hi2v', he]; rfl
    refine ⟨{ q with start := i1, len := i2 },
      (pop_effect refM mutM refP mutP _ _).mpr (.next hne hi2 h0 v.hmeta hi hi1),
      { hmeta := v.hmeta, hpay := v.hpay, entries := v.entries, len := hi2v',
        room := by have := v.room; simp only at *; omega, start := ?_, slots := ?_, layout := ?_,
        fitsP := v.fitsP, fitsM := v.fitsM }⟩
    · show i1.val < met.length
      rw [hi1v, slice_len_val]; exact Nat.mod_lt _ v.entries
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
  rw [front_spec refM mutM refP mutP q met v.hmeta hne v.start]
  have h0 := v.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt v.start, List.getElem?_eq_getElem v.start] at h0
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
  rw [Nat.add_zero, Nat.mod_eq_of_lt v.start, List.getElem?_eq_getElem v.start] at h0
  have he : met.val[q.start.val]'v.start = e := by simpa using h0
  have hb : e.offset.val + e.len.val ≤ pay.length :=
    UdpRing.layout_bounds v.layout (run e) (List.mem_map.2 ⟨e, List.mem_cons_self, rfl⟩)
  unfold Queue.front_run
  obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start v.start)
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

/-- What `push` leaves when it appends the send of `data` with its run at
`at'`: the queue holds the entries `es` then that one, every other entry's
octets as they were, and the new run holds `data`. -/
structure PushTxQueued (es : List Meta) (q' : Queue M P) (loc rem : fictionet_core.addresses.Address)
    (port : U16) (entry : Entry) (data pay : Slice U8) (at' : Usize) (met' : Slice Meta)
    (pay' : Slice U8) : Prop where
  /-- The octets are as many. -/
  pay_len : pay'.length = pay.length
  /-- The queue holds `es` then the new entry. -/
  view : View refM refP q' (es ++ [UdpBuild.queueMeta loc rem port at' (Slice.len data) entry]) met' pay'
  /-- Every other entry's octets are as they were. -/
  keeps : ∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e
  /-- The new run holds `data`. -/
  reads : octetsOf pay'.val (UdpBuild.queueMeta loc rem port at' (Slice.len data) entry) = data.val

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
  /-- Appended. -/
  queued : b = true → ∃ (at' : Usize) (met' : Slice Meta) (pay' : Slice U8),
    PushTxQueued refM refP es q' loc rem port entry data pay at' met' pay'

/-- `push` appends one entry holding `data`, or, when `place` finds no room,
changes nothing. -/
theorem push_tx_view
    (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (data : Slice U8) :
    ∃ b q', PushTxOut refM mutM refP mutP q es pay loc rem port entry data b q' := by
  have hst := v.start
  have hs : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length := by
    intro h0
    refine ⟨hst, fun m' hm' => ?_⟩
    have hne : 0 < es.length := by have := v.len; omega
    have h0' := v.slots 0 hne
    rw [Nat.add_zero, Nat.mod_eq_of_lt hst, Option.mem_def] at *
    rw [hm', Option.some.injEq] at h0'
    have := UdpRing.layout_bounds v.layout (run es[0]) (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
    subst h0'
    simp only [run] at this
    omega
  have hdl := slice_len_val data
  obtain ⟨o, hplace, hpo⟩ := place_spec refM mutM refP mutP q (Slice.len data) met pay
    v.hmeta v.hpay v.room hs (layout_tail v.layout)
  rcases o with _ | at'
  · refine ⟨false, q, { call := ?_, full := fun _ => ⟨rfl, ?_⟩, queued := (fun h => by cases h) }⟩
    · unfold Queue.push Queue.reserve
      simp [hplace]
    · rcases hpo with hne | h0 | hlt
      · left; intro he; subst he; have hv := v.len
        exact hne (by simpa using hv.symm)
      · exact absurd h0 (Nat.ne_of_gt v.entries)
      · right; rw [hdl] at hlt; exact hlt
  · have hat := hpo.fits
    have hqlt := hpo.room
    have hpl0 := hpo.placed_empty
    have hpl1 := hpo.placed_after
    have hlen : (Slice.len data).val = data.length := hdl
    obtain ⟨backM, hmutM, hbM⟩ := lawful_of hM v.hmeta
    obtain ⟨backP, hmutP, hbP⟩ := lawful_of hP v.hpay
    have hn : es.length < met.length := by have := v.len; omega
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := q.len) (by
      have := v.fitsM; omega))
    obtain ⟨slot, hslot, hslotv⟩ := wrap_slot_spec s1 (Slice.len met)
      (by rw [slice_len_val]; exact v.entries)
    have hslot_eq : slot.val = (q.start.val + es.length) % met.length := by
      rw [hslotv, hs1v, slice_len_val, v.len]
    have hslotlt : slot.val < met.length := by
      rw [hslot_eq]; exact Nat.mod_lt _ v.entries
    set m' : Meta := (UdpBuild.queueMeta loc rem port at' (Slice.len data) entry) with hm'def
    obtain ⟨met', hupd, hmet'v⟩ := ok_of_spec (Slice.update_spec met slot m' hslotlt)
    have hml : met'.length = met.length := by
      show met'.val.length = met.val.length
      rw [hmet'v, Slice.set_val_eq, List.length_set]
    obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec (Usize.add_spec (x := q.len) (y := 1#usize) (by
      have := v.fitsM; scalar_tac))
    obtain ⟨tail1, htail1, htail1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := Slice.len data) (by
      have := v.fitsP; omega))
    have hres : Queue.reserve refM mutM refP mutP q loc rem port entry (Slice.len data) =
        ok (some at', { q with «meta» := backM met', len := len1, tail := tail1 }) := by
      unfold Queue.reserve
      simp [hplace, v.hmeta, hs1, hslot, hmutM, ← hm'def, hupd, hlen1, htail1]
    obtain ⟨sp, imb, hsp, hspf⟩ := range_mut_spec
        ({ start := at', «end» := tail1 } : core.ops.range.Range Usize) pay
        (by show at'.val ≤ tail1.val; omega) (by show tail1.val ≤ pay.length; omega)
    have hspv := hspf.val
    have hspl := hspf.length
    have himb := hspf.write
    obtain ⟨s2, hs2, hs2e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 sp data (by rw [hspl]; show tail1.val - at'.val = data.length; omega))
    set pay' : Slice U8 := imb s2 with hpay'def
    have hpay'v : pay'.val = pay.val.setSlice! at'.val data.val := by
      rw [hpay'def, himb, Slice.setSlice!_val, hs2e]
    have hcap : pay'.length = pay.length := by
      show pay'.val.length = pay.val.length
      rw [hpay'v, List.length_setSlice!]
    have hpush : Queue.push refM mutM refP mutP q loc rem port entry data =
        ok (true, { q with «meta» := backM met', payload := backP pay', len := len1, tail := tail1 }) := by
      unfold Queue.push
      simp [hres, hmutP, htail1, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hsp, hs2, hpay'def]
    have hplaced : UdpRing.Placed pay.length q.tail.val (Slice.len data).val
        (((es.map run).head?.map Prod.fst).getD 0) (!(es.map run).isEmpty) at'.val := by
      cases es with
      | nil => exact hpl0 (by have := v.len; simpa using this)
      | cons e es' =>
        have h0 := v.slots 0 (by simp)
        rw [Nat.add_zero, Nat.mod_eq_of_lt hst] at h0
        exact hpl1 e (by have := v.len; simp at this; omega) h0
    obtain ⟨hdis, hlay⟩ := UdpRing.place_layout v.layout hplaced
    refine ⟨true, _, {
        call := hpush, full := fun h => (by cases h), queued := fun _ => ⟨at', met', pay',
      { pay_len := hcap, view := {
          hmeta := hbM met' hml, hpay := hbP pay' hcap, entries := ?_,
          len := ?_, room := ?_, start := ?_, slots := ?_, layout := ?_, fitsP := ?_, fitsM := ?_ },
        keeps := ?_, reads := ?_ }⟩ }⟩
    · rw [hml]; exact v.entries
    · rw [hlen1v, v.len]; simp
    · rw [hlen1v, hml, v.len]; simp; omega
    · rw [hml]; exact hst
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rw [hml, hmet'v, Slice.set_val_eq]
      by_cases hke : k = es.length
      · subst hke
        rw [← hslot_eq, List.getElem?_set_self (by simpa [Slice.length] using hslotlt)]
        simp [hm'def]
      · have hk' : k < es.length := by omega
        rw [List.getElem?_set_ne (by rw [hslot_eq]; exact fun e => mod_ne hk' hn e.symm),
          v.slots k hk', List.getElem_append_left hk']
    · show UdpRing.Layout pay'.length tail1.val ((es ++ [m']).map run)
      rw [htail1v, hcap, List.map_append]
      simpa [run, hm'def] using hlay
    · rw [hcap]; exact v.fitsP
    · rw [hml]; exact v.fitsM
    · intro e he
      have hd := hdis (run e) (List.mem_map.2 ⟨e, he, rfl⟩)
      unfold octetsOf
      rw [hpay'v]
      apply setSlice_keeps
      · simp only [Slice.length] at hat hlen ⊢; omega
      · show UdpRing.Disjoint (at'.val, data.length) (run e)
        rw [← hlen]; exact hd
    · unfold octetsOf
      rw [hpay'v]
      show ((pay.val.setSlice! at'.val data.val).drop at'.val).take (Slice.len data).val = data.val
      rw [hlen]
      exact setSlice_reads _ _ _ (by simp only [Slice.length] at hat hlen ⊢; omega)

/-- A `push` that found no room gave the queue back, whatever the queue holds. -/
theorem push_refused {q q' : Queue M P} {loc rem : fictionet_core.addresses.Address} {port : U16} {entry : Entry}
    {data : Slice U8} (push : Queue.push refM mutM refP mutP q loc rem port entry data = ok (false, q')) :
    q' = q := by
  unfold Queue.push at push
  obtain ⟨⟨place, q1⟩, reserve, push⟩ := Library.bind_ok_inv push
  cases place with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj push)
    unfold Queue.reserve at reserve
    obtain ⟨found, _, reserve⟩ := Library.bind_ok_inv reserve
    cases found with
    | none => exact (Prod.mk.inj (Library.ok_inj reserve)).2.symm
    | some _ =>
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨⟨_, _⟩, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      cases (Prod.mk.inj (Library.ok_inj reserve)).1
  | some _ =>
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
    cases (Prod.mk.inj (Library.ok_inj push)).1

/-- `clear` leaves no entry. -/
theorem clear_view
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) :
    Queue.clear refM mutM refP mutP q = ok (cleared q) ∧ View refM refP (cleared q) [] met pay :=
  ⟨clear_eq refM mutM refP mutP q, {
    hmeta := v.hmeta, hpay := v.hpay, entries := v.entries, len := rfl, room := by simp [cleared],
    start := by simp [cleared]; exact v.entries, slots := fun k hk => by simp at hk,
    layout := by simp [cleared, UdpRing.Layout], fitsP := v.fitsP, fitsM := v.fitsM }⟩

end UdpQueue
