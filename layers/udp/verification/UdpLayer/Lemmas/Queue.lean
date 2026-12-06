import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Record.Build.Meta
import UdpLayer.Effect.QueuePop
import UdpLayer.Effect.QueueClear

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
    second met pay v.hmeta v.hpay v.room hs (layout_tail v.layout) v.fitsP v.fitsM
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
    refine ⟨{ q with start := 0#usize, len := i2, tail := 0#usize, fragment := none },
      (pop_effect refM mutM refP mutP _ _).mpr (.last hne hi2 h0), {
        hmeta := v.hmeta, hpay := v.hpay, entries := v.entries,
        len := hi2v', room := ?_, start := by simp; exact v.entries,
        slots := fun k hk => by simp at hk, layout := by simp [UdpRing.Layout], fitsP := v.fitsP,
        fitsM := v.fitsM }⟩
    rw [h0]; simp
  · have hes : es ≠ [] := by
      intro he; apply h0; apply UScalar.eq_of_val_eq; rw [hi2v', he]; rfl
    refine ⟨{ q with start := i1, len := i2, fragment := none },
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
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (data : Slice U8)
    (hover : pay.length + data.length ≤ Usize.max) :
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
    v.hmeta v.hpay v.room hs (layout_tail v.layout) (by rw [hdl]; exact hover)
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

/-- `clear` leaves no entry. -/
theorem clear_view
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) :
    Queue.clear refM mutM refP mutP q = ok (cleared q) ∧ View refM refP (cleared q) [] met pay :=
  ⟨clear_eq refM mutM refP mutP q, {
    hmeta := v.hmeta, hpay := v.hpay, entries := v.entries, len := rfl, room := by simp [cleared],
    start := by simp [cleared]; exact v.entries, slots := fun k hk => by simp at hk,
    layout := by simp [cleared, UdpRing.Layout], fitsP := v.fitsP, fitsM := v.fitsM }⟩

/-! ## Checking the sources of queued sends

`Queue::check_sources` rewrites the source check of each queued send's entry
(`Entry::Outbound`'s `source`) and nothing else. -/

/-- The parts an `Entry::Outbound` carries: Source Port, source check, TOS,
TTL and DF flag. -/
structure _root_.UdpLayerSim.Outbound where
  srcPort : U16
  check : SourceCheck
  tos : U8
  ttl : Option U8
  df : Bool

/-- `m`'s entry is `Entry::Outbound` with the parts `o`, its source check not
`SourceCheck::Unspecified`, and the entry `e` is it with the source check
`sc'`, what `check` answers against `s4`, `s6` and `ad` when the source and
remote are of one family. -/
structure Rechecked (s4 : U32) (s6 : U128) (ad : memory.Addresses) (m : Meta) (e : Entry)
    (o : UdpLayerSim.Outbound) (sc' : SourceCheck) : Prop where
  /-- `m`'s entry is outbound, with the parts `o`. -/
  outbound : m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df
  /-- Its source check is not `Unspecified`. -/
  specified : o.check ≠ .Unspecified
  /-- `e` is it with the source check `sc'`. -/
  rewritten : e = .Outbound o.srcPort sc' o.tos o.ttl o.df
  /-- `sc'` is what `check` answers when the source and remote are of one family. -/
  checked : same_family m.local m.remote = ok true → check s4 s6 ad m.local = ok sc'

/-- `m'` is `m` with at most its source check changed, to what `check`
answers against `s4`, `s6` and `ad` when the source and remote are of one
family; an entry that names the unspecified address under the bootstrap
permission (`SourceCheck::Unspecified`) keeps its mark. -/
structure SameBut (s4 : U32) (s6 : U128) (ad : memory.Addresses) (m m' : Meta) : Prop where
  /-- `m'` is `m` but for its entry. -/
  rest : m' = { m with entry := m'.entry }
  /-- Its entry is `m`'s, or `m`'s rechecked. -/
  entry : m'.entry = m.entry ∨ ∃ o sc', Rechecked s4 s6 ad m m'.entry o sc'

theorem sameBut_refl (s4 : U32) (s6 : U128) (ad : memory.Addresses) (m : Meta) :
    SameBut s4 s6 ad m m := { rest := rfl, entry := Or.inl rfl }

theorem holds_total (s4 : U32) (s6 : U128) (ad : memory.Addresses)
    (a : fictionet_core.addresses.Address) : ∃ b, holds s4 s6 ad a = ok b := by
  unfold holds
  rcases a with o | o
  · obtain ⟨g, hg, -⟩ := group4_spec s4
    obtain ⟨h, hh, -⟩ := held4_spec ad.v4 (core.num.U32.from_be_bytes o)
    obtain ⟨g', hg', -⟩ := group4_spec (core.num.U32.from_be_bytes o)
    exact ⟨_, by simp only [lift, bind_ok, hg, hh, hg']; rfl⟩
  · obtain ⟨g, hg, -⟩ := group6_spec s6
    obtain ⟨h, hh, -⟩ := held6_spec ad.v6 (core.num.U128.from_be_bytes o)
    obtain ⟨g', hg', -⟩ := group6_spec (core.num.U128.from_be_bytes o)
    exact ⟨_, by simp only [lift, bind_ok, hg, hh, hg']; rfl⟩

theorem check_total (s4 : U32) (s6 : U128) (ad : memory.Addresses)
    (a : fictionet_core.addresses.Address) : ∃ sc, check s4 s6 ad a = ok sc := by
  obtain ⟨b, hb⟩ := holds_total s4 s6 ad a
  unfold check
  rcases a with o | o
  · obtain ⟨g, hg, -⟩ := group4_spec s4
    by_cases h0 : core.num.U32.from_be_bytes o = 0#u32
    · simp only [lift, bind_ok, h0, ↓reduceIte, hg]
      split <;> exact ⟨_, rfl⟩
    · simp only [lift, bind_ok, h0, ↓reduceIte, hb]
      split <;> exact ⟨_, rfl⟩
  · obtain ⟨g, hg, -⟩ := group6_spec s6
    by_cases h0 : core.num.U128.from_be_bytes o = 0#u128
    · simp only [lift, bind_ok, h0, ↓reduceIte, hg]
      split <;> exact ⟨_, rfl⟩
    · simp only [lift, bind_ok, h0, ↓reduceIte, hb]
      split <;> exact ⟨_, rfl⟩

theorem same_family_total (a b : fictionet_core.addresses.Address) : ∃ r, same_family a b = ok r := by
  unfold same_family
  rcases a with _ | _ <;> rcases b with _ | _ <;> exact ⟨_, rfl⟩

/-- What the loop of `check_sources` leaves from entry `seen` on: entries
`met'` as many as `met`, the slots before `seen` as they were, and each
queued entry's slot from `seen` on with at most its source check changed. -/
structure ChecksLoopOut (s4 : U32) (s6 : U128) (ad : memory.Addresses) (start len entries : Usize)
    (es : List Meta) (seen : Usize) (t : M) (met : Slice Meta) (t' : M) (met' : Slice Meta) : Prop where
  /-- The call. -/
  call : Queue.check_sources_loop refM mutM t start len s4 s6 ad entries seen = ok t'
  /-- The entries written. -/
  metas : refM.as_ref t' = ok met'
  /-- As many entries. -/
  length : met'.length = met.length
  /-- The slots before `seen` keep what they hold. -/
  before : ∀ j, j < seen.val → met'.val[(start.val + j) % entries.val]? =
    met.val[(start.val + j) % entries.val]?
  /-- Each queued entry from `seen` on has at most its source check changed. -/
  after : ∀ j (hj : j < es.length), seen.val ≤ j →
    ∃ m', met'.val[(start.val + j) % entries.val]? = some m' ∧ SameBut s4 s6 ad es[j] m'

/-- The loop of `check_sources`: from entry `seen` on, each queued entry's
slot is rewritten with at most its source check changed; the slots before
`seen` keep what they hold. -/
theorem check_sources_loop_spec
    (hM : Lawful refM mutM)
    (s4 : U32) (s6 : U128) (ad : memory.Addresses) (start len entries : Usize)
    (hent : 0 < entries.val) (hlen : len.val ≤ entries.val) (hst : start.val < entries.val)
    (hfit : entries.val + entries.val ≤ Usize.max) (es : List Meta) (hes : es.length = len.val) :
    ∀ (k : Nat) (seen : Usize) (t : M) (met : Slice Meta), len.val - seen.val = k →
      seen.val ≤ len.val → refM.as_ref t = ok met → met.length = entries.val →
      (∀ j (hj : j < es.length), seen.val ≤ j →
        met.val[(start.val + j) % entries.val]? = some es[j]) →
      ∃ t' met', ChecksLoopOut refM mutM s4 s6 ad start len entries es seen t met t' met' := by
  intro k
  induction k with
  | zero =>
    intro seen t met hk hle hm hml _
    have hs : seen.val = len.val := by omega
    refine ⟨t, met, {
      call := ?_, metas := hm, length := rfl, before := fun _ _ => rfl,
      after := fun j hj hj' => by omega }⟩
    unfold Queue.check_sources_loop
    have : ¬ seen < len := by scalar_tac
    simp [this]
  | succ k ih =>
    intro seen t met hk hle hm hml hslots
    have hlt : seen.val < len.val := by omega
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
    obtain ⟨seen1, hseen1, hseen1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize)
      (by scalar_tac))
    have hseen1' : seen1.val = seen.val + 1 := by rw [hseen1v]; rfl
    have hm_es : m = es[seen.val] := by rw [hmv, ← hmeq]
    -- slots other than this one are untouched by writing it
    have hother : ∀ j, j < es.length → j ≠ seen.val →
        (start.val + j) % entries.val ≠ slot.val := by
      intro j hj hne
      rw [hsl]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact UdpQueue.mod_ne h (by omega)
      · exact fun e => UdpQueue.mod_ne h (by omega) e.symm
    cases hent' : m.entry with
    | Outbound sp sc tos hl df =>
      cases sc
      case Unspecified =>
        obtain ⟨back, hmut, hback⟩ := lawful_of hM hm
        set s2 := met.set slot m with hs2
        have hs2l : s2.length = met.length := by rw [hs2]; simp
        have hm2 : refM.as_ref (back s2) = ok s2 := hback s2 hs2l
        have hs2v : ∀ j (hj : j < es.length), seen1.val ≤ j →
            s2.val[(start.val + j) % entries.val]? = some es[j] := by
          intro j hj hj'
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j hj (by omega)
          rw [hs2, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
          exact hslots j hj (by omega)
        obtain ⟨t', met', hih⟩ := ih seen1 (back s2) s2 (by omega) (by omega) hm2 (by rw [hs2l, hml]) hs2v
        have hloop := hih.call
        have hml' := hih.length
        have hkeep := hih.before
        have hnew := hih.after
        have hmm : ({ m with entry := Entry.Outbound sp SourceCheck.Unspecified tos hl df } : Meta) = m := by
          rw [← hent']
        refine ⟨t', met', {
          call := ?_, metas := hih.metas, length := by rw [hml', hs2l],
          before := fun j hj => ?_, after := fun j hj hj' => ?_ }⟩
        · unfold Queue.check_sources_loop
          have hc : seen < len := by scalar_tac
          simp [hc, hi2, hslot, hm, hmi, hent', hmut, hseen1, Slice.index_mut_usize, hmm]
          exact hloop
        · rw [hkeep j (by omega), hs2, Slice.set_val_eq]
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j (by omega) (by omega)
          rw [List.getElem?_set_ne (Ne.symm hne)]
        · by_cases hjs : j = seen.val
          · subst hjs
            refine ⟨m, ?_, by rw [hm_es]; exact sameBut_refl _ _ _ _⟩
            rw [hkeep seen.val (by omega), hs2, Slice.set_val_eq, ← hsl,
              List.getElem?_set_self (by simpa using hslotlt)]
          · exact hnew j hj (by omega)
      all_goals
        obtain ⟨scx, hscx, hscxu⟩ : ∃ scx, m.entry = .Outbound sp scx tos hl df ∧
            scx ≠ .Unspecified := ⟨_, hent', fun h => by cases h⟩
        obtain ⟨fam, hfam⟩ := same_family_total m.local m.remote
        obtain ⟨sc', hsc'⟩ : ∃ sc', (if fam then check s4 s6 ad m.local else ok SourceCheck.Unchecked) =
            ok sc' := by
          cases fam
          · exact ⟨_, rfl⟩
          · obtain ⟨x, hx⟩ := check_total s4 s6 ad m.local
            exact ⟨x, by simp [hx]⟩
        obtain ⟨back, hmut, hback⟩ := lawful_of hM hm
        set m' : Meta := { m with entry := .Outbound sp sc' tos hl df } with hm'def
        set s2 := met.set slot m' with hs2
        have hs2l : s2.length = met.length := by rw [hs2]; simp
        have hm2 : refM.as_ref (back s2) = ok s2 := hback s2 hs2l
        have hs2v : ∀ j (hj : j < es.length), seen1.val ≤ j →
            s2.val[(start.val + j) % entries.val]? = some es[j] := by
          intro j hj hj'
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j hj (by omega)
          rw [hs2, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
          exact hslots j hj (by omega)
        obtain ⟨t', met', hih⟩ := ih seen1 (back s2) s2 (by omega) (by omega) hm2 (by rw [hs2l, hml]) hs2v
        have hloop := hih.call
        have hml' := hih.length
        have hkeep := hih.before
        have hnew := hih.after
        refine ⟨t', met', {
          call := ?_, metas := hih.metas, length := by rw [hml', hs2l],
          before := fun j hj => ?_, after := fun j hj hj' => ?_ }⟩
        · unfold Queue.check_sources_loop
          have hc : seen < len := by scalar_tac
          simp [hc, hi2, hslot, hm, hmi, hent', hfam, hsc', hmut, hseen1, Slice.index_mut_usize]
          exact hloop
        · rw [hkeep j (by omega), hs2, Slice.set_val_eq]
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j (by omega) (by omega)
          rw [List.getElem?_set_ne (Ne.symm hne)]
        · by_cases hjs : j = seen.val
          · subst hjs
            refine ⟨m', ?_,
              { rest := by rw [hm'def, hm_es]
                entry := Or.inr ⟨{ srcPort := sp, check := scx, tos := tos, ttl := hl, df := df }, sc',
                  { outbound := by rw [← hm_es]; exact hscx, specified := hscxu,
                    rewritten := by rw [hm'def], checked := ?_ }⟩ }⟩
            · rw [hkeep seen.val (by omega), hs2, Slice.set_val_eq, ← hsl,
                List.getElem?_set_self (by simpa using hslotlt)]
            · intro hsf
              rw [← hm_es, hfam, Result.ok.injEq] at hsf
              subst hsf
              rw [← hm_es]
              simpa using hsc'
          · exact hnew j hj (by omega)
    | Datagram _ _ _ =>
      obtain ⟨t', met', hih⟩ :=
        ih seen1 t met (by omega) (by omega) hm hml (fun j hj hj' => hslots j hj (by omega))
      have hloop := hih.call
      have hkeep := hih.before
      have hnew := hih.after
      refine ⟨t', met', {
        call := ?_, metas := hih.metas, length := hih.length,
        before := fun j hj => hkeep j (by omega), after := fun j hj hj' => ?_ }⟩
      · unfold Queue.check_sources_loop
        have hc : seen < len := by scalar_tac
        simp only [hc, ↓reduceIte, hi2, bind_ok, hslot, hm, hmi, hent', hseen1]
        exact hloop
      · by_cases hjs : j = seen.val
        · subst hjs
          refine ⟨es[seen.val], ?_, sameBut_refl _ _ _ _⟩
          rw [hkeep seen.val (by omega)]
          exact hslots seen.val hseen (le_refl _)
        · exact hnew j hj (by omega)

/-- What `check_sources` leaves of a queue `q` holding `es`: `q'`, the same
octets, positions and length, holding `es'`, each entry of `es` with at most
its source check changed. -/
structure CheckSourcesOut (q : Queue M P) (es : List Meta) (pay : Slice U8) (s4 : U32) (s6 : U128)
    (ad : memory.Addresses) (q' : Queue M P) (es' : List Meta) (met' : Slice Meta) : Prop where
  /-- The call. -/
  call : Queue.check_sources refM mutM refP mutP q s4 s6 ad = ok q'
  /-- The octets are the same store. -/
  payload : q'.payload = q.payload
  /-- The start is the same. -/
  start : q'.start = q.start
  /-- The length is the same. -/
  len : q'.len = q.len
  /-- The tail is the same. -/
  tail : q'.tail = q.tail
  /-- The queue holds `es'`. -/
  view : View refM refP q' es' met' pay
  /-- Each entry has at most its source check changed. -/
  same_but : List.Forall₂ (SameBut s4 s6 ad) es es'

/-- `check_sources` leaves the queue holding the same entries but for their
source checks. -/
theorem check_sources_view
    (hM : Lawful refM mutM)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) (s4 : U32) (s6 : U128) (ad : memory.Addresses) :
    ∃ q' es' met', CheckSourcesOut refM mutM refP mutP q es pay s4 s6 ad q' es' met' := by
  have hml := slice_len_val met
  obtain ⟨t', met', hlo⟩ :=
    check_sources_loop_spec refM mutM hM s4 s6 ad q.start q.len (Slice.len met)
      (by rw [hml]; exact v.entries) (by rw [hml]; exact v.room) (by rw [hml]; exact v.start)
      (by rw [hml]; exact v.fitsM) es v.len.symm (q.len.val - 0) 0#usize q.meta met
      (by simp) (by simp) v.hmeta hml.symm
      (fun j hj _ => by rw [hml]; exact v.slots j hj)
  have hloop := hlo.call
  have hm' := hlo.metas
  have hml' := hlo.length
  have hnew := hlo.after
  have hpick : ∀ j (hj : j < es.length), ∃ m', met'.val[(q.start.val + j) % met.length]? = some m' ∧
      SameBut s4 s6 ad es[j] m' := fun j hj => by rw [← hml]; exact hnew j hj (Nat.zero_le _)
  choose f hf using hpick
  set es' := List.ofFn (fun j : Fin es.length => f j.val j.isLt) with hes'
  have hlen' : es'.length = es.length := by simp [hes']
  refine ⟨{ q with «meta» := t' }, es', met', {
    call := ?_, payload := rfl, start := rfl, len := rfl,
    tail := rfl, view := ?_, same_but := ?_ }⟩
  · unfold Queue.check_sources
    simp only [v.hmeta, bind_ok, hloop]
  · have hrun : es'.map run = es.map run := by
      apply List.ext_getElem (by simp [hlen'])
      intro j h1 h2
      simp only [List.getElem_map, hes', List.getElem_ofFn]
      have he := (hf j (by simpa using h2)).2.rest
      rw [he]; rfl
    refine {
      hmeta := hm', hpay := v.hpay, entries := by rw [hml']; exact v.entries,
      len := by rw [hlen']; exact v.len, room := by rw [hml']; exact v.room,
      start := by rw [hml']; exact v.start, slots := fun j hj => ?_,
      layout := by rw [hrun]; exact v.layout, fitsP := v.fitsP, fitsM := by rw [hml']; exact v.fitsM }
    have hj' : j < es.length := by rw [← hlen']; exact hj
    rw [hml']
    simp only [hes', List.getElem_ofFn]
    exact (hf j hj').1
  · rw [List.forall₂_iff_get]
    refine ⟨hlen'.symm, fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, hes', List.getElem_ofFn]
    exact (hf j h1).2

/-- What `Socket::check_source` leaves of `s`, whose send queue holds `es`:
`s'`, the same port, addresses, receive queue, deferral, bootstrap mode and
send queue positions, its send queue holding `es'`, each entry of `es` with
at most its source check changed. -/
structure CheckSourceOut (s : Socket M P) (es : List Meta) (pay : Slice U8) (s4 : U32) (s6 : U128)
    (ad : memory.Addresses) (s' : Socket M P) (es' : List Meta) (met' : Slice Meta) : Prop where
  /-- The call. -/
  call : Socket.check_source refM mutM refP mutP s s4 s6 ad = ok s'
  /-- The port is the same. -/
  port : s'.port = s.port
  /-- The address is the same. -/
  address : s'.address = s.address
  /-- The remote is the same. -/
  remote : s'.remote = s.remote
  /-- The receive queue is the same. -/
  rx : s'.rx = s.rx
  /-- The deferral is the same. -/
  deferred : s'.deferred = s.deferred
  /-- The bootstrap mode is the same. -/
  bootstrap : s'.bootstrap = s.bootstrap
  /-- The send queue's octets are the same store. -/
  tx_payload : s'.tx.payload = s.tx.payload
  /-- Its start is the same. -/
  tx_start : s'.tx.start = s.tx.start
  /-- Its length is the same. -/
  tx_len : s'.tx.len = s.tx.len
  /-- Its tail is the same. -/
  tx_tail : s'.tx.tail = s.tx.tail
  /-- It holds `es'`. -/
  view : View refM refP s'.tx es' met' pay
  /-- Each entry has at most its source check changed. -/
  same_but : List.Forall₂ (SameBut s4 s6 ad) es es'

/-- `Socket::check_source` changes only the socket's checked flags and the
source checks of its queued sends: its port, addresses, receive queue and
the rest of its send queue stay. -/
theorem check_source_view
    (hM : Lawful refM mutM) (s : Socket M P)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP s.tx es met pay)
    (s4 : U32) (s6 : U128) (ad : memory.Addresses) :
    ∃ s' es' met', CheckSourceOut refM mutM refP mutP s es pay s4 s6 ad s' es' met' := by
  obtain ⟨q', es', met', hqo⟩ := check_sources_view refM mutM refP mutP hM v s4 s6 ad
  have hq := hqo.call
  rcases ha : s.address with _ | a
  · obtain ⟨c4, hc4⟩ := check_total s4 s6 ad (.V4 (Array.repeat 4#usize 0#u8))
    obtain ⟨c6, hc6⟩ := check_total s4 s6 ad (.V6 (Array.repeat 16#usize 0#u8))
    refine ⟨{ s with address := none, checked4 := c4, checked6 := c6, tx := q' }, es', met',
      { call := ?_, port := rfl, address := ha.symm, remote := rfl, rx := rfl, deferred := rfl,
        bootstrap := rfl, tx_payload := hqo.payload, tx_start := hqo.start, tx_len := hqo.len,
        tx_tail := hqo.tail, view := hqo.view, same_but := hqo.same_but }⟩
    unfold Socket.check_source
    simp [ha, hc4, hc6, hq]
  · obtain ⟨ca, hca⟩ := check_total s4 s6 ad a
    rcases a with o | o
    · refine ⟨{ s with checked4 := ca, checked6 := SourceCheck.Unchecked, tx := q' }, es', met',
        { call := ?_, port := rfl, address := rfl, remote := rfl, rx := rfl, deferred := rfl,
          bootstrap := rfl, tx_payload := hqo.payload, tx_start := hqo.start, tx_len := hqo.len,
          tx_tail := hqo.tail, view := hqo.view, same_but := hqo.same_but }⟩
      unfold Socket.check_source
      simp [ha, hca, hq]
    · refine ⟨{ s with checked4 := SourceCheck.Unchecked, checked6 := ca, tx := q' }, es', met',
        { call := ?_, port := rfl, address := rfl, remote := rfl, rx := rfl, deferred := rfl,
          bootstrap := rfl, tx_payload := hqo.payload, tx_start := hqo.start, tx_len := hqo.len,
          tx_tail := hqo.tail, view := hqo.view, same_but := hqo.same_but }⟩
      unfold Socket.check_source
      simp [ha, hca, hq]

#print axioms push_view
#print axioms check_source_view
#print axioms check_sources_view
#print axioms push_tx_view
#print axioms pop_view
#print axioms front_view
#print axioms front_run_view
#print axioms clear_view

end UdpQueue
