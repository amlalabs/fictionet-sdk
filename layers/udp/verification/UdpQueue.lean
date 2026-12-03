import UdpLayerRfc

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

/-- An entry's run: its offset and length. -/
def run (m : Meta) : Nat × Nat := (m.offset.val, m.len.val)

/-- The octets of an entry's run. -/
def octetsOf (pay : List U8) (m : Meta) : List U8 := (pay.drop m.offset.val).take m.len.val

/-- The queue `q` holds the entries `es`, oldest first (see the module doc). -/
structure View {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (q : Queue M P) (es : List Meta) (met : Slice Meta)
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
    obtain ⟨u, w, he, hu, cu, eu, hw⟩ := h
    obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil hu
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have := UdpRing.lastEnd_ge r us cu
    rcases hw with ⟨-, ht⟩ | ⟨-, -, -, -, -, -, htlt⟩ <;> omega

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

/-- `push_parts` appends one entry holding the two parts, or, only when the
queue holds an entry or the parts do not fit its octets, changes nothing. -/
theorem push_view {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) (m : Meta) (first second : Slice U8) :
    ∃ b q', Queue.push_parts refM mutM refP mutP q m first second = ok (b, q') ∧
      (b = false → q' = q ∧ (es ≠ [] ∨ pay.length < first.length + second.length)) ∧
      (b = true → ∃ (at' len : Usize) (met' : Slice Meta) (pay' : Slice U8),
        len.val = first.length + second.length ∧ pay'.length = pay.length ∧
        View refM refP q' (es ++ [{ m with offset := at', len := len }]) met' pay' ∧
        (∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e) ∧
        octetsOf pay'.val { m with offset := at', len := len } = first.val ++ second.val) := by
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
  obtain ⟨b, q', hpush, hfalse, htrue⟩ := push_parts_spec refM mutM refP mutP hM hP q m first
    second met pay v.hmeta v.hpay v.room hs (layout_tail v.layout) v.fitsP v.fitsM
  refine ⟨b, q', hpush, fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨rfl, h⟩ := hfalse hb
    refine ⟨rfl, ?_⟩
    rcases h with h | h | h
    · left; intro he; rw [he] at v; have := v.len; simp at this; omega
    · have := v.entries; omega
    · exact Or.inr h
  · obtain ⟨at', len, hlen, hat, hqlt, hpl0, hpl1, hmq, ⟨pay', hpq, hpv⟩, hst', hln, htl⟩ :=
      htrue hb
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
    refine ⟨at', len, met.set slot m', pay', hlen, hcap, ⟨hmq, hpq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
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
theorem pop_view {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    {q : Queue M P} {e : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q (e :: es) met pay) :
    ∃ q', Queue.pop refM mutM refP mutP q = ok q' ∧ View refM refP q' es met pay := by
  have hst := v.start
  have hlen := v.len
  have hne : q.len ≠ 0#usize := by
    intro h; rw [h] at hlen; simp at hlen
  unfold Queue.pop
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
      by simp [hne, hi2, h0], ⟨v.hmeta, v.hpay, v.entries, hi2v', ?_,
        by simp; exact v.entries, fun k hk => by simp at hk, by simp [UdpRing.Layout],
        v.fitsP, v.fitsM⟩⟩
    rw [h0]; simp
  · have hes : es ≠ [] := by
      intro he; apply h0; apply UScalar.eq_of_val_eq; rw [hi2v', he]; rfl
    refine ⟨{ q with start := i1, len := i2, fragment := none }, by simp [hne, v.hmeta, hi, hi1, hi2, h0],
      ⟨v.hmeta, v.hpay, v.entries, hi2v', by have := v.room; simp only at *; omega, ?_, ?_, ?_,
        v.fitsP, v.fitsM⟩⟩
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
theorem front_view {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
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
theorem front_run_view {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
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

/-- `push` appends one entry holding `data`, or, when `place` finds no room,
changes nothing. -/
theorem push_tx_view {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay)
    (loc rem : fictionet_core.addresses.Address) (port : U16) (entry : Entry) (data : Slice U8)
    (hover : pay.length + data.length ≤ Usize.max) :
    ∃ b q', Queue.push refM mutM refP mutP q loc rem port entry data = ok (b, q') ∧
      (b = false → q' = q ∧ (es ≠ [] ∨ pay.length < data.length)) ∧
      (b = true → ∃ (at' : Usize) (met' : Slice Meta) (pay' : Slice U8),
        pay'.length = pay.length ∧
        View refM refP q' (es ++ [⟨loc, rem, port, at', Slice.len data, entry⟩]) met' pay' ∧
        (∀ e ∈ es, octetsOf pay'.val e = octetsOf pay.val e) ∧
        octetsOf pay'.val ⟨loc, rem, port, at', Slice.len data, entry⟩ = data.val) := by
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
  · refine ⟨false, q, ?_, fun _ => ⟨rfl, ?_⟩, fun h => by cases h⟩
    · unfold Queue.push Queue.reserve
      simp [hplace]
    · rcases hpo with hne | h0 | hlt
      · left; intro he; subst he; have hv := v.len
        exact hne (by simpa using hv.symm)
      · exact absurd h0 (Nat.ne_of_gt v.entries)
      · right; rw [hdl] at hlt; exact hlt
  · obtain ⟨hat, hqlt, hpl0, hpl1⟩ := hpo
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
    set m' : Meta := ⟨loc, rem, port, at', Slice.len data, entry⟩ with hm'def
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
    obtain ⟨⟨sp, imb⟩, hsp, hspv, hspl, himb⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        ({ start := at', «end» := tail1 } : core.ops.range.Range Usize) pay
        (by show at'.val ≤ tail1.val; omega) (by show tail1.val ≤ pay.length; omega))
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
    refine ⟨true, _, hpush, (fun h => by cases h), fun _ => ⟨at', met', pay', hcap,
      ⟨hbM met' hml, hbP pay' hcap, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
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
theorem clear_view {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) :
    Queue.clear refM mutM refP mutP q = ok { q with start := 0#usize, len := 0#usize, tail := 0#usize, fragment := none } ∧
      View refM refP { q with start := 0#usize, len := 0#usize, tail := 0#usize, fragment := none } [] met pay :=
  ⟨rfl, ⟨v.hmeta, v.hpay, v.entries, rfl, by simp, by simp; exact v.entries,
    fun k hk => by simp at hk, by simp [UdpRing.Layout], v.fitsP, v.fitsM⟩⟩

/-! ## Checking the sources of queued sends

`Queue::check_sources` rewrites the source check of each queued send's entry
(`Entry::Outbound`'s `source`) and nothing else. -/

/-- The host's address list reads back: `ipv4` and `ipv6` succeed on every
value (as they do on `memory.Addresses` over arrays, `addrLawful_arrays`). -/
def AddrLawful {T : Type} (addrL : memory.AddressList T) : Prop :=
  ∀ a, (∃ v4, addrL.ipv4 a = ok v4) ∧ (∃ v6, addrL.ipv6 a = ok v6)

/-- `m'` is `m` with at most its source check changed, to what `check`
answers against `s4`, `s6` and `ad` when the source and remote are of one
family; an entry that names the unspecified address under the bootstrap
permission (`SourceCheck::Unspecified`) keeps its mark. -/
def SameBut {T : Type} (addrL : memory.AddressList T) (s4 : U32) (s6 : U128) (ad : T)
    (m m' : Meta) : Prop :=
  ∃ e, m' = { m with entry := e } ∧
    (e = m.entry ∨ ∃ sp sc t hl df sc', m.entry = .Outbound sp sc t hl df ∧
      sc ≠ .Unspecified ∧ e = .Outbound sp sc' t hl df ∧
      (same_family m.local m.remote = ok true → check addrL s4 s6 ad m.local = ok sc'))

theorem sameBut_refl {T : Type} (addrL : memory.AddressList T) (s4 : U32) (s6 : U128) (ad : T)
    (m : Meta) : SameBut addrL s4 s6 ad m m := ⟨m.entry, rfl, Or.inl rfl⟩

theorem holds_total {T : Type} (addrL : memory.AddressList T) (hA : AddrLawful addrL)
    (s4 : U32) (s6 : U128) (ad : T)
    (a : fictionet_core.addresses.Address) : ∃ b, holds addrL s4 s6 ad a = ok b := by
  obtain ⟨⟨v4, h4⟩, ⟨v6, h6⟩⟩ := hA ad
  unfold holds
  rcases a with o | o
  · obtain ⟨g, hg, -⟩ := group4_spec s4
    obtain ⟨h, hh, -⟩ := held4_spec v4 (core.num.U32.from_be_bytes o)
    exact ⟨_, by simp only [lift, bind_ok, hg, h4, hh]; rfl⟩
  · obtain ⟨g, hg, -⟩ := group6_spec s6
    obtain ⟨h, hh, -⟩ := held6_spec v6 (core.num.U128.from_be_bytes o)
    exact ⟨_, by simp only [lift, bind_ok, hg, h6, hh]; rfl⟩

theorem check_total {T : Type} (addrL : memory.AddressList T) (hA : AddrLawful addrL)
    (s4 : U32) (s6 : U128) (ad : T)
    (a : fictionet_core.addresses.Address) : ∃ sc, check addrL s4 s6 ad a = ok sc := by
  obtain ⟨b, hb⟩ := holds_total addrL hA s4 s6 ad a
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

/-- The loop of `check_sources`: from entry `seen` on, each queued entry's
slot is rewritten with at most its source check changed; the slots before
`seen` keep what they hold. -/
theorem check_sources_loop_spec {M : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (hM : Lawful refM mutM)
    {T : Type} (addrL : memory.AddressList T) (hA : AddrLawful addrL)
    (s4 : U32) (s6 : U128) (ad : T) (start len entries : Usize)
    (hent : 0 < entries.val) (hlen : len.val ≤ entries.val) (hst : start.val < entries.val)
    (hfit : entries.val + entries.val ≤ Usize.max) (es : List Meta) (hes : es.length = len.val) :
    ∀ (k : Nat) (seen : Usize) (t : M) (met : Slice Meta), len.val - seen.val = k →
      seen.val ≤ len.val → refM.as_ref t = ok met → met.length = entries.val →
      (∀ j (hj : j < es.length), seen.val ≤ j →
        met.val[(start.val + j) % entries.val]? = some es[j]) →
      ∃ t' met', Queue.check_sources_loop refM mutM addrL t start len s4 s6 ad entries seen = ok t' ∧
        refM.as_ref t' = ok met' ∧ met'.length = met.length ∧
        (∀ j, j < seen.val → met'.val[(start.val + j) % entries.val]? =
          met.val[(start.val + j) % entries.val]?) ∧
        ∀ j (hj : j < es.length), seen.val ≤ j →
          ∃ m', met'.val[(start.val + j) % entries.val]? = some m' ∧ SameBut addrL s4 s6 ad es[j] m' := by
  intro k
  induction k with
  | zero =>
    intro seen t met hk hle hm hml _
    have hs : seen.val = len.val := by omega
    refine ⟨t, met, ?_, hm, rfl, fun _ _ => rfl, fun j hj hj' => by omega⟩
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
    rcases hent' : m.entry with ⟨sp, sc, tos, hl, df⟩ | ⟨a, b, c⟩
    · cases sc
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
        obtain ⟨t', met', hloop, hm', hml', hkeep, hnew⟩ :=
          ih seen1 (back s2) s2 (by omega) (by omega) hm2 (by rw [hs2l, hml]) hs2v
        have hmm : ({ m with entry := Entry.Outbound sp SourceCheck.Unspecified tos hl df } : Meta) = m := by
          rw [← hent']
        refine ⟨t', met', ?_, hm', by rw [hml', hs2l], fun j hj => ?_, fun j hj hj' => ?_⟩
        · unfold Queue.check_sources_loop
          have hc : seen < len := by scalar_tac
          simp [hc, hi2, hslot, hm, hmi, hent', hmut, hseen1, Slice.index_mut_usize, hmm]
          exact hloop
        · rw [hkeep j (by omega), hs2, Slice.set_val_eq]
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j (by omega) (by omega)
          rw [List.getElem?_set_ne (Ne.symm hne)]
        · by_cases hjs : j = seen.val
          · subst hjs
            refine ⟨m, ?_, by rw [hm_es]; exact sameBut_refl _ _ _ _ _⟩
            rw [hkeep seen.val (by omega), hs2, Slice.set_val_eq, ← hsl,
              List.getElem?_set_self (by simpa using hslotlt)]
          · exact hnew j hj (by omega)
      all_goals
        obtain ⟨fam, hfam⟩ := same_family_total m.local m.remote
        obtain ⟨sc', hsc'⟩ : ∃ sc', (if fam then check addrL s4 s6 ad m.local else ok SourceCheck.Unchecked) =
            ok sc' := by
          cases fam
          · exact ⟨_, rfl⟩
          · obtain ⟨x, hx⟩ := check_total addrL hA s4 s6 ad m.local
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
        obtain ⟨t', met', hloop, hm', hml', hkeep, hnew⟩ :=
          ih seen1 (back s2) s2 (by omega) (by omega) hm2 (by rw [hs2l, hml]) hs2v
        refine ⟨t', met', ?_, hm', by rw [hml', hs2l], fun j hj => ?_, fun j hj hj' => ?_⟩
        · unfold Queue.check_sources_loop
          have hc : seen < len := by scalar_tac
          simp [hc, hi2, hslot, hm, hmi, hent', hfam, hsc', hmut, hseen1, Slice.index_mut_usize]
          exact hloop
        · rw [hkeep j (by omega), hs2, Slice.set_val_eq]
          have hne : (start.val + j) % entries.val ≠ slot.val := hother j (by omega) (by omega)
          rw [List.getElem?_set_ne (Ne.symm hne)]
        · by_cases hjs : j = seen.val
          · subst hjs
            refine ⟨m', ?_, ⟨_, by rw [hm'def, hm_es], Or.inr ⟨sp, _, tos, hl, df, sc',
              (by rw [← hm_es]; exact hent'), (fun h => by cases h), rfl, ?_⟩⟩⟩
            · rw [hkeep seen.val (by omega), hs2, Slice.set_val_eq, ← hsl,
                List.getElem?_set_self (by simpa using hslotlt)]
            · intro hsf
              rw [← hm_es, hfam, Result.ok.injEq] at hsf
              subst hsf
              rw [← hm_es]
              simpa using hsc'
          · exact hnew j hj (by omega)
    · obtain ⟨t', met', hloop, hm', hml', hkeep, hnew⟩ :=
        ih seen1 t met (by omega) (by omega) hm hml (fun j hj hj' => hslots j hj (by omega))
      refine ⟨t', met', ?_, hm', hml', fun j hj => hkeep j (by omega), fun j hj hj' => ?_⟩
      · unfold Queue.check_sources_loop
        have hc : seen < len := by scalar_tac
        simp only [hc, ↓reduceIte, hi2, bind_ok, hslot, hm, hmi, hent', hseen1]
        exact hloop
      · by_cases hjs : j = seen.val
        · subst hjs
          refine ⟨es[seen.val], ?_, sameBut_refl _ _ _ _ _⟩
          rw [hkeep seen.val (by omega)]
          exact hslots seen.val hseen (le_refl _)
        · exact hnew j hj (by omega)

/-- `check_sources` leaves the queue holding the same entries but for their
source checks. -/
theorem check_sources_view {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hM : Lawful refM mutM)
    {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) {T : Type} (addrL : memory.AddressList T)
    (hA : AddrLawful addrL) (s4 : U32) (s6 : U128) (ad : T) :
    ∃ q' es' met', Queue.check_sources refM mutM refP mutP addrL q s4 s6 ad = ok q' ∧
      q'.payload = q.payload ∧ q'.start = q.start ∧ q'.len = q.len ∧ q'.tail = q.tail ∧
      View refM refP q' es' met' pay ∧ List.Forall₂ (SameBut addrL s4 s6 ad) es es' := by
  have hml := slice_len_val met
  obtain ⟨t', met', hloop, hm', hml', -, hnew⟩ :=
    check_sources_loop_spec refM mutM hM addrL hA s4 s6 ad q.start q.len (Slice.len met)
      (by rw [hml]; exact v.entries) (by rw [hml]; exact v.room) (by rw [hml]; exact v.start)
      (by rw [hml]; exact v.fitsM) es v.len.symm (q.len.val - 0) 0#usize q.meta met
      (by simp) (by simp) v.hmeta hml.symm
      (fun j hj _ => by rw [hml]; exact v.slots j hj)
  have hpick : ∀ j (hj : j < es.length), ∃ m', met'.val[(q.start.val + j) % met.length]? = some m' ∧
      SameBut addrL s4 s6 ad es[j] m' := fun j hj => by rw [← hml]; exact hnew j hj (Nat.zero_le _)
  choose f hf using hpick
  set es' := List.ofFn (fun j : Fin es.length => f j.val j.isLt) with hes'
  have hlen' : es'.length = es.length := by simp [hes']
  refine ⟨{ q with «meta» := t' }, es', met', ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold Queue.check_sources
    simp only [v.hmeta, bind_ok, hloop]
  · have hrun : es'.map run = es.map run := by
      apply List.ext_getElem (by simp [hlen'])
      intro j h1 h2
      simp only [List.getElem_map, hes', List.getElem_ofFn]
      obtain ⟨e, he, -⟩ := (hf j (by simpa using h2)).2
      rw [he]; rfl
    refine ⟨hm', v.hpay, by rw [hml']; exact v.entries, by rw [hlen']; exact v.len,
      by rw [hml']; exact v.room, by rw [hml']; exact v.start, fun j hj => ?_, by rw [hrun]; exact v.layout,
      v.fitsP, by rw [hml']; exact v.fitsM⟩
    have hj' : j < es.length := by rw [← hlen']; exact hj
    rw [hml']
    simp only [hes', List.getElem_ofFn]
    exact (hf j hj').1
  · rw [List.forall₂_iff_get]
    refine ⟨hlen'.symm, fun j h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, hes', List.getElem_ofFn]
    exact (hf j h1).2

/-- `Socket::check_source` changes only the socket's checked flags and the
source checks of its queued sends: its port, addresses, receive queue and
the rest of its send queue stay. -/
theorem check_source_view {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (hM : Lawful refM mutM) (s : Socket M P)
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (v : View refM refP s.tx es met pay)
    {T : Type} (addrL : memory.AddressList T) (hA : AddrLawful addrL)
    (s4 : U32) (s6 : U128) (ad : T) :
    ∃ s' es' met', Socket.check_source refM mutM refP mutP addrL s s4 s6 ad = ok s' ∧
      s'.port = s.port ∧ s'.address = s.address ∧ s'.remote = s.remote ∧ s'.rx = s.rx ∧
      s'.deferred = s.deferred ∧ s'.bootstrap = s.bootstrap ∧ s'.tx.payload = s.tx.payload ∧
      s'.tx.start = s.tx.start ∧
      s'.tx.len = s.tx.len ∧ s'.tx.tail = s.tx.tail ∧
      View refM refP s'.tx es' met' pay ∧ List.Forall₂ (SameBut addrL s4 s6 ad) es es' := by
  obtain ⟨q', es', met', hq, hp, hst, hl, ht, hv, hf⟩ :=
    check_sources_view refM mutM refP mutP hM v addrL hA s4 s6 ad
  rcases ha : s.address with _ | a
  · obtain ⟨c4, hc4⟩ := check_total addrL hA s4 s6 ad (.V4 (Array.repeat 4#usize 0#u8))
    obtain ⟨c6, hc6⟩ := check_total addrL hA s4 s6 ad (.V6 (Array.repeat 16#usize 0#u8))
    refine ⟨{ s with address := none, checked4 := c4, checked6 := c6, tx := q' }, es', met', ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, hp, hst, hl, ht, hv, hf⟩
    unfold Socket.check_source
    simp [ha, hc4, hc6, hq]
  · obtain ⟨ca, hca⟩ := check_total addrL hA s4 s6 ad a
    rcases a with o | o
    · refine ⟨{ s with checked4 := ca, checked6 := SourceCheck.Unchecked, tx := q' }, es', met', ?_,
        rfl, ha, rfl, rfl, rfl, rfl, hp, hst, hl, ht, hv, hf⟩
      unfold Socket.check_source
      simp [ha, hca, hq]
    · refine ⟨{ s with checked4 := SourceCheck.Unchecked, checked6 := ca, tx := q' }, es', met', ?_,
        rfl, ha, rfl, rfl, rfl, rfl, hp, hst, hl, ht, hv, hf⟩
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
