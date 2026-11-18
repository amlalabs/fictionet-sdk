import Http2EngineArena

/-! # The translated stream table

Theorems about `streams::Streams` (engines/http2/src), for every input:
the state tests, the kept counts (`tally`), the retirement test
(`retirable`), retiring one record (`retire`), and the sweep's pass
(`retire_all`), which keeps exactly the records that are not retirable, in
order, and returns the others' slots and content chunks.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena

namespace Http2EngineTable

open fictionet_engine_http2 in
@[simp] theorem idle_spec (s : streams.State) : streams.State.idle s = ok (idleS s) := by
  cases s <;> rfl

open fictionet_engine_http2 in
@[simp] theorem closed_spec (s : streams.State) : streams.State.closed s = ok (closedS s) := by
  cases s <;> rfl

open fictionet_engine_http2 in
@[simp] theorem active_spec (s : streams.State) : streams.State.active s = ok (activeS s) := by
  cases s <;> rfl

open fictionet_engine_http2 in
@[simp] theorem reserved_spec (s : streams.State) :
    streams.State.reserved_remote s = ok (reservedS s) := by
  cases s <;> rfl

theorem local_spec (t : Table) (id : U32) :
    fictionet_engine_http2.streams.Streams.local t id = ok (localOf t.server id.val) := by
  unfold fictionet_engine_http2.streams.Streams.local
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U32.rem_spec id (y := 2#u32) (by decide))
  have hv : i.val = id.val % 2 := by simpa using hiv
  have hone : (i = 1#u32) ↔ id.val % 2 = 1 := by
    constructor
    · intro h; rw [h] at hv; simp at hv; omega
    · intro h; apply UScalar.eq_of_val_eq; simp; omega
  simp only [hi, bind_ok]
  cases t.server <;> simp [localOf, hone]

/-! ## Counting -/

theorem filter_split {α : Type} (pre post : List α) (x : α) (p : α → Bool) :
    ((pre ++ x :: post).filter p).length = ((pre ++ post).filter p).length + (if p x then 1 else 0) := by
  simp only [List.filter_append, List.filter_cons, List.length_append]
  split <;> simp
  omega

/-- The record in a slot, read through `holds`. -/
theorem holds_at (t : Table) (p : RecordOf → Bool) (s : Usize) (h : s.val < t.records.val.length) :
    holds t p s = p t.records.val[s.val] := by
  simp [holds, List.getElem?_eq_getElem h]

theorem idOf_at (t : Table) (s : Usize) (h : s.val < t.ids.val.length) :
    idOf t s = t.ids.val[s.val].val := by
  simp [idOf, List.getElem?_eq_getElem h]


theorem dec_if (c : Usize) (b : Bool) (n : Nat) (h : c.val = n + if b = true then 1 else 0) :
    ∃ c' : Usize, (if b = true then c - 1#usize else ok c) = ok c' ∧ c'.val = n := by
  cases b
  · exact ⟨c, by simp, by simpa using h⟩
  · obtain ⟨c', hc', hv⟩ := usize_sub c 1#usize (by simp at h ⊢; omega)
    exact ⟨c', by simpa using hc', by simp at h hv; omega⟩

theorem dec_unless (c : Usize) (b : Bool) (n : Nat)
    (h : c.val = n + if (!b) = true then 1 else 0) :
    ∃ c' : Usize, (if ¬b = true then c - 1#usize else ok c) = ok c' ∧ c'.val = n := by
  cases b
  · obtain ⟨c', hc', hv⟩ := usize_sub c 1#usize (by simp at h ⊢; omega)
    exact ⟨c', by simpa using hc', by simp at h hv; omega⟩
  · exact ⟨c, by simp, by simpa using h⟩

theorem dec_pair (al ar : Usize) (a l : Bool) (nl nr : Nat)
    (hl : al.val = nl + if (a && l) = true then 1 else 0)
    (hr : ar.val = nr + if (a && !l) = true then 1 else 0) :
    ∃ x y : Usize, (if a = true then
        (if l = true then do let i3 ← al - 1#usize; ok (i3, ar)
         else do let i3 ← ar - 1#usize; ok (al, i3))
      else ok (al, ar)) = ok (x, y) ∧ x.val = nl ∧ y.val = nr := by
  cases a <;> cases l
  · exact ⟨al, ar, by simp, by simpa using hl, by simpa using hr⟩
  · exact ⟨al, ar, by simp, by simpa using hl, by simpa using hr⟩
  · obtain ⟨c', hc', hv⟩ := usize_sub ar 1#usize (by simp at hr ⊢; omega)
    exact ⟨al, c', by simp [hc'], by simpa using hl, by simp at hr hv; omega⟩
  · obtain ⟨c', hc', hv⟩ := usize_sub al 1#usize (by simp at hl ⊢; omega)
    exact ⟨c', ar, by simp [hc'], by simp at hl hv; omega, by simpa using hr⟩

/-- `t'` is `t` with at most the kept counts changed. -/
def CountsOnly (t t' : Table) : Prop :=
  t'.ids = t.ids ∧ t'.records = t.records ∧ t'.content = t.content ∧ t'.order = t.order ∧
    t'.count = t.count ∧ t'.free = t.free ∧ t'.free_count = t.free_count ∧ t'.server = t.server

/-- `tally(slot, false)`: the record in `slot`, counted once among the slots
`pre ++ slot :: post`, leaves the counts. -/
theorem tally_down_spec (t : Table) (pre post : List Usize) (s : Usize)
    (hs : s.val < t.records.val.length) (hi : s.val < t.ids.val.length)
    (hc : CountedOver t (pre ++ s :: post)) :
    ∃ t', fictionet_engine_http2.streams.Streams.tally t s false = ok t' ∧ CountsOnly t t' ∧
      CountedOver t' (pre ++ post) := by
  obtain ⟨hal, har, hrr, hlv, hen⟩ := hc
  simp only [filter_split, activeLocalS, activeRemoteS, holds_at _ _ _ hs, idOf_at _ _ hi] at hal har hrr hlv hen
  unfold fictionet_engine_http2.streams.Streams.tally
  simp only [index_ok _ _ hs, index_ok _ _ hi, bind_ok, local_spec, active_spec, reserved_spec,
    idle_spec, closed_spec, Bool.false_eq_true, ↓reduceIte]
  generalize t.records.val[s.val] = r at *
  generalize localOf t.server t.ids.val[s.val].val = loc at *
  obtain ⟨a1, a2, hpair, ha1, ha2⟩ := dec_pair t.active_local t.active_remote (activeS r.state) loc
    _ _ hal har
  obtain ⟨r3, hr3, hr3v⟩ := dec_if t.reserved_remote (reservedS r.state) _ hrr
  obtain ⟨l4, hl4, hl4v⟩ := dec_unless t.live (idleS r.state) _ hlv
  rw [hpair, bind_ok]
  simp only [hr3, hl4, bind_ok]
  have hend : (decide ¬idleS r.state = true && (closedS r.state || (r.failed || r.closed_delivered))) =
      endingS r := by
    cases h : idleS r.state <;> simp [endingS, h, Bool.or_assoc]
  rw [hend]
  have hsame (e : Usize) : CountsOnly t
      { ids := t.ids, records := t.records, content := t.content, order := t.order, count := t.count,
        free := t.free, free_count := t.free_count, server := t.server, active_local := a1,
        active_remote := a2, reserved_remote := r3, live := l4, ending := e } := by
    simp [CountsOnly]
  by_cases he : endingS r = true
  · simp only [he, ite_true] at hen
    obtain ⟨e5, he5, he5v⟩ := usize_sub t.ending 1#usize (by simp; omega)
    replace he5v : e5.val = t.ending.val - 1 := by simpa using he5v
    simp only [he, ↓reduceIte, he5, bind_ok]
    refine ⟨_, rfl, hsame e5, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | exact ha1 | exact ha2 | exact hr3v | exact hl4v | (show e5.val = ((pre ++ post).filter (holds t endingS)).length; omega)
  · simp only [he, Bool.false_eq_true, ite_false, Nat.add_zero] at hen
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, hsame t.ending, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | exact ha1 | exact ha2 | exact hr3v | exact hl4v | exact hen


/-! ## The retirement test -/

/-- RFC 9113 section 5.4.2: the last reset sent, if any, is more than a
round trip old. -/
def quietS (r : RecordOf) (sw : fictionet_engine_http2.Sweep) : Bool :=
  if r.has_reset_at then
    decide (r.reset_at.val < sw.now.val) && decide (sw.rtt.val < sw.now.val - r.reset_at.val)
  else true

/-- What the translated `retirable` computes for the record in slot `s`. -/
def retirableS (t : Table) (sw : fictionet_engine_http2.Sweep) (s : Usize) : Bool :=
  match t.records.val[s.val]? with
  | none => false
  | some r =>
    let id := idOf t s
    let high := if localOf t.server id then sw.local_high.val else sw.remote_high.val
    (decide (0 < id) && decide (id ≤ high) && !idleS r.state &&
      ((sw.transport_closed && (sw.failed || (r.failed || r.closed_delivered))) ||
        (closedS r.state && (r.peer_saw || decide (r.closed_at.val < sw.settings_acked.val)) &&
          (r.failed || r.closed_delivered) && quietS r sw))) &&
    ((sw.transport_closed && (sw.failed || r.failed)) || decide ((heldOf t s).len.val = 0))

theorem heldOf_at (t : Table) (s : Usize) (h : s.val < t.content.val.length) :
    heldOf t s = t.content.val[s.val] := by
  simp [heldOf, List.getElem?_eq_getElem h]

theorem retirable_spec (t : Table) (s : Usize) (sw : fictionet_engine_http2.Sweep)
    (hi : s.val < t.ids.val.length) (hr : s.val < t.records.val.length)
    (hc : s.val < t.content.val.length) :
    fictionet_engine_http2.streams.Streams.retirable t s sw = ok (retirableS t sw s) := by
  unfold fictionet_engine_http2.streams.Streams.retirable retirableS
  simp only [index_ok _ _ hi, index_ok _ _ hr, index_ok _ _ hc, bind_ok, local_spec, idle_spec,
    closed_spec, List.getElem?_eq_getElem hr, idOf_at _ _ hi, heldOf_at _ _ hc,
    fictionet_engine_http2.octets.Octets.impl.len]
  have hq : (if t.records.val[s.val].has_reset_at = true then
      (if t.records.val[s.val].reset_at < sw.now then
        (do let i ← sw.now - t.records.val[s.val].reset_at; ok (decide (sw.rtt < i)))
       else ok false)
      else ok true) = ok (quietS t.records.val[s.val] sw) := by
    unfold quietS
    split
    · by_cases hlt : t.records.val[s.val].reset_at < sw.now
      · have hv : t.records.val[s.val].reset_at.val < sw.now.val := (UScalar.lt_equiv _ _).mp hlt
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.sub_spec (x := sw.now)
          (y := t.records.val[s.val].reset_at) (by omega))
        simp [hlt, hd, hv, UScalar.lt_equiv, hdv]
      · have hv : ¬ t.records.val[s.val].reset_at.val < sw.now.val :=
          fun hv => hlt ((UScalar.lt_equiv _ _).mpr hv)
        simp [hlt, hv]
    · rfl
  rw [hq]
  simp only [bind_ok, UScalar.lt_equiv, UScalar.le_equiv]
  have hz : ((t.content.val[s.val]).len = 0#usize) ↔ (t.content.val[s.val]).len.val = 0 :=
    ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq (by simpa using e)⟩
  cases localOf t.server t.ids.val[s.val].val <;> simp [hz]


/-! ## Retiring one record -/

/-- The counts read only the records, identifiers, side and kept counts. -/
theorem counted_congr {t t' : Table} {L : List Usize} (hr : t'.records = t.records)
    (hi : t'.ids = t.ids) (hsv : t'.server = t.server)
    (h1 : t'.active_local = t.active_local) (h2 : t'.active_remote = t.active_remote)
    (h3 : t'.reserved_remote = t.reserved_remote) (h4 : t'.live = t.live)
    (h5 : t'.ending = t.ending) (hc : CountedOver t L) : CountedOver t' L := by
  have e1 : activeLocalS t' = activeLocalS t := by
    funext s; simp [activeLocalS, holds, idOf, hr, hi, hsv]
  have e2 : activeRemoteS t' = activeRemoteS t := by
    funext s; simp [activeRemoteS, holds, idOf, hr, hi, hsv]
  have e3 : ∀ p, holds t' p = holds t p := by intro p; funext s; simp [holds, hr]
  exact ⟨by rw [h1, e1]; exact hc.activeLocal, by rw [h2, e2]; exact hc.activeRemote,
    by rw [h3, e3]; exact hc.reserved, by rw [h4, e3]; exact hc.live,
    by rw [h5, e3]; exact hc.ending⟩

theorem usize_ne_val {a b : Usize} (h : a ≠ b) : a.val ≠ b.val :=
  fun e => h (UScalar.eq_of_val_eq e)

theorem cast_u64 (i : Usize) : (UScalar.cast .U64 i).val = i.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

/-- `retire(slot)`: the record in `slot`, counted once among the slots
`pre ++ slot :: post`, leaves the counts; its content returns to the arena
and the slot joins the free list. -/
theorem retire_spec (t : Table) (A : Chunks) (pre post : List Usize) (s : Usize)
    (hs : s.val < t.records.val.length) (hi : s.val < t.ids.val.length)
    (hcl : s.val < t.content.val.length) (hf : t.free_count.val < t.free.val.length)
    (hnd : (pre ++ s :: post).Nodup)
    (hc : CountedOver t (pre ++ s :: post))
    (ha : ArenaHolds A ((pre ++ s :: post).map (heldOf t))) :
    ∃ freed t' A', fictionet_engine_http2.streams.Streams.retire t A s = ok (freed, t', A') ∧
      freed.val = (heldOf t s).len.val ∧
      t'.ids = t.ids ∧ t'.records = t.records ∧ t'.order = t.order ∧ t'.count = t.count ∧
      t'.server = t.server ∧ t'.content.val.length = t.content.val.length ∧
      t'.free.val = t.free.val.set t.free_count.val s ∧
      t'.free_count.val = t.free_count.val + 1 ∧
      (∀ s', s' ≠ s → heldOf t' s' = heldOf t s') ∧
      CountedOver t' (pre ++ post) ∧
      ArenaHolds A' ((pre ++ post).map (heldOf t')) ∧ A'.bytes = A.bytes ∧
      (∀ s' ∈ pre ++ post, chainOf A' (heldOf t' s') = chainOf A (heldOf t s')) := by
  obtain ⟨t1, htally, ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩, hc1⟩ := tally_down_spec t pre post s hs hi hc
  have hperm : ((pre ++ s :: post).map (heldOf t)).Perm
      (heldOf t s :: (pre ++ post).map (heldOf t)) := by
    simp only [List.map_append, List.map_cons]
    exact List.perm_middle
  obtain ⟨A1, o1, hclear, ho1, ha1, hb1, -, hch1⟩ :=
    clear_spec A (heldOf t s) ((pre ++ post).map (heldOf t)) (holds_perm _ _ _ ha hperm)
  have hfree1 : t1.free_count.val < t1.free.val.length := by rw [e6, e7]; exact hf
  have hcl1 : s.val < t1.content.val.length := by rw [e3]; exact hcl
  obtain ⟨n1, hn1, hn1v⟩ := usize_add t1.free_count 1#usize (by
    have := t1.free.property; simp; scalar_tac)
  have hheld : t1.content.val[s.val] = heldOf t s := by
    rw [heldOf_at _ _ hcl]; simp [e3]
  let t' : Table := { t1 with content := alloc.vec.Vec.set t1.content s o1, free := alloc.vec.Vec.set t1.free t1.free_count s, free_count := n1 }
  have hother : ∀ s', s' ≠ s → heldOf t' s' = heldOf t s' := by
    intro s' hne
    simp only [heldOf, t', alloc.vec.Vec.set_val_eq, e3]
    rw [List.getElem?_set_ne (Ne.symm (usize_ne_val hne))]
  have hnotin : ∀ s' ∈ pre ++ post, s' ≠ s := by
    intro s' hm he
    subst he
    have := List.nodup_middle.mp hnd
    exact (List.nodup_cons.mp this).1 hm
  have hmap : (pre ++ post).map (heldOf t') = (pre ++ post).map (heldOf t) :=
    List.map_congr_left (fun s' hm => hother s' (hnotin s' hm))
  refine ⟨UScalar.cast .U64 (heldOf t s).len, t', A1, ?_, ?_, e1, e2, e4, e5, e8, ?_, ?_, ?_,
    hother, ?_, ?_, hb1, ?_⟩
  · unfold fictionet_engine_http2.streams.Streams.retire
    simp only [htally, bind_ok, index_ok _ _ hcl1, hheld, fictionet_engine_http2.octets.Octets.impl.len,
      lift, hclear, index_mut_ok _ _ hcl1, index_mut_ok _ _ hfree1, hn1]
    rfl
  · exact cast_u64 _
  · simp [t', alloc.vec.Vec.set_val_eq, e3]
  · simp [t', alloc.vec.Vec.set_val_eq, e6, e7]
  · simp [t', hn1v, e7]
  · exact counted_congr (t := t1) rfl rfl rfl rfl rfl rfl rfl rfl hc1
  · rw [hmap]; exact ha1
  · intro s' hm
    rw [hother s' (hnotin s' hm)]
    exact hch1 _ (List.mem_map.mpr ⟨s', hm, rfl⟩)


/-! ## The sweep's pass -/

theorem retirableS_congr (t t0 : Table) (sw : fictionet_engine_http2.Sweep) (s : Usize)
    (hr : t.records = t0.records) (hi : t.ids = t0.ids) (hsv : t.server = t0.server)
    (hh : heldOf t s = heldOf t0 s) : retirableS t sw s = retirableS t0 sw s := by
  unfold retirableS idOf
  rw [hr, hi, hsv, hh]

/-- The slots after `pos` of the order `t0` started the pass with. -/
def rest (t0 : Table) (pos : Nat) : List Usize := (t0.order.val.take t0.count.val).drop pos

theorem rest_cons (t0 : Table) (pos : Nat) (h : pos < t0.count.val)
    (hl : t0.count.val ≤ t0.order.val.length) :
    rest t0 pos = t0.order.val[pos]'(by omega) :: rest t0 (pos + 1) := by
  unfold rest
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp [List.getElem_take]

/-- What the pass keeps so far. -/
def keptOf (t : Table) (kept : Nat) : List Usize := t.order.val.take kept

/-- The invariant of the pass, pos slot position `pos` with `kept` slots
kept: see `retire_all_loop_spec`. -/
structure Pass (t0 t : Table) (A : Chunks) (kept pos : Nat) : Prop where
  ids : t.ids = t0.ids
  records : t.records = t0.records
  count : t.count = t0.count
  server : t.server = t0.server
  orderLen : t.order.val.length = t0.order.val.length
  contentLen : t.content.val.length = t0.order.val.length
  freeLen : t.free.val.length = t0.order.val.length
  idsLen : t0.ids.val.length = t0.order.val.length
  recordsLen : t0.records.val.length = t0.order.val.length
  keptLe : kept ≤ pos
  atLe : pos ≤ t0.count.val
  countLe : t0.count.val ≤ t0.order.val.length
  freeLe : t.free_count.val ≤ t0.order.val.length
  unvisited : ∀ i, pos ≤ i → i < t0.count.val → t.order.val[i]? = t0.order.val[i]?
  partition : ((keptOf t kept ++ rest t0 pos ++ freeSlots t).map (·.val)).Perm
    (List.range t0.order.val.length)
  counted : CountedOver t (keptOf t kept ++ rest t0 pos)
  arena : ArenaHolds A ((keptOf t kept ++ rest t0 pos).map (heldOf t))
  held : ∀ s ∈ keptOf t kept ++ rest t0 pos, heldOf t s = heldOf t0 s

theorem pass_lengths (h : Pass t0 t A kept pos) :
    kept + (rest t0 pos).length + t.free_count.val = t0.order.val.length := by
  have := h.partition.length_eq
  simp only [List.length_map, List.length_append, List.length_range, keptOf, freeSlots,
    List.length_take, h.orderLen, h.freeLen] at this
  have hk : kept ≤ t0.order.val.length := by have := h.keptLe; have := h.atLe; have := h.countLe; omega
  have hf := h.freeLe
  rw [Nat.min_eq_left hk, Nat.min_eq_left hf] at this
  exact this

theorem pass_nodup (h : Pass t0 t A kept pos) : (keptOf t kept ++ rest t0 pos).Nodup := by
  have := (h.partition.nodup_iff.mpr List.nodup_range)
  rw [List.map_append] at this
  exact ((List.nodup_append.mp this).1).of_map _

theorem pass_lt (h : Pass t0 t A kept pos) (s : Usize) (hs : s ∈ keptOf t kept ++ rest t0 pos) :
    s.val < t0.order.val.length := by
  apply List.mem_range.mp
  apply h.partition.mem_iff.mp
  exact List.mem_map.mpr ⟨s, List.mem_append_left _ hs, rfl⟩


theorem take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_set]
    by_cases hj : j < i
    · rw [List.getElem_append_left (by simp; omega)]
      simp [List.getElem_take]; omega
    · have : j = i := by simp at h1; omega
      subst this
      rw [List.getElem_append_right (by simp)]
      simp

theorem take_set_le {α : Type} (l : List α) (i k : Nat) (x : α) (h : k ≤ i) :
    (l.set i x).take k = l.take k := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_set]
    split <;> first | rfl | (simp at h1; omega)

/-- The sum of the content lengths of the slots `L`, in `t0`. -/
def heldSum (t0 : Table) (L : List Usize) : Nat := (L.map (fun s => (heldOf t0 s).len.val)).sum

/-- The pass from slot position `pos`: the records still to visit that are
not retirable are kept after those already kept, the others' slots join the
free list in order, the counts and the arena follow, and `freed` grows by
the retired content. -/
theorem retire_all_loop_spec (t0 : Table) (sw : fictionet_engine_http2.Sweep) :
    ∀ (n : Nat) (t : Table) (A : Chunks) (freed : U64) (kept pos : Usize),
      t0.count.val - pos.val = n → Pass t0 t A kept.val pos.val →
      freed.val + heldSum t0 ((rest t0 pos.val).filter (retirableS t0 sw)) ≤ U64.max →
      ∃ (t' : Table) (A' : Chunks) (freed' : U64) (kept' : Usize),
        fictionet_engine_http2.streams.Streams.retire_all_loop t A sw freed kept pos =
          ok (t'.ids, t'.records, t'.content, t'.order, t'.free, t'.free_count, t'.server,
            t'.active_local, t'.active_remote, t'.reserved_remote, t'.live, t'.ending, A', freed',
            kept') ∧
        t'.ids = t0.ids ∧ t'.records = t0.records ∧ t'.server = t0.server ∧
        t'.order.val.length = t0.order.val.length ∧
        t'.content.val.length = t0.order.val.length ∧
        t'.free.val.length = t0.order.val.length ∧
        t'.order.val.take kept'.val =
          keptOf t kept.val ++ (rest t0 pos.val).filter (fun s => !retirableS t0 sw s) ∧
        kept'.val ≤ t0.order.val.length ∧
        freeSlots t' = freeSlots t ++ (rest t0 pos.val).filter (retirableS t0 sw) ∧
        t'.free_count.val ≤ t0.order.val.length ∧
        CountedOver t' (t'.order.val.take kept'.val) ∧
        ArenaHolds A' ((t'.order.val.take kept'.val).map (heldOf t')) ∧ A'.bytes = A.bytes ∧
        (∀ s ∈ t'.order.val.take kept'.val, heldOf t' s = heldOf t0 s ∧
          chainOf A' (heldOf t' s) = chainOf A (heldOf t s)) ∧
        freed'.val = freed.val + heldSum t0 ((rest t0 pos.val).filter (retirableS t0 sw)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t A freed kept pos hn h hfreed
  rw [fictionet_engine_http2.streams.Streams.retire_all_loop]
  by_cases hlt : pos < t.count
  · have hposv : pos.val < t0.count.val := by
      have := (UScalar.lt_equiv _ _).mp hlt; rw [h.count] at this; exact this
    have hcl := h.countLe
    have hrest := rest_cons t0 pos.val hposv hcl
    set slot0 := t0.order.val[pos.val]'(by omega) with hslot0
    have hordpos : pos.val < t.order.val.length := by rw [h.orderLen]; omega
    have hslot : t.order.val[pos.val] = slot0 := by
      have := h.unvisited pos.val (le_refl _) hposv
      rw [List.getElem?_eq_getElem hordpos, List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have hmem : slot0 ∈ keptOf t kept.val ++ rest t0 pos.val := by
      rw [hrest]; simp
    have hslotlt : slot0.val < t0.order.val.length := pass_lt h slot0 hmem
    have hlens := pass_lengths h
    rw [hrest] at hlens
    simp only [List.length_cons] at hlens
    obtain ⟨p1, hp1, hp1v⟩ := usize_add pos 1#usize (by
      have := usize_max_ge; have := t0.order.property; simp; scalar_tac)
    have hp1v' : p1.val = pos.val + 1 := by simpa using hp1v
    have hretS : fictionet_engine_http2.streams.Streams.retirable t slot0 sw =
        ok (retirableS t0 sw slot0) := by
      rw [retirable_spec t slot0 sw (by rw [h.ids, h.idsLen]; exact hslotlt)
        (by rw [h.records, h.recordsLen]; exact hslotlt) (by rw [h.contentLen]; exact hslotlt)]
      rw [retirableS_congr t t0 sw slot0 h.records h.ids h.server (h.held slot0 hmem)]
    simp only [hlt, ↓reduceIte, index_ok _ _ hordpos, hslot, bind_ok, hretS]
    have hp1le : p1.val ≤ t0.count.val := by omega
    have hheld0 : heldOf t slot0 = heldOf t0 slot0 := h.held slot0 hmem
    have hnd := pass_nodup h
    rw [hrest] at hnd
    have hunv : ∀ i, p1.val ≤ i → i < t0.count.val → t.order.val[i]? = t0.order.val[i]? :=
      fun i hi hi2 => h.unvisited i (by omega) hi2
    by_cases hq : retirableS t0 sw slot0 = true
    · have hc := h.counted
      rw [hrest] at hc
      have ha := h.arena
      rw [hrest] at ha
      obtain ⟨fr, t1, A1, hret, hfr, i1, r1, o1, c1, s1, cl1, fs1, fc1, hoth, hc1, ha1, hb1, hch1⟩ :=
        retire_spec t A (keptOf t kept.val) (rest t0 (pos.val + 1)) slot0
          (by rw [h.records, h.recordsLen]; exact hslotlt) (by rw [h.ids, h.idsLen]; exact hslotlt)
          (by rw [h.contentLen]; exact hslotlt) (by rw [h.freeLen]; omega) hnd hc ha
      have hsum : heldSum t0 ((rest t0 pos.val).filter (retirableS t0 sw)) =
          (heldOf t0 slot0).len.val + heldSum t0 ((rest t0 (pos.val + 1)).filter (retirableS t0 sw)) := by
        rw [hrest, List.filter_cons_of_pos hq]; simp [heldSum]
      obtain ⟨f2, hf2, hf2v⟩ := ok_of_spec (U64.add_spec (x := freed) (y := fr)
        (by rw [hfr, hheld0]; rw [hsum] at hfreed; omega))
      have hkeep1 : keptOf t1 kept.val = keptOf t kept.val := by simp [keptOf, o1]
      have hfree1 : freeSlots t1 = freeSlots t ++ [slot0] := by
        simp only [freeSlots, fs1, fc1]
        exact take_set_succ _ _ _ (by rw [h.freeLen]; omega)
      have hnotin : ∀ s ∈ keptOf t kept.val ++ rest t0 (pos.val + 1), s ≠ slot0 := by
        intro s hm he
        subst he
        exact (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1 hm
      have hpass : Pass t0 t1 A1 kept.val p1.val := by
        refine ⟨i1.trans h.ids, r1.trans h.records, c1.trans h.count, s1.trans h.server,
          by rw [o1]; exact h.orderLen, cl1.trans h.contentLen,
          by rw [fs1, List.length_set]; exact h.freeLen, h.idsLen, h.recordsLen,
          by have := h.keptLe; omega, hp1le, hcl, by rw [fc1]; omega,
          fun i hi hi2 => by rw [o1]; exact hunv i hi hi2, ?_, ?_, ?_, ?_⟩
        · rw [hkeep1, hfree1, hp1v']
          refine List.Perm.trans ?_ h.partition
          rw [hrest]
          apply List.Perm.map
          simp only [List.append_assoc, List.cons_append]
          exact List.Perm.append_left _ (by rw [← List.append_assoc]; exact List.perm_append_singleton _ _)
        · rw [hkeep1, hp1v']; exact hc1
        · rw [hkeep1, hp1v']; exact ha1
        · rw [hkeep1, hp1v']
          intro s hs
          rw [hoth s (hnotin s hs)]
          apply h.held
          rw [hrest]
          rcases List.mem_append.mp hs with hk | hr
          · exact List.mem_append_left _ hk
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
      have hbound : f2.val + heldSum t0 ((rest t0 p1.val).filter (retirableS t0 sw)) ≤ U64.max := by
        rw [hf2v, hfr, hheld0, hp1v']; rw [hsum] at hfreed; omega
      obtain ⟨t', A', freed', kept', hloop, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13,
        e14, e15⟩ := ih (t0.count.val - p1.val) (by omega) t1 A1 f2 kept p1 rfl hpass hbound
      refine ⟨t', A', freed', kept', ?_, e1, e2, e3, e4, e5, e6, ?_, e8, ?_, e10, e11, e12,
        by rw [e13, hb1], ?_, ?_⟩
      · simp [hq, hret, hf2, hp1, hloop]
      · rw [e7, hkeep1, hp1v', hrest, List.filter_cons]
        simp [hq]
      · rw [e9, hfree1, hp1v', hrest, List.filter_cons_of_pos hq, List.append_assoc]
        rfl
      · intro s hs
        obtain ⟨h1, h2⟩ := e14 s hs
        refine ⟨h1, ?_⟩
        rw [h2]
        apply hch1
        rw [e7, hkeep1, hp1v'] at hs
        rcases List.mem_append.mp hs with hk | hr
        · exact List.mem_append_left _ hk
        · exact List.mem_append_right _ (List.mem_of_mem_filter hr)
      · rw [e15, hf2v, hfr, hheld0, hsum, hp1v']; omega
    · have hkept : kept.val < t.order.val.length := by
        rw [h.orderLen]; have := h.keptLe; omega
      obtain ⟨k1, hk1, hk1v⟩ := usize_add kept 1#usize (by
        have := usize_max_ge; have := t0.order.property; simp; scalar_tac)
      have hk1v' : k1.val = kept.val + 1 := by simpa using hk1v
      let t1 : Table := { t with order := alloc.vec.Vec.set t.order kept slot0 }
      have hkeep1 : keptOf t1 k1.val = keptOf t kept.val ++ [slot0] := by
        simp only [keptOf, t1, alloc.vec.Vec.set_val_eq, hk1v']
        exact take_set_succ _ _ _ hkept
      have hlist : keptOf t1 k1.val ++ rest t0 p1.val = keptOf t kept.val ++ rest t0 pos.val := by
        rw [hkeep1, hp1v', hrest]; simp
      have hpass : Pass t0 t1 A k1.val p1.val := by
        refine ⟨h.ids, h.records, h.count, h.server,
          by simp [t1, alloc.vec.Vec.set_val_eq, h.orderLen], h.contentLen, h.freeLen, h.idsLen,
          h.recordsLen, by have := h.keptLe; omega, hp1le, hcl, h.freeLe, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi hi2
          simp only [t1, alloc.vec.Vec.set_val_eq]
          rw [List.getElem?_set_ne (by have := h.keptLe; omega)]
          exact hunv i hi hi2
        · rw [hlist]; exact h.partition
        · rw [hlist]; exact counted_congr (t := t) rfl rfl rfl rfl rfl rfl rfl rfl h.counted
        · rw [hlist]; exact h.arena
        · rw [hlist]; exact h.held
      have hbound : freed.val + heldSum t0 ((rest t0 p1.val).filter (retirableS t0 sw)) ≤ U64.max := by
        rw [hp1v']; rw [hrest, List.filter_cons_of_neg (by simpa using hq)] at hfreed; exact hfreed
      obtain ⟨t', A', freed', kept', hloop, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13,
        e14, e15⟩ := ih (t0.count.val - p1.val) (by omega) t1 A freed k1 p1 rfl hpass hbound
      refine ⟨t', A', freed', kept', ?_, e1, e2, e3, e4, e5, e6, ?_, e8, ?_, e10, e11, e12, e13,
        e14, ?_⟩
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, index_mut_ok _ _ hkept, bind_ok, hk1, hp1]
        simp only [t1] at hloop
        simpa using hloop
      · rw [e7, hkeep1, hp1v', hrest, List.filter_cons]
        simp [hq]
      · rw [e9, hp1v', hrest, List.filter_cons_of_neg (by simpa using hq)]
        rfl
      · rw [e15, hp1v', hrest, List.filter_cons_of_neg (by simpa using hq)]
  · have hge : t0.count.val ≤ pos.val := by
      have := (UScalar.lt_equiv pos t.count).not.mp hlt; rw [h.count] at this; omega
    have hnil : rest t0 pos.val = [] := by
      simp only [rest]; apply List.drop_eq_nil_of_le; simp; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨t, A, freed, kept, rfl, h.ids, h.records, h.server, h.orderLen, h.contentLen,
      h.freeLen, ?_, ?_, ?_, h.freeLe, ?_, ?_, rfl, ?_, ?_⟩
    · simp [hnil, keptOf]
    · have := h.keptLe; have := h.countLe; have := h.atLe; omega
    · simp [hnil]
    · have := h.counted; simp only [hnil, List.append_nil, keptOf] at this; exact this
    · have := h.arena; simp only [hnil, List.append_nil, keptOf] at this; exact this
    · intro s hs
      refine ⟨h.held s ?_, rfl⟩
      simp only [hnil, List.append_nil, keptOf]; exact hs
    · simp [hnil, heldSum]


/-- What a sweep of table `t` with arena `A` leaves: the records that are not
retirable stay, in order, with their counts, content and chains; the others'
slots join the free list; `freed` counts their content. -/
structure Swept (t : Table) (A : Chunks) (sw : fictionet_engine_http2.Sweep)
    (freed : U64) (t' : Table) (A' : Chunks) : Prop where
  ids : t'.ids = t.ids
  records : t'.records = t.records
  server : t'.server = t.server
  slots : Slots t'
  kept : order t' = (order t).filter (fun s => !retirableS t sw s)
  counted : CountedOver t' (order t')
  arena : ArenaHolds A' ((order t').map (heldOf t'))
  held : ∀ s ∈ order t', heldOf t' s = heldOf t s
  chains : ∀ s ∈ order t', chainOf A' (heldOf t' s) = chainOf A (heldOf t s)
  bytes : A'.bytes = A.bytes
  orderLen : t'.order.val.length = t.order.val.length
  freed : freed.val = heldSum t ((order t).filter (retirableS t sw))

/-- `retire_all`: the pass over every stored record. -/
theorem retire_all_spec (t : Table) (A : Chunks) (sw : fictionet_engine_http2.Sweep)
    (hs : Slots t) (hc : CountedOver t (order t)) (ha : ArenaHolds A ((order t).map (heldOf t)))
    (hsum : heldSum t (order t) ≤ U64.max) :
    ∃ freed t' A', fictionet_engine_http2.streams.Streams.retire_all t A sw = ok (freed, t', A') ∧
      Swept t A sw freed t' A' := by
  have hcl : t.count.val ≤ t.order.val.length := by have := hs.counted; omega
  have hrest0 : rest t 0 = order t := by simp [rest, order]
  have hpass : Pass t t A (0#usize).val (0#usize).val := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, hs.content, hs.free, hs.ids, hs.records, by simp, by simp, hcl,
      by have := hs.counted; omega, fun _ _ _ => rfl, ?_, ?_, ?_, fun _ _ => rfl⟩
    · simpa [keptOf, hrest0] using hs.partition
    · simpa [keptOf, hrest0] using hc
    · simpa [keptOf, hrest0] using ha
  have hbound : (0#u64).val + heldSum t ((rest t (0#usize).val).filter (retirableS t sw)) ≤
      U64.max := by
    have : heldSum t ((order t).filter (retirableS t sw)) ≤ heldSum t (order t) := by
      unfold heldSum
      exact List.Sublist.sum_le_sum (List.filter_sublist.map _) (fun _ _ => Nat.zero_le _)
    rw [show (0#u64).val = 0 by simp, Nat.zero_add]
    rw [show (0#usize).val = 0 by simp, hrest0]
    omega
  obtain ⟨t', A', freed', kept', hloop, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    e15⟩ := retire_all_loop_spec t sw _ t A 0#u64 0#usize 0#usize rfl hpass hbound
  rw [show (0#usize).val = 0 by simp, hrest0] at e7 e9 e15
  simp only [keptOf, List.take_zero, List.nil_append] at e7
  let T : Table := { t' with count := kept' }
  have hordT : order T = (order t).filter (fun s => !retirableS t sw s) := by
    show t'.order.val.take kept'.val = _
    exact e7
  have hfreeT : freeSlots T = freeSlots t ++ (order t).filter (retirableS t sw) := e9
  have hpartT : ((order T ++ freeSlots T).map (·.val)).Perm (List.range T.order.val.length) := by
    rw [hordT, hfreeT]
    show List.Perm _ (List.range t'.order.val.length)
    rw [e4]
    refine List.Perm.trans (List.Perm.map _ ?_) hs.partition
    refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
    rw [← List.append_assoc]
    exact List.Perm.append_right _ (List.perm_append_comm.trans (List.filter_append_perm _ _))
  refine ⟨freed', T, A', ?_, ⟨e1, e2, e3, ?_, hordT, counted_congr (t := t') rfl rfl rfl rfl rfl rfl rfl rfl e11, e12, ?_, ?_, e13, e4, ?_⟩⟩
  · unfold fictionet_engine_http2.streams.Streams.retire_all
    simp only [hloop, bind_ok]
    rfl
  · refine ⟨by show t'.ids.val.length = t'.order.val.length; rw [e1, e4]; exact hs.ids,
      by show t'.records.val.length = t'.order.val.length; rw [e2, e4]; exact hs.records,
      by show t'.content.val.length = t'.order.val.length; rw [e5, e4],
      by show t'.free.val.length = t'.order.val.length; rw [e6, e4], ?_, hpartT, ?_⟩
    · have hl := hpartT.length_eq
      simp only [List.length_map, List.length_append, List.length_range, order, freeSlots,
        List.length_take] at hl
      show kept'.val + t'.free_count.val = t'.order.val.length
      have hk : kept'.val ≤ t'.order.val.length := by rw [e4]; exact e8
      have hf : t'.free_count.val ≤ t'.free.val.length := by rw [e6]; exact e10
      have hk' : (T.order.val.take T.count.val).length = kept'.val := by
        show (t'.order.val.take kept'.val).length = _; simp; omega
      have hf' : (T.free.val.take T.free_count.val).length = t'.free_count.val := by
        show (t'.free.val.take t'.free_count.val).length = _; simp; omega
      simp only [List.length_take] at hk' hf'
      rw [hk', hf'] at hl
      exact hl
    · rw [hordT]
      have : ∀ s, idOf T s = idOf t s := fun s => by simp [idOf, T, e1]
      simp only [this]
      exact hs.sorted.filter _
  · intro s hm; exact (e14 s hm).1
  · intro s hm; exact (e14 s hm).2
  · rw [e15]; simp

/-- No stored record can be retirable while `settled` holds. -/
theorem settled_none (t : Table) (sw : fictionet_engine_http2.Sweep)
    (hc : CountedOver t (order t))
    (hset : (decide (t.ending = 0#usize) && (decide ¬(sw.transport_closed && sw.failed) = true ||
      decide (t.live = 0#usize))) = true) :
    (order t).filter (retirableS t sw) = [] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hset
  obtain ⟨hend, hlive⟩ := hset
  have none_of (p : Usize → Bool) (c : Usize) (hcount : c.val = ((order t).filter p).length)
      (hz : c = 0#usize) : ∀ s ∈ order t, p s = false := by
    intro s hs
    have : ((order t).filter p).length = 0 := by rw [← hcount, hz]; rfl
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at this
    simpa using this s hs
  have he := none_of _ _ hc.ending hend
  rw [List.filter_eq_nil_iff]
  intro s hs
  have h1 := he s hs
  unfold retirableS
  unfold holds at h1
  cases hr : t.records.val[s.val]? with
  | none => simp
  | some r =>
    simp only [hr, Option.any_some] at h1
    by_cases hi : idleS r.state = true
    · simp [hi]
    · have hfalse : closedS r.state = false ∧ r.failed = false ∧ r.closed_delivered = false := by
        simp only [endingS, hi, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff] at h1
        simp only [Bool.not_eq_true] at hi
        simp_all
      obtain ⟨hcl, hf, hcd⟩ := hfalse
      rcases hlive with hl | hl
      · simp only [not_and] at hl
        cases htc : sw.transport_closed <;> cases hsf : sw.failed <;> simp_all
      · have hlv := none_of _ _ hc.live hl s hs
        simp [holds, hr] at hlv
        exact absurd hlv hi

/-- `Streams::sweep`: either nothing can retire, or the pass. -/
theorem sweep_spec (t : Table) (A : Chunks) (sw : fictionet_engine_http2.Sweep)
    (hs : Slots t) (hc : CountedOver t (order t)) (ha : ArenaHolds A ((order t).map (heldOf t)))
    (hsum : heldSum t (order t) ≤ U64.max) :
    ∃ freed t' A', fictionet_engine_http2.streams.Streams.sweep t A sw = ok (freed, t', A') ∧
      Swept t A sw freed t' A' := by
  unfold fictionet_engine_http2.streams.Streams.sweep fictionet_engine_http2.streams.Streams.settled
  simp only [bind_ok]
  split
  · rename_i hset
    have hnone := settled_none t sw hc hset
    have hkeep : (order t).filter (fun s => !retirableS t sw s) = order t := by
      rw [List.filter_eq_self]
      intro s hs
      have : retirableS t sw s = false := by
        rw [List.filter_eq_nil_iff] at hnone; simpa using hnone s hs
      simp [this]
    refine ⟨0#u64, t, A, rfl, ⟨rfl, rfl, rfl, hs, hkeep.symm, hc, ha, fun _ _ => rfl, fun _ _ => rfl,
      rfl, rfl, ?_⟩⟩
    rw [hnone]; simp [heldSum]
  · exact retire_all_spec t A sw hs hc ha hsum

end Http2EngineTable
