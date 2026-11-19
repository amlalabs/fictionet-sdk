import Http2EngineFind
import Http2EngineFits

/-! # Changing one stored record in place

`Http2::edit`, `Streams::record_mut` and `Streams::finish`
(engines/http2/src) change the record stored for one identifier, as the
spec's `Put c id {Lookup c id with ..}`: `edit` takes the record out of the
kept counts and reads it as `Lookup` does (a skipped idle identifier reads
as closed), the caller changes fields of it, and `finish` counts it again.
This file proves the three steps over the translation and that the relation
`Represents` holds after them with the spec's `Put`, for a change that
leaves a record the table keeps (not the default one).
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable Http2EngineFind Http2EngineFail
  Http2EngineSweep Http2EngineSteps
open Http2Spec Http2Spec.Interface

namespace Http2EngineEdit

variable {B : Type}

/-! ## Counting a record back in -/

theorem inc_if (c : Usize) (b : Bool) (n : Nat) (h : c.val = n) (hb : n + 1 ≤ Usize.max) :
    ∃ c' : Usize, (if b = true then c + 1#usize else ok c) = ok c' ∧
      c'.val = n + if b = true then 1 else 0 := by
  cases b
  · exact ⟨c, by simp, by simp [h]⟩
  · obtain ⟨c', hc', hv⟩ := usize_add c 1#usize (by simp; omega)
    exact ⟨c', by simpa using hc', by simp at hv ⊢; omega⟩

theorem inc_unless (c : Usize) (b : Bool) (n : Nat) (h : c.val = n) (hb : n + 1 ≤ Usize.max) :
    ∃ c' : Usize, (if ¬b = true then c + 1#usize else ok c) = ok c' ∧
      c'.val = n + if (!b) = true then 1 else 0 := by
  cases b
  · obtain ⟨c', hc', hv⟩ := usize_add c 1#usize (by simp; omega)
    exact ⟨c', by simpa using hc', by simp at hv ⊢; omega⟩
  · exact ⟨c, by simp, by simp [h]⟩

theorem inc_pair (al ar : Usize) (a l : Bool) (nl nr : Nat)
    (hl : al.val = nl) (hr : ar.val = nr) (hbl : nl + 1 ≤ Usize.max) (hbr : nr + 1 ≤ Usize.max) :
    ∃ x y : Usize, (if a = true then
        (if l = true then do let i3 ← al + 1#usize; ok (i3, ar)
         else do let i3 ← ar + 1#usize; ok (al, i3))
      else ok (al, ar)) = ok (x, y) ∧ x.val = nl + (if (a && l) = true then 1 else 0) ∧
        y.val = nr + (if (a && !l) = true then 1 else 0) := by
  cases a <;> cases l
  · exact ⟨al, ar, by simp, by simp [hl], by simp [hr]⟩
  · exact ⟨al, ar, by simp, by simp [hl], by simp [hr]⟩
  · obtain ⟨c', hc', hv⟩ := usize_add ar 1#usize (by simp; omega)
    exact ⟨al, c', by simp [hc'], by simp [hl], by simp at hv ⊢; omega⟩
  · obtain ⟨c', hc', hv⟩ := usize_add al 1#usize (by simp; omega)
    exact ⟨c', ar, by simp [hc'], by simp at hv ⊢; omega, by simp [hr]⟩

/-- The counts of a table whose records, identifiers and side are those of
`t` are read on `t`'s records. -/
theorem counted_of {t t' : Table} {L : List Usize} (hco : CountsOnly t t')
    (h1 : t'.active_local.val = (L.filter (activeLocalS t)).length)
    (h2 : t'.active_remote.val = (L.filter (activeRemoteS t)).length)
    (h3 : t'.reserved_remote.val = (L.filter (holds t (fun r => reservedS r.state))).length)
    (h4 : t'.live.val = (L.filter (holds t (fun r => !idleS r.state))).length)
    (h5 : t'.ending.val = (L.filter (holds t endingS)).length) : CountedOver t' L := by
  obtain ⟨hi, hr, -, -, -, -, -, hsv⟩ := hco
  have e1 : activeLocalS t' = activeLocalS t := by
    funext s; simp [activeLocalS, holds, idOf, hr, hi, hsv]
  have e2 : activeRemoteS t' = activeRemoteS t := by
    funext s; simp [activeRemoteS, holds, idOf, hr, hi, hsv]
  have e3 : ∀ p, holds t' p = holds t p := by intro p; funext s; simp [holds, hr]
  exact ⟨by rw [e1]; exact h1, by rw [e2]; exact h2, by rw [e3]; exact h3,
    by rw [e3]; exact h4, by rw [e3]; exact h5⟩

/-- `tally(slot, true)`: the record in `slot` joins the counts of the slots
`pre ++ post`, giving the counts of `pre ++ slot :: post`. -/
theorem tally_up_spec (t : Table) (pre post : List Usize) (s : Usize)
    (hs : s.val < t.records.val.length) (hi : s.val < t.ids.val.length)
    (hc : CountedOver t (pre ++ post)) (hb : (pre ++ post).length + 1 ≤ Usize.max) :
    ∃ t', fictionet_engine_http2.streams.Streams.tally t s true = ok t' ∧ CountsOnly t t' ∧
      CountedOver t' (pre ++ s :: post) := by
  obtain ⟨hal, har, hrr, hlv, hen⟩ := hc
  have b1 := List.length_filter_le (activeLocalS t) (pre ++ post)
  have b2 := List.length_filter_le (activeRemoteS t) (pre ++ post)
  have b3 := List.length_filter_le (holds t (fun r => reservedS r.state)) (pre ++ post)
  have b4 := List.length_filter_le (holds t (fun r => !idleS r.state)) (pre ++ post)
  have b5 := List.length_filter_le (holds t endingS) (pre ++ post)
  have g1 := filter_split pre post s (activeLocalS t)
  have g2 := filter_split pre post s (activeRemoteS t)
  have g3 := filter_split pre post s (holds t (fun r => reservedS r.state))
  have g4 := filter_split pre post s (holds t (fun r => !idleS r.state))
  have g5 := filter_split pre post s (holds t endingS)
  simp only [activeLocalS, activeRemoteS, holds_at _ _ _ hs, idOf_at _ _ hi] at g1 g2 g3 g4 g5
  unfold fictionet_engine_http2.streams.Streams.tally
  simp only [index_ok _ _ hs, index_ok _ _ hi, bind_ok, local_spec, Http2EngineTable.active_spec, reserved_spec,
    idle_spec, closed_spec, ↓reduceIte]
  generalize t.records.val[s.val] = r at *
  generalize localOf t.server t.ids.val[s.val].val = loc at *
  obtain ⟨a1, a2, hpair, ha1, ha2⟩ := inc_pair t.active_local t.active_remote (activeS r.state)
    loc _ _ hal har (by omega) (by omega)
  obtain ⟨r3, hr3, hr3v⟩ := inc_if t.reserved_remote (reservedS r.state) _ hrr (by omega)
  obtain ⟨l4, hl4, hl4v⟩ := inc_unless t.live (idleS r.state) _ hlv (by omega)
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
  · obtain ⟨e5, he5, he5v⟩ := usize_add t.ending 1#usize (by simp; omega)
    replace he5v : e5.val = t.ending.val + 1 := by simpa using he5v
    simp only [he, ↓reduceIte, he5, bind_ok]
    refine ⟨_, rfl, hsame e5, counted_of (hsame e5) ?_ ?_ ?_ ?_ ?_⟩
    · show a1.val = _; rw [g1, ha1]
    · show a2.val = _; rw [g2, ha2]
    · show r3.val = _; rw [g3, hr3v]
    · show l4.val = _; rw [g4, hl4v]
    · show e5.val = _; rw [g5, he5v, hen, he]; rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, hsame t.ending, counted_of (hsame t.ending) ?_ ?_ ?_ ?_ ?_⟩
    · show a1.val = _; rw [g1, ha1]
    · show a2.val = _; rw [g2, ha2]
    · show r3.val = _; rw [g3, hr3v]
    · show l4.val = _; rw [g4, hl4v]
    · show t.ending.val = _; rw [g5, hen]; simp [he]

/-! ## The default record -/

theorem dec_u64 (v w : U64) : decide (v = w) = decide (v.val = w.val) :=
  decide_eq_decide.mpr ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

theorem dec_i64 (v w : I64) : decide (v = w) = decide (v.val = w.val) :=
  decide_eq_decide.mpr ⟨fun h => h ▸ rfl, IScalar.eq_of_val_eq⟩

/-- `Declared::present`: a content-length is kept. -/
theorem present_spec (d : fictionet_engine_http2.fields.Declared) :
    fictionet_engine_http2.fields.Declared.present d = ok (!decide (keptLength d = none)) := by
  cases d <;> simp [fictionet_engine_http2.fields.Declared.present, keptLength]

/-- `Stream::is_default` is the spec's test against `{}`. -/
theorem is_default_spec (r : RecordOf) :
    fictionet_engine_http2.streams.Stream.is_default r = ok (decide (stream r = {})) := by
  unfold fictionet_engine_http2.streams.Stream.is_default
  have hw : fictionet_engine_http2.streams.INITIAL_WINDOW = 65535#i64 := by
    unfold fictionet_engine_http2.streams.INITIAL_WINDOW; rfl
  cases hs : r.state <;>
    simp [hs, stream, state, idle_spec, idleS, hw, Http2EngineView.optional, present_spec,
      InitialWindow, Http2.defaultWindow]
  cases hp : r.send_phase <;> cases hq : r.recv_phase <;>
    simp [fictionet_engine_http2.streams.Phase.initial, phase, dec_u64, dec_i64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true]
  constructor <;> intro h <;> simp_all


/-! ## One record replaced -/

/-- `t'` is `t` with the record in slot `s` replaced by `v`; the kept
counts may differ. -/
structure Replaced (t t' : Table) (s : Usize) (v : RecordOf) : Prop where
  ids : t'.ids = t.ids
  content : t'.content = t.content
  orderSame : t'.order = t.order
  count : t'.count = t.count
  free : t'.free = t.free
  freeCount : t'.free_count = t.free_count
  server : t'.server = t.server
  records : t'.records.val = t.records.val.set s.val v

theorem Replaced.order_eq {t t' : Table} {s : Usize} {v : RecordOf} (h : Replaced t t' s v) :
    order t' = order t := by
  simp [order, h.orderSame, h.count]

theorem Replaced.idOf_eq {t t' : Table} {s : Usize} {v : RecordOf} (h : Replaced t t' s v) :
    idOf t' = idOf t := by
  funext r; simp [idOf, h.ids]

theorem Replaced.heldOf_eq {t t' : Table} {s : Usize} {v : RecordOf} (h : Replaced t t' s v) :
    heldOf t' = heldOf t := by
  funext r; simp [heldOf, h.content]

theorem Replaced.slotOf_eq {t t' : Table} {s : Usize} {v : RecordOf} (h : Replaced t t' s v) :
    slotOf t' = slotOf t := by
  funext k; simp [slotOf, h.order_eq, h.idOf_eq]

/-- A replacement after a replacement of the same slot. -/
theorem Replaced.trans {t t1 t2 : Table} {s : Usize} {v w : RecordOf} (h1 : Replaced t t1 s v)
    (h2 : Replaced t1 t2 s w) : Replaced t t2 s w :=
  ⟨by rw [h2.ids, h1.ids], by rw [h2.content, h1.content], by rw [h2.orderSame, h1.orderSame],
    by rw [h2.count, h1.count], by rw [h2.free, h1.free], by rw [h2.freeCount, h1.freeCount],
    by rw [h2.server, h1.server], by rw [h2.records, h1.records, List.set_set]⟩

/-- A table that only recounted is a replacement of a slot by its own record. -/
theorem replaced_of_counts {t t' : Table} (h : CountsOnly t t') (s : Usize)
    (hs : s.val < t.records.val.length) : Replaced t t' s t.records.val[s.val] := by
  obtain ⟨hi, hr, hc, ho, hn, hf, hfc, hsv⟩ := h
  exact ⟨hi, hc, ho, hn, hf, hfc, hsv, by rw [hr, List.set_getElem_self]⟩

/-- Counts over slots other than `s` do not read the record in `s`. -/
theorem counted_set {t t' : Table} {L : List Usize} {s : Usize} {v : RecordOf}
    (hrep : Replaced t t' s v) (h1 : t'.active_local = t.active_local)
    (h2 : t'.active_remote = t.active_remote) (h3 : t'.reserved_remote = t.reserved_remote)
    (h4 : t'.live = t.live) (h5 : t'.ending = t.ending)
    (hc : CountedOver t L) (hn : s ∉ L) : CountedOver t' L := by
  have hh : ∀ p, ∀ r ∈ L, holds t' p r = holds t p r := by
    intro p r hr
    have hne : r.val ≠ s.val := fun e => hn (by rw [← UScalar.eq_of_val_eq e]; exact hr)
    simp [holds, hrep.records, List.getElem?_set_ne (Ne.symm hne)]
  have hi := hrep.idOf_eq
  have hsv := hrep.server
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, c1]; congr 1; apply List.filter_congr; intro r hr
    simp only [activeLocalS, hh _ r hr, hi, hsv]
  · rw [h2, c2]; congr 1; apply List.filter_congr; intro r hr
    simp only [activeRemoteS, hh _ r hr, hi, hsv]
  · rw [h3, c3]; congr 1; apply List.filter_congr; intro r hr; exact (hh _ r hr).symm
  · rw [h4, c4]; congr 1; apply List.filter_congr; intro r hr; exact (hh _ r hr).symm
  · rw [h5, c5]; congr 1; apply List.filter_congr; intro r hr; exact (hh _ r hr).symm

theorem record_mut_spec (t : Table) (s : Usize) (hs : s.val < t.records.val.length) :
    fictionet_engine_http2.streams.Streams.record_mut t s =
      ok (t.records.val[s.val], fun v => { t with records := alloc.vec.Vec.set t.records s v }) := by
  unfold fictionet_engine_http2.streams.Streams.record_mut
  simp [index_mut_ok _ _ hs]

theorem replaced_set (t : Table) (s : Usize) (v : RecordOf) :
    Replaced t { t with records := alloc.vec.Vec.set t.records s v } s v :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [alloc.vec.Vec.set_val_eq]⟩

/-! ## `edit` -/

/-- `Lookup`'s reading of a stored record: a skipped idle identifier is
closed (RFC 9113 section 5.1.1). -/
def lookupR (high id : Nat) (r : RecordOf) : RecordOf :=
  if idleS r.state = true ∧ id ≤ high then { r with state := .Closed } else r

/-- The high-water mark of the side that initiates `id`. -/
def highOf (x : Conn B) (id : Nat) : Nat :=
  if localOf x.streams.server id then x.local_high.val else x.remote_high.val

theorem local_id_spec (bytes : B → List UInt8) (h : Represents bytes x a) (id : U32) :
    fictionet_engine_http2.Http2.local_id x id = ok (localOf x.streams.server id.val) := by
  unfold fictionet_engine_http2.Http2.local_id
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U32.rem_spec id (y := 2#u32) (by decide))
  have hv : i.val = id.val % 2 := by simpa using hiv
  have hone : (i = 1#u32) ↔ id.val % 2 = 1 := by
    constructor
    · intro e; rw [e] at hv; simp at hv; omega
    · intro e; apply UScalar.eq_of_val_eq; simp; omega
  have hsv := h.server
  simp only [hi, bind_ok]
  cases hr : x.role <;> simp [hr, Http2EngineView.role] at hsv <;> simp [localOf, hsv, hone]

theorem high_spec (bytes : B → List UInt8) (h : Represents bytes x a) (id : U32) :
    ∃ hi : U32, fictionet_engine_http2.Http2.high x id = ok hi ∧ hi.val = highOf x id.val := by
  unfold fictionet_engine_http2.Http2.high
  rw [local_id_spec bytes h id]
  simp only [bind_ok, highOf]
  split <;> exact ⟨_, rfl, rfl⟩

/-- A stored slot: its position, the slots before and after it. -/
theorem split_at (t : Table) (hs : Slots t) (pos : Usize) (id : Nat) (hf : Found t id (.At pos)) :
    ∃ s pre post, order t = pre ++ s :: post ∧ pre.length = pos.val ∧ s ∈ order t ∧
      t.order.val[pos.val]? = some s ∧ idOf t s = id ∧ slotOf t id = some s := by
  obtain ⟨s, hos, hs', hid, hslot⟩ := at_slot t hs id pos hf
  have hlt : pos.val < (order t).length := (List.getElem?_eq_some_iff.mp hos).1
  have hget : (order t)[pos.val] = s := (List.getElem?_eq_some_iff.mp hos).2
  refine ⟨s, (order t).take pos.val, (order t).drop (pos.val + 1), ?_, ?_,
    List.mem_of_getElem? hos, hs', hid, hslot⟩
  · conv_lhs => rw [← List.take_append_drop pos.val (order t)]
    rw [List.drop_eq_getElem_cons hlt, hget]
  · simp; omega

/-- `edit(at)` on the record stored for `id` at position `at`: it leaves
the counts and is read as `Lookup` reads it. -/
theorem edit_spec (bytes : B → List UInt8) (h : Represents bytes x a) (pos : Usize) (id : Nat)
    (hf : Found x.streams id (.At pos)) :
    ∃ s pre post t1, ∃ hs : s.val < x.streams.records.val.length,
      order x.streams = pre ++ s :: post ∧ s ∈ order x.streams ∧ idOf x.streams s = id ∧
      fictionet_engine_http2.streams.Streams.slot x.streams pos = ok s ∧ s ∉ pre ++ post ∧
      fictionet_engine_http2.Http2.edit x pos = ok (s, { x with streams := t1 }) ∧
      Replaced x.streams t1 s (lookupR (highOf x id) id x.streams.records.val[s.val]) ∧
      CountedOver t1 (pre ++ post) := by
  obtain ⟨s, pre, post, hord, -, hm, hos, hid, -⟩ := split_at x.streams h.slots pos id hf
  have hlen := order_mem_lt x.streams h.slots s hm
  have hs : s.val < x.streams.records.val.length := by rw [h.slots.records]; exact hlen
  have hi : s.val < x.streams.ids.val.length := by rw [h.slots.ids]; exact hlen
  have hat : pos.val < x.streams.order.val.length := (List.getElem?_eq_some_iff.mp hos).1
  have hc := h.counted
  rw [hord] at hc
  obtain ⟨t0, ht0, hco, hc0⟩ := tally_down_spec x.streams pre post s hs hi hc
  have hv0 : Replaced x.streams t0 s x.streams.records.val[s.val] := replaced_of_counts hco s hs
  obtain ⟨hi0, hr0, -, -, -, -, -, -⟩ := hco
  have hs0 : s.val < t0.records.val.length := by rw [hr0]; exact hs
  obtain ⟨hi32, hhi, hhiv⟩ := high_spec bytes h (x.streams.ids.val[s.val])
  have hidv : x.streams.ids.val[s.val].val = id := by rw [← hid, idOf_at _ _ hi]
  rw [hidv] at hhiv
  have hrec : t0.records.val[s.val] = x.streams.records.val[s.val] := by simp [hr0]
  have ndall : ((order x.streams ++ freeSlots x.streams).map (·.val)).Nodup :=
    h.slots.partition.nodup_iff.mpr List.nodup_range
  have nd : (order x.streams).Nodup :=
    (List.Nodup.of_map _ ndall).sublist (List.sublist_append_left _ _)
  rw [hord] at nd
  have hnd : s ∉ pre ++ post := by
    intro hmem
    rw [List.nodup_middle] at nd
    exact (List.nodup_cons.mp nd).1 hmem
  have hat' : x.streams.order.val[pos.val] = s := (List.getElem?_eq_some_iff.mp hos).2
  refine ⟨s, pre, post,
    { t0 with records := (alloc.vec.Vec.set t0.records s (lookupR (highOf x id) id x.streams.records.val[s.val])) },
    hs, hord, hm, hid, by unfold fictionet_engine_http2.streams.Streams.slot; simp [index_ok _ _ hat, hat'], hnd, ?_,
    hv0.trans (replaced_set t0 s _), counted_set (replaced_set t0 s _) rfl rfl rfl rfl rfl hc0 hnd⟩
  unfold fictionet_engine_http2.Http2.edit fictionet_engine_http2.streams.Streams.slot
    fictionet_engine_http2.streams.Streams.id fictionet_engine_http2.streams.Streams.begin
  simp only [index_ok _ _ hat, hat', index_ok _ _ hi, hhi, ht0, record_mut_spec t0 s hs0, hrec,
    idle_spec, bind_ok]
  by_cases hcond : idleS x.streams.records.val[s.val].state = true ∧ id ≤ highOf x id
  · have hle : x.streams.ids.val[s.val] ≤ hi32 := by
      rw [UScalar.le_equiv, hidv, hhiv]; exact hcond.2
    simp [hcond.1, hle, lookupR, hcond]
  · have hl : lookupR (highOf x id) id x.streams.records.val[s.val] =
        x.streams.records.val[s.val] := by simp [lookupR, hcond]
    rw [hl]
    simp
    intro hidle hle
    exact absurd ⟨hidle, by omega⟩ hcond


/-! ## `finish` -/

/-- `finish(at, slot)` on a record that is not the default one: it rejoins
the counts. -/
theorem finish_spec (t : Table) (pos s : Usize) (pre post : List Usize)
    (hs : s.val < t.records.val.length) (hi : s.val < t.ids.val.length)
    (hnd : stream t.records.val[s.val] ≠ {})
    (hc : CountedOver t (pre ++ post)) (hb : (pre ++ post).length + 1 ≤ Usize.max) :
    ∃ t', fictionet_engine_http2.streams.Streams.finish t pos s = ok t' ∧ CountsOnly t t' ∧
      CountedOver t' (pre ++ s :: post) := by
  obtain ⟨t', ht', hco, hc'⟩ := tally_up_spec t pre post s hs hi hc hb
  refine ⟨t', ?_, hco, hc'⟩
  unfold fictionet_engine_http2.streams.Streams.finish
  simp [index_ok _ _ hs, is_default_spec, hnd, ht']

/-! ## `Lookup` through the relation -/

theorem lookupR_stream (high id : Nat) (r : RecordOf) :
    stream (lookupR high id r) =
      (if (stream r).state == .idle && decide (id ≤ high) then { stream r with state := .closed }
       else stream r) := by
  unfold lookupR
  by_cases hh : id ≤ high <;> cases hs : r.state <;> simp [hs, hh, stream, state, idleS]

/-- RFC 9113 section 5.1.1 (`Lookup`) of a stored identifier is `edit`'s
reading of its record. -/
theorem lookup_at (bytes : B → List UInt8) (h : Represents bytes x a) (s : Usize)
    (hm : s ∈ order x.streams) (hs : s.val < x.streams.records.val.length) :
    Lookup a.engine (idOf x.streams s) =
      stream (lookupR (highOf x (idOf x.streams s)) (idOf x.streams s) x.streams.records.val[s.val]) := by
  have hget : a.engine.streams (idOf x.streams s) = stream x.streams.records.val[s.val] := by
    rw [h.records.2, slotOf_eq x.streams h.slots s hm]
    simp [recordOf_at _ _ hs]
  rw [lookupR_stream]
  unfold Lookup highOf
  rw [hget, local_eq h, h.localHigh, h.remoteHigh]

/-! ## The relation after `Put` -/

/-- The relation holds after the record stored for `id` (in slot `s`) is
replaced by `v`, which is not the default record and whose content the
spec keeps (a failed stream holds none). The spec's `Put`. -/
theorem represents_put (bytes : B → List UInt8) (h : Represents bytes x a) (s : Usize)
    (hm : s ∈ order x.streams) (t' : Table) (v : RecordOf) (hrep : Replaced x.streams t' s v)
    (hc : CountedOver t' (order x.streams)) (hnd : stream v ≠ {})
    (hfail : v.failed = true → a.content (idOf x.streams s) = []) :
    Represents bytes { x with streams := t' }
      { a with engine := Put a.engine (idOf x.streams s) (stream v) } := by
  have hord := hrep.order_eq
  have hid := hrep.idOf_eq
  have hheld := hrep.heldOf_eq
  have hslot := hrep.slotOf_eq
  have hlen := order_mem_lt x.streams h.slots s hm
  have hs : s.val < x.streams.records.val.length := by rw [h.slots.records]; exact hlen
  have hrec : ∀ r : Usize, recordOf t' r = if r = s then stream v else recordOf x.streams r := by
    intro r
    by_cases e : r = s
    · subst e; simp [recordOf, hrep.records, List.getElem?_set_self hs]
    · have hne : r.val ≠ s.val := fun q => e (UScalar.eq_of_val_eq q)
      simp [recordOf, hrep.records, List.getElem?_set_ne (Ne.symm hne), e]
  have hslots : Slots t' := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := h.slots
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrep.ids, hrep.orderSame]; exact s1
    · rw [hrep.records, List.length_set, hrep.orderSame]; exact s2
    · rw [hrep.content, hrep.orderSame]; exact s3
    · rw [hrep.free, hrep.orderSame]; exact s4
    · rw [hrep.count, hrep.freeCount, hrep.orderSame]; exact s5
    · have hf : freeSlots t' = freeSlots x.streams := by
        simp [freeSlots, hrep.free, hrep.freeCount]
      rw [hord, hf, hrep.orderSame]; exact s6
    · rw [hord, hid]; exact s7
  obtain ⟨hfn, hget⟩ := h.records
  refine { h with
    slots := hslots
    counted := by rw [hord]; exact hc
    server := by rw [hrep.server]; exact h.server
    records := ?_
    nondefault := ?_
    named := ?_
    tableRoom := by rw [hrep.orderSame]; exact h.tableRoom
    content := ?_
    arena := by rw [hord, hheld]; exact h.arena
    contentBytes := by rw [hord, hheld]; exact h.contentBytes
    failedEmpty := ?_ }
  · refine ⟨?_, ?_⟩
    · show FiniteNormal (a.engine.streams.put (idOf x.streams s) (stream v))
      exact hfn.put _ _
    · intro k
      show (a.engine.streams.put (idOf x.streams s) (stream v)) k = _
      rw [Records.get_put, hslot, hget]
      by_cases e : k = idOf x.streams s
      · subst e
        rw [slotOf_eq x.streams h.slots s hm]
        simp [hrec]
      · simp only [e, ↓reduceIte]
        cases hk : slotOf x.streams k with
        | none => rfl
        | some r =>
          have hr := slotOf_some x.streams k r hk
          have hne : r ≠ s := fun q => e (by rw [← hr.2, q])
          simp [hrec, hne]
  · intro r hr
    rw [hord] at hr
    rw [hrec]
    split
    · exact hnd
    · exact h.nondefault r hr
  · intro r hr
    rw [hord] at hr
    rw [hid, hrep.server]
    exact h.named r hr
  · obtain ⟨hcf, hcg⟩ := h.content
    refine ⟨hcf, fun k => ?_⟩
    rw [hslot, hheld]; exact hcg k
  · intro k hk
    rw [lookup_failed] at hk
    show a.content k = []
    simp only [Put, Records.get_put] at hk
    split at hk
    · rename_i e; subst e; exact hfail hk
    · exact h.failedEmpty k (by rw [lookup_failed]; exact hk)


/-! ## One field change, end to end -/

/-- The stored records fit far inside `usize`. -/
theorem order_room (bytes : B → List UInt8) (h : Represents bytes x a) :
    (order x.streams).length ≤ 2 ^ 20 := by
  have hc := Http2EngineFind.count_le x.streams h.slots
  have := h.tableRoom
  have := h.limitsRoom.2
  simp only [order, List.length_take]
  omega

/-- RFC 9113 section 5.1.1 (`Put c id {Lookup c id with ..}`): the record
stored for `id`, read as `Lookup` reads it, changed by `f` (the spec's
`g`), a change that keeps the stream's failure and leaves a record the
table keeps. `edit`, `record_mut` and `finish` return, and the relation
holds after them with the spec's `Put`. -/
theorem edit_put (bytes : B → List UInt8) (h : Represents bytes x a) (pos : Usize) (id : Nat)
    (hf : Found x.streams id (.At pos)) (f : RecordOf → RecordOf)
    (g : Http2Spec.Stream → Http2Spec.Stream) (hfg : ∀ r, stream (f r) = g (stream r))
    (hfail : ∀ r, (f r).failed = r.failed) (hnd : ∀ r, stream (f r) ≠ {}) :
    ∃ s r t1 r1 back t3,
      fictionet_engine_http2.streams.Streams.slot x.streams pos = ok s ∧
      fictionet_engine_http2.streams.Streams.record x.streams s = ok r ∧
      Lookup a.engine id = stream (lookupR (highOf x id) id r) ∧
      fictionet_engine_http2.Http2.edit x pos = ok (s, { x with streams := t1 }) ∧
      fictionet_engine_http2.streams.Streams.record_mut t1 s = ok (r1, back) ∧
      fictionet_engine_http2.streams.Streams.finish (back (f r1)) pos s = ok t3 ∧
      t3.count = x.streams.count ∧
      Represents bytes { x with streams := t3 }
        { a with engine := Put a.engine id (g (Lookup a.engine id)) } := by
  obtain ⟨s, pre, post, t1, hs, hord, hm, hid, hslot, hnd', hedit, hrep1, hc1⟩ :=
    edit_spec bytes h pos id hf
  have hlook := lookup_at bytes h s hm hs
  rw [hid] at hlook
  have hlen := order_mem_lt x.streams h.slots s hm
  have hi : s.val < x.streams.ids.val.length := by rw [h.slots.ids]; exact hlen
  have hs1 : s.val < t1.records.val.length := by rw [hrep1.records, List.length_set]; exact hs
  have hi1 : s.val < t1.ids.val.length := by rw [hrep1.ids]; exact hi
  let v := lookupR (highOf x id) id x.streams.records.val[s.val]
  have hr1 : t1.records.val[s.val] = v := by simp [hrep1.records, v]
  let t2 := { t1 with records := alloc.vec.Vec.set t1.records s (f v) }
  have hrep2 : Replaced x.streams t2 s (f v) := hrep1.trans (replaced_set t1 s (f v))
  have hc2 : CountedOver t2 (pre ++ post) :=
    counted_set (replaced_set t1 s (f v)) rfl rfl rfl rfl rfl hc1 hnd'
  have hs2 : s.val < t2.records.val.length := by rw [hrep2.records, List.length_set]; exact hs
  have hi2 : s.val < t2.ids.val.length := by rw [hrep2.ids]; exact hi
  have hv2 : t2.records.val[s.val] = f v := by simp [t2, alloc.vec.Vec.set_val_eq]
  have hroom := order_room bytes h
  rw [hord] at hroom
  have hmax := usize_max_ge
  obtain ⟨t3, hfin, hco3, hc3⟩ := finish_spec t2 pos s pre post hs2 hi2 (by rw [hv2]; exact hnd _)
    hc2 (by simp at hroom ⊢; omega)
  have hrep3 : Replaced x.streams t3 s (f v) := by
    have := hrep2.trans (replaced_of_counts hco3 s hs2)
    rwa [hv2] at this
  have hput := represents_put bytes h s hm t3 (f v) hrep3 (by rw [hord]; exact hc3) (hnd v)
    (by
      intro hfv
      rw [hfail] at hfv
      apply h.failedEmpty
      rw [hid, hlook, lookupR_stream]
      have : (stream v).failed = true := by simpa [stream] using hfv
      simp only [v, lookupR_stream] at this
      exact this)
  refine ⟨s, x.streams.records.val[s.val], t1, v,
    fun w => { t1 with records := alloc.vec.Vec.set t1.records s w }, t3, hslot,
    by unfold fictionet_engine_http2.streams.Streams.record; simp [index_ok _ _ hs],
    hlook, hedit, by rw [record_mut_spec t1 s hs1, hr1], hfin, hrep3.count, ?_⟩
  rw [hid] at hput
  rw [hlook, ← hfg]
  exact hput

end Http2EngineEdit
