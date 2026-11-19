import TcpEngineRefines.View.Send
import TcpEngineRefines.TcbReads
import TcpEngineSpec.SendReach

/-! # The retransmission queue's wire-start lookups

Step 5 of the TCP completion plan (the trunk), the ring lookups that
`queue_segment` and `new_data` read. When a segment is queued for IP,
`TcpSpec.enqueue` takes its path MTU limit from the first outstanding
entry, oldest first, whose wire start is the segment's sequence number
(`outstanding.find?`, RFC 1191 and RFC 8201 path MTU probes), and
`TcpSpec.newData` asks whether any outstanding entry starting there is a
window probe (`outstanding.any`, RFC 3168 section 6.1.5: no ECT on a
probe).

The engine's `SentRing::find_start` and `SentRing::probe_at` answer both.
When the starts of the queue span less than 2^32 (`starts_distinct`), no two
entries share a wire start, and `find_distinct` tries the oldest and the
newest entry before the rest; otherwise `scan_start` and `scan_probe` walk
every entry in order (Astra 17:09 TCP-H1).

- `slot_spec`, `entry_at`, `get_spec`: the ring's places, oldest first, are
  `ringEntries`.
- `scan_start_loop_spec`, `distinct_loop_spec`, `scan_probe_loop_spec`: the
  loops are `findIdx?` and `any` over the entries.
- `starts_distinct_spec`, `distinct_nodup`: a true `starts_distinct` over
  starts that rise along the queue makes the wire starts distinct.
- `find_distinct_spec`: with distinct wire starts, `find_distinct` is
  `findIdx?`.
- `find_start_ring`, `probe_at_ring`: both lookups over the ring, for every
  queue whose starts rise.
- `find_start_spec`, `probe_at_spec`: the same against the spec's
  `outstanding` through `SentView`, with the rise from `SendReach.Chain`
  (`chain_rise`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {SENT : Usize}

/-- An entry starts at wire position `w`: its start is `w` modulo 2^32. -/
def startsAt (w : U32) (e : send.Sent) : Bool := decide (e.start.val % 2 ^ 32 = w.val)

/-- An entry is a window probe starting at wire position `w`. -/
def probeAt (w : U32) (e : send.Sent) : Bool := e.probe && startsAt w e

/-! ## The ring's places -/

theorem ringEntries_length (q : send.SentRing SENT) (hl : q.len.val ≤ SENT.val) :
    (ringEntries q).length = q.len.val := by
  have h : q.entries.val.length = SENT.val := q.entries.property
  simp [ringEntries, List.length_take, List.length_rotate, h, hl]

/-- `slot j` is the place `j` after the head, around the ring. -/
theorem slot_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val) (j : Usize)
    (hj : j.val < SENT.val) :
    ∃ i, send.SentRing.slot q j = ok i ∧ i.val = (q.head.val + j.val) % SENT.val := by
  unfold send.SentRing.slot
  have bound := SENT.hBounds
  obtain ⟨room, hr, hrv⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := SENT) (y := q.head) (by omega))
  simp only [hr, bind_ok]
  by_cases hlt : j < room
  · have hlt' : j.val < room.val := hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := q.head) (y := j) (by scalar_tac))
    refine ⟨i, hi, ?_⟩
    rw [hiv]
    rw [Nat.mod_eq_of_lt (by omega)]
  · have hge : room.val ≤ j.val := by
      have : ¬ j.val < room.val := hlt
      omega
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := j) (y := room) hge)
    refine ⟨i, hi, ?_⟩
    rw [hiv.1, hrv.1]
    have : q.head.val + j.val - SENT.val < SENT.val := by omega
    rw [show q.head.val + j.val = (q.head.val + j.val - SENT.val) + SENT.val by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt this]
    omega

/-- The entry `j` places after the oldest sits at `slot j`. -/
theorem entry_at (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (j : Usize) (hj : j.val < q.len.val) :
    ∃ i, send.SentRing.slot q j = ok i ∧ ∃ lt : i.val < q.entries.val.length,
      (ringEntries q)[j.val]? = some (q.entries.val[i.val]'lt) := by
  have h : q.entries.val.length = SENT.val := q.entries.property
  obtain ⟨i, hi, hiv⟩ := slot_spec q hh j (by omega)
  have pos : 0 < SENT.val := by omega
  have lt : i.val < q.entries.val.length := by rw [hiv, h]; exact Nat.mod_lt _ pos
  refine ⟨i, hi, lt, ?_⟩
  unfold ringEntries
  rw [List.getElem?_take]
  simp only [hj, ↓reduceIte]
  rw [List.getElem?_rotate (by rw [h]; omega), h,
    Nat.add_comm j.val, ← hiv, List.getElem?_eq_getElem lt]

/-- `get j` is the entry `j` places after the oldest. -/
theorem get_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (j : Usize) (hj : j.val < q.len.val) :
    ∃ e, send.SentRing.get q j = ok e ∧ (ringEntries q)[j.val]? = some e := by
  obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl j hj
  refine ⟨_, ?_, he⟩
  unfold send.SentRing.get
  have hj' : j < q.len := hj
  simp only [hj', ↓reduceIte, hi, bind_ok]
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
  rw [hx, hxv]

/-- One wire comparison of the loops. -/
theorem wire_eq (p : U64) (w : U32) :
    ∃ r, control.wire p = ok r ∧ (r = w ↔ p.val % 2 ^ 32 = w.val) := by
  obtain ⟨r, hr, hv⟩ := wire_spec p
  refine ⟨r, hr, ?_⟩
  constructor
  · intro e; rw [← e, hv]
  · intro e; apply UScalar.eq_of_val_eq; rw [hv, e]

theorem drop_at {α : Type} (l : List α) (j : Nat) (x : α) (h : l[j]? = some x) :
    l.drop j = x :: l.drop (j + 1) := by
  have lt : j < l.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.drop_eq_getElem_cons lt]
  have e : l[j] = x := by
    have := (List.getElem?_eq_getElem lt).symm.trans h
    exact Option.some.inj this
  rw [e]

/-! ## The loops -/

/-- `scan_start`'s loop from place `j` is `findIdx?` of `startsAt` over the
entries from `j`. -/
theorem scan_start_loop_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (w : U32) :
    ∀ (d : Nat) (j : Usize), q.len.val - j.val = d → j.val ≤ q.len.val →
      ∃ o, send.SentRing.scan_start_loop q w j = ok o ∧
        o.map (·.val) = (((ringEntries q).drop j.val).findIdx? (startsAt w)).map (· + j.val) := by
  intro d
  induction d with
  | zero =>
    intro j hd hle
    unfold send.SentRing.scan_start_loop
    have : ¬ j < q.len := by intro h; have : j.val < q.len.val := h; omega
    simp only [this, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by rw [ringEntries_length q hl]; omega)]
    rfl
  | succ d ih =>
    intro j hd hle
    have hj : j.val < q.len.val := by omega
    have hlt : j < q.len := hj
    obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl j hj
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
    obtain ⟨r, hr, hre⟩ := wire_eq x.start w
    have drop := drop_at _ _ _ (hxv ▸ he)
    unfold send.SentRing.scan_start_loop
    simp only [hlt, ↓reduceIte, hi, hx, hr, bind_ok]
    by_cases hm : r = w
    · have hs : startsAt w x = true := decide_eq_true (hre.mp hm)
      simp only [hm, ↓reduceIte]
      refine ⟨some j, rfl, ?_⟩
      rw [drop, List.findIdx?_cons, hs]
      simp
    · have hs : startsAt w x = false := by
        simp only [startsAt, decide_eq_false_iff_not]
        exact fun h => hm (hre.mpr h)
      simp only [hm, ↓reduceIte]
      obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by have := SENT.hBounds; scalar_tac))
      have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
      simp only [hj1, bind_ok]
      obtain ⟨o, ho, hov⟩ := ih j1 (by omega) (by omega)
      refine ⟨o, ho, ?_⟩
      rw [hov, drop, List.findIdx?_cons, hs, j1v]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map]
      congr 1
      funext k
      simp only [Function.comp]
      omega

/-- `find_distinct`'s loop from place `j` to `last` is `findIdx?` of
`startsAt` over the entries in `[j, last)`. -/
theorem distinct_loop_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (w : U32) (last : Usize) (hlast : last.val ≤ q.len.val) :
    ∀ (d : Nat) (j : Usize), last.val - j.val = d →
      ∃ o, send.SentRing.find_distinct_loop q.entries q.head q.len q.text w last j = ok o ∧
        o.map (·.val) =
          ((((ringEntries q).take last.val).drop j.val).findIdx? (startsAt w)).map (· + j.val) := by
  intro d
  induction d with
  | zero =>
    intro j hd
    unfold send.SentRing.find_distinct_loop
    have : ¬ j < last := by intro h; have : j.val < last.val := h; omega
    simp only [this, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    rw [List.drop_eq_nil_of_le (by
      rw [List.length_take, ringEntries_length q hl]; omega)]
    rfl
  | succ d ih =>
    intro j hd
    have hj : j.val < last.val := by omega
    have hlt : j < last := hj
    obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl j (by omega)
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
    obtain ⟨r, hr, hre⟩ := wire_eq x.start w
    have he' : ((ringEntries q).take last.val)[j.val]? = some x := by
      rw [List.getElem?_take]
      simp only [hj, ↓reduceIte]
      exact hxv ▸ he
    have drop := drop_at _ _ _ he'
    unfold send.SentRing.find_distinct_loop
    simp only [hlt, ↓reduceIte, hi, hx, hr, bind_ok]
    by_cases hm : r = w
    · have hs : startsAt w x = true := decide_eq_true (hre.mp hm)
      simp only [hm, ↓reduceIte]
      refine ⟨some j, rfl, ?_⟩
      rw [drop, List.findIdx?_cons, hs]
      simp
    · have hs : startsAt w x = false := by
        simp only [startsAt, decide_eq_false_iff_not]
        exact fun h => hm (hre.mpr h)
      simp only [hm, ↓reduceIte]
      obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by have := SENT.hBounds; scalar_tac))
      have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
      simp only [hj1, bind_ok]
      obtain ⟨o, ho, hov⟩ := ih j1 (by omega)
      refine ⟨o, ho, ?_⟩
      rw [hov, drop, List.findIdx?_cons, hs, j1v]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map]
      congr 1
      funext k
      simp only [Function.comp]
      omega

/-- `scan_probe`'s loop from place `j`: whether some entry from `j` is a
window probe starting at `w`. -/
theorem scan_probe_loop_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (w : U32) :
    ∀ (d : Nat) (j : Usize), q.len.val - j.val = d → j.val ≤ q.len.val →
      send.SentRing.scan_probe_loop q w j = ok (((ringEntries q).drop j.val).any (probeAt w)) := by
  intro d
  induction d with
  | zero =>
    intro j hd hle
    unfold send.SentRing.scan_probe_loop
    have : ¬ j < q.len := by intro h; have : j.val < q.len.val := h; omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by rw [ringEntries_length q hl]; omega)]
    rfl
  | succ d ih =>
    intro j hd hle
    have hj : j.val < q.len.val := by omega
    have hlt : j < q.len := hj
    obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl j hj
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
    obtain ⟨r, hr, hre⟩ := wire_eq x.start w
    have drop := drop_at _ _ _ (hxv ▸ he)
    unfold send.SentRing.scan_probe_loop
    simp only [hlt, ↓reduceIte, hi, hx, hr, bind_ok]
    have hp : (x.probe && decide (r = w)) = probeAt w x := by
      simp only [probeAt, startsAt]
      congr 1
      exact decide_eq_decide.mpr hre
    rw [hp, drop, List.any_cons]
    cases hpx : probeAt w x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      obtain ⟨j1, hj1, hj1v⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := j) (y := 1#usize) (by have := SENT.hBounds; scalar_tac))
      have j1v : j1.val = j.val + 1 := by rw [hj1v]; rfl
      simp only [hj1, bind_ok]
      rw [ih j1 (by omega) (by omega), j1v]
    · simp

/-! ## Distinct wire starts -/

/-- The oldest entry sits at the head. -/
theorem head_at (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (pos : 0 < q.len.val) :
    ∃ lt : q.head.val < q.entries.val.length,
      (ringEntries q)[0]? = some (q.entries.val[q.head.val]'lt) := by
  have h : q.entries.val.length = SENT.val := q.entries.property
  have lt : q.head.val < q.entries.val.length := by rw [h]; exact hh
  refine ⟨lt, ?_⟩
  unfold ringEntries
  rw [List.getElem?_take]
  simp only [pos, ↓reduceIte]
  rw [List.getElem?_rotate (by rw [h]; omega), h, Nat.zero_add, Nat.mod_eq_of_lt hh,
    List.getElem?_eq_getElem lt]

theorem cycle_spec : control.CYCLE = ok 4294967296#u64 := by
  unfold control.CYCLE
  rfl

/-- The queue's starts rise, oldest first. -/
def Rise (q : send.SentRing SENT) : Prop :=
  (ringEntries q).Pairwise (fun a b => a.start.val < b.start.val)

/-- A true `starts_distinct` means the newest entry starts less than 2^32
after the oldest. -/
theorem starts_distinct_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (pos : 0 < q.len.val) :
    ∃ b, send.SentRing.starts_distinct q = ok b ∧
      (b = true → ∃ f g, (ringEntries q)[0]? = some f ∧
        (ringEntries q)[q.len.val - 1]? = some g ∧
        f.start.val ≤ g.start.val ∧ g.start.val < f.start.val + 2 ^ 32) := by
  obtain ⟨lt0, h0⟩ := head_at q hh pos
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries q.head lt0)
  obtain ⟨k, hk, hkv⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := q.len) (y := 1#usize) (by show 1 ≤ q.len.val; omega))
  have kv : k.val = q.len.val - 1 := by rw [hkv.1]; rfl
  obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl k (by omega)
  obtain ⟨y, hy, hyv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
  unfold send.SentRing.starts_distinct
  simp only [hx, hk, hi, hy, bind_ok]
  by_cases hle : x.start ≤ y.start
  · have hle' : x.start.val ≤ y.start.val := hle
    simp only [hle, ↓reduceIte]
    obtain ⟨dd, hd, hdv⟩ := TableProofs.ok_of_spec
      (U64.sub_spec (x := y.start) (y := x.start) hle')
    simp only [hd, cycle_spec, bind_ok]
    refine ⟨_, rfl, fun hb => ⟨x, y, hxv ▸ h0, ?_, hle', ?_⟩⟩
    · rw [← kv]; exact hyv ▸ he
    · have : dd.val < 4294967296 := by
        have : dd < 4294967296#u64 := of_decide_eq_true hb
        exact this
      omega
  · simp only [hle, ↓reduceIte]
    exact ⟨false, rfl, by simp⟩

/-- Rising starts that span less than 2^32 are distinct modulo 2^32. -/
theorem rise_nodup (l : List send.Sent) (rise : l.Pairwise (fun a b => a.start.val < b.start.val))
    (f g : send.Sent) (hf : l[0]? = some f) (hg : l[l.length - 1]? = some g)
    (span : g.start.val < f.start.val + 2 ^ 32) :
    (l.map fun e => e.start.val % 2 ^ 32).Nodup := by
  have pos : 0 < l.length := (List.getElem?_eq_some_iff.mp hf).1
  have ef : l[0] = f := Option.some.inj ((List.getElem?_eq_getElem pos).symm.trans hf)
  have eg : l[l.length - 1] = g :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hg)
  have r := List.pairwise_iff_getElem.mp rise
  have bounds : ∀ e ∈ l, f.start.val ≤ e.start.val ∧ e.start.val ≤ g.start.val := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    constructor
    · rcases Nat.eq_zero_or_pos k with h | kp
      · subst h; rw [ef]
      · rw [← ef]; exact Nat.le_of_lt (r 0 k pos hk kp)
    · rcases Nat.lt_or_ge k (l.length - 1) with kl | kl
      · rw [← eg]; exact Nat.le_of_lt (r k (l.length - 1) hk (by omega) kl)
      · have : k = l.length - 1 := by omega
        subst this; rw [eg]
  rw [List.Nodup, List.pairwise_map]
  refine rise.imp_of_mem ?_
  intro a b ha hb lt
  have := bounds a ha
  have := bounds b hb
  omega

/-- With distinct keys, the one element with key `v` is the first. -/
theorem findIdx_unique {α : Type} (l : List α) (g : α → Nat) (nd : (l.map g).Nodup) (v k : Nat)
    (hk : k < l.length) (hv : g l[k] = v) :
    l.findIdx? (fun e => decide (g e = v)) = some k := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hk, by simp [hv], fun j hj => ?_⟩
  simp only [decide_eq_true_eq]
  intro e
  have hm : (l.map g)[j]'(by simp; omega) = (l.map g)[k]'(by simp; omega) := by
    simp [e, hv]
  have := (List.Nodup.getElem_inj nd).mp hm
  omega

/-- The elements past `n` fail `p`: `findIdx?` looks only at the first `n`. -/
theorem findIdx_take {α : Type} (p : α → Bool) (l : List α) (n : Nat)
    (tail : ∀ x ∈ l.drop n, p x = false) : l.findIdx? p = (l.take n).findIdx? p := by
  conv_lhs => rw [← List.take_append_drop n l]
  rw [List.findIdx?_append]
  have : (l.drop n).findIdx? p = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    simp [tail x hx]
  rw [this]
  simp

/-- `find_distinct`'s middle: neither the first nor the last of `n + 1`
elements passes. -/
theorem findIdx_middle {α : Type} (p : α → Bool) (l : List α) (n : Nat) (hn : l.length = n + 1)
    (h0 : ∀ x, l[0]? = some x → p x = false) (hl : ∀ x, l[n]? = some x → p x = false) :
    l.findIdx? p = (((l.take n).drop 1).findIdx? p).map (· + 1) := by
  have tail : ∀ x ∈ l.drop n, p x = false := by
    intro x hx
    rw [List.drop_eq_getElem_cons (by omega)] at hx
    have : l.drop (n + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [this, List.mem_singleton] at hx
    subst hx
    exact hl _ (List.getElem?_eq_getElem _)
  rw [findIdx_take p l n tail]
  cases l with
  | nil => simp at hn
  | cons x rest =>
    have px : p x = false := h0 x rfl
    cases n with
    | zero => simp
    | succ m => simp [List.take_succ_cons, List.findIdx?_cons, px]

/-- With distinct wire starts, `find_distinct` is the first entry, oldest
first, starting at `w`. -/
theorem find_distinct_spec (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (pos : 0 < q.len.val)
    (nd : ((ringEntries q).map fun e => e.start.val % 2 ^ 32).Nodup) (w : U32) :
    ∃ o, send.SentRing.find_distinct q w = ok o ∧
      o.map (·.val) = (ringEntries q).findIdx? (startsAt w) := by
  have len := ringEntries_length q hl
  obtain ⟨lt0, h0⟩ := head_at q hh pos
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries q.head lt0)
  have hx0 : (ringEntries q)[0]? = some x := hxv ▸ h0
  obtain ⟨r, hr, hre⟩ := wire_eq x.start w
  unfold send.SentRing.find_distinct
  simp only [hx, hr, bind_ok]
  by_cases hm : r = w
  · simp only [hm, ↓reduceIte]
    refine ⟨some 0#usize, rfl, ?_⟩
    have e : ringEntries q = x :: (ringEntries q).drop 1 := by
      have := drop_at _ 0 x hx0
      simpa using this
    have hs : startsAt w x = true := decide_eq_true (hre.mp hm)
    rw [e, List.findIdx?_cons, hs]
    rfl
  · have hs0 : startsAt w x = false := by
      simp only [startsAt, decide_eq_false_iff_not]
      exact fun h => hm (hre.mpr h)
    simp only [hm, ↓reduceIte]
    obtain ⟨k, hk, hkv⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := q.len) (y := 1#usize) (by show 1 ≤ q.len.val; omega))
    have kv : k.val = q.len.val - 1 := by rw [hkv.1]; rfl
    obtain ⟨i, hi, lt, he⟩ := entry_at q hh hl k (by omega)
    obtain ⟨y, hy, hyv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries i lt)
    have hyk : (ringEntries q)[k.val]? = some y := hyv ▸ he
    obtain ⟨r2, hr2, hre2⟩ := wire_eq y.start w
    simp only [hk, hi, hy, hr2, bind_ok]
    by_cases hm2 : r2 = w
    · simp only [hm2, ↓reduceIte]
      refine ⟨some k, rfl, ?_⟩
      have klt : k.val < (ringEntries q).length := by omega
      have eqy : (ringEntries q)[k.val] = y :=
        Option.some.inj ((List.getElem?_eq_getElem klt).symm.trans hyk)
      exact (findIdx_unique _ (fun e => e.start.val % 2 ^ 32) nd w.val k.val klt
        (by rw [eqy]; exact hre2.mp hm2)).symm
    · have hs2 : startsAt w y = false := by
        simp only [startsAt, decide_eq_false_iff_not]
        exact fun h => hm2 (hre2.mpr h)
      simp only [hm2, ↓reduceIte]
      obtain ⟨o, ho, hov⟩ := distinct_loop_spec q hh hl w k (by omega) _ 1#usize rfl
      refine ⟨o, ho, ?_⟩
      rw [hov, findIdx_middle (startsAt w) (ringEntries q) k.val (by omega)
        (fun z hz => by rw [hx0] at hz; cases hz; exact hs0)
        (fun z hz => by rw [hyk] at hz; cases hz; exact hs2)]
      rfl

/-- With distinct wire starts, a window probe starts at `w` exactly when
the first entry starting there is one. -/
theorem any_unique (l : List send.Sent) (nd : (l.map fun e => e.start.val % 2 ^ 32).Nodup)
    (w : U32) (k : Nat) (hk : k < l.length) (hs : startsAt w l[k] = true) :
    l.any (probeAt w) = l[k].probe := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, probeAt, Bool.and_eq_true]
  constructor
  · rintro ⟨e, he, hp, he2⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hm : (l.map fun e => e.start.val % 2 ^ 32)[j]'(by simp; omega) =
        (l.map fun e => e.start.val % 2 ^ 32)[k]'(by simp; omega) := by
      simp only [startsAt, decide_eq_true_eq] at hs he2
      simp only [List.getElem_map]
      omega
    have := (List.Nodup.getElem_inj nd).mp hm
    subst this
    exact hp
  · intro hp
    exact ⟨l[k], List.getElem_mem hk, hp, hs⟩

/-! ## The lookups over the ring -/

/-- `find_start` is the first entry, oldest first, starting at wire
position `w`, for every queue whose starts rise. -/
theorem find_start_ring (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (rise : Rise q) (w : U32) :
    ∃ o, send.SentRing.find_start q w = ok o ∧
      o.map (·.val) = (ringEntries q).findIdx? (startsAt w) := by
  have len := ringEntries_length q hl
  unfold send.SentRing.find_start
  by_cases hz : q.len = 0#usize
  · simp only [hz, ↓reduceIte]
    have : (ringEntries q) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [len, hz]; rfl
    refine ⟨none, rfl, ?_⟩
    rw [this]; rfl
  · have pos : 0 < q.len.val := by
      have : q.len.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      omega
    simp only [hz, ↓reduceIte]
    obtain ⟨b, hb, hbt⟩ := starts_distinct_spec q hh hl pos
    simp only [hb, bind_ok]
    cases b with
    | true =>
      obtain ⟨f, g, hf, hg, -, span⟩ := hbt rfl
      have nd := rise_nodup (ringEntries q) rise f g hf (by rw [len]; exact hg) span
      exact find_distinct_spec q hh hl pos nd w
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨o, ho, hov⟩ := scan_start_loop_spec q hh hl w _ 0#usize rfl (Nat.zero_le _)
      refine ⟨o, ho, ?_⟩
      rw [hov]
      simp

/-- `probe_at` is whether some entry is a window probe starting at wire
position `w`, for every queue whose starts rise. -/
theorem probe_at_ring (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (rise : Rise q) (w : U32) :
    send.SentRing.probe_at q w = ok ((ringEntries q).any (probeAt w)) := by
  have len := ringEntries_length q hl
  unfold send.SentRing.probe_at
  by_cases hz : q.len = 0#usize
  · simp only [hz, ↓reduceIte]
    have : (ringEntries q) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [len, hz]; rfl
    rw [this]; rfl
  · have pos : 0 < q.len.val := by
      have : q.len.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      omega
    simp only [hz, ↓reduceIte]
    obtain ⟨b, hb, hbt⟩ := starts_distinct_spec q hh hl pos
    simp only [hb, bind_ok]
    cases b with
    | true =>
      obtain ⟨f, g, hf, hg, -, span⟩ := hbt rfl
      have nd := rise_nodup (ringEntries q) rise f g hf (by rw [len]; exact hg) span
      obtain ⟨o, ho, hov⟩ := find_distinct_spec q hh hl pos nd w
      simp only [↓reduceIte, ho, bind_ok]
      cases o with
      | none =>
        have hn : (ringEntries q).findIdx? (startsAt w) = none := by rw [← hov]; rfl
        rw [List.findIdx?_eq_none_iff] at hn
        have : (ringEntries q).any (probeAt w) = false := by
          rw [List.any_eq_false]
          intro e he
          simp [probeAt, hn e he]
        rw [this]
      | some j =>
        have hs : (ringEntries q).findIdx? (startsAt w) = some j.val := by rw [← hov]; rfl
        obtain ⟨jl, hj, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hs
        obtain ⟨e, he, hev⟩ := get_spec q hh hl j (by omega)
        have ee : (ringEntries q)[j.val] = e :=
          Option.some.inj ((List.getElem?_eq_getElem jl).symm.trans hev)
        simp only [he, bind_ok]
        rw [any_unique _ nd w j.val jl hj, ee]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := scan_probe_loop_spec q hh hl w _ 0#usize rfl (Nat.zero_le _)
      simpa using this

/-! ## Against the spec's queue -/

/-- RFC 9293 section 3.3.1: a chain of nonempty consecutive entries has
rising starts, each at or above its low end. -/
theorem chain_rise : ∀ (lo hi : Int) (l : List TcpSpec.Sent), TcpSpec.SendReach.Chain lo hi l →
    l.Pairwise (fun a b => a.start < b.start) ∧ ∀ s ∈ l, lo ≤ s.start
  | _, _, [], _ => ⟨List.Pairwise.nil, by simp⟩
  | lo, hi, s :: rest, ⟨hs, hp, tail⟩ => by
    obtain ⟨pr, ge⟩ := chain_rise (lo + s.length) hi rest tail
    refine ⟨List.Pairwise.cons (fun b hb => ?_) pr, ?_⟩
    · have := ge b hb
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst h; omega
      · have := ge x h
        omega

/-- The send-side invariant gives rising starts: a queue in a state that
holds sequence space is a chain, and any other queue is empty. -/
theorem side_rise {S Y D : Nat} {t : TcpSpec.Tcb} (h : TcpSpec.SendReach.Side S Y D t) :
    t.outstanding.Pairwise (fun a b => a.start < b.start) := by
  cases hs : TcpSpec.holdsSequence t.state with
  | true => exact (chain_rise _ _ _ (h.chain hs)).1
  | false =>
    have e : t.outstanding = [] := h.idle hs
    rw [e]
    exact List.Pairwise.nil

theorem forall2_mem {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (r : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b ∈ l2, R a b := by
  induction r with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst h; exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem forall2_pairwise {α β : Type} {R : α → β → Prop} {P : α → α → Prop} {P' : β → β → Prop}
    (h : ∀ a b a' b', R a b → R a' b' → P' b b' → P a a') {l1 : List α} {l2 : List β}
    (r : List.Forall₂ R l1 l2) (p : l2.Pairwise P') : l1.Pairwise P := by
  induction r with
  | nil => exact List.Pairwise.nil
  | cons hab rest ih =>
    rw [List.pairwise_cons] at p
    refine List.Pairwise.cons (fun a' ha' => ?_) (ih p.2)
    obtain ⟨b', hb', hr⟩ := forall2_mem rest ha'
    exact h _ _ _ _ hab hr (p.1 b' hb')

theorem forall2_findIdx {α β : Type} {R : α → β → Prop} {p : α → Bool} {p' : β → Bool}
    (h : ∀ a b, R a b → p a = p' b) {l1 : List α} {l2 : List β} (r : List.Forall₂ R l1 l2) :
    l1.findIdx? p = l2.findIdx? p' := by
  induction r with
  | nil => rfl
  | cons hab _ ih => rw [List.findIdx?_cons, List.findIdx?_cons, h _ _ hab, ih]

theorem forall2_any {α β : Type} {R : α → β → Prop} {p : α → Bool} {p' : β → Bool}
    (h : ∀ a b, R a b → p a = p' b) {l1 : List α} {l2 : List β} (r : List.Forall₂ R l1 l2) :
    l1.any p = l2.any p' := by
  induction r with
  | nil => rfl
  | cons hab _ ih => rw [List.any_cons, List.any_cons, h _ _ hab, ih]

/-- An engine entry starts at wire position `w` exactly when its spec
entry's start has wire form `w` (RFC 9293 section 3.4). -/
theorem startsAt_spec {base : Int} {text : List UInt8} {e : send.Sent} {s : TcpSpec.Sent}
    (r : SentRel base text e s) (w : U32) :
    startsAt w e = (TcpSpec.wireSeq s.start == seq w) := by
  obtain ⟨x, hx, hxs⟩ := wire_spos e.start s.start r.start
  obtain ⟨y, hy, hyv⟩ := wire_spec e.start
  have xy : x = y := by
    have h := hx.symm.trans hy
    exact Result.ok_injective h
  rw [← hxs, xy]
  apply Bool.eq_iff_iff.mpr
  simp only [startsAt, decide_eq_true_eq, beq_iff_eq, seq_eq]
  rw [← hyv]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => h ▸ rfl⟩

theorem probeAt_spec {base : Int} {text : List UInt8} {e : send.Sent} {s : TcpSpec.Sent}
    (r : SentRel base text e s) (w : U32) :
    probeAt w e = (s.probe && TcpSpec.wireSeq s.start == seq w) := by
  rw [probeAt, startsAt_spec r w, r.probe]

/-- The ring's starts rise when the spec queue's do. -/
theorem rise_of_view {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) (rise : out.Pairwise (fun a b => a.start < b.start)) :
    Rise q :=
  forall2_pairwise (fun a b a' b' r r' lt => by
    have h1 := r.start
    have h2 := r'.start
    unfold spos at h1 h2
    omega) v.entries rise

/-- The path MTU lookup of `TcpSpec.enqueue` (RFC 1191, RFC 8201): the
translated `find_start` is the place of the first outstanding entry, oldest
first, whose start has the wire form `w`, for every queue whose starts rise
(`side_rise`). -/
theorem find_start_spec {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) (rise : out.Pairwise (fun a b => a.start < b.start))
    (w : U32) :
    ∃ o, send.SentRing.find_start q w = ok o ∧
      o.map (·.val) = out.findIdx? (fun s => TcpSpec.wireSeq s.start == seq w) := by
  obtain ⟨o, ho, hov⟩ := find_start_ring q v.head v.len (rise_of_view v rise) w
  exact ⟨o, ho, hov.trans (forall2_findIdx (p := startsAt w)
    (p' := fun s => TcpSpec.wireSeq s.start == seq w) (fun _ _ r => startsAt_spec r w) v.entries)⟩

/-- `find_start` then `get`: the entry it finds is the spec's
`outstanding.find?`, and finding none is the spec's none. -/
theorem find_start_entry {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) (rise : out.Pairwise (fun a b => a.start < b.start))
    (w : U32) :
    ∃ o, send.SentRing.find_start q w = ok o ∧
      match o with
      | none => out.find? (fun s => TcpSpec.wireSeq s.start == seq w) = none
      | some j => ∃ e s, send.SentRing.get q j = ok e ∧
          out.find? (fun s => TcpSpec.wireSeq s.start == seq w) = some s ∧
          SentRel base text e s := by
  obtain ⟨o, ho, hov⟩ := find_start_spec v rise w
  refine ⟨o, ho, ?_⟩
  rw [List.find?_eq_bind_findIdx?_getElem?, ← hov]
  cases o with
  | none => rfl
  | some j =>
    have len := v.entries.length_eq
    have hre := ringEntries_length q v.len
    have jo : j.val < out.length := by
      have h : out.findIdx? (fun s => TcpSpec.wireSeq s.start == seq w) = some j.val := by
        rw [← hov]; rfl
      exact (List.findIdx?_eq_some_iff_getElem.mp h).1
    obtain ⟨e, he, hev⟩ := get_spec q v.head v.len j (by omega)
    refine ⟨e, out[j.val], he, ?_, ?_⟩
    · simp [List.getElem?_eq_getElem jo]
    · have r := List.forall₂_iff_get.mp v.entries
      have rj := r.2 j.val (by omega) jo
      have ee : (ringEntries q)[j.val] = e :=
        Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hev)
      simp only [List.get_eq_getElem] at rj
      rw [ee] at rj
      exact rj

/-- The ECN test of `TcpSpec.newData` (RFC 3168 section 6.1.5): the
translated `probe_at` is whether some outstanding entry starting at wire
position `w` is a window probe, for every queue whose starts rise. -/
theorem probe_at_spec {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) (rise : out.Pairwise (fun a b => a.start < b.start))
    (w : U32) :
    send.SentRing.probe_at q w =
      ok (out.any (fun s => s.probe && TcpSpec.wireSeq s.start == seq w)) := by
  rw [probe_at_ring q v.head v.len (rise_of_view v rise) w,
    forall2_any (p := probeAt w) (p' := fun s => s.probe && TcpSpec.wireSeq s.start == seq w)
      (fun _ _ r => probeAt_spec r w) v.entries]

#print axioms find_start_ring
#print axioms probe_at_ring
#print axioms find_start_spec
#print axioms find_start_entry
#print axioms probe_at_spec

end TcpEngineRefines
