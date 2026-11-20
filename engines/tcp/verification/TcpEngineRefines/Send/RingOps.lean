import TcpEngineRefines.Send.Ring

/-! # The retransmission queue: pop, push at the front, replace

The Send fork's `send::SentRing` updates the retransmission (`retransmit_head`)
and the segment finisher (`finish_segment`) use, against `SentView`
(`View/Send.lean`). The ring's `len` entries from `head` are the spec's
`outstanding`, oldest first (RFC 9293 sections 3.3.1 and 3.10.7.4); each
entry's timestamp record is the spec's history record at the entry's end
(RFC 7323 section 4).

Ring level (`ringEntries`, the `text` count):
- `ringEntries_getElem?`: the entry `j` places after the head.
- `sent_pop_front_ring`: `pop_front` answers the oldest entry and drops it.
- `sent_push_front_ring`, both sides: `push_front` puts an entry before the
  oldest exactly when a place is free.
- `sent_set_ring`: `set j` replaces entry `j`, and changes nothing past the
  live entries.

View level:
- `ends_rise`: in a queue that is a chain (`SendReach.Chain`), entry ends rise,
  so no two entries share a timestamp key.
- `sent_pop_front_spec`: the oldest entry leaves with its record.
- `sent_push_front_spec`, both sides: an entry put first brings its record.
- `sent_set_spec`: replacing an entry by one with the same end replaces its
  record (the stamp `finish_segment` writes).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {SENT : Usize}

/-! ## Ring places -/

/-- The entry `j` places after the head. -/
theorem ringEntries_getElem? (q : send.SentRing SENT)
    (hl : q.len.val ≤ SENT.val) (j : Nat) :
    (ringEntries q)[j]? =
      if j < q.len.val then q.entries.val[(q.head.val + j) % SENT.val]? else none := by
  have hs : q.entries.val.length = SENT.val := q.entries.property
  unfold ringEntries
  rw [List.getElem?_take]
  split
  · rw [List.getElem?_rotate (by rw [hs]; omega), hs, show j + q.head.val = q.head.val + j by omega]
  · rfl

/-- How many entries carry text. -/
def textCount (l : List send.Sent) : Nat := (l.filter fun e => 0 < e.len.val).length

theorem textCount_cons (e : send.Sent) (l : List send.Sent) :
    textCount (e :: l) = (if 0 < e.len.val then 1 else 0) + textCount l := by
  unfold textCount
  rw [List.filter_cons]
  by_cases h : 0 < e.len.val
  · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- A `usize` sum bounded by a `usize` value fits. -/
theorem usize_add_le (x y H : Usize) (h : x.val + y.val ≤ H.val) : x.val + y.val ≤ Usize.max := by
  have := H.hBounds
  scalar_tac

theorem textCount_set (l : List send.Sent) (j : Nat) (hj : j < l.length) (e : send.Sent) :
    textCount (l.set j e) + (if 0 < l[j].len.val then 1 else 0) =
      textCount l + (if 0 < e.len.val then 1 else 0) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp only [List.set_cons_zero, textCount_cons, List.getElem_cons_zero]; omega
    | succ j =>
      simp only [List.set_cons_succ, textCount_cons, List.getElem_cons_succ]
      have := ih j (by simpa using hj)
      omega

theorem textCount_le (l : List send.Sent) : textCount l ≤ l.length :=
  List.length_filter_le _ _

/-- The oldest entry, when there is one. -/
theorem ringEntries_cons (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (pos : 0 < q.len.val) :
    ∃ lt : q.head.val < q.entries.val.length,
      ringEntries q = q.entries.val[q.head.val]'lt :: (ringEntries q).tail := by
  obtain ⟨lt, h0⟩ := head_at q hh pos
  refine ⟨lt, ?_⟩
  cases hq : ringEntries q with
  | nil => rw [hq] at h0; simp at h0
  | cons x xs =>
    rw [hq] at h0
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    rw [h0]; rfl

/-- Moving the head one place and shortening by one drops the oldest entry. -/
theorem ringEntries_pop (q q' : send.SentRing SENT)
    (hl : q.len.val ≤ SENT.val) (he : q'.entries = q.entries)
    (hh' : q'.head.val = (q.head.val + 1) % SENT.val) (hl' : q'.len.val = q.len.val - 1) :
    ringEntries q' = (ringEntries q).tail := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_tail, ringEntries_getElem? q' (by omega), ringEntries_getElem? q hl,
    he, hh', hl']
  by_cases hj : j < q.len.val - 1
  · simp only [hj, show j + 1 < q.len.val by omega, ↓reduceIte]
    rw [Nat.mod_add_mod, show q.head.val + 1 + j = q.head.val + (j + 1) by omega]
  · simp only [hj, show ¬ (j + 1 < q.len.val) by omega, ↓reduceIte]

/-! ## The three updates -/

/-- `pop_front`: the oldest entry, if any, and the ring without it. -/
theorem sent_pop_front_ring (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (ht : q.text.val = textCount (ringEntries q)) :
    ∃ o q', send.SentRing.pop_front q = ok (o, q') ∧ o = (ringEntries q).head? ∧
      q'.entries = q.entries ∧ q'.head.val < SENT.val ∧ q'.len.val ≤ SENT.val ∧
      ringEntries q' = (ringEntries q).tail ∧ q'.text.val = textCount (ringEntries q') := by
  unfold send.SentRing.pop_front
  by_cases h0 : q.len = 0#usize
  · have h0' : q.len.val = 0 := by rw [h0]; rfl
    have hz : ringEntries q = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [ringEntries_length q hl, h0']
    simp only [h0, ↓reduceIte]
    exact ⟨_, _, rfl, by rw [hz]; rfl, rfl, hh, hl, by rw [hz]; rfl, ht⟩
  have pos : 0 < q.len.val := by
    have : q.len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simp [e]))
    omega
  simp only [h0, ↓reduceIte]
  obtain ⟨lt, hcons⟩ := ringEntries_cons q hh pos
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries q.head lt)
  obtain ⟨n, hn, hnv⟩ := texts_spec x
  have hcount : q.text.val = n.val + textCount (ringEntries q).tail := by
    rw [ht, hcons, textCount_cons, hnv, hxv]; rfl
  obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := q.text) (y := n) (by omega))
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := q.head) (y := 1#usize) (usize_add_le _ _ SENT (by simp; omega)))
  have hi2' : i2.val = q.head.val + 1 := by simpa using hi2v
  obtain ⟨i3, h3, h3v⟩ : ∃ i3 : Usize, (if i2 < SENT then ok i2 else ok 0#usize) = ok i3 ∧
      i3.val = (q.head.val + 1) % SENT.val := by
    by_cases h : i2 < SENT
    · have h' : i2.val < SENT.val := h
      exact ⟨i2, by simp only [h, ↓reduceIte], by rw [hi2', Nat.mod_eq_of_lt (by omega)]⟩
    · have h' : ¬ i2.val < SENT.val := h
      exact ⟨0#usize, by simp only [h, ↓reduceIte], by
        rw [show q.head.val + 1 = SENT.val by omega, Nat.mod_self]; rfl⟩
  obtain ⟨i4, hi4, hi4v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := q.len) (y := 1#usize) (by simp; omega))
  have hi4' : i4.val = q.len.val - 1 := by simpa using hi4v.1
  simp only [hx, hn, hi1, hi2, h3, hi4, bind_ok]
  have hpop := ringEntries_pop q ({ q with head := i3, len := i4, text := i1 } : send.SentRing SENT)
    hl rfl h3v hi4'
  refine ⟨_, _, rfl, ?_, rfl, ?_, ?_, hpop, ?_⟩
  · rw [hcons, hxv]; rfl
  · show i3.val < SENT.val; rw [h3v]; exact Nat.mod_lt _ (by omega)
  · show i4.val ≤ SENT.val; omega
  · rw [hpop]; show i1.val = _; rw [hi1v.1]; omega

/-- `push_front`, both sides: with a free place the entry goes before the
oldest; with none the ring is unchanged and the answer is `false`. -/
theorem sent_push_front_ring (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (ht : q.text.val = textCount (ringEntries q)) (e : send.Sent) :
    ∃ b q', send.SentRing.push_front q e = ok (b, q') ∧ (b = true ↔ q.len.val < SENT.val) ∧
      (b = true → q'.head.val < SENT.val ∧ q'.len.val ≤ SENT.val ∧
        ringEntries q' = e :: ringEntries q ∧ q'.text.val = textCount (ringEntries q')) ∧
      (b = false → q' = q) := by
  unfold send.SentRing.push_front
  by_cases hfull : q.len >= SENT
  · have hf : SENT.val ≤ q.len.val := hfull
    simp only [hfull, ↓reduceIte]
    exact ⟨false, q, rfl, ⟨fun h => (by cases h), fun h => (by omega)⟩, fun h => (by cases h),
      fun _ => rfl⟩
  have hlt : q.len.val < SENT.val := by
    have : ¬ SENT.val ≤ q.len.val := hfull
    omega
  simp only [hfull, ↓reduceIte]
  have hs : q.entries.val.length = SENT.val := q.entries.property
  obtain ⟨i, hi, hiv⟩ : ∃ i : Usize,
      (if q.head = 0#usize then SENT - 1#usize else q.head - 1#usize) = ok i ∧
      ((q.head.val = 0 ∧ i.val = SENT.val - 1) ∨ (0 < q.head.val ∧ i.val = q.head.val - 1)) := by
    by_cases h0 : q.head = 0#usize
    · have h0' : q.head.val = 0 := by rw [h0]; rfl
      obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := SENT) (y := 1#usize) (by simp; omega))
      exact ⟨i, by simp only [h0, ↓reduceIte, hi], Or.inl ⟨h0', by simpa using hiv.1⟩⟩
    · have h0' : q.head.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simp [e]))
      obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
        (Usize.sub_spec (x := q.head) (y := 1#usize) (by simp; omega))
      exact ⟨i, by simp only [h0, ↓reduceIte, hi], Or.inr ⟨by omega, by simpa using hiv.1⟩⟩
  have hilt : i.val < SENT.val := by omega
  obtain ⟨n, hn, hnv⟩ := texts_spec e
  have hcount : q.text.val ≤ q.len.val := by
    rw [ht, ← ringEntries_length q hl]; exact textCount_le _
  obtain ⟨t1, ht1, ht1v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := q.text) (y := n) (by
      have : n.val ≤ 1 := by rw [hnv]; split <;> omega
      have := SENT.hBounds
      scalar_tac))
  obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec
    (Array.update_spec q.entries i e (by scalar_tac))
  obtain ⟨l, hl', hlv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  have hlv' : l.val = q.len.val + 1 := by simpa using hlv
  simp only [hi, hn, ht1, ha, hl', bind_ok]
  refine ⟨true, _, rfl, ⟨fun _ => hlt, fun _ => rfl⟩, fun _ => ?_, fun h => by cases h⟩
  have hring : ringEntries ({ entries := a, head := i, len := l, text := t1 } :
      send.SentRing SENT) = e :: ringEntries q := by
    apply List.ext_getElem?
    intro j
    rw [ringEntries_getElem? _ (by show l.val ≤ SENT.val; omega)]
    show (if j < l.val then a.val[(i.val + j) % SENT.val]? else none) = _
    rw [hav, hlv']
    cases j with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero, Nat.mod_eq_of_lt hilt,
        List.getElem?_cons_zero, Array.set_val_eq]
      rw [List.getElem?_set_self (by omega)]
    | succ j =>
      rw [List.getElem?_cons_succ, ringEntries_getElem? q hl]
      by_cases hj : j < q.len.val
      · simp only [show j + 1 < q.len.val + 1 by omega, hj, ↓reduceIte, Array.set_val_eq]
        have e1 : (i.val + (j + 1)) % SENT.val = (q.head.val + j) % SENT.val := by
          rw [mod_lt_two _ _ (by omega), mod_lt_two _ _ (by omega)]; split_ifs <;> omega
        have hne : i.val ≠ (q.head.val + j) % SENT.val := by
          rw [mod_lt_two _ _ (by omega)]; split_ifs <;> omega
        rw [e1, List.getElem?_set_ne hne]
      · simp only [show ¬ (j + 1 < q.len.val + 1) by omega, hj, ↓reduceIte]
  refine ⟨hilt, by show l.val ≤ SENT.val; omega, hring, ?_⟩
  rw [hring, textCount_cons]
  show t1.val = _
  rw [ht1v, hnv, ht]
  omega

/-- `set j e`: entry `j` becomes `e`; past the live entries nothing changes. -/
theorem sent_set_ring (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (ht : q.text.val = textCount (ringEntries q)) (j : Usize)
    (e : send.Sent) :
    ∃ q', send.SentRing.set q j e = ok q' ∧ q'.head = q.head ∧ q'.len = q.len ∧
      ringEntries q' = (ringEntries q).set j.val e ∧ q'.text.val = textCount (ringEntries q') := by
  unfold send.SentRing.set
  by_cases hj : j < q.len
  · have hj' : j.val < q.len.val := hj
    simp only [hj, ↓reduceIte]
    have hs : q.entries.val.length = SENT.val := q.entries.property
    obtain ⟨at_, hat, lt, hget⟩ := entry_at q hh hl j hj'
    obtain ⟨w, hat', hatv⟩ := slot_spec q hh j (by omega)
    have hatv' : at_.val = (q.head.val + j.val) % SENT.val := by
      have e := hat.symm.trans hat'
      simp only [ok.injEq] at e
      rw [e]; exact hatv
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (Array.index_usize_spec q.entries at_ lt)
    obtain ⟨n, hn, hnv⟩ := texts_spec x
    have hlen : j.val < (ringEntries q).length := by rw [ringEntries_length q hl]; exact hj'
    have hjx : (ringEntries q)[j.val] = x := by
      have h2 := List.getElem?_eq_getElem hlen
      rw [hget, ← hxv] at h2
      exact (Option.some.inj h2).symm
    have hset := textCount_set (ringEntries q) j.val hlen e
    rw [hjx] at hset
    have hnle : n.val ≤ q.text.val := by
      have := textCount_set (ringEntries q) j.val hlen { e with len := 0#u64 }
      have h0 : ¬ (0 < ({ e with len := 0#u64 } : send.Sent).len.val) := by simp
      rw [hjx] at this
      rw [ht, hnv]
      by_cases hx0 : 0 < x.len.val <;> simp only [hx0, h0, ↓reduceIte] at this ⊢ <;> omega
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := q.text) (y := n) hnle)
    obtain ⟨n2, hn2, hn2v⟩ := texts_spec e
    have hcount : q.text.val ≤ q.len.val := by
      rw [ht, ← ringEntries_length q hl]; exact textCount_le _
    have hfin : i1.val + n2.val ≤ q.len.val := by
      have := textCount_le ((ringEntries q).set j.val e)
      rw [List.length_set, ringEntries_length q hl] at this
      rw [hi1v.1]
      by_cases hx0 : 0 < x.len.val <;> by_cases he0 : 0 < e.len.val <;>
        simp only [hx0, he0, ↓reduceIte] at hset hnv hn2v <;> omega
    obtain ⟨i3, hi3, hi3v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := i1) (y := n2) (usize_add_le _ _ SENT (by omega)))
    obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec
      (Array.update_spec q.entries at_ e (by scalar_tac))
    simp only [hat, hx, hn, hi1, hn2, hi3, ha, bind_ok]
    have hring : ringEntries ({ q with entries := a, text := i3 } : send.SentRing SENT) =
        (ringEntries q).set j.val e := by
      apply List.ext_getElem?
      intro k
      rw [ringEntries_getElem? ({ q with entries := a, text := i3 } : send.SentRing SENT) hl]
      show (if k < q.len.val then a.val[(q.head.val + k) % SENT.val]? else none) = _
      rw [hav, Array.set_val_eq]
      by_cases hk : k = j.val
      · subst hk
        simp only [hj', ↓reduceIte]
        rw [← hatv', List.getElem?_set_self (by omega), List.getElem?_set_self hlen]
      · rw [List.getElem?_set_ne (Ne.symm hk), ringEntries_getElem? q hl]
        by_cases hkl : k < q.len.val
        · simp only [hkl, ↓reduceIte]
          have hne : at_.val ≠ (q.head.val + k) % SENT.val := by
            rw [hatv', mod_lt_two _ _ (by omega), mod_lt_two _ _ (by omega)]
            split_ifs <;> omega
          rw [List.getElem?_set_ne hne]
        · simp only [hkl, ↓reduceIte]
    refine ⟨_, rfl, rfl, rfl, hring, ?_⟩
    show i3.val = _
    rw [hring, hi3v, hi1v.1, hn2v, hnv]
    by_cases hx0 : 0 < x.len.val <;> by_cases he0 : 0 < e.len.val <;>
      simp only [hx0, he0, ↓reduceIte] at hset hnv ⊢ <;> omega
  · have hj' : ¬ j.val < q.len.val := hj
    simp only [hj, ↓reduceIte]
    refine ⟨q, rfl, rfl, rfl, ?_, ht⟩
    rw [List.set_eq_of_length_le (by rw [ringEntries_length q hl]; omega)]

/-- `stamp j ts` is `set j` of entry `j` with its stamp `ts`, written where
the entry lies: the entries are those with entry `j` stamped, and the text
count, which no stamp changes, is kept. -/
theorem sent_stamp_ring (q : send.SentRing SENT) (hh : q.head.val < SENT.val)
    (hl : q.len.val ≤ SENT.val) (ht : q.text.val = textCount (ringEntries q)) (j : Usize)
    (old : send.Sent) (hold : (ringEntries q)[j.val]? = some old) (ts : Option (U32 × U64)) :
    ∃ q', send.SentRing.stamp q j ts = ok q' ∧ q'.head = q.head ∧ q'.len = q.len ∧
      ringEntries q' = (ringEntries q).set j.val { old with ts := ts } ∧
      q'.text.val = textCount (ringEntries q') := by
  have hs : q.entries.val.length = SENT.val := q.entries.property
  have hlen : j.val < (ringEntries q).length := (List.getElem?_eq_some_iff.mp hold).1
  have hj' : j.val < q.len.val := by rwa [ringEntries_length q hl] at hlen
  have hj : j < q.len := hj'
  obtain ⟨at_, hat, lt, hget⟩ := entry_at q hh hl j hj'
  obtain ⟨w, hat', hatv⟩ := slot_spec q hh j (by omega)
  have hatv' : at_.val = (q.head.val + j.val) % SENT.val := by
    have e := hat.symm.trans hat'
    simp only [ok.injEq] at e
    rw [e]; exact hatv
  have hx : q.entries.val[at_.val] = old := by
    rw [hget] at hold
    exact Option.some.inj hold
  obtain ⟨⟨x, back⟩, hm, hxv, hb⟩ := TableProofs.ok_of_spec
    (Array.index_mut_usize_spec q.entries at_ lt)
  have hxo : x = old := by rw [hxv, ← hx]
  unfold send.SentRing.stamp
  simp only [hj, ↓reduceIte, hat, hm, bind_ok, hb, hxo]
  have hring : ringEntries ({ q with entries := q.entries.set at_ { old with ts := ts } } :
      send.SentRing SENT) = (ringEntries q).set j.val { old with ts := ts } := by
    apply List.ext_getElem?
    intro k
    rw [ringEntries_getElem? ({ q with entries := q.entries.set at_ { old with ts := ts } } :
      send.SentRing SENT) hl]
    show (if k < q.len.val then (q.entries.set at_ { old with ts := ts }).val[(q.head.val + k) %
      SENT.val]? else none) = _
    rw [Array.set_val_eq]
    by_cases hk : k = j.val
    · subst hk
      simp only [hj', ↓reduceIte]
      rw [← hatv', List.getElem?_set_self (by omega), List.getElem?_set_self hlen]
    · rw [List.getElem?_set_ne (Ne.symm hk), ringEntries_getElem? q hl]
      by_cases hkl : k < q.len.val
      · simp only [hkl, ↓reduceIte]
        have hne : at_.val ≠ (q.head.val + k) % SENT.val := by
          rw [hatv', mod_lt_two _ _ (by omega), mod_lt_two _ _ (by omega)]
          split_ifs <;> omega
        rw [List.getElem?_set_ne hne]
      · simp only [hkl, ↓reduceIte]
  refine ⟨_, rfl, rfl, rfl, hring, ?_⟩
  show q.text.val = _
  rw [hring, ht]
  have hset := textCount_set (ringEntries q) j.val hlen { old with ts := ts }
  have hold' : (ringEntries q)[j.val] = old := (List.getElem?_eq_some_iff.mp hold).2
  rw [hold'] at hset
  simp only at hset
  omega

/-! ## Against the spec's queue -/

/-- An entry ends where its spec entry does. -/
theorem sentEnd_rel {base : Int} {text : List UInt8} {e : send.Sent} {s : TcpSpec.Sent}
    (r : SentRel base text e s) : (sentEnd e : Int) = s.start + s.length := by
  have h1 := r.start
  unfold spos at h1
  unfold sentEnd sentLength
  rw [TcpSpec.SendReach.length_int, ← r.syn, ← r.fin, ← r.len, ← h1]
  rcases Bool.eq_false_or_eq_true e.syn with h | h <;>
    rcases Bool.eq_false_or_eq_true e.fin with h' | h' <;>
    simp only [h, h', ↓reduceIte, Bool.false_eq_true] <;> push_cast <;> omega

/-- RFC 9293 section 3.3.1: in a chain of nonempty consecutive entries the
ends rise, each above the chain's low end. -/
theorem chain_ends : ∀ (lo hi : Int) (l : List TcpSpec.Sent), TcpSpec.SendReach.Chain lo hi l →
    l.Pairwise (fun a b => a.start + (a.length : Int) < b.start + (b.length : Int)) ∧
      ∀ s ∈ l, lo < s.start + (s.length : Int)
  | _, _, [], _ => ⟨List.Pairwise.nil, by simp⟩
  | lo, hi, s :: rest, ⟨hs, hp, tail⟩ => by
    obtain ⟨pr, gt⟩ := chain_ends (lo + s.length) hi rest tail
    refine ⟨List.Pairwise.cons (fun b hb => ?_) pr, ?_⟩
    · have := gt b hb
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst h; omega
      · have := gt x h
        omega

/-- The ring's entry ends rise when the spec queue is a chain, so no two
entries share a timestamp key. -/
theorem ends_rise {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) {lo hi : Int}
    (chain : TcpSpec.SendReach.Chain lo hi out) :
    (ringEntries q).Pairwise (fun a b => sentEnd a < sentEnd b) :=
  forall2_pairwise (fun a b a' b' r r' lt => by
    have h1 := sentEnd_rel r
    have h2 := sentEnd_rel r'
    omega) v.entries (chain_ends _ _ _ chain).1

theorem ends_nodup {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {live : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out live) {lo hi : Int}
    (chain : TcpSpec.SendReach.Chain lo hi out) :
    ((ringEntries q).map sentEnd).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact (ends_rise v chain).imp (fun h => Nat.ne_of_lt h)

/-- The timestamp record an entry carries: one keyed by its end, or none. -/
def stampOf (e : send.Sent) : List (UInt32 × TcpSpec.Tick × Int) :=
  match e.ts with
  | none => []
  | some (v, sent) => [(seq v, sent.val, (sentEnd e : Int))]

theorem mem_stampOf (e : send.Sent) (h : UInt32 × TcpSpec.Tick × Int) :
    h ∈ stampOf e ↔ ∃ v sent, e.ts = some (v, sent) ∧ h = (seq v, sent.val, (sentEnd e : Int)) := by
  unfold stampOf
  cases hts : e.ts with
  | none => simp
  | some p =>
    obtain ⟨v, sent⟩ := p
    simp

theorem stampOf_keys (e : send.Sent) :
    ∀ h ∈ stampOf e, h.2.2 = (sentEnd e : Int) := by
  intro h hh
  obtain ⟨v, sent, -, rfl⟩ := (mem_stampOf e h).mp hh
  rfl

theorem stampOf_nodup (e : send.Sent) : ((stampOf e).map fun h => h.2.2).Nodup := by
  unfold stampOf
  cases e.ts with
  | none => simp
  | some p => simp

/-- The view of a ring whose oldest entry `e` has left (by `pop_front`, or
by `acknowledge` covering it): the queue less its first entry, and every
record but `e`'s. -/
theorem view_pop (q q' : send.SentRing SENT) (base : Int) (text : List UInt8)
    (s : TcpSpec.Sent) (out : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int))
    (view : SentView q base text (s :: out) live) (nd : ((ringEntries q).map sentEnd).Nodup)
    (hh' : q'.head.val < SENT.val) (hl' : q'.len.val ≤ SENT.val)
    (hring : ringEntries q' = (ringEntries q).tail) (ht' : q'.text.val = textCount (ringEntries q')) :
    ∃ e, (ringEntries q).head? = some e ∧ SentRel base text e s ∧
      SentView q' base text out (live.filter fun h => decide (h.2.2 ≠ (sentEnd e : Int))) := by
  have hrel := view.entries
  cases hq : ringEntries q with
  | nil => rw [hq] at hrel; cases hrel
  | cons e rest =>
    rw [hq] at hrel hring nd
    cases hrel with
    | cons hr hrest =>
    simp only [List.tail_cons] at hring
    have hnd : (sentEnd e) ∉ rest.map sentEnd := (List.nodup_cons.mp nd).1
    refine ⟨e, rfl, hr, ?_⟩
    refine
      { head := hh'
        len := hl'
        entries := by rw [hring]; exact hrest
        texts := ht'
        stamps := ?_
        keyed := (view.keyed).sublist ((List.filter_sublist).map _) }
    intro h
    rw [List.mem_filter, decide_eq_true_iff, view.stamps h, hring, hq]
    constructor
    · rintro ⟨⟨x, hx, v, sent, hts, rfl⟩, hne⟩
      rcases List.mem_cons.mp hx with hxe | hx
      · subst hxe; exact absurd rfl hne
      · exact ⟨x, hx, v, sent, hts, rfl⟩
    · rintro ⟨x, hx, v, sent, hts, rfl⟩
      refine ⟨⟨x, List.mem_cons_of_mem _ hx, v, sent, hts, rfl⟩, ?_⟩
      intro heq
      apply hnd
      have h' : ((sentEnd x : Nat) : Int) = (sentEnd e : Int) := heq
      have : sentEnd x = sentEnd e := by exact_mod_cast h'
      rw [← this]
      exact List.mem_map_of_mem hx

/-- `pop_front` against the view: the oldest entry leaves with its record. -/
theorem sent_pop_front_spec (q : send.SentRing SENT) (base : Int) (text : List UInt8)
    (s : TcpSpec.Sent) (out : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int))
    (view : SentView q base text (s :: out) live) (nd : ((ringEntries q).map sentEnd).Nodup) :
    ∃ e q', send.SentRing.pop_front q = ok (some e, q') ∧ SentRel base text e s ∧
      SentView q' base text out (live.filter fun h => decide (h.2.2 ≠ (sentEnd e : Int))) ∧
      q'.entries = q.entries := by
  obtain ⟨o, q', hpop, ho, hent, hh', hl', hring, ht'⟩ :=
    sent_pop_front_ring q view.head view.len view.texts
  obtain ⟨e, he, hr, hv⟩ := view_pop q q' base text s out live view nd hh' hl' hring ht'
  rw [he] at ho
  subst ho
  exact ⟨e, q', hpop, hr, hv, hent⟩

/-- `push_front`, both sides, against the view: with a free place the
queue holds `s :: out` and the entry's record, if it carries one, joins
the records; with none nothing changes. -/
theorem sent_push_front_spec (q : send.SentRing SENT) (base : Int) (text : List UInt8)
    (out : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int))
    (view : SentView q base text out live) (e : send.Sent) (s : TcpSpec.Sent)
    (hrel : SentRel base text e s)
    (fresh : e.ts.isSome → ∀ h ∈ live, h.2.2 ≠ (sentEnd e : Int)) :
    ∃ b q', send.SentRing.push_front q e = ok (b, q') ∧ (b = true ↔ q.len.val < SENT.val) ∧
      (b = true → SentView q' base text (s :: out) (stampOf e ++ live)) ∧
      (b = false → q' = q) := by
  obtain ⟨b, q', hpush, hiff, htrue, hfalse⟩ :=
    sent_push_front_ring q view.head view.len view.texts e
  refine ⟨b, q', hpush, hiff, fun hb => ?_, hfalse⟩
  obtain ⟨hh', hl', hring, ht'⟩ := htrue hb
  refine
    { head := hh'
      len := hl'
      entries := by rw [hring]; exact List.Forall₂.cons hrel view.entries
      texts := ht'
      stamps := ?_
      keyed := ?_ }
  · intro h
    rw [List.mem_append, mem_stampOf, view.stamps h, hring]
    constructor
    · rintro (⟨v, sent, hts, rfl⟩ | ⟨x, hx, rest⟩)
      · exact ⟨e, List.mem_cons_self, v, sent, hts, rfl⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, rest⟩
    · rintro ⟨x, hx, v, sent, hts, rfl⟩
      rcases List.mem_cons.mp hx with hxe | hx
      · subst hxe; exact Or.inl ⟨v, sent, hts, rfl⟩
      · exact Or.inr ⟨x, hx, v, sent, hts, rfl⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨stampOf_nodup e, view.keyed, ?_⟩
    intro a ha b hb hab
    obtain ⟨h1, h1m, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h2, h2m, rfl⟩ := List.mem_map.mp hb
    have k1 := stampOf_keys e h1 h1m
    have hsome : e.ts.isSome := by
      obtain ⟨v, sent, hts, -⟩ := (mem_stampOf e h1).mp h1m
      rw [hts]; rfl
    exact fresh hsome h2 h2m (by rw [← hab, k1])

/-- Two lists related pointwise stay related when one place of each is
replaced by related values. -/
theorem forall2_set {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (r : List.Forall₂ R l1 l2) (j : Nat) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1.set j a) (l2.set j b) := by
  induction r generalizing j with
  | nil => exact List.Forall₂.nil
  | cons hxy _ ih =>
    cases j with
    | zero => exact List.Forall₂.cons hab (by assumption)
    | succ j => exact List.Forall₂.cons hxy (ih j)

/-- The view of a ring `q'` that is `q` with entry `j` replaced by `e`, an
entry with the same end as the one it replaces: the queue holds
`out.set j s`, and the old entry's record is replaced by the new entry's,
if any. -/
theorem sentView_set (q q' : send.SentRing SENT) (base : Int) (text : List UInt8)
    (out : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int))
    (view : SentView q base text out live) (nd : ((ringEntries q).map sentEnd).Nodup)
    (j : Usize) (old : send.Sent) (hold : (ringEntries q)[j.val]? = some old)
    (e : send.Sent) (s : TcpSpec.Sent) (hrel : SentRel base text e s)
    (hend : sentEnd e = sentEnd old) (hh' : q'.head = q.head) (hl' : q'.len = q.len)
    (hring : ringEntries q' = (ringEntries q).set j.val e)
    (ht' : q'.text.val = textCount (ringEntries q')) :
    SentView q' base text (out.set j.val s)
      ((live.filter fun h => decide (h.2.2 ≠ (sentEnd e : Int))) ++ stampOf e) := by
  have hjl : j.val < (ringEntries q).length := (List.getElem?_eq_some_iff.mp hold).1
  have hold' : (ringEntries q)[j.val] = old := (List.getElem?_eq_some_iff.mp hold).2
  refine
    { head := by rw [hh']; exact view.head
      len := by rw [hl']; exact view.len
      entries := by rw [hring]; exact forall2_set view.entries j.val hrel
      texts := ht'
      stamps := ?_
      keyed := ?_ }
  · intro h
    rw [List.mem_append, List.mem_filter, decide_eq_true_iff, mem_stampOf, view.stamps h, hring]
    constructor
    · rintro (⟨⟨x, hx, v, sent, hts, rfl⟩, hne⟩ | ⟨v, sent, hts, rfl⟩)
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
        refine ⟨(ringEntries q)[k], ?_, v, sent, hts, rfl⟩
        have hkj : j.val ≠ k := by
          rintro rfl
          apply hne
          rw [hold', hend]
        rw [List.mem_iff_getElem]
        exact ⟨k, by simpa using hk, by rw [List.getElem_set_ne hkj]⟩
      · exact ⟨e, List.mem_iff_getElem.mpr ⟨j.val, by simpa using hjl, by simp⟩, v, sent, hts, rfl⟩
    · rintro ⟨x, hx, v, sent, hts, rfl⟩
      obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx
      by_cases hkj : j.val = k
      · subst hkj
        simp only [List.getElem_set_self] at hxk
        subst hxk
        exact Or.inr ⟨v, sent, hts, rfl⟩
      · rw [List.getElem_set_ne hkj] at hxk
        have hk' : k < (ringEntries q).length := by simpa using hk
        refine Or.inl ⟨⟨x, ?_, v, sent, hts, rfl⟩, ?_⟩
        · rw [← hxk]; exact List.getElem_mem hk'
        · intro heq
          have hxe : sentEnd x = sentEnd old := by
            have h' : ((sentEnd x : Nat) : Int) = (sentEnd e : Int) := heq
            have : sentEnd x = sentEnd e := by exact_mod_cast h'
            rw [this, hend]
          have hinj := (List.Nodup.getElem_inj_iff nd (i := k) (j := j.val)
            (hi := by simpa using hk') (hj := by simpa using hjl)).mp (by
              simp only [List.getElem_map]; rw [hold', hxk, hxe])
          exact hkj hinj.symm
  · rw [List.map_append, List.nodup_append]
    refine ⟨(view.keyed).sublist ((List.filter_sublist).map _), stampOf_nodup e, ?_⟩
    intro a ha b hb hab
    obtain ⟨h1, h1m, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h2, h2m, rfl⟩ := List.mem_map.mp hb
    have k2 := stampOf_keys e h2 h2m
    have hne := (decide_eq_true_iff.mp (List.mem_filter.mp h1m).2)
    exact hne (by rw [hab, k2])

/-- `set j e` against the view, for an entry with the same end as the one
it replaces (the stamp `finish_segment` writes, RFC 7323 section 4): the
queue holds `out.set j s`, and the old entry's record is replaced by the
new entry's, if any. -/
theorem sent_set_spec (q : send.SentRing SENT) (base : Int) (text : List UInt8)
    (out : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int))
    (view : SentView q base text out live) (nd : ((ringEntries q).map sentEnd).Nodup)
    (j : Usize) (old : send.Sent) (hold : (ringEntries q)[j.val]? = some old)
    (e : send.Sent) (s : TcpSpec.Sent) (hrel : SentRel base text e s)
    (hend : sentEnd e = sentEnd old) :
    ∃ q', send.SentRing.set q j e = ok q' ∧ q'.head = q.head ∧ q'.len = q.len ∧
      SentView q' base text (out.set j.val s)
        ((live.filter fun h => decide (h.2.2 ≠ (sentEnd e : Int))) ++ stampOf e) := by
  obtain ⟨q', hset, hh', hl', hring, ht'⟩ := sent_set_ring q view.head view.len view.texts j e
  exact ⟨q', hset, hh', hl',
    sentView_set q q' base text out live view nd j old hold e s hrel hend hh' hl' hring ht'⟩

/-- `stamp j ts` against the view: `sent_set_spec` of entry `j` with its
stamp `ts` (RFC 7323 section 4), which keeps the entry's end. -/
theorem sent_stamp_spec (q : send.SentRing SENT) (base : Int) (text : List UInt8)
    (out : List TcpSpec.Sent) (live : List (UInt32 × TcpSpec.Tick × Int))
    (view : SentView q base text out live) (nd : ((ringEntries q).map sentEnd).Nodup)
    (j : Usize) (old : send.Sent) (hold : (ringEntries q)[j.val]? = some old)
    (ts : Option (U32 × U64)) (s : TcpSpec.Sent)
    (hrel : SentRel base text { old with ts := ts } s) :
    ∃ q', send.SentRing.stamp q j ts = ok q' ∧ q'.head = q.head ∧ q'.len = q.len ∧
      SentView q' base text (out.set j.val s)
        ((live.filter fun h => decide (h.2.2 ≠ (sentEnd { old with ts := ts } : Int))) ++
          stampOf { old with ts := ts }) := by
  obtain ⟨q', hst, hh', hl', hring, ht'⟩ :=
    sent_stamp_ring q view.head view.len view.texts j old hold ts
  exact ⟨q', hst, hh', hl', sentView_set q q' base text out live view nd j old hold
    { old with ts := ts } s hrel rfl hh' hl' hring ht'⟩

#print axioms sent_stamp_ring
#print axioms sent_stamp_spec
#print axioms sentView_set
#print axioms sent_pop_front_ring
#print axioms sent_push_front_ring
#print axioms sent_set_ring
#print axioms view_pop
#print axioms sent_pop_front_spec
#print axioms sent_push_front_spec
#print axioms sent_set_spec

end TcpEngineRefines
