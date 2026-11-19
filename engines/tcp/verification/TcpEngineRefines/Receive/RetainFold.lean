import TcpEngineRefines.Receive.TextSpec

/-! # `retainText` in closed form (the spec side of `retain_text`)

RFC 9293 section 3.10.7.4, step seven, with SHLD-31: `TcpSpec.retainText`
keeps a segment's in-window octets that are not held yet, first copy wins,
while the held list is below the reassembly capacity. Folded over the
octets in order, that is: the held list, then each admitted octet whose
position is free, as long as fewer than `capacity - held` such octets came
before it. `fold_retain` states this for any fold of that shape;
`retainText_closed` is the instance for `retainText`, with `admits` (not
at or above a held FIN, inside the honored window) the admission test.

The engine's `retain` sets the bits `NewPos` names: free positions of
`[low, high)` with fewer than `budget` free ones before them. `newEntries`
names the same set in the spec's terms (`admitCount` is the count of free
admitted positions before an index).
-/

open TcpSpec

namespace TcpEngineRefines

/-- RFC 9293 section 3.10.7.4: position `q` is admitted for keeping: below
any held FIN and inside the honored window. -/
def admits (t : Tcb) (q : Int) : Bool :=
  !(t.heldFin.any fun f => decide (f ≤ q)) && decide (inWindow t.rcvNext (honoredWindow t) q)

/-- How many of the positions `start + j`, `j < i`, are admitted and free
in `held`. -/
def admitCount (adm : Int → Bool) (held : List (Int × UInt8)) (start : Int) (i : Nat) : Nat :=
  ∑ j ∈ Finset.range i, (adm (start + j) && !ByteStream.Held.Has Prod.fst held (start + j)).toNat

/-- The entries a fold of `retain` adds to `held`, in index order: the
octet at index `i`, at position `start + i`, when that position is
admitted and free and fewer than `budget` such positions came before it. -/
def newEntries (adm : Int → Bool) (held : List (Int × UInt8)) (start : Int) (data : List UInt8)
    (budget : Nat) : List (Int × UInt8) :=
  (List.range data.length).filterMap fun (i : Nat) =>
    if (adm (start + i) && !ByteStream.Held.Has Prod.fst held (start + i) &&
        decide (admitCount adm held start i < budget)) = true
    then some (start + i, data.getD i 0) else none

theorem mem_newEntries {adm : Int → Bool} {held : List (Int × UInt8)} {start : Int}
    {data : List UInt8} {budget : Nat} {e : Int × UInt8} :
    e ∈ newEntries adm held start data budget ↔
      ∃ i : Nat, i < data.length ∧ (adm (start + i) && !ByteStream.Held.Has Prod.fst held (start + i) &&
        decide (admitCount adm held start i < budget)) = true ∧
        e = (start + i, data.getD i 0) := by
  unfold newEntries
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · exact ⟨i, hi, ‹_›, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨i, hi, h, rfl⟩
    exact ⟨i, hi, by simp only [h, ↓reduceIte]⟩

theorem newEntries_append (adm : Int → Bool) (held : List (Int × UInt8)) (start : Int)
    (l : List UInt8) (b : UInt8) (budget : Nat) :
    newEntries adm held start (l ++ [b]) budget =
      newEntries adm held start l budget ++
        (if (adm (start + l.length) && !ByteStream.Held.Has Prod.fst held (start + l.length) &&
            decide (admitCount adm held start l.length < budget)) = true
        then [(start + l.length, b)] else []) := by
  unfold newEntries
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  congr 1
  · apply List.filterMap_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · have last : (l ++ [b]).getD l.length 0 = b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    simp only [List.filterMap_cons, List.filterMap_nil, last]
    split_ifs <;> rfl

/-- A fold that keeps each admitted octet with `retain` while the held list
is below `cap` is the held list followed by `newEntries`, of length the
admitted free count capped at `cap - held.length`. -/
theorem fold_retain (adm : Int → Bool) (cap : Nat) (held0 : List (Int × UInt8)) (start : Int)
    (step : List (Int × UInt8) → UInt8 × Nat → List (Int × UInt8))
    (hstep : ∀ h e, step h e =
      if (adm (start + e.2) && decide (h.length < cap)) = true
      then ByteStream.Held.retain Prod.fst h (start + e.2, e.1) else h)
    (l : List UInt8) :
    l.zipIdx.foldl step held0 = held0 ++ newEntries adm held0 start l (cap - held0.length) ∧
      (newEntries adm held0 start l (cap - held0.length)).length =
        min (admitCount adm held0 start l.length) (cap - held0.length) := by
  induction l using List.reverseRecOn with
  | nil => simp [newEntries, admitCount]
  | append_singleton l b ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [List.zipIdx_append, List.foldl_append, ih1]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add]
    rw [hstep, newEntries_append]
    dsimp only
    set A := newEntries adm held0 start l (cap - held0.length) with hA
    set q := start + (l.length : Int) with hq
    -- No entry added so far sits at the new position.
    have fresh : ByteStream.Held.Has Prod.fst A q = false := by
      unfold ByteStream.Held.Has
      rw [List.any_eq_false]
      intro e he
      obtain ⟨i, hi, -, rfl⟩ := mem_newEntries.mp he
      simp only [beq_iff_eq]
      omega
    have has : ByteStream.Held.Has Prod.fst (held0 ++ A) q = ByteStream.Held.Has Prod.fst held0 q := by
      unfold ByteStream.Held.Has at fresh ⊢
      rw [List.any_append, fresh, Bool.or_false]
    have cnt : admitCount adm held0 start (l.length + 1) =
        admitCount adm held0 start l.length + (adm q && !ByteStream.Held.Has Prod.fst held0 q).toNat := by
      unfold admitCount; rw [Finset.sum_range_succ]
    simp only [List.length_append, List.length_singleton]
    rw [cnt]
    by_cases ha : adm q = true
    · by_cases hh : ByteStream.Held.Has Prod.fst held0 q = true
      · have c2 : (adm q && !ByteStream.Held.Has Prod.fst held0 q &&
            decide (admitCount adm held0 start l.length < cap - held0.length)) = false := by simp [hh]
        rw [c2]
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        refine ⟨?_, by simp [hh, ih2]⟩
        split
        · exact ByteStream.Held.retain_of_has (by rw [has]; exact hh)
        · rfl
      · have hh' : ByteStream.Held.Has Prod.fst held0 q = false := by simpa using hh
        by_cases hc : admitCount adm held0 start l.length < cap - held0.length
        · have hl : held0.length + A.length < cap := by rw [ih2]; omega
          have c1 : (adm q && decide (held0.length + A.length < cap)) = true := by simp [ha, hl]
          have c2 : (adm q && !ByteStream.Held.Has Prod.fst held0 q &&
              decide (admitCount adm held0 start l.length < cap - held0.length)) = true := by
            simp [ha, hh', hc]
          rw [c1, c2]
          simp only [↓reduceIte]
          rw [ByteStream.Held.retain_of_not_has (by rw [has]; exact hh'), List.append_assoc]
          refine ⟨rfl, ?_⟩
          have v : (adm q && !ByteStream.Held.Has Prod.fst held0 q).toNat = 1 := by simp [ha, hh']
          rw [ih2, v]
          simp only [List.length_cons, List.length_nil]
          omega
        · have hl : ¬ held0.length + A.length < cap := by rw [ih2]; omega
          have c1 : (adm q && decide (held0.length + A.length < cap)) = false := by simp [hl]
          have c2 : (adm q && !ByteStream.Held.Has Prod.fst held0 q &&
              decide (admitCount adm held0 start l.length < cap - held0.length)) = false := by
            simp [hc]
          rw [c1, c2]
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          refine ⟨trivial, ?_⟩
          have v : (adm q && !ByteStream.Held.Has Prod.fst held0 q).toNat = 1 := by simp [ha, hh']
          rw [ih2, v]
          simp only [List.length_nil]
          omega
    · have ha' : adm q = false := by simpa using ha
      have c1 : (adm q && decide (held0.length + A.length < cap)) = false := by simp [ha']
      have c2 : (adm q && !ByteStream.Held.Has Prod.fst held0 q &&
          decide (admitCount adm held0 start l.length < cap - held0.length)) = false := by simp [ha']
      rw [c1, c2]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine ⟨trivial, ?_⟩
      have v : (adm q && !ByteStream.Held.Has Prod.fst held0 q).toNat = 0 := by simp [ha']
      rw [ih2, v]
      simp only [List.length_nil]
      omega

/-- RFC 9293 section 3.10.7.4 and SHLD-31: `retainText` is the held list
followed by the segment's admitted octets at free positions, the first
`receiveCapacity - ready - held` of them. -/
theorem retainText_closed (t : Tcb) (p : Segment) :
    retainText t p = t.held ++ newEntries (admits t) t.held (segStart t p) p.data
        (t.receiveCapacity - t.ready.length - t.held.length) ∧
      (newEntries (admits t) t.held (segStart t p) p.data
        (t.receiveCapacity - t.ready.length - t.held.length)).length =
        min (admitCount (admits t) t.held (segStart t p) p.data.length)
          (t.receiveCapacity - t.ready.length - t.held.length) := by
  rw [retainText_eq_fold]
  apply fold_retain
  intro h e
  unfold retainStep retainByte admits
  cases hf : t.heldFin.any (fun f => decide (f ≤ segStart t p + e.2)) <;>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]

/-! ## `drain` does not read the held list's order -/

/-- With each position held once, the entry `find?` gives for a position is
the one member at it. -/
theorem find_key {l : List (Int × UInt8)} (nd : (l.map Prod.fst).Nodup) (k : Int) (e : Int × UInt8) :
    l.find? (fun x => x.1 == k) = some e ↔ e ∈ l ∧ e.1 = k := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · rintro ⟨he, hk⟩
    obtain ⟨x, hx⟩ : ∃ x, l.find? (fun x => x.1 == k) = some x := by
      rw [← Option.isSome_iff_exists, List.find?_isSome]
      exact ⟨e, he, by simpa using hk⟩
    have hxm := List.mem_of_find?_eq_some hx
    have hxk : x.1 = k := by simpa using List.find?_some hx
    have : x = e := by
      have inj := List.inj_on_of_nodup_map nd
      exact inj hxm he (by rw [hxk, hk])
    rw [hx, this]

theorem find_perm {l l' : List (Int × UInt8)} (p : l.Perm l') (nd : (l.map Prod.fst).Nodup) (k : Int) :
    l.find? (fun x => x.1 == k) = l'.find? (fun x => x.1 == k) := by
  have nd' : (l'.map Prod.fst).Nodup := (p.map Prod.fst).nodup_iff.mp nd
  cases h : l.find? (fun x => x.1 == k) with
  | none =>
    cases h' : l'.find? (fun x => x.1 == k) with
    | none => rfl
    | some e =>
      obtain ⟨he, hk⟩ := (find_key nd' k e).mp h'
      have := (find_key nd k e).mpr ⟨p.mem_iff.mpr he, hk⟩
      rw [h] at this; cases this
  | some e =>
    obtain ⟨he, hk⟩ := (find_key nd k e).mp h
    exact ((find_key nd' k e).mpr ⟨p.mem_iff.mp he, hk⟩).symm

/-- RFC 9293 section 3.10.7.4: `drain` takes the same octets, to the same
next position, from any order of a held list that holds each position once,
and leaves the same rest up to order. -/
theorem drain_perm : ∀ (fuel : Nat) (next : Int) {l l' : List (Int × UInt8)}, l.Perm l' →
    (l.map Prod.fst).Nodup →
    (drain fuel next l).1 = (drain fuel next l').1 ∧ (drain fuel next l).2.1 = (drain fuel next l').2.1 ∧
      (drain fuel next l).2.2.Perm (drain fuel next l').2.2 := by
  intro fuel
  induction fuel with
  | zero => intro next l l' p _; exact ⟨rfl, rfl, p⟩
  | succ fuel ih =>
    intro next l l' p nd
    have hf := find_perm p nd next
    have pf : (l.filter (fun e => e.1 != next)).Perm (l'.filter (fun e => e.1 != next)) := p.filter _
    have ndf : ((l.filter (fun e => e.1 != next)).map Prod.fst).Nodup :=
      nd.sublist ((List.filter_sublist).map Prod.fst)
    obtain ⟨a, b, c⟩ := ih (next + 1) pf ndf
    simp only [drain, hf]
    cases l'.find? (fun e => e.1 == next) with
    | none => exact ⟨rfl, rfl, p⟩
    | some e => exact ⟨by rw [a], b, c⟩

#print axioms fold_retain
#print axioms retainText_closed
#print axioms drain_perm

end TcpEngineRefines
