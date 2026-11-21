module

public import NetSorted
public import NetLookup
public import NetTimeFacts
public import NetTimeline

@[expose] public section

/-! # Building the windows' timeline

Theorems about the build side of `network/src/timeline.rs`: `cut`, the
loop in `Windows.add`, `pair_of`, `add`, `new`, `pair`, `pairs` and
`target`.

`cut` keeps a pair's segments answering for its windows (`SegInv`) and makes
the cut time a segment start. `add` cuts at the new window's start and stop
and gives every segment between them that no earlier window decides the new
window's condition, so the segments answer for the pair's windows with the
new one last. `Keys W A` says the pairs of `W` answer for the windows `A`:
the keys are in order of ports, each names its own pair, that pair goes to
the key's `to` and its segments answer for the windows of `A` from the key's
`from` to its `to`, and every window of `A` has a key. `WInv` adds that the
windows added are `A`.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetTimeFacts NetSorted NetTimeline

namespace NetTimelineBuild

/-! ## A row put in at a place -/

section Ins

variable {T : Type}

/-- The rows `l` with `x` put in at place `p`. -/
def ins (l : List T) (p : Nat) (x : T) : List T := l.take p ++ [x] ++ l.drop p

theorem ins_length (l : List T) (p : Nat) (x : T) (hp : p ≤ l.length) :
    (ins l p x).length = l.length + 1 := by
  simp only [ins, List.length_append, List.length_take, List.length_singleton, List.length_drop]
  omega

theorem ins_lt (l : List T) (p : Nat) (x : T) (hp : p ≤ l.length) (i : Nat) (hi : i < p)
    (h : i < (ins l p x).length) : (ins l p x)[i] = l[i]'(by omega) := by
  simp only [ins]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
  simp

theorem ins_eq (l : List T) (p : Nat) (x : T) (hp : p ≤ l.length)
    (h : p < (ins l p x).length) : (ins l p x)[p] = x := by
  simp only [ins]
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
  simp

theorem ins_gt (l : List T) (p : Nat) (x : T) (hp : p ≤ l.length) (i : Nat) (hi : p < i)
    (h : i < (ins l p x).length) : (ins l p x)[i] = l[i - 1]'(by
      rw [ins_length l p x hp] at h; omega) := by
  simp only [ins]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_append, List.length_take, List.length_singleton, List.getElem_drop]
  congr 1
  omega

theorem mem_ins (l : List T) (p : Nat) (x y : T) (h : y ∈ l) : y ∈ ins l p x := by
  simp only [ins, List.mem_append, List.mem_singleton]
  rw [← List.take_append_drop p l] at h
  simp only [List.mem_append] at h
  tauto

end Ins

/-! ## Segments -/

/-- A segment list's starts. -/
def starts (segs : List Segment) : List Nat := segs.map (fun s => s.start.val)

theorem mem_starts {segs : List Segment} {b : Nat} :
    b ∈ starts segs ↔ ∃ i, ∃ hi : i < segs.length, segs[i].start.val = b := by
  simp only [starts, List.mem_iff_getElem, List.length_map, List.getElem_map]

theorem starts_ins (segs : List Segment) (p : Nat) (x : Segment) :
    starts (ins segs p x) = ins (starts segs) p x.start.val := by
  simp [starts, ins, List.map_take, List.map_drop]

theorem seginv_mono {ws B B' segs} (inv : SegInv ws B segs) (h : ∀ b ∈ B, b ∈ B') :
    SegInv ws B' segs :=
  ⟨inv.zero, inv.inc, inv.cover, fun i hi hp => h _ (inv.src i hi hp), inv.eff⟩

/-- Putting a segment in between two, with the condition of the one before
it, keeps the segments answering for the windows. -/
theorem seginv_ins {ws B} {segs : List Segment} (inv : SegInv ws B segs) (p : Nat) (x : Segment)
    (hp0 : 0 < p) (hp : p ≤ segs.length)
    (hlo : (segs[p - 1]'(by omega)).start.val < x.start.val)
    (hhi : ∀ h : p < segs.length, x.start.val < (segs[p]'h).start.val)
    (hx : x.effect = (segs[p - 1]'(by omega)).effect) :
    SegInv ws (B ++ [x.start.val]) (ins segs p x) := by
  have hlen := ins_length segs p x hp
  -- The start of each row of the new list.
  have get : ∀ i (hi : i < (ins segs p x).length),
      (∃ _ : i < p, (ins segs p x)[i] = segs[i]'(by omega)) ∨
      (∃ _ : i = p, (ins segs p x)[i] = x) ∨
      (∃ _ : p < i, (ins segs p x)[i] = segs[i - 1]'(by omega)) := by
    intro i hi
    rcases Nat.lt_trichotomy i p with h | h | h
    · exact Or.inl ⟨h, ins_lt segs p x hp i h hi⟩
    · subst h; exact Or.inr (Or.inl ⟨rfl, ins_eq segs i x hp hi⟩)
    · exact Or.inr (Or.inr ⟨h, ins_gt segs p x hp i h hi⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, hs0⟩ := inv.zero
    refine ⟨by omega, ?_⟩
    rw [ins_lt segs p x hp 0 hp0]
    exact hs0
  · intro i j hi hj hij
    rcases get i hi with ⟨hi', ei⟩ | ⟨hi', ei⟩ | ⟨hi', ei⟩ <;>
    rcases get j hj with ⟨hj', ej⟩ | ⟨hj', ej⟩ | ⟨hj', ej⟩ <;> rw [ei, ej]
    · exact inv.inc i j _ _ hij
    · have := mono inv i (p - 1) (by omega) (by omega) (by omega); omega
    · exact inv.inc i (j - 1) _ _ (by omega)
    · omega
    · omega
    · have := hhi (by omega)
      have := mono inv p (j - 1) (by omega) (by omega) (by omega); omega
    · omega
    · omega
    · exact inv.inc (i - 1) (j - 1) _ _ (by omega)
  · intro b hb
    have := (mem_starts).mpr (inv.cover b hb)
    have h2 : b ∈ starts (ins segs p x) := by
      rw [starts_ins]; exact mem_ins _ _ _ _ this
    exact (mem_starts).mp h2
  · intro i hi hpos
    rcases get i hi with ⟨hi', ei⟩ | ⟨hi', ei⟩ | ⟨hi', ei⟩ <;> rw [ei]
    · exact List.mem_append_left _ (inv.src i _ hpos)
    · simp
    · exact List.mem_append_left _ (inv.src (i - 1) _ (by omega))
  · intro i hi
    rcases get i hi with ⟨hi', ei⟩ | ⟨hi', ei⟩ | ⟨hi', ei⟩ <;> rw [ei]
    · exact inv.eff i _
    · rw [hx, inv.eff (p - 1) _]
      congr 1
      apply NetRouteFacts.find?_congr'
      intro w hw
      have h1 := steady inv (p - 1) (by omega) x.start.val (Nat.le_of_lt hlo)
        (fun hj => by
          have := hhi (by omega)
          simp only [show p - 1 + 1 = p by omega]
          exact this)
      exact (h1 w hw).symm
    · exact inv.eff (i - 1) _

theorem starting_pure (at' : U64) :
    Pure fictionet_network.timeline.Starting.Insts.Fictionet_networkSortedBelowSegment ⟨at'⟩
      (fun s => decide (s.start.val < at'.val)) := by
  intro k
  simp only [fictionet_network.timeline.Starting.Insts.Fictionet_networkSortedBelowSegment.below]
  congr 1

theorem starting_ordered {ws B segs} (inv : SegInv ws B segs) (at' : U64) :
    Ordered (fun s : Segment => decide (s.start.val < at'.val)) segs := by
  intro i j hi hj hij h
  simp only [decide_eq_true_eq] at h ⊢
  have := mono inv i j hi hj hij
  omega

/-- `cut` makes `at'` a segment start and keeps the segments answering for
the windows; every start before stays one. -/
theorem cut_spec (segs : alloc.vec.Vec Segment) (at' : U64) (ws : List NetworkSpec.Window)
    (B : List Nat) (inv : SegInv ws B segs.val) (hroom : segs.val.length < Usize.max) :
    fictionet_network.timeline.cut segs at' ⦃ s => SegInv ws (B ++ [at'.val]) s.val ∧
      at'.val ∈ starts s.val ∧ (∀ b ∈ starts segs.val, b ∈ starts s.val) ∧
      s.val.length ≤ segs.val.length + 1 ⦄ := by
  unfold fictionet_network.timeline.cut
  obtain ⟨h0, hs0⟩ := inv.zero
  step with place_of_spec _ (alloc.vec.Vec.deref segs) ({ «at» := at' } : fictionet_network.timeline.Starting) _
    (starting_pure at') (by rw [NetLookup.deref_val]; exact starting_ordered inv at') as ⟨place, hplace⟩
  rw [NetLookup.deref_val] at hplace
  obtain ⟨hle, hbelow, habove⟩ := hplace
  -- Every start at or after `place` is at or after `at'`.
  have hge : ∀ i (hi : i < segs.val.length), place.val ≤ i → at'.val ≤ segs.val[i].start.val := by
    intro i hi h
    have := habove i hi h
    simp only [decide_eq_false_iff_not] at this
    omega
  have hlt : ∀ i (hi : i < segs.val.length), i < place.val → segs.val[i].start.val < at'.val := by
    intro i hi h
    have := hbelow i hi h
    simpa using this
  -- The insertion, once `place` is known to be past the first segment.
  have finish : 0 < place.val →
      (∀ h : place.val < segs.val.length, at'.val < (segs.val[place.val]'h).start.val) →
      ∀ i1 : Usize, i1.val = place.val - 1 →
      (do
        let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Segment) segs i1
        fictionet_network.sorted.insert fictionet_network.timeline.Segment.Insts.CoreMarkerCopy segs place { s1 with start := at' })
        ⦃ s => SegInv ws (B ++ [at'.val]) s.val ∧ at'.val ∈ starts s.val ∧
          (∀ b ∈ starts segs.val, b ∈ starts s.val) ∧ s.val.length ≤ segs.val.length + 1 ⦄ := by
    intro hpos hhi i1 hi1
    step as ⟨s1, hs1⟩
    step with insert_spec _ segs place { s1 with start := at' } hle hroom as ⟨s2, hs2⟩
    have hx := seginv_ins inv place.val { s1 with start := at' } hpos hle
      (hlt _ _ (by omega))
      hhi (by simp only [hs1, hi1])
    have hs2' : s2.val = ins segs.val place.val { s1 with start := at' } := hs2
    rw [hs2']
    refine ⟨hx, ?_, ?_, ?_⟩
    · rw [starts_ins]; simp [ins]
    · intro b hb; rw [starts_ins]; exact mem_ins _ _ _ _ hb
    · rw [ins_length _ _ _ hle]
  split
  · rename_i hpl
    have hpl' : place.val < segs.val.length := by scalar_tac
    step as ⟨s1, hs1⟩
    split
    · rename_i heq
      simp only [spec_ok]
      refine ⟨seginv_mono inv (fun b hb => List.mem_append_left _ hb), ?_, fun b hb => hb, by omega⟩
      exact (mem_starts).mpr ⟨place.val, hpl', by rw [← hs1, heq]⟩
    · rename_i hne
      have hne' : s1.start.val ≠ at'.val := fun h => hne (by scalar_tac)
      have hpos : 0 < place.val := by
        rcases Nat.eq_zero_or_pos place.val with h | h
        · exfalso
          have : s1.start.val = 0 := by rw [hs1]; simp only [h]; exact hs0
          have := hge 0 h0 (by omega)
          simp only [hs0] at this
          omega
        · exact h
      step as ⟨i1, hi1⟩
      apply finish hpos
      · intro h
        have := hge place.val h (Nat.le_refl _)
        rw [← hs1] at this ⊢
        omega
      · exact hi1
  · rename_i hpl
    have hpl' : place.val = segs.val.length := by scalar_tac
    have hpos : 0 < place.val := by omega
    step as ⟨i1, hi1⟩
    apply finish hpos
    · intro h; omega
    · exact hi1

/-! ## The loop in `add` -/

/-- The translation's window as the spec's. -/
def specWindow (w : fictionet_network.setup.Window) : NetworkSpec.Window :=
  ⟨w.from.val, w.to.val, tval w.start, w.stop.map tval, specCondition w.effect⟩

/-- A segment as `add` leaves it: where the window `w` applies and no earlier
window decides, it gets the condition `c`. -/
def mark (w : NetworkSpec.Window) (c : fictionet_network.setup.Condition) (s : Segment) : Segment :=
  if live w s.start.val && s.effect.isNone then { s with effect := some c } else s

theorem mark_start (w : NetworkSpec.Window) (c : fictionet_network.setup.Condition) (s : Segment) :
    (mark w c s).start = s.start := by
  unfold mark; split <;> rfl

theorem starts_map_mark (w : NetworkSpec.Window) (c : fictionet_network.setup.Condition) (segs : List Segment) :
    starts (segs.map (mark w c)) = starts segs := by
  simp [starts, mark_start]

theorem mark_dead (w : NetworkSpec.Window) (c : fictionet_network.setup.Condition) (s : Segment)
    (h : live w s.start.val = false) : mark w c s = s := by
  simp [mark, h]

section Lists

variable {T : Type}

theorem map_step (l : List T) (f : T → T) (a : Nat) (ha : a < l.length) :
    ((l.take a).map f ++ l.drop a).set a (f l[a]) = (l.take (a + 1)).map f ++ l.drop (a + 1) := by
  rw [List.take_succ_eq_append_getElem ha, List.drop_eq_getElem_cons ha]
  rw [List.set_append_right _ _ (by simp)]
  simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt ha), Nat.sub_self,
    List.set_cons_zero, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append]

theorem get_step (l : List T) (f : T → T) (a : Nat) (ha : a < l.length)
    (h : a < ((l.take a).map f ++ l.drop a).length) :
    ((l.take a).map f ++ l.drop a)[a] = l[a] := by
  rw [List.getElem_append_right (by simp)]
  simp [Nat.min_eq_left (Nat.le_of_lt ha)]

theorem map_rest (l : List T) (f : T → T) (a : Nat)
    (h : ∀ j (hj : j < l.length), a ≤ j → f l[j] = l[j]) :
    (l.take a).map f ++ l.drop a = l.map f := by
  conv_rhs => rw [← List.take_append_drop a l]
  rw [List.map_append]
  congr 1
  symm
  rw [List.map_congr_left (g := id), List.map_id]
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.getElem_drop]
  exact h _ _ (by omega)

end Lists

theorem add_loop_unfold (back : fictionet_network.timeline.Pair → alloc.vec.Vec fictionet_network.timeline.Pair)
    (o : Option Time) (c : fictionet_network.setup.Condition) (segs : alloc.vec.Vec Segment) (dst at' : Usize) :
    fictionet_network.timeline.Windows.add_loop back o c segs dst at' =
      Std.bind (fictionet_network.timeline.Windows.add_loop.body back c dst o segs at') (fun r =>
        match r with
        | cont x => fictionet_network.timeline.Windows.add_loop back x.1 c x.2.1 dst x.2.2
        | done x => ok x) := by
  unfold fictionet_network.timeline.Windows.add_loop
  conv_lhs => rw [loop]
  congr 1
  funext r
  rcases r with ⟨a, b, d⟩ | x <;> rfl

/-- The loop in `add` marks every segment from `at'` on, stopping at the
first that starts at or after the window's stop. -/
theorem add_loop_spec (back : fictionet_network.timeline.Pair → alloc.vec.Vec fictionet_network.timeline.Pair)
    (o : Option Time) (c : fictionet_network.setup.Condition) (dst : Usize) (w : NetworkSpec.Window)
    (segs : List Segment) (place : Nat) (hstop : w.stop = o.map tval)
    (hge : ∀ i (hi : i < segs.length), place ≤ i → w.start ≤ segs[i].start.val)
    (hmono : ∀ i j (hi : i < segs.length) (hj : j < segs.length), i ≤ j →
      segs[i].start.val ≤ segs[j].start.val) :
    ∀ (n : Nat) (cur : alloc.vec.Vec Segment) (at' : Usize), segs.length - at'.val = n →
      place ≤ at'.val → at'.val ≤ segs.length →
      cur.val = (segs.take at'.val).map (mark w c) ++ segs.drop at'.val →
      fictionet_network.timeline.Windows.add_loop back o c cur dst at' ⦃ v =>
        ∃ cur' : alloc.vec.Vec Segment, cur'.val = segs.map (mark w c) ∧
          v = back { «to» := dst, segments := cur' } ⦄ := by
  intro n
  induction n with
  | zero =>
    intro cur at' hn hp hle hcur
    have he : at'.val = segs.length := by omega
    rw [add_loop_unfold]
    simp only [fictionet_network.timeline.Windows.add_loop.body]
    have hc : ¬ at' < alloc.vec.Vec.len cur := by
      have : cur.val.length = segs.length := by rw [hcur]; simp; omega
      scalar_tac
    simp only [hc, ↓reduceIte, bind_ok, spec_ok]
    refine ⟨cur, ?_, rfl⟩
    rw [hcur, he]; simp
  | succ n ih =>
    intro cur at' hn hp hle hcur
    have hlt : at'.val < segs.length := by omega
    have hlen : cur.val.length = segs.length := by rw [hcur]; simp; omega
    have hc : at' < alloc.vec.Vec.len cur := by scalar_tac
    have hcur_at : cur.val[at'.val]'(by omega) = segs[at'.val] := by
      simp only [List.getElem_of_eq hcur]; exact get_step _ _ _ hlt _
    have hstart : w.start ≤ segs[at'.val].start.val := hge _ hlt hp
    -- One segment marked, or left as it is when an earlier window decides.
    have hmarked : ∀ b : Bool, b = (segs[at'.val]).effect.isNone →
        live w segs[at'.val].start.val = true →
        (if b = true then do
            let (s1, index_mut_back1) ← cur.index_mut_usize at'
            ok (index_mut_back1 { start := s1.start, effect := some c })
          else ok cur) ⦃ c1 => c1.val = (segs.take (at'.val + 1)).map (mark w c) ++
            segs.drop (at'.val + 1) ⦄ := by
      intro b hb hlive
      have hm : mark w c segs[at'.val] =
          if b then { segs[at'.val] with effect := some c } else segs[at'.val] := by
        rw [hb]; simp [mark, hlive]
      cases b with
      | true =>
        simp only [↓reduceIte]
        step as ⟨s1, back1, hs1, hback1⟩
        rw [hback1, alloc.vec.Vec.set_val_eq, hs1, hcur_at]
        simp only [↓reduceIte] at hm
        rw [hcur, ← hm]
        exact map_step _ _ _ hlt
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        have := map_step segs (mark w c) at'.val hlt
        rw [hm, ← hcur, ← hcur_at, List.set_getElem_self] at this
        exact this
    rw [add_loop_unfold]
    simp only [fictionet_network.timeline.Windows.add_loop.body, hc, ↓reduceIte]
    cases ho : o with
    | none =>
      simp only
      step as ⟨s, hs⟩
      rw [hcur_at] at hs
      subst hs
      have hlive : live w segs[at'.val].start.val = true := by
        simp [live, hstop, ho, decide_eq_true hstart]
      step with hmarked _ rfl hlive as ⟨c1, hc1⟩
      step as ⟨at1, hat1⟩
      rw [← ho]
      exact ih c1 at1 (by omega) (by omega) (by omega) (by rw [hc1, hat1])
    | some stop =>
      step as ⟨s, hs⟩
      rw [hcur_at] at hs
      subst hs
      split
      · rename_i hge'
        simp only [bind_ok, spec_ok]
        refine ⟨cur, ?_, rfl⟩
        rw [hcur]
        apply map_rest
        intro j hj hj'
        apply mark_dead
        have := hmono _ _ hlt hj hj'
        have : stop.val ≤ segs[j].start.val := by
          have : stop.val ≤ segs[at'.val].start.val := by scalar_tac
          omega
        simp [live, hstop, ho, tval, Nat.not_lt.mpr this]
      · rename_i hlt'
        have hlive : live w segs[at'.val].start.val = true := by
          have : segs[at'.val].start.val < stop.val := by scalar_tac
          simp [live, hstop, ho, decide_eq_true hstart, tval, this]
        step with hmarked _ rfl hlive as ⟨c1, hc1⟩
        step as ⟨at1, hat1⟩
        rw [← ho]
        exact ih c1 at1 (by omega) (by omega) (by omega) (by rw [hc1, hat1])

/-- Marking the segments for a window whose start and stop are segment
starts makes them answer for the windows with the new one last. -/
theorem seginv_mark {ws B} {segs : List Segment} (inv : SegInv ws B segs)
    (w : NetworkSpec.Window) (c : fictionet_network.setup.Condition) (hc : specCondition c = w.effect)
    (hcov : ∀ b ∈ bounds [w], b ∈ starts segs) :
    SegInv (ws ++ [w]) B (segs.map (mark w c)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, hs0⟩ := inv.zero
    exact ⟨by simpa using h0, by simp [mark_start, hs0]⟩
  · intro i j hi hj hij
    simp only [List.getElem_map, mark_start]
    exact inv.inc i j _ _ hij
  · intro b hb
    apply (mem_starts).mp
    rw [starts_map_mark]
    simp only [bounds, List.flatMap_append, List.mem_append] at hb
    rcases hb with hb | hb
    · exact (mem_starts).mpr (inv.cover b hb)
    · exact hcov b (by simpa [bounds] using hb)
  · intro i hi hpos
    simp only [List.getElem_map, mark_start]
    exact inv.src i _ hpos
  · intro i hi
    have hi' : i < segs.length := by simpa using hi
    simp only [List.getElem_map, mark_start]
    have he := inv.eff i hi'
    rw [List.find?_append]
    generalize hs : segs[i] = s at he ⊢
    cases hse : s.effect with
    | some e =>
      rw [hse] at he
      cases hf : ws.find? (fun w => live w s.start.val) with
      | none => rw [hf] at he; simp at he
      | some v =>
        rw [hf] at he
        simp only [Option.map_some] at he
        simp [mark, hse, he]
    | none =>
      rw [hse] at he
      cases hf : ws.find? (fun w => live w s.start.val) with
      | some v => rw [hf] at he; simp at he
      | none =>
        cases hl : live w s.start.val with
        | true => simp [mark, hl, hse, hc]
        | false => simp [mark, hl, hse]

/-! ## Pairs and their keys -/

abbrev Key := fictionet_network.timeline.Key

/-- Keys in order of ports: `from` first, then `to`. -/
def keyLt (a b : Key) : Prop :=
  a.from.val < b.from.val ∨ (a.from.val = b.from.val ∧ a.to.val < b.to.val)

/-- The search test for the pair from `f` to `t`: the key comes before it. -/
def before (f t : Nat) (k : Key) : Bool :=
  decide (k.from.val < f ∨ (k.from.val = f ∧ k.to.val < t))

/-- The pairs of `W` answer for the windows `A`. -/
structure Keys (W : fictionet_network.timeline.Windows) (A : List NetworkSpec.Window) : Prop where
  sorted : ∀ i j (hi : i < W.keys.val.length) (hj : j < W.keys.val.length), i < j →
    keyLt W.keys.val[i] W.keys.val[j]
  len : W.keys.val.length = W.pairs.val.length
  inj : ∀ i j (hi : i < W.keys.val.length) (hj : j < W.keys.val.length),
    W.keys.val[i].pair = W.keys.val[j].pair → i = j
  surj : ∀ p, p < W.pairs.val.length → ∃ k ∈ W.keys.val, k.pair.val = p
  answer : ∀ k ∈ W.keys.val, ∃ h : k.pair.val < W.pairs.val.length,
    (W.pairs.val[k.pair.val]).to = k.to ∧
    SegInv (pairOf A k.from.val k.to.val) (bounds (pairOf A k.from.val k.to.val))
      (W.pairs.val[k.pair.val]).segments.val ∧
    (W.pairs.val[k.pair.val]).segments.val.length ≤ 1 + 2 * (pairOf A k.from.val k.to.val).length
  complete : ∀ w ∈ A, ∃ k ∈ W.keys.val, k.from.val = w.fromPort ∧ k.to.val = w.toPort

/-- The pairs answer for the windows added. -/
structure WInv (W : fictionet_network.timeline.Windows) (A : List NetworkSpec.Window) : Prop where
  keys : Keys W A
  added : W.added.val.map specWindow = A
  pairs : W.pairs.val.length ≤ A.length

theorem ports_pure (f t : Usize) :
    Pure fictionet_network.timeline.Ports.Insts.Fictionet_networkSortedBelowKey ⟨f, t⟩ (before f.val t.val) := by
  intro k
  simp only [fictionet_network.timeline.Ports.Insts.Fictionet_networkSortedBelowKey.below, before]
  split
  · rename_i h; simp only [ok.injEq]; have : k.from.val < f.val := by scalar_tac
    simp [this]
  · rename_i h
    split
    · rename_i h2; simp only [ok.injEq]; have : f.val < k.from.val := by scalar_tac
      rw [eq_comm, decide_eq_false_iff_not]; omega
    · rename_i h2; simp only [ok.injEq]; have : k.from.val = f.val := by scalar_tac
      simp only [this, true_and, Nat.lt_irrefl, false_or]
      simp only [decide_eq_decide]
      constructor <;> intro h3 <;> scalar_tac

theorem ports_ordered {W A} (h : Keys W A) (f t : Nat) : Ordered (before f t) W.keys.val := by
  intro i j hi hj hij hb
  rcases Nat.lt_or_eq_of_le hij with hlt | heq
  · have := h.sorted i j hi hj hlt
    simp only [before, decide_eq_true_eq] at hb ⊢
    simp only [keyLt] at this
    omega
  · subst heq; exact hb

/-- Two keys of the same ports are the same key. -/
theorem keys_unique {W A} (h : Keys W A) (i j : Nat) (hi : i < W.keys.val.length)
    (hj : j < W.keys.val.length) (hf : W.keys.val[i].from.val = W.keys.val[j].from.val)
    (ht : W.keys.val[i].to.val = W.keys.val[j].to.val) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have := h.sorted i j hi hj hlt; simp only [keyLt] at this; omega
  · exact heq
  · have := h.sorted j i hj hi hgt; simp only [keyLt] at this; omega

/-- With no key for the ports, no window is between them. -/
theorem pairOf_absent {W A} (h : Keys W A) (f t : Nat)
    (hno : ∀ k ∈ W.keys.val, ¬ (k.from.val = f ∧ k.to.val = t)) : pairOf A f t = [] := by
  simp only [pairOf, List.filter_eq_nil_iff, Bool.and_eq_true, beq_iff_eq, not_and]
  intro w hw hf ht
  obtain ⟨k, hk, hkf, hkt⟩ := h.complete w hw
  exact hno k hk ⟨by rw [hkf, hf], by rw [hkt, ht]⟩

theorem pairOf_append (A : List NetworkSpec.Window) (w : NetworkSpec.Window) (f t : Nat) :
    pairOf (A ++ [w]) f t = pairOf A f t ++ (if w.fromPort = f ∧ w.toPort = t then [w] else []) := by
  simp only [pairOf, List.filter_append, List.filter_cons, List.filter_nil, Bool.and_eq_true,
    beq_iff_eq]

theorem bounds_append (a b : List NetworkSpec.Window) : bounds (a ++ b) = bounds a ++ bounds b := by
  simp [bounds]

theorem seginv_new : SegInv [] [] [({ start := 0#u64, effect := none } : Segment)] := by
  refine ⟨⟨by simp, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij; simp at hi hj; omega
  · intro b hb; simp [bounds] at hb
  · intro i hi hpos; simp at hi; omega
  · intro i hi; simp at hi; subst hi; rfl

/-- A row put in among rows, by place: before, at, or after the new row. -/
theorem ins_get {T : Type} (l : List T) (p : Nat) (x : T) (hp : p ≤ l.length) (i : Nat)
    (hi : i < (ins l p x).length) :
    (∃ h : i < p, (ins l p x)[i] = l[i]'(by omega)) ∨
    (∃ _ : i = p, (ins l p x)[i] = x) ∨
    (∃ h : p < i, (ins l p x)[i] = l[i - 1]'(by rw [ins_length l p x hp] at hi; omega)) := by
  rcases Nat.lt_trichotomy i p with h | h | h
  · exact Or.inl ⟨h, ins_lt l p x hp i h hi⟩
  · subst h; exact Or.inr (Or.inl ⟨rfl, ins_eq l i x hp hi⟩)
  · exact Or.inr (Or.inr ⟨h, ins_gt l p x hp i h hi⟩)

/-- A new pair from `f` to `t`, its key put in at its place among the keys. -/
theorem keys_fresh {W A} (h : Keys W A) (f t : Usize) (place : Nat) (hp : place ≤ W.keys.val.length)
    (hbelow : ∀ i (hi : i < W.keys.val.length), i < place → before f.val t.val W.keys.val[i] = true)
    (habove : ∀ i (hi : i < W.keys.val.length), place ≤ i → before f.val t.val W.keys.val[i] = false)
    (hno : ∀ k ∈ W.keys.val, ¬ (k.from.val = f.val ∧ k.to.val = t.val))
    (pair : Usize) (hpair : pair.val = W.pairs.val.length)
    (segs : alloc.vec.Vec Segment) (hsegs : segs.val = [{ start := 0#u64, effect := none }])
    (pairs : alloc.vec.Vec fictionet_network.timeline.Pair)
    (hpairs : pairs.val = W.pairs.val ++ [{ «to» := t, segments := segs }])
    (keys : alloc.vec.Vec Key) (hkeys : keys.val = ins W.keys.val place ⟨f, t, pair⟩) :
    Keys { W with pairs := pairs, keys := keys } A := by
  have hlen := ins_length W.keys.val place ⟨f, t, pair⟩ hp
  have hplen : pairs.val.length = W.pairs.val.length + 1 := by rw [hpairs]; simp
  have hold : ∀ k ∈ W.keys.val, k.pair.val < W.pairs.val.length := fun k hk => (h.answer k hk).1
  have hnil := pairOf_absent h f.val t.val hno
  -- The old keys are new keys, and a new key is old or the one put in.
  have hmem : ∀ k ∈ keys.val, k ∈ W.keys.val ∨ k = ⟨f, t, pair⟩ := by
    intro k hk
    rw [hkeys] at hk
    simp only [ins, List.mem_append, List.mem_singleton] at hk
    rcases hk with (hk | hk) | hk
    · exact Or.inl (List.mem_of_mem_take hk)
    · exact Or.inr hk
    · exact Or.inl (List.mem_of_mem_drop hk)
  have get := fun i hi => ins_get W.keys.val place ⟨f, t, pair⟩ hp i hi
  -- The new key against an old one before and after its place.
  have hlo : ∀ i (hi : i < W.keys.val.length), i < place → keyLt W.keys.val[i] ⟨f, t, pair⟩ := by
    intro i hi hip
    have := hbelow i hi hip
    simp only [before, decide_eq_true_eq] at this
    exact this
  have hhi : ∀ i (hi : i < W.keys.val.length), place ≤ i → keyLt ⟨f, t, pair⟩ W.keys.val[i] := by
    intro i hi hip
    have h1 := habove i hi hip
    have h2 := hno _ (List.getElem_mem hi)
    simp only [before, decide_eq_false_iff_not] at h1
    simp only [keyLt]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hij
    simp only at hi hj ⊢
    rw [hkeys] at hi hj
    simp only [List.getElem_of_eq hkeys]
    rcases get i hi with ⟨hi', ei⟩ | ⟨hi', ei⟩ | ⟨hi', ei⟩ <;>
    rcases get j hj with ⟨hj', ej⟩ | ⟨hj', ej⟩ | ⟨hj', ej⟩ <;> rw [ei, ej]
    · exact h.sorted i j _ _ hij
    · exact hlo i _ hi'
    · exact h.sorted i (j - 1) _ _ (by omega)
    · omega
    · omega
    · exact hhi (j - 1) _ (by omega)
    · omega
    · omega
    · exact h.sorted (i - 1) (j - 1) _ _ (by omega)
  · simp only; rw [hkeys, hlen, hplen, h.len]
  · intro i j hi hj hij
    simp only at hi hj hij
    rw [hkeys] at hi hj
    simp only [List.getElem_of_eq hkeys] at hij
    rcases get i hi with ⟨hi', ei⟩ | ⟨hi', ei⟩ | ⟨hi', ei⟩ <;>
    rcases get j hj with ⟨hj', ej⟩ | ⟨hj', ej⟩ | ⟨hj', ej⟩ <;> rw [ei, ej] at hij
    · exact h.inj i j _ _ hij
    · have := hold _ (List.getElem_mem (by omega : i < W.keys.val.length))
      rw [hij] at this; simp only at this; omega
    · have := h.inj i (j - 1) _ _ hij; omega
    · have := hold _ (List.getElem_mem (by omega : j < W.keys.val.length))
      rw [← hij] at this; simp only at this; omega
    · omega
    · have := hold _ (List.getElem_mem (by omega : j - 1 < W.keys.val.length))
      rw [← hij] at this; simp only at this; omega
    · have := h.inj (i - 1) j _ _ hij; omega
    · have := hold _ (List.getElem_mem (by omega : i - 1 < W.keys.val.length))
      rw [hij] at this; simp only at this; omega
    · have := h.inj (i - 1) (j - 1) _ _ hij; omega
  · intro p hp'
    simp only at hp' ⊢
    rw [hplen] at hp'
    rcases Nat.lt_or_ge p W.pairs.val.length with hlt | hge
    · obtain ⟨k, hk, hkp⟩ := h.surj p hlt
      refine ⟨k, ?_, hkp⟩
      rw [hkeys]; exact mem_ins _ _ _ _ hk
    · refine ⟨⟨f, t, pair⟩, ?_, by simp only; omega⟩
      rw [hkeys]; simp [ins]
  · intro k hk
    simp only at hk ⊢
    rcases hmem k hk with hk | hk
    · obtain ⟨hlt, hto, hinv, hsize⟩ := h.answer k hk
      have hget : pairs.val[k.pair.val]'(by omega) = W.pairs.val[k.pair.val] := by
        simp only [List.getElem_of_eq hpairs]
        rw [List.getElem_append_left]
      refine ⟨by omega, ?_⟩
      rw [hget]
      exact ⟨hto, hinv, hsize⟩
    · subst hk
      simp only
      have hget : pairs.val[pair.val]'(by omega) = { «to» := t, segments := segs } := by
        simp only [List.getElem_of_eq hpairs, hpair]
        simp
      refine ⟨by omega, ?_⟩
      rw [hget]
      simp only [hnil, hsegs]
      exact ⟨trivial, seginv_new, by simp⟩
  · intro w hw
    obtain ⟨k, hk, hkf, hkt⟩ := h.complete w hw
    exact ⟨k, by simp only; rw [hkeys]; exact mem_ins _ _ _ _ hk, hkf, hkt⟩

/-- What `pair_of` gives: the pairs still answer for the windows, a key names
the pair it returns, and the pairs before are kept with at most one new. -/
def PairOfPost (W : fictionet_network.timeline.Windows) (A : List NetworkSpec.Window) (f t : Usize)
    (r : Usize × fictionet_network.timeline.Windows) : Prop :=
  Keys r.2 A ∧ r.2.added = W.added ∧
    (∃ k ∈ r.2.keys.val, k.from = f ∧ k.to = t ∧ k.pair = r.1) ∧
    (∃ rest, r.2.pairs.val = W.pairs.val ++ rest ∧ rest.length ≤ 1)

theorem fresh_spec {W A} (h : Keys W A) (f t : Usize) (place : Usize)
    (hp : place.val ≤ W.keys.val.length)
    (hbelow : ∀ i (hi : i < W.keys.val.length), i < place.val → before f.val t.val W.keys.val[i] = true)
    (habove : ∀ i (hi : i < W.keys.val.length), place.val ≤ i → before f.val t.val W.keys.val[i] = false)
    (hno : ∀ k ∈ W.keys.val, ¬ (k.from.val = f.val ∧ k.to.val = t.val))
    (hroom : W.pairs.val.length < Usize.max) :
    (do
      let segments ← alloc.vec.Vec.push (alloc.vec.Vec.new Segment)
        ({ start := 0#u64, effect := none } : Segment)
      let v ← alloc.vec.Vec.push W.pairs ({ «to» := t, segments := segments } : fictionet_network.timeline.Pair)
      let v1 ← fictionet_network.sorted.insert fictionet_network.timeline.Key.Insts.CoreMarkerCopy W.keys place
        { «from» := f, «to» := t, pair := alloc.vec.Vec.len W.pairs }
      ok (alloc.vec.Vec.len W.pairs, { W with pairs := v, keys := v1 })) ⦃ r => PairOfPost W A f t r ⦄ := by
  step as ⟨segs, hsegs⟩
  step as ⟨v, hv⟩
  step with insert_spec _ W.keys place { «from» := f, «to» := t, pair := alloc.vec.Vec.len W.pairs } hp
    (by rw [h.len]; exact hroom) as ⟨v1, hv1⟩
  refine ⟨?_, rfl, ⟨⟨f, t, alloc.vec.Vec.len W.pairs⟩, ?_, rfl, rfl, rfl⟩, ⟨_, hv, by simp⟩⟩
  · exact keys_fresh h f t place.val hp hbelow habove hno _ (by simp) segs (by simpa using hsegs) v hv v1 hv1
  · simp only; rw [hv1]; simp

theorem pair_of_spec (W : fictionet_network.timeline.Windows) (A : List NetworkSpec.Window) (h : Keys W A)
    (f t : Usize) (hroom : W.pairs.val.length < Usize.max) :
    fictionet_network.timeline.Windows.pair_of W f t ⦃ r => PairOfPost W A f t r ⦄ := by
  unfold fictionet_network.timeline.Windows.pair_of
  step with place_of_spec _ (alloc.vec.Vec.deref W.keys) ({ «from» := f, «to» := t } : fictionet_network.timeline.Ports) _
    (ports_pure f t) (by rw [NetLookup.deref_val]; exact ports_ordered h f.val t.val) as ⟨place, hplace⟩
  rw [NetLookup.deref_val] at hplace
  obtain ⟨hle, hbelow, habove⟩ := hplace
  -- No key has the ports unless the key at `place` does.
  have hno : (∀ hpl : place.val < W.keys.val.length,
      ¬ ((W.keys.val[place.val]).from.val = f.val ∧ (W.keys.val[place.val]).to.val = t.val)) →
      ∀ k ∈ W.keys.val, ¬ (k.from.val = f.val ∧ k.to.val = t.val) := by
    intro hat k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    rcases Nat.lt_trichotomy i place.val with hlt | heq | hgt
    · have := hbelow i hi hlt
      simp only [before, decide_eq_true_eq] at this
      omega
    · subst heq; exact hat hi
    · have h1 := habove place.val (by omega) (Nat.le_refl _)
      have h2 := h.sorted place.val i (by omega) hi hgt
      have h3 := hat (by omega)
      simp only [before, decide_eq_false_iff_not] at h1
      simp only [keyLt] at h2
      omega
  split
  · rename_i hpl
    have hpl' : place.val < W.keys.val.length := by scalar_tac
    step as ⟨key, hkey⟩
    split
    · rename_i hf
      split
      · rename_i ht
        simp only [spec_ok]
        refine ⟨h, rfl, ⟨key, ?_, hf, ht, rfl⟩, ⟨[], by simp, by simp⟩⟩
        rw [hkey]; exact List.getElem_mem _
      · rename_i ht
        apply fresh_spec h f t place hle hbelow habove _ hroom
        apply hno
        intro _ ⟨_, h2⟩
        apply ht
        rw [hkey]
        scalar_tac
    · rename_i hf
      apply fresh_spec h f t place hle hbelow habove _ hroom
      apply hno
      intro _ ⟨h1, _⟩
      apply hf
      rw [hkey]
      scalar_tac
  · rename_i hpl
    apply fresh_spec h f t place hle hbelow habove _ hroom
    apply hno
    intro hlt
    exfalso
    scalar_tac

/-! ## Adding a window -/

theorem take_map_dead {T : Type} (l : List T) (f : T → T) (a : Nat)
    (h : ∀ j (hj : j < l.length), j < a → f l[j] = l[j]) : (l.take a).map f = l.take a := by
  rw [List.map_congr_left (g := id), List.map_id]
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.getElem_take]
  simp only [List.length_take] at hj
  exact h _ _ (by omega)

/-- The end of `add`: the segments from the window's start are marked. -/
theorem add_tail (W1 : fictionet_network.timeline.Windows) (back : fictionet_network.timeline.Pair → alloc.vec.Vec fictionet_network.timeline.Pair)
    (o : Option Time) (c : fictionet_network.setup.Condition) (dst : Usize) (sw : NetworkSpec.Window)
    (start : Time) (segs1 : alloc.vec.Vec Segment) {ws B} (inv : SegInv ws B segs1.val)
    (hstart : sw.start = tval start) (hstop : sw.stop = o.map tval) :
    (do
      let «at» ← fictionet_network.sorted.place_of fictionet_network.timeline.Starting.Insts.Fictionet_networkSortedBelowSegment
        (alloc.vec.Vec.deref segs1) { «at» := start }
      let v1 ← fictionet_network.timeline.Windows.add_loop back o c segs1 dst «at»
      ok { W1 with pairs := v1 }) ⦃ W' => ∃ cur' : alloc.vec.Vec Segment,
        cur'.val = segs1.val.map (mark sw c) ∧
        W' = { W1 with pairs := back { «to» := dst, segments := cur' } } ⦄ := by
  step with place_of_spec _ (alloc.vec.Vec.deref segs1) ({ «at» := start } : fictionet_network.timeline.Starting) _
    (starting_pure start) (by rw [NetLookup.deref_val]; exact starting_ordered inv start) as ⟨place, hplace⟩
  rw [NetLookup.deref_val] at hplace
  obtain ⟨hle, hbelow, habove⟩ := hplace
  have hge : ∀ i (hi : i < segs1.val.length), place.val ≤ i → sw.start ≤ segs1.val[i].start.val := by
    intro i hi hpi
    have := habove i hi hpi
    simp only [decide_eq_false_iff_not] at this
    rw [hstart]; exact Nat.le_of_not_lt this
  have hcur : segs1.val = (segs1.val.take place.val).map (mark sw c) ++ segs1.val.drop place.val := by
    rw [take_map_dead, List.take_append_drop]
    intro j hj hjp
    apply mark_dead
    have := hbelow j hj hjp
    simp only [decide_eq_true_eq] at this
    have hn : ¬ sw.start ≤ segs1.val[j].start.val := by rw [hstart]; exact Nat.not_le.mpr this
    simp [live, hn]
  step with add_loop_spec back o c dst sw segs1.val place.val hstop hge (mono inv) _ segs1 place rfl
    (Nat.le_refl _) hle hcur as ⟨v1, cur', hc', hv1⟩
  exact ⟨cur', hc', by rw [hv1]⟩

/-- Setting the pair of key `k0` to segments that answer for its windows
with a new window last keeps the pairs answering, now for `A ++ [sw]`. -/
theorem keys_set {W1 A} (h : Keys W1 A) (k0 : Key) (hk0 : k0 ∈ W1.keys.val)
    (sw : NetworkSpec.Window) (hsf : sw.fromPort = k0.from.val) (hst : sw.toPort = k0.to.val)
    (newpair : fictionet_network.timeline.Pair) (hnp : newpair.to = k0.to)
    (hinv : SegInv (pairOf A k0.from.val k0.to.val ++ [sw])
      (bounds (pairOf A k0.from.val k0.to.val ++ [sw])) newpair.segments.val)
    (hsize : newpair.segments.val.length ≤ 1 + 2 * (pairOf A k0.from.val k0.to.val).length + 2)
    (pairs' : alloc.vec.Vec fictionet_network.timeline.Pair)
    (hpairs' : pairs'.val = W1.pairs.val.set k0.pair.val newpair) :
    Keys { W1 with pairs := pairs' } (A ++ [sw]) := by
  have hlen : pairs'.val.length = W1.pairs.val.length := by rw [hpairs']; simp
  obtain ⟨i0, hi0, hk0e⟩ := List.mem_iff_getElem.mp hk0
  have hp0 := (h.answer k0 hk0).1
  refine ⟨h.sorted, by simp only; rw [hlen]; exact h.len, h.inj, ?_, ?_, ?_⟩
  · intro p hp; simp only at hp ⊢; rw [hlen] at hp; exact h.surj p hp
  · intro k hk
    simp only at hk ⊢
    obtain ⟨hlt, hto, hkinv, hksize⟩ := h.answer k hk
    obtain ⟨i, hi, hke⟩ := List.mem_iff_getElem.mp hk
    by_cases hsame : k.pair.val = k0.pair.val
    · have hii : i = i0 := h.inj i i0 hi hi0 (by rw [hke, hk0e]; exact UScalar.eq_of_val_eq hsame)
      subst hii
      have hkk : k = k0 := by rw [← hke, ← hk0e]
      subst hkk
      have hget : pairs'.val[k.pair.val]'(by omega) = newpair := by
        simp only [List.getElem_of_eq hpairs', List.getElem_set_self]
      refine ⟨by omega, ?_⟩
      have hcond : (sw.fromPort = k.from.val ∧ sw.toPort = k.to.val) := ⟨hsf, hst⟩
      rw [hget, pairOf_append]
      simp only [hcond, and_self, ↓reduceIte]
      refine ⟨hnp, hinv, ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
    · have hget : pairs'.val[k.pair.val]'(by omega) = W1.pairs.val[k.pair.val] := by
        simp only [List.getElem_of_eq hpairs']
        exact List.getElem_set_ne (Ne.symm hsame) _
      have hports : ¬ (sw.fromPort = k.from.val ∧ sw.toPort = k.to.val) := by
        intro ⟨h1, h2⟩
        apply hsame
        have hii : i = i0 := keys_unique h i i0 hi hi0 (by rw [hke, hk0e]; exact h1.symm.trans hsf)
          (by rw [hke, hk0e]; exact h2.symm.trans hst)
        subst hii
        rw [← hke, ← hk0e]
      refine ⟨by omega, ?_⟩
      rw [hget, pairOf_append]
      simp only [hports, ↓reduceIte, List.append_nil]
      exact ⟨hto, hkinv, hksize⟩
  · intro w hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | hw
    · exact h.complete w hw
    · subst hw; exact ⟨k0, hk0, hsf.symm, hst.symm⟩

theorem pairOf_length (A : List NetworkSpec.Window) (f t : Nat) : (pairOf A f t).length ≤ A.length :=
  List.length_filter_le _ _

/-- `add` puts the window last among the windows the pairs answer for. -/
theorem add_spec (W : fictionet_network.timeline.Windows) (A : List NetworkSpec.Window) (h : Keys W A)
    (w : fictionet_network.setup.Window) (hadded : W.added.val.length < Usize.max)
    (hpairs : W.pairs.val.length < Usize.max) (hroom : 2 * A.length + 3 < Usize.max) :
    fictionet_network.timeline.Windows.add W w ⦃ W' => Keys W' (A ++ [specWindow w]) ∧
      W'.added.val = W.added.val ++ [w] ∧ W'.pairs.val.length ≤ W.pairs.val.length + 1 ⦄ := by
  unfold fictionet_network.timeline.Windows.add
  step as ⟨v, hv⟩
  step with pair_of_spec { W with added := v } A ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩ w.from w.to hpairs
    as ⟨pair, W1, hpost⟩
  simp only [PairOfPost] at hpost
  obtain ⟨hk1, hadd1, ⟨k0, hk0, hf0, ht0, hp0⟩, ⟨rest, hrest, hrl⟩⟩ := hpost
  obtain ⟨hplt, hto0, hinv0, hsize0⟩ := hk1.answer k0 hk0
  have hplt' : pair.val < W1.pairs.val.length := by rw [← hp0]; exact hplt
  step as ⟨p, back, hp, hback⟩
  have hpk : p = W1.pairs.val[k0.pair.val] := by rw [hp]; simp only [hp0]
  rw [← hpk] at hinv0 hsize0 hto0
  rw [hf0, ht0] at hinv0 hsize0
  have hplen := pairOf_length A w.from.val w.to.val
  generalize hws : pairOf A w.from.val w.to.val = ws at hinv0 hsize0 hplen
  let sw := specWindow w
  -- The pair's segments after both cuts, whatever the window's stop.
  have hcuts : ∀ (o : Option Time) (segs1 : alloc.vec.Vec Segment), o = w.stop →
      SegInv ws (bounds ws ++ bounds [sw]) segs1.val →
      (∀ b ∈ bounds [sw], b ∈ starts segs1.val) →
      segs1.val.length ≤ p.segments.val.length + 2 →
      (do
        let «at» ← fictionet_network.sorted.place_of fictionet_network.timeline.Starting.Insts.Fictionet_networkSortedBelowSegment
          (alloc.vec.Vec.deref segs1) { «at» := w.start }
        let v1 ← fictionet_network.timeline.Windows.add_loop back o w.effect segs1 p.to «at»
        ok { W1 with pairs := v1 }) ⦃ W' => Keys W' (A ++ [specWindow w]) ∧
          W'.added.val = W.added.val ++ [w] ∧ W'.pairs.val.length ≤ W.pairs.val.length + 1 ⦄ := by
    intro o segs1 ho hinv1 hcov hlen1
    apply WP.spec_mono (add_tail W1 back o w.effect p.to sw w.start segs1 hinv1 rfl
      (by rw [ho]; rfl))
    intro W' ⟨cur', hc', hW'⟩
    subst hW'
    have hset : (back { «to» := p.to, segments := cur' }).val =
        W1.pairs.val.set k0.pair.val { «to» := p.to, segments := cur' } := by
      rw [hback, alloc.vec.Vec.set_val_eq, hp0]
    refine ⟨?_, ?_, ?_⟩
    · apply keys_set hk1 k0 hk0 sw (by rw [hf0]; rfl) (by rw [ht0]; rfl)
        { «to» := p.to, segments := cur' } hto0 _ _ _ hset
      · simp only
        rw [hf0, ht0, hws, hc', bounds_append]
        exact seginv_mark hinv1 sw w.effect rfl hcov
      · simp only
        rw [hf0, ht0, hws, hc', List.length_map]
        omega
    · simp only; rw [hadd1]; exact hv
    · simp only
      rw [hset, List.length_set, hrest]
      simp only [List.length_append]
      omega
  have hroom1 : p.segments.val.length < Usize.max := by omega
  step with cut_spec p.segments w.start ws (bounds ws) hinv0 hroom1 as ⟨segsA, hA1, hA2, hA3, hA4⟩
  cases hst : w.stop with
  | none =>
    simp only [bind_ok]
    apply hcuts none segsA hst.symm
    · apply seginv_mono hA1
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | hb
      · exact List.mem_append_left _ hb
      · subst hb; simp [bounds, sw, specWindow, hst, tval]
    · intro b hb
      simp only [bounds, sw, specWindow, hst, List.flatMap_cons, List.flatMap_nil, Option.map_none,
        Option.toList_none, List.append_nil, List.mem_singleton] at hb
      subst hb; exact hA2
    · omega
  | some stop =>
    simp only
    step with cut_spec segsA stop ws (bounds ws ++ [w.start.val]) hA1 (by omega) as ⟨segsB, hB1, hB2, hB3, hB4⟩
    apply hcuts (some stop) segsB hst.symm
    · apply seginv_mono hB1
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with (hb | hb) | hb
      · exact List.mem_append_left _ hb
      · subst hb; simp [bounds, sw, specWindow, hst, tval]
      · subst hb; simp [bounds, sw, specWindow, hst, tval]
    · intro b hb
      simp only [bounds, sw, specWindow, hst, List.flatMap_cons, List.flatMap_nil, Option.map_some,
        Option.toList_some, List.append_nil, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | hb
      · subst hb; exact hB3 _ hA2
      · subst hb; exact hB2
    · omega

/-! ## Reading the pairs -/

theorem new_spec : fictionet_network.timeline.Windows.new ⦃ W => WInv W [] ∧ W.pairs.val = [] ⦄ := by
  unfold fictionet_network.timeline.Windows.new
  simp only [spec_ok]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> simp

/-- `pairs` is how many pairs there are. -/
theorem pairs_spec (W : fictionet_network.timeline.Windows) :
    fictionet_network.timeline.Windows.impl.pairs W ⦃ n => n.val = W.pairs.val.length ⦄ := by
  unfold fictionet_network.timeline.Windows.impl.pairs
  simp

theorem winv_add (W : fictionet_network.timeline.Windows) (A : List NetworkSpec.Window) (h : WInv W A)
    (w : fictionet_network.setup.Window) (hroom : 2 * A.length + 3 < Usize.max) :
    fictionet_network.timeline.Windows.add W w ⦃ W' => WInv W' (A ++ [specWindow w]) ⦄ := by
  have hlen : W.added.val.length = A.length := by rw [← h.added, List.length_map]
  apply WP.spec_mono (add_spec W A h.keys w (by omega) (by have := h.pairs; omega) hroom)
  intro W' ⟨hk, ha, hp⟩
  refine ⟨hk, ?_, ?_⟩
  · rw [ha, List.map_append, h.added]; rfl
  · have := h.pairs; simp only [List.length_append, List.length_singleton]; omega

/-- `pair` finds the key of the ports, or there is no window between them. -/
theorem pair_spec (W : fictionet_network.timeline.Windows) (A : List NetworkSpec.Window) (h : Keys W A)
    (f t : Usize) :
    fictionet_network.timeline.Windows.pair W f t ⦃ r =>
      (∀ p, r = some p → ∃ k ∈ W.keys.val, k.from = f ∧ k.to = t ∧ k.pair = p) ∧
      (r = none → pairOf A f.val t.val = []) ⦄ := by
  unfold fictionet_network.timeline.Windows.pair
  step with place_of_spec _ (alloc.vec.Vec.deref W.keys) ({ «from» := f, «to» := t } : fictionet_network.timeline.Ports) _
    (ports_pure f t) (by rw [NetLookup.deref_val]; exact ports_ordered h f.val t.val) as ⟨place, hplace⟩
  rw [NetLookup.deref_val] at hplace
  obtain ⟨hle, hbelow, habove⟩ := hplace
  have hno : (∀ hpl : place.val < W.keys.val.length,
      ¬ ((W.keys.val[place.val]).from.val = f.val ∧ (W.keys.val[place.val]).to.val = t.val)) →
      pairOf A f.val t.val = [] := by
    intro hat
    apply pairOf_absent h
    intro k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    rcases Nat.lt_trichotomy i place.val with hlt | heq | hgt
    · have := hbelow i hi hlt
      simp only [before, decide_eq_true_eq] at this
      omega
    · subst heq; exact hat hi
    · have h1 := habove place.val (by omega) (Nat.le_refl _)
      have h2 := h.sorted place.val i (by omega) hi hgt
      have h3 := hat (by omega)
      simp only [before, decide_eq_false_iff_not] at h1
      simp only [keyLt] at h2
      omega
  split
  · rename_i hpl
    rw [spec_ok]
    refine ⟨(fun p hp => by cases hp), fun _ => hno (fun hlt => by exfalso; scalar_tac)⟩
  · rename_i hpl
    have hpl' : place.val < W.keys.val.length := by scalar_tac
    step as ⟨key, hkey⟩
    split
    · rename_i hf
      have hf' : key.from ≠ f := by simpa using hf
      rw [spec_ok]
      refine ⟨(fun p hp => by cases hp), fun _ => hno (fun _ ⟨h1, _⟩ => hf' ?_)⟩
      rw [hkey]; scalar_tac
    · rename_i hf
      have hf' : key.from = f := UScalar.eq_of_val_eq (by simpa using hf)
      split
      · rename_i ht
        have ht' : key.to ≠ t := by simpa using ht
        rw [spec_ok]
        refine ⟨(fun p hp => by cases hp), fun _ => hno (fun _ ⟨_, h2⟩ => ht' ?_)⟩
        rw [hkey]; scalar_tac
      · rename_i ht
        have ht' : key.to = t := UScalar.eq_of_val_eq (by simpa using ht)
        rw [spec_ok]
        refine ⟨fun p hp => ?_, fun hn => by cases hn⟩
        simp only [Option.some.injEq] at hp
        exact ⟨key, by rw [hkey]; exact List.getElem_mem _, hf', ht', hp⟩

theorem target_spec (W : fictionet_network.timeline.Windows) (pair : Usize) (h : pair.val < W.pairs.val.length) :
    fictionet_network.timeline.Windows.target W pair ⦃ r => r = (W.pairs.val[pair.val]).to ⦄ := by
  unfold fictionet_network.timeline.Windows.target
  step as ⟨p, hp⟩
  simp only [hp]

/-- A pair's phase is the spec's condition among the windows between its
ports, and its next boundary. -/
theorem phase_keys (W : fictionet_network.timeline.Windows) (A : List NetworkSpec.Window) (h : Keys W A)
    (k : Key) (hk : k ∈ W.keys.val) (now : Time) :
    fictionet_network.timeline.Windows.phase W k.pair now ⦃ ph =>
      specCondition ph.effect = (((pairOf A k.from.val k.to.val).find? (fun w => live w (tval now))).map
        NetworkSpec.Window.effect).getD (.open 0) ∧
      ph.until.map tval = nextBoundary (pairOf A k.from.val k.to.val) (tval now) ⦄ := by
  obtain ⟨hlt, _, hinv, _⟩ := h.answer k hk
  exact phase_spec W k.pair now _ _ hlt hinv (fun b hb => hb)

#print axioms add_spec
#print axioms winv_add
#print axioms new_spec
#print axioms pairs_spec
#print axioms pair_spec
#print axioms target_spec
#print axioms phase_keys
#print axioms keys_fresh
#print axioms pair_of_spec
#print axioms seginv_ins
#print axioms cut_spec
#print axioms add_loop_spec
#print axioms seginv_mark

end NetTimelineBuild
