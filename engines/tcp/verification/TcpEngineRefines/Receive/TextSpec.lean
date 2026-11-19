import TcpEngineRefines.Receive.Text

/-! # `receiveText` with nothing held (the spec side of the fast path)

RFC 9293 section 3.10.7.4, steps six and seven. When nothing is held and
the text reaches RCV.NXT, `TcpSpec.retainText` keeps one contiguous run of
octets from RCV.NXT, and `TcpSpec.drain` takes all of it. These are the
spec facts the engine's `append_text` branch is compared with:

- `retainText_eq_fold`: `retainText` is a left fold of `retainStep` over the
  octets with their indices;
- `fold_fresh`: from an empty held list, the fold keeps the run
  `runFrom next data k c`: the octets from index `k` (the one at RCV.NXT)
  at positions `next, next + 1, ...`, as many as fit both below the end `E`
  of the admissible positions (the honored right edge and a held FIN) and
  in the capacity;
- `drain_run`: `drain` takes such a run whole when the fuel covers it.
-/

open TcpSpec

namespace TcpEngineRefines

/-- The octets of `data` from index `k`, `c` of them, at positions `next,
next + 1, ...`. -/
def runFrom (next : Int) (data : List UInt8) (k c : Nat) : List (Int × UInt8) :=
  (List.range c).map fun (j : Nat) => (next + (j : Int), data.getD (k + j) 0)

/-- One step of `retainText`: the octet at index `e.2`, unless a held FIN
is at or below its position. -/
def retainStep (t : Tcb) (start : Int) (cap : Nat) (held : List (Int × UInt8))
    (e : UInt8 × Nat) : List (Int × UInt8) :=
  if t.heldFin.any (fun f => decide (f ≤ start + e.2)) then held else
    retainByte t.rcvNext (honoredWindow t) cap held (start + e.2) e.1

theorem retainText_eq_fold (t : Tcb) (p : Segment) :
    retainText t p =
      p.data.zipIdx.foldl (retainStep t (segStart t p) (t.receiveCapacity - t.ready.length)) t.held :=
  rfl

theorem runFrom_succ (next : Int) (data : List UInt8) (k c : Nat) :
    runFrom next data k (c + 1) = runFrom next data k c ++ [(next + (c : Int), data.getD (k + c) 0)] := by
  simp [runFrom, List.range_succ]

theorem runFrom_cons (next : Int) (data : List UInt8) (k c : Nat) :
    runFrom next data k (c + 1) =
      (next, data.getD k 0) :: runFrom (next + 1) data (k + 1) c := by
  unfold runFrom
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.cast_zero, Int.add_zero, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Prod.mk.injEq]
  constructor
  · push_cast; ring
  · congr 1; omega

theorem runFrom_mem (next : Int) (data : List UInt8) (k c : Nat) (e : Int × UInt8)
    (h : e ∈ runFrom next data k c) : next ≤ e.1 ∧ e.1 < next + c := by
  unfold runFrom at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_range] at hj
  constructor <;> simp only [] <;> omega

/-- Reading past a list's end changes nothing below it. -/
theorem runFrom_append (next : Int) (l : List UInt8) (b : UInt8) (k c : Nat)
    (h : k + c ≤ l.length) : runFrom next (l ++ [b]) k c = runFrom next l k c := by
  unfold runFrom
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]

/-- RFC 9293 section 3.10.7.4 from an empty held list: positions at or above
RCV.NXT and below `E` are admissible (`hE`); the fold keeps the run from
RCV.NXT, capped by the capacity. -/
theorem fold_fresh (t : Tcb) (start E : Int) (cap : Nat) (hs : start ≤ t.rcvNext)
    (hE : ∀ q, t.rcvNext ≤ q →
      ((t.heldFin.any (fun f => decide (f ≤ q))) = false ∧ q < t.rcvNext + honoredWindow t ↔ q < E))
    (l : List UInt8) :
    l.zipIdx.foldl (retainStep t start cap) [] =
      runFrom t.rcvNext l (t.rcvNext - start).toNat
        (min (l.length - (t.rcvNext - start).toNat) (min (E - t.rcvNext).toNat cap)) := by
  induction l using List.reverseRecOn with
  | nil => simp [runFrom]
  | append_singleton l b ih =>
    rw [List.zipIdx_append, List.foldl_append, ih]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add,
      List.length_append, List.length_cons, List.length_nil]
    generalize hk : (t.rcvNext - start).toNat = k
    generalize hH : (E - t.rcvNext).toNat = H
    have hkv : (k : Int) = t.rcvNext - start := by rw [← hk]; omega
    -- The held list so far.
    set c := min (l.length - k) (min H cap) with hc
    have hcl : k + c ≤ l.length ∨ c = 0 := by omega
    unfold retainStep
    by_cases hlo : l.length < k
    · -- Below RCV.NXT: not in the window.
      have c0 : c = 0 := by omega
      have c1 : min (l.length + 1 - k) (min H cap) = 0 := by omega
      rw [c0, c1]
      have nw : ¬ inWindow t.rcvNext (honoredWindow t) (start + (l.length : Int)) := by
        unfold inWindow; omega
      split
      · rfl
      · unfold retainByte
        simp only [nw, false_and, ↓reduceIte]
        rfl
    · obtain ⟨j, hj⟩ : ∃ j, l.length = k + j := ⟨l.length - k, by omega⟩
      have hpos : start + (l.length : Int) = t.rcvNext + j := by rw [hj]; push_cast; omega
      rw [hpos]
      have hcv : c = min j (min H cap) := by rw [hc]; congr 1; omega
      have hpe := hE (t.rcvNext + j) (by omega)
      by_cases hin : t.rcvNext + j < E
      · have ⟨hf, hw⟩ := hpe.mpr hin
        have hjH : j < H := by omega
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        unfold retainByte
        have iw : inWindow t.rcvNext (honoredWindow t) (t.rcvNext + j) := by
          unfold inWindow; omega
        have hlen : (runFrom t.rcvNext l k c).length = c := by simp [runFrom]
        by_cases hcap : j < cap
        · have cj : c = j := by omega
          have c1 : min (l.length + 1 - k) (min H cap) = j + 1 := by omega
          rw [c1, runFrom_succ, runFrom_append _ _ _ _ _ (by omega),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨iw, by rw [hlen]; omega⟩)]
          unfold ByteStream.Held.retain ByteStream.Held.Has
          have none : (runFrom t.rcvNext l k c).any (fun e => e.1 == t.rcvNext + j) = false := by
            rw [List.any_eq_false]
            intro e he
            have := runFrom_mem _ _ _ _ e he
            simp only [beq_iff_eq]
            omega
          simp only [none, Bool.false_eq_true, ↓reduceIte]
          rw [cj, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hj, Nat.sub_self]
          rfl
        · have cc : c = cap := by omega
          have c1 : min (l.length + 1 - k) (min H cap) = c := by omega
          rw [c1, runFrom_append _ _ _ _ _ (by omega)]
          simp only [hlen, show ¬ c < cap by omega, and_false, ↓reduceIte]
      · have c1 : min (l.length + 1 - k) (min H cap) = c := by omega
        rw [c1, runFrom_append _ _ _ _ _ (by omega)]
        split
        · rfl
        · rename_i hf
          have hf' : (t.heldFin.any (fun f => decide (f ≤ t.rcvNext + j))) = false := by
            simpa using hf
          unfold retainByte
          have nw : ¬ inWindow t.rcvNext (honoredWindow t) (t.rcvNext + j) := by
            unfold inWindow
            intro ⟨_, h2⟩
            exact hin (hpe.mp ⟨hf', h2⟩)
          simp only [nw, false_and, ↓reduceIte]

/-- `drain` takes a run from the next position whole, when the fuel covers
it. -/
theorem drain_run (data : List UInt8) :
    ∀ c fuel (next : Int) k, c ≤ fuel →
      drain fuel next (runFrom next data k c) =
        ((List.range c).map (fun j => data.getD (k + j) 0), next + c, []) := by
  intro c
  induction c with
  | zero =>
    intro fuel next k _
    cases fuel <;> simp [runFrom, drain]
  | succ c ih =>
    intro fuel next k hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [runFrom_cons]
    unfold drain
    have rest : (runFrom (next + 1) data (k + 1) c).filter (fun e => e.1 != next) =
        runFrom (next + 1) data (k + 1) c := by
      rw [List.filter_eq_self]
      intro e he
      have := runFrom_mem _ _ _ _ e he
      simp only [bne_iff_ne, ne_eq]
      omega
    simp only [List.find?_cons, beq_self_eq_true, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, rest]
    rw [ih f (next + 1) (k + 1) (by omega), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero, Prod.mk.injEq]
    refine ⟨?_, by push_cast; ring, trivial⟩
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply]
    congr 1
    omega

#print axioms fold_fresh
#print axioms drain_run

end TcpEngineRefines
