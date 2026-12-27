import Http1BridgeHead

/-! # Bridge: `head.rs`, the field section

`field_section` reads the field lines of a head, one row each, through
`field::field_line`, and records what they came to: whether some line is bad,
has whitespace before its colon, or starts with whitespace; whether the first
line does; whether a line that starts with whitespace follows one that does
not (an obs-fold, RFC 9112 5.2); whether a line holds a bare CR; and for each
known field (Host, Content-Length, Transfer-Encoding, Connection, Expect,
Upgrade, TE) its first and last line and how many lines it has, with the lines
of each known field chained in order through the rows' `next`, so the
readers of `field.rs` can walk a field's lines in order (RFC 9110 5.2, 5.3).

`field_section_spec` says what it computes, in closed form over what
`field_line` gives for each line: `s k` is line `k`'s shape and `r k` its row
as `field_line` leaves it. Which octets each shape and row stand for is the
bridge of `field.rs` (`field_line_spec`); this file takes `field_line`'s result
as a hypothesis about its input and is put together with it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec

set_option autoImplicit false

namespace Http1Bridge.Head

/-! ## The closed form -/

def isField : http1.field.Shape → Bool
  | .Field => true
  | _ => false

def isWsColon : http1.field.Shape → Bool
  | .WsBeforeColon => true
  | _ => false

def isCont : http1.field.Shape → Bool
  | .Continuation => true
  | _ => false

def isBad : http1.field.Shape → Bool
  | .Bad => true
  | _ => false

/-- Line `k` is a field line of known field `j` (one of the seven, 1 to 7). -/
def InField (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row) (j k : Nat) : Bool :=
  isField (s k) && (r k).known.val == j && j != 0 && decide (j < 8)

/-- The lines among the first `n` that are field lines of known field `j`, in
order. -/
def group (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row) (j n : Nat) : List Nat :=
  (List.range n).filter (InField s r j)

/-- A line number plus one, zero for none: how the section counts lines. -/
def plusOne : Option Nat → Nat
  | some k => k + 1
  | none => 0

/-- The first line of `g` after line `k`. -/
def later (g : List Nat) (k : Nat) : Option Nat := (g.filter (fun m => decide (k < m))).head?

/-- The `next` row `k` holds once the first `n` lines are read: for a line of
a known field with a later line of the same field, that line plus one;
otherwise what `field_line` left there. -/
def nextAfter (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row) (n k : Nat) : Nat :=
  if InField s r (r k).known.val k then
    match later (group s r (r k).known.val n) k with
    | some m => m + 1
    | none => (r k).next.val
  else (r k).next.val

/-- Some line among the first `n` that starts with whitespace follows one that
does not. -/
def foldIn (s : Nat → http1.field.Shape) (n : Nat) : Bool :=
  (List.range n).any (fun k => decide (k + 1 < n) && !isCont (s k) && isCont (s (k + 1)))

/-- What a `Section` holds once the first `n` lines are read. -/
structure SectionIs (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row) (n : Nat)
    (out : http1.head.Section) : Prop where
  bad : out.bad = (List.range n).any (fun k => isBad (s k))
  ws_colon : out.ws_colon = (List.range n).any (fun k => isWsColon (s k))
  continuation : out.continuation = (List.range n).any (fun k => isCont (s k))
  leading : out.leading = (decide (0 < n) && isCont (s 0))
  fold : out.fold = foldIn s n
  bare_cr : out.bare_cr = (List.range n).any (fun k => (r k).bare_cr)
  first : ∀ j, j < 8 → (wordAt out.first j).val = plusOne (group s r j n).head?
  last : ∀ j, j < 8 → (wordAt out.last j).val = plusOne (group s r j n).getLast?
  lines : ∀ j, j < 8 → (wordAt out.lines j).val = (group s r j n).length

/-- The row table once the first `n` lines are read: each of them is the row
`field_line` gave, chained to the next line of its field; the rows after them
are as they were. -/
structure RowsAre (rows0 rows : Slice http1.lines.Row) (s : Nat → http1.field.Shape)
    (r : Nat → http1.lines.Row) (n : Nat) : Prop where
  length : rows.val.length = rows0.val.length
  read : ∀ k, k < n → ∃ row, rows.val[k]? = some row ∧ row = { r k with next := row.next } ∧
    row.next.val = nextAfter s r n k
  rest : ∀ k, n ≤ k → rows.val[k]? = rows0.val[k]?

/-! ## `field_section` -/

theorem group_succ (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (j n : Nat) : group s r j (n + 1) =
      group s r j n ++ (if InField s r j n then [n] else []) := by
  simp [group, List.range_succ, List.filter_append, List.filter_cons]

theorem group_mem (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (j n k : Nat) : k ∈ group s r j n ↔ k < n ∧ InField s r j k = true := by
  simp [group]

theorem group_zero (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (n : Nat) : group s r 0 n = [] := by
  simp [group, InField]

theorem later_none_last (g : List Nat) (k : Nat)
    (hp : g.Pairwise (· < ·)) (hk : k ∈ g) :
    later g k = none ↔ g.getLast? = some k := by
  cases hl : g.getLast? with
  | none =>
    have hg : g = [] := List.getLast?_eq_none_iff.mp hl
    simp [hg] at hk
  | some m =>
    obtain ⟨ys, he⟩ := List.getLast?_eq_some_iff.mp hl
    subst g
    have hall : ∀ a ∈ ys, a < m := by
      intro a ha
      exact (List.pairwise_append.mp hp).2.2 a ha m (by simp)
    have hkm : k ≤ m := by
      rcases List.mem_append.mp hk with h | h
      · exact Nat.le_of_lt (hall k h)
      · have : k = m := by simpa using h
        omega
    by_cases h : k = m
    · subst k
      simp only [iff_true]
      apply List.head?_eq_none_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · simp only [decide_eq_true_eq]
        have := hall a ha
        omega
      · simp only [List.mem_singleton] at ha
        simp [ha]
    · have hlt : k < m := by omega
      have hm : m ∈ (ys ++ [m]).filter (fun a => decide (k < a)) := by
        simp [hlt]
      have hn : later (ys ++ [m]) k ≠ none := by
        intro hn
        have he := List.head?_eq_none_iff.mp hn
        simp [he] at hm
      simp only [hn, false_iff, Option.some.injEq]
      omega

theorem nextAfter_current (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (n : Nat) : nextAfter s r (n + 1) n = (r n).next.val := by
  have hl : later (group s r (r n).known.val (n + 1)) n = none := by
    apply List.head?_eq_none_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have := (group_mem s r (r n).known.val (n + 1) k).mp hk
    simp only [decide_eq_true_eq]
    omega
  simp [nextAfter, hl]

theorem nextAfter_succ (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (n k : Nat) (hk : k < n) :
    nextAfter s r (n + 1) k =
      if InField s r (r k).known.val n &&
        decide ((group s r (r k).known.val n).getLast? = some k)
      then n + 1 else nextAfter s r n k := by
  by_cases hf : InField s r (r k).known.val k = true
  · have hm := (group_mem s r (r k).known.val n k).mpr ⟨hk, hf⟩
    have hp : (group s r (r k).known.val n).Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    have he := later_none_last (group s r (r k).known.val n) k hp hm
    by_cases hn : InField s r (r k).known.val n = true
    · simp only [nextAfter, hf, ↓reduceIte, group_succ, hn, later,
        List.filter_append, List.filter_cons, show decide (k < n) = true from by simp [hk],
        List.filter_nil, ↓reduceIte, List.head?_append]
      cases hl : later (group s r (r k).known.val n) k with
      | none =>
        have hlast := he.mp hl
        simp only [later] at hl
        simp [hl, hlast]
      | some m =>
        have hlast : (group s r (r k).known.val n).getLast? ≠ some k := by
          intro h
          have := he.mpr h
          rw [hl] at this
          contradiction
        simp only [later] at hl
        simp [hl, hlast]
    · simp [nextAfter, hf, group_succ, hn]
  · have hn : (InField s r (r k).known.val n &&
        decide ((group s r (r k).known.val n).getLast? = some k)) = false := by
      by_cases hg : (group s r (r k).known.val n).getLast? = some k
      · have hm : k ∈ group s r (r k).known.val n :=
          List.mem_of_mem_getLast? (by simp [hg])
        exact (hf ((group_mem s r (r k).known.val n k).mp hm).2).elim
      · simp [hg]
    simp [nextAfter, hf, hn]

theorem last_link_iff (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (n k : Nat) :
    (if isField (s n) then (group s r (r n).known.val n).getLast? else none) = some k ↔
      (InField s r (r k).known.val n &&
        decide ((group s r (r k).known.val n).getLast? = some k)) = true := by
  constructor
  · intro h
    have hf : isField (s n) = true := by
      cases he : isField (s n) <;> simp_all
    simp only [hf, ↓reduceIte] at h
    have hm : k ∈ group s r (r n).known.val n :=
      List.mem_of_mem_getLast? (by simp [h])
    have hp := ((group_mem s r (r n).known.val n k).mp hm).2
    simp only [InField, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq, and_assoc] at hp
    obtain ⟨_, he, hn, hb⟩ := hp
    simp [InField, hf, he, hn, hb, h]
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨hf, hg⟩
    simp only [InField, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq, and_assoc] at hf
    obtain ⟨hs, he, _, _⟩ := hf
    simp [hs, he, hg]

theorem rows_advance (rows0 rows rows1 rows2 : Slice http1.lines.Row)
    (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row) (n : Nat)
    (number : U32) (hr : RowsAre rows0 rows s r n) (hn : n < rows.val.length)
    (hnum : number.val = n + 1)
    (hm : rows1.val = match
        (if isField (s n) then (group s r (r n).known.val n).getLast? else none) with
      | none => rows.val
      | some m => rows.val.set m
          { rows.val[m]?.getD http1.lines.Row.EMPTY with next := number })
    (hw : rows2.val = rows1.val.set n (r n)) : RowsAre rows0 rows2 s r (n + 1) := by
  have hm_lt : ∀ m, (if isField (s n) then
      (group s r (r n).known.val n).getLast? else none) = some m → m < n := by
    intro m he
    have hf : isField (s n) = true := by
      cases hf : isField (s n) <;> simp_all
    simp only [hf, ↓reduceIte] at he
    have hm : m ∈ group s r (r n).known.val n :=
      List.mem_of_mem_getLast? (by simp [he])
    exact ((group_mem s r (r n).known.val n m).mp hm).1
  have hlen : rows1.val.length = rows.val.length := by
    rw [hm]
    split <;> simp
  refine ⟨by rw [hw, List.length_set, hlen, hr.length], ?_, ?_⟩
  · intro k hk
    by_cases he : k = n
    · subst k
      refine ⟨r n, ?_, rfl, ?_⟩
      · rw [hw, List.getElem?_set_self (by omega)]
      · exact (nextAfter_current s r n).symm
    · have hk' : k < n := by omega
      obtain ⟨row, hrow, hshape, hnext⟩ := hr.read k hk'
      rw [hw, List.getElem?_set_ne (by omega)]
      rw [nextAfter_succ s r n k hk']
      cases hl : (if isField (s n) then
          (group s r (r n).known.val n).getLast? else none) with
      | none =>
        have hc : (InField s r (r k).known.val n &&
            decide ((group s r (r k).known.val n).getLast? = some k)) = false := by
          apply Bool.eq_false_iff.mpr
          intro hc
          have := (last_link_iff s r n k).mpr hc
          rw [hl] at this
          contradiction
        simp only [hm, hl, hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨row, hrow, hshape, hnext⟩
      | some m =>
        have hmi := hm_lt m hl
        by_cases hkm : k = m
        · subst k
          have hc := (last_link_iff s r n m).mp hl
          simp only [hm, hl, hc, ↓reduceIte, hrow, Option.getD_some]
          refine ⟨{ row with next := number }, ?_, ?_, ?_⟩
          · exact List.getElem?_set_self (by omega)
          · rw [hshape]
          · exact hnum
        · have hc : (InField s r (r k).known.val n &&
              decide ((group s r (r k).known.val n).getLast? = some k)) = false := by
            apply Bool.eq_false_iff.mpr
            intro hc
            have := (last_link_iff s r n k).mpr hc
            rw [hl, Option.some.injEq] at this
            exact hkm this.symm
          simp only [hm, hl, hc, Bool.false_eq_true, ↓reduceIte,
            List.getElem?_set_ne (Ne.symm hkm)]
          exact ⟨row, hrow, hshape, hnext⟩
  · intro k hk
    rw [hw, List.getElem?_set_ne (by omega), hm]
    cases hl : (if isField (s n) then
        (group s r (r n).known.val n).getLast? else none) with
    | none => exact hr.rest k (by omega)
    | some m =>
      have := hm_lt m hl
      rw [List.getElem?_set_ne (by omega)]
      exact hr.rest k (by omega)

theorem foldIn_succ (s : Nat → http1.field.Shape) (n : Nat) :
    foldIn s (n + 1) = (foldIn s n ||
      (decide (0 < n) && !isCont (s (n - 1)) && isCont (s n))) := by
  rw [Bool.eq_iff_iff]
  simp only [foldIn, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨k, hk, hkn, hc, hcn⟩
    by_cases hlt : k + 1 < n
    · exact Or.inl ⟨k, by omega, hlt, hc, hcn⟩
    · have he : k + 1 = n := by omega
      have hp : n - 1 = k := by omega
      exact Or.inr ⟨by omega, by simpa only [hp] using hc,
        by simpa only [he] using hcn⟩
  · rintro (⟨k, hk, hkn, hc, hcn⟩ | ⟨hn, hc, hcn⟩)
    · exact ⟨k, by omega, by omega, hc, hcn⟩
    · refine ⟨n - 1, by omega, by omega, hc, ?_⟩
      have he : n - 1 + 1 = n := by omega
      simpa only [he] using hcn

theorem section_last_all (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (n : Nat) (out : http1.head.Section) (hs : SectionIs s r n out) (j : Nat) :
    (wordAt out.last j).val = plusOne (group s r j n).getLast? := by
  by_cases hj : j < 8
  · exact hs.last j hj
  · have hlength : out.last.val.length = 8 := by simp
    have hnone : out.last.val[j]? = none := List.getElem?_eq_none (by omega)
    have hg : group s r j n = [] := by simp [group, InField, hj]
    simp [wordAt, hnone, hg, plusOne]

theorem wordAt_set {size : Usize} (a b : Std.Array U32 size) (k j : Nat) (w : U32)
    (hv : b.val = a.val.set k w) (hj : j < size.val) :
    wordAt b j = if k = j then w else wordAt a j := by
  unfold wordAt
  rw [hv, List.getElem?_set]
  by_cases he : k = j
  · subst k
    simp [hj]
  · simp [he]

theorem plusOne_eq_zero (o : Option Nat) : plusOne o = 0 ↔ o = none := by
  cases o <;> simp [plusOne]

theorem section_tables_link (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (n : Nat) (out out' : http1.head.Section) (known : Usize) (number : U32)
    (hs : SectionIs s r n out) (hshape : s n = .Field)
    (hknown : known.val = (r n).known.val) (hnum : number.val = n + 1)
    (hzero : known.val = 0 → out'.first.val = out.first.val ∧
      out'.last.val = out.last.val ∧ out'.lines.val = out.lines.val)
    (hnonzero : known.val ≠ 0 →
      out'.first.val = (if wordAt out.last known.val = 0#u32 then
        out.first.val.set known.val number else out.first.val) ∧
      out'.last.val = out.last.val.set known.val number ∧
      out'.lines.val = out.lines.val.set known.val
        (core.num.U32.wrapping_add (wordAt out.lines known.val) 1#u32)) :
    (∀ j, j < 8 → (wordAt out'.first j).val = plusOne (group s r j (n + 1)).head?) ∧
    (∀ j, j < 8 → (wordAt out'.last j).val = plusOne (group s r j (n + 1)).getLast?) ∧
    (∀ j, j < 8 → (wordAt out'.lines j).val = (group s r j (n + 1)).length) := by
  by_cases h0 : known.val = 0
  · obtain ⟨hf, hl, hc⟩ := hzero h0
    have hg : ∀ j, group s r j (n + 1) = group s r j n := by
      intro j
      have hi : InField s r j n = false := by
        by_cases hj : j = 0
        · simp [InField, hj]
        · have he : (r n).known.val ≠ j := by omega
          simp [InField, he]
      simp [group_succ, hi]
    exact ⟨fun j hj => by simpa only [wordAt, hf, hg] using hs.first j hj,
      fun j hj => by simpa only [wordAt, hl, hg] using hs.last j hj,
      fun j hj => by simpa only [wordAt, hc, hg] using hs.lines j hj⟩
  · obtain ⟨hf, hl, hc⟩ := hnonzero h0
    have ht : ∀ j, j < 8 →
        (wordAt out'.first j).val = plusOne (group s r j (n + 1)).head? ∧
        (wordAt out'.last j).val = plusOne (group s r j (n + 1)).getLast? ∧
        (wordAt out'.lines j).val = (group s r j (n + 1)).length := by
      intro j hj
      by_cases he : known.val = j
      · have hjk : known.val < 8 := by omega
        have hj0 : j ≠ 0 := by omega
        have hi : InField s r j n = true := by
          simp [InField, hshape, isField, ← hknown, he, hj0, hj]
        have hg : group s r j (n + 1) = group s r j n ++ [n] := by
          simp [group_succ, hi]
        have hz : wordAt out.last known.val = 0#u32 ↔ group s r j n = [] := by
          rw [UScalar.eq_equiv]
          change (wordAt out.last known.val).val = 0 ↔ _
          rw [hs.last known.val hjk, he, plusOne_eq_zero, List.getLast?_eq_none_iff]
        refine ⟨?_, ?_, ?_⟩
        · by_cases hlast : wordAt out.last known.val = 0#u32
          · have hv : out'.first.val = out.first.val.set known.val number := by
              simpa only [hlast, ↓reduceIte] using hf
            rw [wordAt_set out.first out'.first known.val j number hv hj, ite_eq_left he]
            simp [hnum, hg, hz.mp hlast, plusOne]
          · have hv : out'.first.val = out.first.val := by
              simpa only [hlast, ↓reduceIte] using hf
            have hne : group s r j n ≠ [] := fun h => hlast (hz.mpr h)
            have hhead : (group s r j n ++ [n]).head? = (group s r j n).head? := by
              cases hh : group s r j n with
              | nil => exact (hne hh).elim
              | cons a rest => rfl
            simpa only [wordAt, hv, hg, hhead] using hs.first j hj
        · rw [wordAt_set out.last out'.last known.val j number hl hj, ite_eq_left he]
          simp [hnum, hg, plusOne]
        · have hlength : (group s r j n).length ≤ n := by
            simpa only [group, List.length_range] using
              (List.length_filter_le (InField s r j) (List.range n))
          have hbound : n + 1 < 2 ^ 32 := by
            simpa only [hnum, UScalarTy.numBits] using number.hBounds
          have hadd : (core.num.U32.wrapping_add (wordAt out.lines known.val) 1#u32).val =
              (group s r j n).length + 1 := by
            rw [core.num.U32.wrapping_add_val_eq, hs.lines known.val hjk, he]
            simp only [UScalar.ofNatCore_val_eq, UScalar.size_def, UScalarTy.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          rw [wordAt_set out.lines out'.lines known.val j _ hc hj, ite_eq_left he, hadd]
          simp [hg]
      · have hi : InField s r j n = false := by
          simp [InField, hshape, ← hknown, he]
        have hg : group s r j (n + 1) = group s r j n := by
          simp [group_succ, hi]
        have hv : wordAt out'.first j = wordAt out.first j := by
          by_cases hlast : wordAt out.last known.val = 0#u32
          · have hv : out'.first.val = out.first.val.set known.val number := by
              simpa only [hlast, ↓reduceIte] using hf
            simpa only [he, ↓reduceIte] using wordAt_set out.first out'.first known.val j number hv hj
          · have hv : out'.first.val = out.first.val := by
              simpa only [hlast, ↓reduceIte] using hf
            simp only [wordAt, hv]
        exact ⟨by simpa only [hv, hg] using hs.first j hj,
          by simpa only [wordAt_set out.last out'.last known.val j number hl hj, he,
            ↓reduceIte, hg] using hs.last j hj,
          by simpa only [wordAt_set out.lines out'.lines known.val j _ hc hj, he,
            ↓reduceIte, hg] using hs.lines j hj⟩
    exact ⟨fun j hj => (ht j hj).1, fun j hj => (ht j hj).2.1,
      fun j hj => (ht j hj).2.2⟩

theorem link_rows_form (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (n : Nat) (out : http1.head.Section) (rows rows1 : Slice http1.lines.Row)
    (known : Usize) (number : U32) (hs : SectionIs s r n out)
    (hshape : s n = .Field) (hknown : known.val = (r n).known.val)
    (hz : known.val = 0 → rows1 = rows)
    (hnz : known.val ≠ 0 → rows1.val =
      if wordAt out.last known.val = 0#u32 then rows.val else
        rows.val.set ((wordAt out.last known.val).val - 1)
          { rows.val[(wordAt out.last known.val).val - 1]?.getD
              http1.lines.Row.EMPTY with next := number }) :
    rows1.val = match
        (if isField (s n) then (group s r (r n).known.val n).getLast? else none) with
      | none => rows.val
      | some m => rows.val.set m
          { rows.val[m]?.getD http1.lines.Row.EMPTY with next := number } := by
  simp only [hshape, isField, ↓reduceIte, ← hknown]
  by_cases h0 : known.val = 0
  · rw [hz h0, h0, group_zero]
    rfl
  · rw [hnz h0]
    have hv := section_last_all s r n out hs known.val
    cases hg : (group s r known.val n).getLast? with
    | none =>
      have hlast : wordAt out.last known.val = 0#u32 := by
        apply UScalar.eq_of_val_eq
        change (wordAt out.last known.val).val = 0
        simpa only [hg, plusOne] using hv
      simp only [hlast, ↓reduceIte]
    | some m =>
      have hval : (wordAt out.last known.val).val = m + 1 := by
        simpa only [hg, plusOne] using hv
      have hlast : wordAt out.last known.val ≠ 0#u32 := by
        intro he
        have := congrArg UScalar.val he
        change (wordAt out.last known.val).val = 0 at this
        simp only [hval] at this
        omega
      simp only [hlast, ↓reduceIte, hval, Nat.add_sub_cancel]

/-- The rows after `link` marks row `m`, when there is one, as followed by
row `number`. -/
def linkedRows (rows : List http1.lines.Row) (g : Option Nat) (number : U32) :
    List http1.lines.Row :=
  match g with
  | none => rows
  | some m => rows.set m { rows[m]?.getD http1.lines.Row.EMPTY with next := number }

theorem linkedRows_length (rows : List http1.lines.Row) (g : Option Nat) (number : U32) :
    (linkedRows rows g number).length = rows.length := by
  cases g <;> simp [linkedRows]

/-- Writing row `i` commutes with marking another row. -/
theorem linkedRows_set (rows : List http1.lines.Row) (g : Option Nat) (number : U32)
    (i : Nat) (x : http1.lines.Row) (hg : ∀ m, g = some m → i ≠ m) :
    linkedRows (rows.set i x) g number = (linkedRows rows g number).set i x := by
  cases g with
  | none => rfl
  | some m =>
    have hne := hg m rfl
    simp only [linkedRows]
    rw [List.getElem?_set_ne hne]
    exact List.set_comm _ _ hne

/-- The loop of `field_section`, from line `i` with the first `i` read. -/
theorem field_section_loop_spec (sec : Slice U8) (rows0 : Slice http1.lines.Row) (count : Usize)
    (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (hlen : count.val ≤ rows0.val.length) (hsmall : count.val < 2 ^ 32)
    (hfl : ∀ k, k < count.val →
      http1.field.field_line sec (rows0.val[k]?.getD http1.lines.Row.EMPTY) = ok (s k, r k)) :
    ∀ (i : Usize) (out : http1.head.Section) (rows : Slice http1.lines.Row) (after : Bool),
      i.val ≤ count.val → SectionIs s r i.val out → RowsAre rows0 rows s r i.val →
      after = (decide (0 < i.val) && !isCont (s (i.val - 1))) →
      ∃ out' rows', http1.head.field_section_loop sec rows count out after i = ok (out', rows') ∧
        SectionIs s r count.val out' ∧ RowsAre rows0 rows' s r count.val := by
  intro i out rows after hi hs hr ha
  generalize hd : count.val - i.val = d
  induction d generalizing i out rows after with
  | zero =>
    have he : i.val = count.val := by omega
    refine ⟨out, rows, ?_, ?_, ?_⟩
    · rw [http1.head.field_section_loop]
      simp only [UScalar.lt_equiv, show ¬ i.val < count.val from by omega, ↓reduceIte]
    · simpa only [he] using hs
    · simpa only [he] using hr
  | succ d ih =>
    have hlt : i.val < count.val := by omega
    have hrowlen : i.val < rows.val.length := by rw [hr.length]; omega
    let ni := core.num.Usize.wrapping_add i 1#usize
    have hni : ni.val = i.val + 1 := by
      dsimp only [ni]
      apply Http1Bridge.wadd_val
      have hc : count.val ≤ Usize.max := by scalar_tac
      change i.val + 1 ≤ Usize.max
      omega
    let number := UScalar.cast .U32 ni
    have hnumber : number.val = i.val + 1 := by
      dsimp only [number]
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
        simp only [UScalarTy.numBits]
        rw [hni]
        omega), hni]
    let next := UScalar.cast .Usize number
    have hnext : next.val = i.val + 1 := by
      dsimp only [next]
      rw [cast32, hnumber]
    let known := UScalar.cast .Usize (r i.val).known
    have hknown : known.val = (r i.val).known.val := by
      dsimp only [known]
      apply UScalar.cast_val_mod_pow_greater_numBits_eq
      simp only [UScalarTy.numBits]
      cases System.Platform.numBits_eq <;> omega
    -- The row is read where it is: `field_line` reads it and the result is
    -- written back before the line is linked.
    have hget : rows[i]? = some (rows.val[i.val]'hrowlen) := by
      simp [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hrowlen]
    have hfl' : http1.field.field_line sec (rows.val[i.val]'hrowlen) = ok (s i.val, r i.val) := by
      have hrest := hr.rest i.val (by omega)
      have h0 : rows0.val[i.val]? = some (rows.val[i.val]'hrowlen) := by
        rw [← hrest, List.getElem?_eq_getElem hrowlen]
      have := hfl i.val hlt
      simpa only [h0, Option.getD_some] using this
    let rows1 := rows.set_opt i (some (r i.val))
    have hrows1 : rows1.val = rows.val.set i.val (r i.val) := by
      simp only [rows1, Slice.set_opt, Slice.from_val]
      exact Http1Bridge.set_opt_some _ _ _
    let out1 := { out with bare_cr := out.bare_cr || (r i.val).bare_cr }
    let step : Result (Slice http1.lines.Row × http1.head.Section) :=
      match s i.val with
      | .Field => do
        let (o, rs) ← http1.head.link out1 rows1 known number
        ok (rs, o)
      | .WsBeforeColon => ok (rows1, { out1 with ws_colon := true })
      | .Continuation => ok (rows1, { out1 with
          continuation := true, leading := out1.leading || (i = 0#usize),
          fold := out1.fold || after })
      | .Bad => ok (rows1, { out1 with bad := true })
    let g := if isField (s i.val) then (group s r (r i.val).known.val i.val).getLast? else none
    have hg_ne : ∀ m, g = some m → i.val ≠ m := by
      intro m he
      have hf : isField (s i.val) = true := by
        cases hf : isField (s i.val) <;> simp_all [g]
      simp only [g, hf, ↓reduceIte] at he
      have hm : m ∈ group s r (r i.val).known.val i.val :=
        List.mem_of_mem_getLast? (by simp [he])
      have := ((group_mem s r (r i.val).known.val i.val m).mp hm).1
      omega
    let linked : Slice http1.lines.Row := Slice.from (linkedRows rows.val g number) (by
      rw [linkedRows_length]
      scalar_tac)
    have finish (outF : http1.head.Section) (rowsF : Slice http1.lines.Row)
        (hstep : step = ok (rowsF, outF)) (hs1 : SectionIs s r (i.val + 1) outF)
        (hm : rowsF.val = (linkedRows rows.val g number).set i.val (r i.val)) :
        ∃ out' rows', http1.head.field_section_loop sec rows count out after i = ok (out', rows') ∧
          SectionIs s r count.val out' ∧ RowsAre rows0 rows' s r count.val := by
      have hrs := rows_advance rows0 rows linked rowsF s r i.val number hr hrowlen hnumber
        (by simp only [linked, Slice.from_val]; rfl) (by simpa only [linked, Slice.from_val] using hm)
      have haf : (!isCont (s i.val)) =
          (decide (0 < next.val) && !isCont (s (next.val - 1))) := by
        simp [hnext]
      obtain ⟨out', rows', hrec, hspec, hrows⟩ :=
        ih next outF rowsF (!isCont (s i.val)) (by rw [hnext]; omega)
          (by simpa only [hnext] using hs1) (by simpa only [hnext] using hrs)
          haf (by rw [hnext]; omega)
      refine ⟨out', rows', ?_, hspec, hrows⟩
      have hb : (match s i.val with
          | .Field => ok false | .WsBeforeColon => ok false
          | .Continuation => ok true | .Bad => ok false) = ok (isCont (s i.val)) := by
        cases s i.val <;> rfl
      have hbody : http1.head.field_section_loop sec rows count out after i =
          Aeneas.Std.bind step (fun p =>
            Aeneas.Std.bind (match s i.val with
              | .Field => ok false | .WsBeforeColon => ok false
              | .Continuation => ok true | .Bad => ok false) (fun b =>
            http1.head.field_section_loop sec p.1 count p.2 (decide (¬ b = true)) next)) := by
        rw [http1.head.field_section_loop]
        simp only [UScalar.lt_equiv, hlt, ↓reduceIte, core.slice.Slice.get_mut,
          core.slice.index.Usize.get_mut, bind_ok, hget]
        cases hsh : s i.val <;>
          simp [hfl', hsh, step, out1, rows1, known, number, next, ni, lift]
        -- The `Field` case: the pair `link` gives, taken apart or not.
        all_goals congr 1
      rw [hbody, hstep, hb]
      simp only [bind_ok, dnot]
      exact hrec
    have hgroups (hshape : isField (s i.val) = false) :
        ∀ j, group s r j (i.val + 1) = group s r j i.val := by
      intro j
      simp [group_succ, InField, hshape]
    -- With no line linked, the rows are `rows1`: row `i` written.
    have hplain (hshape : isField (s i.val) = false) :
        rows1.val = (linkedRows rows.val g number).set i.val (r i.val) := by
      have hgn : g = none := by simp [g, hshape]
      rw [hrows1, hgn]
      rfl
    cases hshape : s i.val with
    | Field =>
      obtain ⟨out3, rows3, hlink, hb, hwc, hc, hl, hf, hcr, hz, hnz⟩ :=
        link_spec out1 rows1 known number
      have ht := section_tables_link s r i.val out out3 known number hs hshape hknown hnumber
        (fun h => by
          obtain ⟨h1, h2, h3, _⟩ := hz h
          exact ⟨congrArg Std.Array.val h1, congrArg Std.Array.val h2, congrArg Std.Array.val h3⟩)
        (fun h => by
          obtain ⟨h1, h2, h3, _⟩ := hnz h
          exact ⟨h1, h2, h3⟩)
      -- The rows `link` leaves, read through `rows1`, which already has row
      -- `i` written: the linked row is an earlier one.
      have hform := link_rows_form s r i.val out rows1 rows3 known number hs hshape hknown
        (fun h => (hz h).2.2.2) (fun h => (hnz h).2.2.2)
      refine finish out3 rows3 ?_ ?_ ?_
      · simp only [step, hshape, hlink, bind_ok]
        rfl
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ht.1, ht.2.1, ht.2.2⟩
        all_goals simp [out1, hb, hwc, hc, hl, hf, hcr, hs.bad, hs.ws_colon,
          hs.continuation, hs.leading, hs.fold, hs.bare_cr, List.range_succ,
          List.any_append, hshape, isBad, isWsColon, isCont, foldIn_succ]
        all_goals by_cases hz : i.val = 0 <;> simp_all [isCont]
        all_goals omega
      · rw [hform]
        change linkedRows rows1.val g number = _
        rw [hrows1]
        exact linkedRows_set rows.val g number i.val (r i.val) hg_ne
    | WsBeforeColon | Continuation | Bad =>
      refine finish (match s i.val with
        | .Field => out
        | .WsBeforeColon => { out1 with ws_colon := true }
        | .Continuation => { out1 with
            continuation := true, leading := out1.leading || (i = 0#usize),
            fold := out1.fold || after }
        | .Bad => { out1 with bad := true }) rows1 ?_ ?_ ?_
      · simp only [step, hshape]
      · simp only [hshape]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
          (fun j hj => by simpa only [hgroups (by simp [hshape, isField])] using hs.first j hj),
          (fun j hj => by simpa only [hgroups (by simp [hshape, isField])] using hs.last j hj),
          (fun j hj => by simpa only [hgroups (by simp [hshape, isField])] using hs.lines j hj)⟩
        all_goals simp [out1, hs.bad, hs.ws_colon, hs.continuation, hs.leading, hs.fold,
          hs.bare_cr, List.range_succ, List.any_append,
          hshape, isBad, isWsColon, isCont, foldIn_succ, ha]
        all_goals
          by_cases hz : i.val = 0
          · simp only [hz] at hshape
            simp [hz, hshape, UScalar.eq_equiv]
          · have hp : 0 < i.val := by omega
            simp [hp, hz]
      · exact hplain (by simp [hshape, isField])

/-- `field_section`: what the first `count` rows come to, given what
`field_line` reads on each (`s k`, `r k`). -/
theorem field_section_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (s : Nat → http1.field.Shape) (r : Nat → http1.lines.Row)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hfl : ∀ k, k < count.val →
      http1.field.field_line sec (rows.val[k]?.getD http1.lines.Row.EMPTY) = ok (s k, r k)) :
    ∃ out rows', http1.head.field_section sec rows count = ok (out, rows') ∧
      SectionIs s r count.val out ∧ RowsAre rows rows' s r count.val := by
  unfold http1.head.field_section
  apply field_section_loop_spec sec rows count s r hlen hsmall hfl 0#usize _ rows false
  · simp
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    all_goals
      intro j hj
      simp only [wordAt, Std.Array.repeat_val, List.getElem?_replicate]
      split <;> rfl
  · refine ⟨rfl, ?_, ?_⟩
    · intro k hk
      simp at hk
    · intro k hk
      rfl
  · rfl

#print axioms field_section_loop_spec
#print axioms field_section_spec

end Http1Bridge.Head
