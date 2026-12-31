import DhcpEngine.Lemmas.Server.Lib

/-! # The two scan shapes of `budget`'s broadcast checks

`nth_loop`: a scan that counts down `k` over the rows that pass `p` and
answers the value of the `k`th one, or hands the rest of the count to
`tail` past the last row (`nth_span` and its three table scans).
`and_loop`: a scan that ands the answer of every row into `ok` and answers
it at the end (`broadcast_legal`, `configured_broadcasts_legal`,
`broadcasts_legal`). Nothing here names a translated function. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace DhcpServerEffect

/-- A scan for the `k`th row from `j` that passes `p`: it answers that row's
value, or `tail` of what is left of `k` past the last row. -/
theorem nth_loop {α β : Type} (rows : List α) (hn : rows.length ≤ Usize.max) (p : α → Bool)
    (v : α → β) (L : Usize → Usize → Result β) (tail : Usize → Result β)
    (step : ∀ (k j z : Usize) (hj : j.val < rows.length), j + 1#usize = ok z →
      L k j = if p rows[j.val] then
        (if k = 0#usize then ok (v rows[j.val]) else Aeneas.Std.bind (k - 1#usize)
            (fun k1 => L k1 z))
        else L k z)
    (stop : ∀ k j : Usize, rows.length ≤ j.val → L k j = tail k) :
    ∀ k j : Usize, j.val ≤ rows.length →
      (∀ x, (((rows.drop j.val).filter p).map v)[k.val]? = some x → L k j = ok x) ∧
      ((((rows.drop j.val).filter p).map v).length ≤ k.val →
        ∃ k' : Usize, k'.val = k.val - (((rows.drop j.val).filter p).map v).length ∧
          L k j = tail k') := by
  suffices key : ∀ m (k j : Usize), rows.length - j.val = m → j.val ≤ rows.length →
      (∀ x, (((rows.drop j.val).filter p).map v)[k.val]? = some x → L k j = ok x) ∧
      ((((rows.drop j.val).filter p).map v).length ≤ k.val →
        ∃ k' : Usize, k'.val = k.val - (((rows.drop j.val).filter p).map v).length ∧
          L k j = tail k') from
    fun k j hj => key _ k j rfl hj
  intro m
  induction m with
  | zero =>
    intro k j hm hj
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨fun x hx => by simp at hx, fun _ => ⟨k, by simp, stop k j (by omega)⟩⟩
  | succ m ih =>
    intro k j hm hj
    have hjl : j.val < rows.length := by omega
    obtain ⟨z, hz, hzv⟩ := next j (by omega)
    have ihz := fun k' : Usize => ih k' z (by omega) (by omega)
    have ih' := ihz k
    rw [hzv] at ih'
    rw [step k j z hjl hz, List.drop_eq_getElem_cons hjl, List.filter_cons]
    cases hp : p rows[j.val]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih'
    · simp only [↓reduceIte, List.map_cons, List.length_cons]
      by_cases hk : k = 0#usize
      · have hk0 : k.val = 0 := by rw [hk]; rfl
        simp only [eq_true hk, ↓reduceIte]
        refine ⟨fun x hx => ?_, fun h => by omega⟩
        rw [hk0] at hx
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        rw [hx]
      · have hk0 : k.val ≠ 0 := fun h => hk (UScalar.eq_of_val_eq (by rw [h]; rfl))
        obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.sub_spec (x := k) (y := 1#usize)
          (by simp; omega))
        have hk1' : k1.val = k.val - 1 := by rw [hk1v.1]; simp
        simp only [eq_false hk, ↓reduceIte, hk1, bind_ok]
        have ih1 := ihz k1
        rw [hzv, hk1'] at ih1
        refine ⟨fun x hx => ?_, fun h => ?_⟩
        · apply ih1.1
          rw [List.getElem?_cons] at hx
          simp only [hk0, ↓reduceIte] at hx
          exact hx
        · obtain ⟨k', hk', hrun⟩ := ih1.2 (by omega)
          exact ⟨k', by omega, hrun⟩

/-- A scan for the `k`th value of `F` that hands what is left past `F` to a
scan for the value of `G`: it answers the `k`th value of `F ++ G`, or `d`
past both. -/
theorem nth_append {β : Type} (F G : List β) (d : β) (r : Result β) (k : Usize)
    (h1 : ∀ x, F[k.val]? = some x → r = ok x)
    (h2 : F.length ≤ k.val → ∃ k' : Usize, k'.val = k.val - F.length ∧ r = ok (G[k'.val]?.getD d)) :
    r = ok ((F ++ G)[k.val]?.getD d) := by
  by_cases hk : k.val < F.length
  · rw [List.getElem?_append_left hk, h1 F[k.val] (List.getElem?_eq_getElem hk),
      List.getElem?_eq_getElem hk]
    rfl
  · obtain ⟨k', hk', hr⟩ := h2 (by omega)
    rw [List.getElem?_append_right (by omega), hr, hk']

/-- A scan that ands each row's answer into `acc` and answers `acc` at the
end: it answers `true` exactly when `acc` is `true` and every row from `i`
answers `true`. `Row u b` says row `u` answers `b`. -/
theorem and_loop (n : Nat) (hn : n ≤ Usize.max) (L : Usize → Bool → Result Bool)
    (Row : Usize → Bool → Prop)
    (step : ∀ (i z : Usize) (acc : Bool), i.val < n → i + 1#usize = ok z →
      (L i acc = ok true ↔ ∃ b, Row i b ∧ L z (acc && b) = ok true))
    (stop : ∀ (i : Usize) (acc : Bool), n ≤ i.val → L i acc = ok acc) :
    ∀ (i : Usize) (acc : Bool), L i acc = ok true ↔
      acc = true ∧ ∀ u : Usize, i.val ≤ u.val → u.val < n → Row u true := by
  suffices key : ∀ m (i : Usize) (acc : Bool), n - i.val = m → (L i acc = ok true ↔
      acc = true ∧ ∀ u : Usize, i.val ≤ u.val → u.val < n → Row u true) from
    fun i acc => key _ i acc rfl
  intro m
  induction m with
  | zero =>
    intro i acc hm
    rw [stop i acc (by omega)]
    constructor
    · intro h
      exact ⟨by simpa using h, fun u hu hun => by omega⟩
    · rintro ⟨rfl, -⟩
      rfl
  | succ m ih =>
    intro i acc hm
    have hi : i.val < n := by omega
    obtain ⟨z, hz, hzv⟩ := next i (by omega)
    rw [step i z acc hi hz]
    constructor
    · rintro ⟨b, hrow, hl⟩
      obtain ⟨hab, hall⟩ := (ih z (acc && b) (by omega)).1 hl
      rw [Bool.and_eq_true] at hab
      obtain ⟨rfl, rfl⟩ := hab
      refine ⟨rfl, fun u hu hun => ?_⟩
      by_cases he : u.val = i.val
      · rw [show u = i from UScalar.eq_of_val_eq he]
        exact hrow
      · exact hall u (by omega) hun
    · rintro ⟨rfl, hall⟩
      refine ⟨true, hall i (Nat.le_refl _) hi, (ih z true (by omega)).2 ⟨rfl, fun u hu hun => ?_⟩⟩
      exact hall u (by omega) hun

/-- A scan that adds one to `acc` for each row that passes `p` and answers
`acc` at the end: it answers `acc` plus the rows from `j` that pass `p`
(`count_explicit`, `count_clients`, `count_classes`, `count_subnets`). -/
theorem count_loop {α : Type} (rows : List α) (hn : rows.length ≤ Usize.max) (p : α → Bool)
    (L : Usize → Usize → Result Usize)
    (step : ∀ (acc j z : Usize) (hj : j.val < rows.length), j + 1#usize = ok z →
      L acc j = if p rows[j.val] then Aeneas.Std.bind (acc + 1#usize) (fun a1 => L a1 z)
        else L acc z)
    (stop : ∀ acc j : Usize, rows.length ≤ j.val → L acc j = ok acc) :
    ∀ acc j : Usize, j.val ≤ rows.length → acc.val + (rows.length - j.val) ≤ Usize.max →
      ∃ x, L acc j = ok x ∧ x.val = acc.val + ((rows.drop j.val).filter p).length := by
  suffices key : ∀ m (acc j : Usize), rows.length - j.val = m → j.val ≤ rows.length →
      acc.val + (rows.length - j.val) ≤ Usize.max →
      ∃ x, L acc j = ok x ∧ x.val = acc.val + ((rows.drop j.val).filter p).length from
    fun acc j => key _ acc j rfl
  intro m
  induction m with
  | zero =>
    intro acc j hm hj hacc
    rw [stop acc j (by omega), List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ m ih =>
    intro acc j hm hj hacc
    have hjl : j.val < rows.length := by omega
    obtain ⟨z, hz, hzv⟩ := next j (by omega)
    rw [step acc j z hjl hz, List.drop_eq_getElem_cons hjl, List.filter_cons]
    have hlen : ((rows.drop (j.val + 1)).filter p).length ≤ rows.length - (j.val + 1) :=
      le_trans (List.length_filter_le _ _) (by simp)
    cases hp : p rows[j.val]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨x, hx, hxv⟩ := ih acc z (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hzv]⟩
    · simp only [↓reduceIte, List.length_cons]
      obtain ⟨a1, ha1, ha1v⟩ := next acc (by omega)
      rw [ha1, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih a1 z (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, ha1v, hzv]; omega⟩

end DhcpServerEffect
