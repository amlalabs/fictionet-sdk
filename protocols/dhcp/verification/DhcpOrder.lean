import DhcpEncode

/-! # Reply option ordering (`order_reply_options`)

Proves `dhcp.order_reply_options` in `protocols/dhcp/src/dhcp.rs` against RFC 2132
§3.3 (subnet mask option 1 before router option 3) and RFC 2132 §9.8 (requested
options in the client's parameter request list order, normalized by
`Dhcp.normalizePrl`):

* `order_reply_options_spec`: `order_reply_options prl options` terminates and
  returns a permutation `options'` of `options` such that:
  1. if both codes 1 and 3 appear, code 1 precedes code 3;
  2. filtering the codes of `options'` to `Dhcp.normalizePrl (wire prl)` yields
     them in `Dhcp.normalizePrl (wire prl)` order.
* `reply_encode_sound`: encoding `options'` with `encode_message` (when
  `fixed.overload = .None`) yields a payload satisfying `Dhcp.InRequestedOrder`,
  `Dhcp.ServerBytesMust`, `Dhcp.ServerOrderMust`, and `Dhcp.ReplyOk`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind DhcpEncode

namespace DhcpOrder

private theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

private theorem bind_ok₃ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  rw [bind_ok]; rfl

private theorem eraseDups_nodup {α : Type _} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: xs => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨fun hm => by have := (List.mem_filter.mp (List.mem_eraseDups.mp hm)).2; simp at this,
      eraseDups_nodup _⟩
termination_by l => l.length
decreasing_by
  have := List.length_filter_le (fun b => !(b == a)) xs
  simp only [List.length_cons]; omega

private theorem eraseDups_of_nodup {α : Type _} [BEq α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.eraseDups_cons]
    have hf : xs.filter (fun b => !(b == a)) = xs :=
      List.filter_eq_self.mpr fun b hb => by
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        exact fun he => h.1 (he ▸ hb)
    rw [hf, eraseDups_of_nodup h.2]
termination_by l => l.length
decreasing_by
  simp

private theorem mem_of_idxOf?_eq_some {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α} {i : Nat}, l.idxOf? a = some i → a ∈ l
  | [], _, _, h => by simp [List.idxOf?] at h
  | x :: xs, a, i, h => by
    rw [List.idxOf?_cons] at h
    cases hbeq : (x == a) with
    | true =>
      have := beq_iff_eq.mp hbeq
      subst this; exact List.mem_cons_self
    | false =>
      cases hx : xs.idxOf? a with
      | none => simp [hbeq, hx] at h
      | some j => exact List.mem_cons_of_mem _ (mem_of_idxOf?_eq_some hx)

private theorem idxOf?_eq_some_of_mem {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ i, l.idxOf? a = some i
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    rw [List.idxOf?_cons]
    cases hbeq : (x == a) with
    | true => exact ⟨0, rfl⟩
    | false =>
      rcases List.mem_cons.mp h with rfl | h'
      · simp at hbeq
      · obtain ⟨j, hj⟩ := idxOf?_eq_some_of_mem h'
        exact ⟨j + 1, by simp [hj]⟩

private theorem idxOf_getElem_of_nodup {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (i : Nat) (h : i < l.length), l.idxOf (l[i]'h) = i
  | [], _, _, h => by simp at h
  | x :: xs, hnd, 0, _ => by simp
  | x :: xs, hnd, i + 1, h => by
    rw [List.nodup_cons] at hnd
    have hne : x ≠ xs[i]'(by simpa using h) := fun he => hnd.1 (he ▸ List.getElem_mem _)
    simp only [List.getElem_cons_succ, List.idxOf_cons, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, ↓reduceIte, idxOf_getElem_of_nodup hnd.2 i (by simpa using h)]

private theorem idxOf_append_not_mem {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ (l₁ l₂ : List α) (a : α), a ∉ l₁ → (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a
  | [], _, _, _ => by simp
  | x :: xs, l₂, a, h => by
    have hne : x ≠ a := fun he => h (he ▸ List.mem_cons_self)
    have h' : a ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [List.cons_append, List.idxOf_cons, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, ↓reduceIte, idxOf_append_not_mem xs l₂ a h', List.length_cons]
    omega

private theorem idxOf_le_getElem {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α} {i : Nat} (h : i < l.length), l[i]'h = a → l.idxOf a ≤ i
  | [], _, _, h, _ => by simp at h
  | x :: xs, a, 0, _, he => by simp at he; subst he; simp
  | x :: xs, a, i + 1, h, he => by
    simp only [List.idxOf_cons]
    by_cases hx : x = a
    · simp [hx]
    · simp only [beq_eq_false_iff_ne.mpr hx, Bool.false_eq_true, ↓reduceIte]
      have := idxOf_le_getElem (l := xs) (i := i) (by simpa using h) he
      omega

private theorem idxOf_of_idxOf?_some {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α} {i : Nat}, l.idxOf? a = some i → l.idxOf a = i
  | [], _, _, h => by simp [List.idxOf?] at h
  | x :: xs, a, i, h => by
    rw [List.idxOf?_cons] at h
    cases hbeq : (x == a) with
    | true =>
      have := beq_iff_eq.mp hbeq
      subst this; simp at h; subst h; simp
    | false =>
      simp only [hbeq, List.idxOf_cons, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hx : xs.idxOf? a with
      | none => simp [hx] at h
      | some j =>
        simp only [hx, Option.map_some, Option.some.injEq] at h
        rw [idxOf_of_idxOf?_some hx, h]

private theorem getElem_of_idxOf?_some {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {a : α} {i : Nat}, l.idxOf? a = some i → ∃ (h : i < l.length), l[i]'h = a
  | [], _, _, h => by simp [List.idxOf?] at h
  | x :: xs, a, i, h => by
    rw [List.idxOf?_cons] at h
    cases hbeq : (x == a) with
    | true =>
      have := beq_iff_eq.mp hbeq
      subst this; simp at h; subst h; exact ⟨by simp, rfl⟩
    | false =>
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      cases hx : xs.idxOf? a with
      | none => simp [hx] at h
      | some j =>
        simp only [hx, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hj, hge⟩ := getElem_of_idxOf?_some hx
        exact ⟨by simp; omega, hge⟩

private theorem normalizePrl_nodup (l : List UInt8) : (Dhcp.normalizePrl l).Nodup := by
  unfold Dhcp.normalizePrl
  dsimp only
  have hnd := eraseDups_nodup l
  cases h1 : l.eraseDups.idxOf? 1 with
  | none => exact hnd
  | some i1 =>
    cases h3 : l.eraseDups.idxOf? 3 with
    | none => exact hnd
    | some i3 =>
      by_cases hlt : i3 < i1
      · simp only [hlt, ↓reduceIte]
        set w1 := l.eraseDups.filter (· != 1)
        have hnd_w1 : w1.Nodup := hnd.filter _
        have h1_not_w1 : (1 : UInt8) ∉ w1 := by simp [w1]
        rw [List.append_assoc, List.nodup_append]
        refine ⟨hnd_w1.sublist (List.take_sublist _ _), ?_, ?_⟩
        · rw [List.singleton_append, List.nodup_cons]
          exact ⟨fun hm => h1_not_w1 (List.mem_of_mem_drop hm), hnd_w1.sublist (List.drop_sublist _ _)⟩
        · intro a ha b hb heq; subst heq
          rw [List.singleton_append, List.mem_cons] at hb
          rcases hb with rfl | hb'
          · exact h1_not_w1 (List.mem_of_mem_take ha)
          · have hsp : w1.take (w1.idxOf 3) ++ w1.drop (w1.idxOf 3) = w1 := List.take_append_drop _ _
            rw [← hsp, List.nodup_append] at hnd_w1
            exact hnd_w1.2.2 a ha a hb' rfl
      · simp [hlt, hnd]

/-! ## `find_option` and `move_option_to` -/

private theorem find_option_loop_spec (options : Slice dhcp.OptionEntry) (code : U8) :
    ∀ k (i : Usize), options.val.length - i.val = k → i.val ≤ options.val.length →
      ∃ idx, dhcp.find_option_loop options code i = ok idx ∧
        i.val ≤ idx.val ∧ idx.val ≤ options.val.length ∧
        (∀ j (hj : j < options.val.length), i.val ≤ j → j < idx.val → options.val[j].code ≠ code) ∧
        (∀ (h : idx.val < options.val.length), (options.val[idx.val]'h).code = code) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [dhcp.find_option_loop]
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    simp only [hnot, ↓reduceIte]
    exact ⟨Slice.len options, rfl, by change i.val ≤ options.val.length; omega, le_refl _,
      fun j hj hge hlt => by omega, fun h => by change options.val.length < options.val.length at h; omega⟩
  | succ k ih =>
    intro i hk hi
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    rw [dhcp.find_option_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
    split
    · rename_i hEq
      exact ⟨i, rfl, le_refl _, by omega, fun _ _ h1 h2 => by omega, fun _ => hEq⟩
    · rename_i hEq
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2, bind_ok]
      obtain ⟨idx, hidx, hge, hle, hne, hfound⟩ := ih i2 (by omega) (by omega)
      refine ⟨idx, hidx, by omega, hle, ?_, hfound⟩
      intro j hj h1 h2
      by_cases hji : j = i.val
      · subst hji; exact hEq
      · exact hne j hj (by omega) h2

theorem find_option_spec (options : Slice dhcp.OptionEntry) (from_ : Usize) (code : U8)
    (hfrom : from_.val ≤ options.val.length) :
    ∃ idx, dhcp.find_option options from_ code = ok idx ∧
      from_.val ≤ idx.val ∧ idx.val ≤ options.val.length ∧
      (∀ j (hj : j < options.val.length), from_.val ≤ j → j < idx.val → options.val[j].code ≠ code) ∧
      (∀ (h : idx.val < options.val.length), (options.val[idx.val]'h).code = code) :=
  find_option_loop_spec options code (options.val.length - from_.val) from_ rfl hfrom

/-- Pure list rotation moving element at `idx` forward to `dst` (`dst ≤ idx < l.length`). -/
def moveTo {α : Type _} (l : List α) (dst idx : Nat) (h : idx < l.length) : List α :=
  l.take dst ++ [l[idx]'h] ++ (l.drop dst).take (idx - dst) ++ l.drop (idx + 1)

theorem moveTo_length {α : Type _} (l : List α) (dst idx : Nat) (hd : dst ≤ idx) (h : idx < l.length) :
    (moveTo l dst idx h).length = l.length := by
  simp [moveTo]; omega

theorem moveTo_perm {α : Type _} (l : List α) (dst idx : Nat) (hd : dst ≤ idx) (h : idx < l.length) :
    (moveTo l dst idx h).Perm l := by
  have hsplit : l = l.take dst ++ ((l.drop dst).take (idx - dst) ++ ([l[idx]'h] ++ l.drop (idx + 1))) := by
    have h1 : (l.drop dst).take (idx - dst) ++ (l.drop dst).drop (idx - dst) = l.drop dst :=
      List.take_append_drop _ _
    have h2 : (l.drop dst).drop (idx - dst) = l[idx]'h :: l.drop (idx + 1) := by
      rw [List.drop_drop, (by omega : dst + (idx - dst) = idx), List.drop_eq_getElem_cons h]
    rw [List.singleton_append, ← h2, h1, List.take_append_drop]
  conv_rhs => rw [hsplit]
  unfold moveTo
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc ([l[idx]'h]), ← List.append_assoc ((l.drop dst).take (idx - dst))]
  apply List.Perm.append_right
  exact List.perm_append_comm

theorem moveTo_self {α : Type _} (l : List α) (dst : Nat) (h : dst < l.length) :
    moveTo l dst dst h = l := by
  unfold moveTo
  simp only [Nat.sub_self, List.take_zero, List.append_nil, List.append_assoc, List.singleton_append]
  rw [← List.drop_eq_getElem_cons h, List.take_append_drop]

private theorem getElem_moveTo {α : Type _} (xs : List α) (d x : Nat) (hdx : d ≤ x) (hx : x < xs.length)
    (m : Nat) (hm : m < xs.length) :
    (moveTo xs d x hx)[m]'(by rw [moveTo_length xs d x hdx hx]; exact hm) =
    if m < d then xs[m]'hm
    else if m = d then xs[x]'hx
    else if m ≤ x then xs[m - 1]'(by omega)
    else xs[m]'hm := by
  have heq : moveTo xs d x hx = xs.take d ++ [xs[x]'hx] ++ (xs.drop d).take (x - d) ++ xs.drop (x + 1) := rfl
  have hlen1 : (xs.take d).length = d := by simp; omega
  have hlen2 : (xs.take d ++ [xs[x]'hx]).length = d + 1 := by simp [hlen1]
  have hlen3 : (xs.take d ++ [xs[x]'hx] ++ (xs.drop d).take (x - d)).length = x + 1 := by
    simp; omega
  simp only [heq]
  by_cases h1 : m < d
  · simp only [h1, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_append_left (by omega), List.getElem_take]
  · by_cases h2 : m = d
    · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_right (by omega)]
      simp [hlen1]
    · by_cases h3 : m ≤ x
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [hlen2, List.getElem_take, List.getElem_drop]
        congr 1; omega
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen3, List.getElem_drop]
        congr 1; omega

private theorem list_swap_step {α : Type _} (l : List α) (j : Nat) (hj0 : 0 < j) (hj : j < l.length) :
    let i := j - 1
    (l.set i (l[j]'hj)).set j (l[i]'(by omega)) = moveTo l i j hj := by
  intro i
  apply List.ext_getElem
  · rw [List.length_set, List.length_set, moveTo_length l i j (by omega) hj]
  · intro k hk1 hk2
    rw [List.length_set, List.length_set] at hk1
    rw [getElem_moveTo l i j (by omega) hj k hk1]
    by_cases hk_lt : k < i
    · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; simp [hk_lt]
    · by_cases hk_i : k = i
      · subst hk_i; rw [List.getElem_set_ne (by omega), List.getElem_set_self]; simp
      · by_cases hk_j : k = j
        · subst hk_j; rw [List.getElem_set_self]
          simp only [hk_lt, hk_i, le_refl, ↓reduceIte]; rfl
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
          have hnotle : ¬ k ≤ j := by omega
          simp only [hk_lt, hk_i, hnotle, ↓reduceIte]

private theorem moveTo_trans {α : Type _} (l : List α) (dst j : Nat)
    (hd : dst < j) (hj : j < l.length) :
    let l1 := moveTo l (j - 1) j hj
    moveTo l1 dst (j - 1) (by rw [moveTo_length l (j - 1) j (by omega) hj]; omega) =
      moveTo l dst j hj := by
  intro l1
  have hl1 : l1.length = l.length := moveTo_length l (j - 1) j (by omega) hj
  apply List.ext_getElem
  · rw [moveTo_length l1 dst (j - 1) (by omega) (by omega), hl1, moveTo_length l dst j (by omega) hj]
  · intro k hk1 hk2
    rw [moveTo_length l dst j (by omega) hj] at hk2
    have hl1_get : ∀ m (hm : m < l.length), l1[m]'(by omega) =
        if m = j - 1 then l[j]'hj else if m = j then l[j - 1]'(by omega) else l[m]'hm := by
      intro m hm
      have hsw := list_swap_step l j (by omega) hj
      have h1 : l1 = (l.set (j - 1) (l[j]'hj)).set j (l[j - 1]'(by omega)) := hsw.symm
      simp only [h1]
      by_cases hm1 : m = j - 1
      · subst hm1; rw [List.getElem_set_ne (by omega), List.getElem_set_self]; simp
      · by_cases hm2 : m = j
        · subst hm2; rw [List.getElem_set_self]; simp [hm1]
        · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]; simp [hm1, hm2]
    rw [getElem_moveTo l1 dst (j - 1) (by omega) (by omega) k (by omega),
      getElem_moveTo l dst j (by omega) hj k hk2]
    by_cases h1 : k < dst
    · simp only [h1, ↓reduceIte, hl1_get k hk2]; split <;> [omega; (split <;> [omega; rfl])]
    · by_cases h2 : k = dst
      · simp only [h2, ↓reduceIte, hl1_get (j - 1) (by omega)]; simp
      · by_cases h3 : k ≤ j - 1
        · simp only [h1, h2, h3, (by omega : k ≤ j), ↓reduceIte, hl1_get (k - 1) (by omega)]
          split <;> [omega; (split <;> [omega; rfl])]
        · by_cases h4 : k = j
          · subst k; simp only [h1, h2, h3, le_refl, ↓reduceIte, hl1_get j hk2]
            have : ¬ j = j - 1 := by omega
            simp [this]
          · simp only [h1, h2, h3, ↓reduceIte, hl1_get k hk2]
            split <;> [omega; (split <;> [omega; rfl])]

private theorem move_option_to_loop_spec :
    ∀ k (options : Slice dhcp.OptionEntry) (dst j : Usize),
      j.val - dst.val = k → dst.val ≤ j.val → ∀ (hj : j.val < options.val.length),
      ∃ options', dhcp.move_option_to_loop options dst j = ok options' ∧
        options'.val = moveTo options.val dst.val j.val hj := by
  intro k
  induction k with
  | zero =>
    intro options dst j hk hd hj
    rw [dhcp.move_option_to_loop]
    have hnot : ¬ (j > dst) := by change ¬ (dst.val < j.val); omega
    have heq : dst.val = j.val := by omega
    simp only [hnot, ↓reduceIte]
    refine ⟨options, rfl, ?_⟩
    simp only [← heq]; exact (moveTo_self options.val dst.val (by omega)).symm
  | succ k ih =>
    intro options dst j hk hd hj
    have hgt : j > dst := by change dst.val < j.val; omega
    rw [dhcp.move_option_to_loop]
    simp only [hgt, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.sub_spec (x := j) (y := 1#usize) (by change 1 ≤ j.val; omega))
    have hiv' : i.val = j.val - 1 := by have h1 := hiv.1; change i.val = j.val - 1 at h1; exact h1
    rw [hi, bind_ok]
    -- Unfold Slice.swap directly
    have hswap : ∃ options1, core.slice.Slice.swap options i j = ok options1 ∧
        options1.val = moveTo options.val (j.val - 1) j.val hj := by
      unfold core.slice.Slice.swap
      rw [slice_idx options i (by omega), bind_tc_ok, slice_idx options j hj, bind_tc_ok]
      obtain ⟨s1, hs1, hs1v⟩ := slice_update_ok options i (options.val[j.val]'hj) (by omega)
      obtain ⟨s2, hs2, hs2v⟩ := slice_update_ok s1 j (options.val[i.val]'(by omega)) (by rw [hs1v, List.length_set]; exact hj)
      rw [hs1, bind_tc_ok, hs2]
      refine ⟨s2, rfl, ?_⟩
      simp only [hs2v, hs1v, hiv']
      exact list_swap_step options.val j.val (by omega) hj
    obtain ⟨options1, hsw, ho1v⟩ := hswap
    rw [hsw, bind_ok]
    have hl1 : options1.val.length = options.val.length := by
      rw [ho1v]; exact moveTo_length options.val (j.val - 1) j.val (by omega) hj
    obtain ⟨options', hrec, ho'v⟩ := ih options1 dst i (by omega) (by omega) (by omega)
    refine ⟨options', hrec, ?_⟩
    rw [ho'v]
    simp only [ho1v, hiv']
    exact moveTo_trans options.val dst.val j.val (by omega) hj

theorem move_option_to_spec (options : Slice dhcp.OptionEntry) (dst idx : Usize)
    (hd : dst.val ≤ idx.val) (hidx : idx.val < options.val.length) :
    ∃ options', dhcp.move_option_to options dst idx = ok options' ∧
      options'.val = moveTo options.val dst.val idx.val hidx :=
  move_option_to_loop_spec (idx.val - dst.val) options dst idx rfl hd hidx

/-! ## `order_reply_options` against `Dhcp.normalizePrl` -/

private theorem order_loop0_spec (prl : Slice U8) :
    ∀ k (h1 h3 : Bool) (i : Usize), prl.val.length - i.val = k → i.val ≤ prl.val.length →
      dhcp.order_reply_options_loop0 prl h1 h3 i =
        ok (h1 || (prl.val.drop i.val).contains 1#u8, h3 || (prl.val.drop i.val).contains 3#u8) := by
  intro k
  induction k with
  | zero =>
    intro h1 h3 i hk hi
    rw [dhcp.order_reply_options_loop0]
    have hnot : ¬ (i < Slice.len prl) := by change ¬ (i.val < prl.val.length); omega
    have hdrop : prl.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [hnot, hdrop]
  | succ k ih =>
    intro h1 h3 i hk hi
    have hlt : i.val < prl.val.length := by omega
    have hlt_u : i < Slice.len prl := hlt
    rw [dhcp.order_reply_options_loop0]
    simp only [hlt_u, ↓reduceIte, DhcpArea.idx prl i hlt, bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1v' : i1.val = i.val + 1 := by simpa using hi1v
    split
    · rename_i h1e
      rw [bind_ok]
      split
      · rename_i h3e
        exfalso; rw [h1e] at h3e; exact absurd h3e (by decide)
      · rename_i h3ne
        rw [bind_ok, hi1, bind_ok, ih true h3 i1 (by omega) (by omega),
          List.drop_eq_getElem_cons hlt, hi1v']
        simp [h1e]
    · rename_i h1ne
      rw [bind_ok]
      split
      · rename_i h3e
        rw [bind_ok, hi1, bind_ok, ih h1 true i1 (by omega) (by omega),
          List.drop_eq_getElem_cons hlt, hi1v']
        simp [h3e]
      · rename_i h3ne
        rw [bind_ok, hi1, bind_ok, ih h1 h3 i1 (by omega) (by omega), hi1v',
          List.drop_eq_getElem_cons hlt]
        simp only [List.contains_cons, beq_eq_false_iff_ne.mpr (Ne.symm h1ne),
          beq_eq_false_iff_ne.mpr (Ne.symm h3ne), Bool.false_or]

/-- Pure step emitting code `c` (if present in `l.drop dst`) to index `dst`. -/
private def emitCode (l : List dhcp.OptionEntry) (dst : Nat) (c : U8) : List dhcp.OptionEntry × Nat :=
  match (l.drop dst).findIdx? (fun e => e.code == c) with
  | none => (l, dst)
  | some rel =>
    if h : dst + rel < l.length then (moveTo l dst (dst + rel) h, dst + 1)
    else (l, dst)

private theorem find_move_bind {α : Type} (options : Slice dhcp.OptionEntry) (dst : Usize) (c : U8)
    (hd : dst.val ≤ options.val.length) (k : Slice dhcp.OptionEntry → Usize → Result α) :
    ∃ options' dst',
      (do
        let idx ← dhcp.find_option options dst c
        let i4 := Slice.len options
        let (o2, d2) ←
          if idx < i4 then do
            let options2 ← dhcp.move_option_to options dst idx
            let dst2 ← dst + 1#usize
            ok (options2, dst2)
          else ok (options, dst)
        k o2 d2) = k options' dst' ∧
      (options'.val, dst'.val) = emitCode options.val dst.val c := by
  obtain ⟨idx, hidx, hge, hle, hne, hfound⟩ := find_option_spec options dst c hd
  rw [hidx, bind_ok]
  by_cases hlt : idx < Slice.len options
  · have hlt' : idx.val < options.val.length := hlt
    have hfind : (options.val.drop dst.val).findIdx? (fun e => e.code == c) = some (idx.val - dst.val) := by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by simp; omega, ?_, fun j hj => ?_⟩
      · simp [List.getElem_drop, (by omega : dst.val + (idx.val - dst.val) = idx.val), hfound hlt']
      · simp only [List.getElem_drop, beq_iff_eq]
        exact hne (dst.val + j) (by omega) (by omega) (by omega)
    obtain ⟨options2, hmv, ho2v⟩ := move_option_to_spec options dst idx hge hlt'
    obtain ⟨dst2, hdst2, hdst2v⟩ := Library.ok_of_spec (Usize.add_spec (x := dst) (y := 1#usize) (by scalar_tac))
    have hdst2v' : dst2.val = dst.val + 1 := by simpa using hdst2v
    simp only [hlt, ↓reduceIte, hmv, bind_ok, hdst2]
    refine ⟨options2, dst2, rfl, ?_⟩
    simp only [emitCode, hfind, (by omega : dst.val + (idx.val - dst.val) = idx.val), hlt', ↓reduceDIte, ho2v, hdst2v']
  · have heq : idx.val = options.val.length := by
      have : ¬ idx.val < options.val.length := hlt; omega
    have hnone : (options.val.drop dst.val).findIdx? (fun e => e.code == c) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      rw [List.length_drop] at hj
      rw [List.getElem_drop, beq_eq_false_iff_ne]
      exact hne (dst.val + j) (by omega) (by omega) (by omega)
    simp only [hlt, ↓reduceIte, bind_ok]
    exact ⟨options, dst, rfl, by simp [emitCode, hnone]⟩

private theorem find_move_eq_emitCode (options : Slice dhcp.OptionEntry) (dst : Usize) (c : U8)
    (hd : dst.val ≤ options.val.length) :
    ∃ options' dst',
      (do
        let idx ← dhcp.find_option options dst c
        let i5 := Slice.len options
        if idx < i5 then do
          let options2 ← dhcp.move_option_to options dst idx
          let dst2 ← dst + 1#usize
          ok (options2, dst2)
        else ok (options, dst)) = ok (options', dst') ∧
      (options'.val, dst'.val) = emitCode options.val dst.val c := by
  obtain ⟨o', d', h, hv⟩ := find_move_bind options dst c hd (fun o d => ok (o, d))
  refine ⟨o', d', ?_, hv⟩
  obtain ⟨idx, hidx, hge, hle, hne, hfound⟩ := find_option_spec options dst c hd
  rw [hidx, bind_ok] at h ⊢
  by_cases hlt : idx < Slice.len options
  · have hlt' : idx.val < options.val.length := hlt
    obtain ⟨o2, hmv, _⟩ := move_option_to_spec options dst idx hge hlt'
    obtain ⟨d2, hd2, _⟩ := Library.ok_of_spec (Usize.add_spec (x := dst) (y := 1#usize) (by scalar_tac))
    simp only [hlt, ↓reduceIte, hmv, bind_ok, hd2] at h ⊢
    exact h
  · simp only [hlt, ↓reduceIte, bind_ok] at h ⊢
    exact h

/-- Sequence of distinct codes emitted by `order_reply_options_loop1` from index `i` onward,
given `seen` set of already-emitted codes and `has1`/`has3`. -/
private def loop1Codes (prl : List U8) (has1 has3 : Bool) (seen : U8 → Bool) : List U8 → List U8
  | [] => []
  | code :: rest =>
    if seen code then loop1Codes prl has1 has3 seen rest
    else
      let seen1 := fun x => if x = code then true else seen x
      if code = 3#u8 ∧ has1 ∧ !seen1 1#u8 then
        let seen2 := fun x => if x = 1#u8 then true else seen1 x
        1#u8 :: 3#u8 :: loop1Codes prl has1 has3 seen2 rest
      else if code = 1#u8 ∧ has3 ∧ seen1 3#u8 then
        loop1Codes prl has1 has3 seen1 rest
      else
        code :: loop1Codes prl has1 has3 seen1 rest

private theorem loop1_exec (prl : Slice U8) (has1 has3 : Bool) :
    ∀ k (options : Slice dhcp.OptionEntry) (seen : Array Bool 256#usize) (dst i : Usize),
      prl.val.length - i.val = k → i.val ≤ prl.val.length → dst.val ≤ options.val.length →
      ∃ options',
        dhcp.order_reply_options_loop1 prl options seen has1 has3 dst i = ok options' ∧
        options'.val = ((loop1Codes prl.val has1 has3 (fun c => seen.val[c.val]'(by rw [seen.property]; have := u8_lt c; simp; omega))
          (prl.val.drop i.val)).foldl (fun st c => emitCode st.1 st.2 c) (options.val, dst.val)).1 := by
  intro k
  induction k with
  | zero =>
    intro options seen dst i hk hi hdst
    rw [dhcp.order_reply_options_loop1]
    have hnot : ¬ (i < Slice.len prl) := by change ¬ (i.val < prl.val.length); omega
    have hdrop : prl.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [hnot, hdrop, loop1Codes]
  | succ k ih =>
    intro options seen dst i hk hi hdst
    have hlt : i.val < prl.val.length := by omega
    have hlt_u : i < Slice.len prl := hlt
    rw [dhcp.order_reply_options_loop1]
    simp only [hlt_u, ↓reduceIte, DhcpArea.idx prl i hlt, bind_ok, lift, bind_ok]
    set code := prl.val[i.val]
    set ci : Usize := UScalar.cast .Usize code
    have hci : ci.val = code.val := cast_val code
    have hci_lt : ci.val < 256 := by rw [hci]; exact u8_lt code
    have hidx_seen := array_idx seen (UScalar.cast .Usize (prl.val[i.val]'hlt)) (by have := cast_val (prl.val[i.val]'hlt); have := u8_lt (prl.val[i.val]'hlt); simp; omega)
    simp only [hidx_seen, bind_ok]
    obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    rw [List.drop_eq_getElem_cons hlt, loop1Codes]
    have hci' : (UScalar.cast .Usize (prl.val[i.val]'hlt)).val = code.val := cast_val code
    have hseen_c : seen.val[(UScalar.cast .Usize (prl.val[i.val]'hlt)).val]'(by rw [seen.property]; have := u8_lt code; simp [hci']; omega) =
        seen.val[code.val]'(by rw [seen.property]; have := u8_lt code; simp; omega) := by
      simp only [hci']
    rw [hseen_c]
    cases hs : seen.val[code.val]'(by rw [seen.property]; have := u8_lt code; simp; omega) with
    | true =>
      simp only [↓reduceIte, hi3, bind_ok]
      obtain ⟨options', hrec, ho'v⟩ := ih options seen dst i3 (by omega) (by omega) hdst
      exact ⟨options', hrec, by simpa [hi3v'] using ho'v⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hseen2_upd := array_update_ok seen (UScalar.cast .Usize (prl.val[i.val]'hlt)) true (by have := u8_lt code; simp [hci']; omega)
      obtain ⟨seen2, hseen2, hseen2v⟩ := hseen2_upd
      rw [hseen2, bind_ok, array_idx seen2 1#usize (by simp), bind_ok]
      have hseen2_fun : (fun c : U8 => seen2.val[c.val]'(by rw [seen2.property]; have := u8_lt c; simp; omega)) =
          (fun x => if x = code then true else seen.val[x.val]'(by rw [seen.property]; have := u8_lt x; simp; omega)) := by
        funext x
        by_cases hx : x = code
        · subst hx; simp [hseen2v, hci']
        · have hne : (UScalar.cast .Usize (prl.val[i.val]'hlt)).val ≠ x.val := by
            rw [hci']; intro h; exact hx ((DhcpArea.u8_eq_iff _ _).mpr h.symm)
          simp only [hx, ↓reduceIte, hseen2v]
          exact List.getElem_set_ne hne _
      have hb1_eq : seen2.val[(1#usize).val]'(by rw [seen2.property]; simp) =
          (if 1#u8 = code then true else seen.val[(1#u8).val]'(by rw [seen.property]; simp)) := by
        have := congrFun hseen2_fun 1#u8; simpa using this
      split
      · rename_i hcond
        have hc3 : code = 3#u8 ∧ has1 = true ∧ (!(if 1#u8 = code then true else seen.val[(1#u8).val]'(by rw [seen.property]; simp))) = true := by
          rw [hb1_eq] at hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          refine ⟨hcond.1.1, hcond.1.2, ?_⟩
          cases h : (if 1#u8 = code then true else seen.val[(1#u8).val]'(by rw [seen.property]; simp))
          · rfl
          · exact absurd h hcond.2
        obtain ⟨seen3, hseen3, hseen3v⟩ := array_update_ok seen2 1#usize true (by simp)
        rw [hseen3, bind_ok]
        have hseen3_fun : (fun c : U8 => seen3.val[c.val]'(by rw [seen3.property]; have := u8_lt c; simp; omega)) =
            (fun x => if x = 1#u8 then true else if x = code then true else seen.val[x.val]'(by rw [seen.property]; have := u8_lt x; simp; omega)) := by
          funext x
          by_cases hx : x = 1#u8
          · subst hx; simp [hseen3v]
          · have hne : (1#usize).val ≠ x.val := by intro h; exact hx ((DhcpArea.u8_eq_iff _ _).mpr (by simpa using h.symm))
            have h2 := congrFun hseen2_fun x
            simp only [hx, ↓reduceIte, hseen3v]
            rw [List.getElem_set_ne hne]
            exact h2
        obtain ⟨o2, d2, hemit1, hemit1v⟩ := find_move_bind options dst 1#u8 hdst
          (fun options2 dst2 => do
            let b2 ← Array.index_usize seen3 3#usize
            let (s, i5) ←
              if ((prl.val[i.val]'hlt = 1#u8) && has3) && b2 then ok (options2, dst2)
              else do
                let idx ← dhcp.find_option options2 dst2 (prl.val[i.val]'hlt)
                let i6 := Slice.len options2
                if idx < i6 then do
                  let options3 ← dhcp.move_option_to options2 dst2 idx
                  let dst3 ← dst2 + 1#usize
                  ok (options3, dst3)
                else ok (options2, dst2)
            ok (s, seen3, i5))
        have hd2_le : d2.val ≤ o2.val.length := by
          unfold emitCode at hemit1v
          split at hemit1v
          · obtain ⟨h1, h2⟩ := Prod.mk.inj hemit1v; rw [h1, h2]; exact hdst
          · split at hemit1v
            · obtain ⟨h1, h2⟩ := Prod.mk.inj hemit1v; rw [h1, h2, moveTo_length _ _ _ (by omega) _]; omega
            · obtain ⟨h1, h2⟩ := Prod.mk.inj hemit1v; rw [h1, h2]; exact hdst
        have hne1 : code ≠ 1#u8 := by rw [hc3.1]; decide
        obtain ⟨o3, d3, hemit3, hemit3v⟩ := find_move_eq_emitCode o2 d2 (prl.val[i.val]'hlt) hd2_le
        have hd3_le : d3.val ≤ o3.val.length := by
          unfold emitCode at hemit3v
          split at hemit3v
          · obtain ⟨h1, h2⟩ := Prod.mk.inj hemit3v; rw [h1, h2]; exact hd2_le
          · split at hemit3v
            · obtain ⟨h1, h2⟩ := Prod.mk.inj hemit3v; rw [h1, h2, moveTo_length _ _ _ (by omega) _]; omega
            · obtain ⟨h1, h2⟩ := Prod.mk.inj hemit3v; rw [h1, h2]; exact hd2_le
        rw [hemit1, array_idx seen3 3#usize (by simp), bind_ok]
        split
        · rename_i hskip
          exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hskip
          exact hne1 hskip.1.1
        · rw [hemit3, bind_ok]
          change ∃ options', (do
            let (options1, seen1, dst1) ← ok (o3, seen3, d3)
            let i3 ← i + 1#usize
            dhcp.order_reply_options_loop1 prl options1 seen1 has1 has3 dst1 i3) = ok options' ∧ _
          rw [bind_ok]
          simp only [hi3, bind_ok]
          obtain ⟨options', hrec, ho'v⟩ := ih o3 seen3 d3 i3 (by omega) (by omega) hd3_le
          refine ⟨options', hrec, ?_⟩
          rw [ho'v, hseen3_fun, hi3v']
          refine Eq.trans ?_ (congrArg (fun l => (List.foldl (fun st c => emitCode st.1 st.2 c) (options.val, dst.val) l).1)
            (ite_eq_left hc3).symm)
          rw [List.foldl_cons, List.foldl_cons, ← hemit1v, ← hc3.1]
          exact congrArg (fun st => (List.foldl (fun st c => emitCode st.1 st.2 c) st _).1) hemit3v
      · rename_i hcond
        have hc3 : ¬ (code = 3#u8 ∧ has1 = true ∧ (!(if 1#u8 = code then true else seen.val[(1#u8).val]'(by rw [seen.property]; simp))) = true) := by
          rintro ⟨h1, h2, h3⟩
          apply hcond
          rw [hb1_eq]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨h1, h2⟩, ?_⟩
          intro ht; rw [ht] at h3; cases h3
        rw [array_idx seen2 3#usize (by simp), bind_ok]
        have hb3_eq : seen2.val[(3#usize).val]'(by rw [seen2.property]; simp) =
            (if 3#u8 = code then true else seen.val[(3#u8).val]'(by rw [seen.property]; simp)) := by
          have := congrFun hseen2_fun 3#u8; simpa using this
        split
        · rename_i hcond1
          have hc1 : code = 1#u8 ∧ has3 = true ∧
              (if 3#u8 = code then true else seen.val[(3#u8).val]'(by rw [seen.property]; simp)) = true := by
            rw [hb3_eq] at hcond1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
            exact ⟨hcond1.1.1, hcond1.1.2, hcond1.2⟩
          rw [bind_ok]
          change ∃ options', (do
            let (options1, seen1, dst1) ← ok (options, seen2, dst)
            let i3 ← i + 1#usize
            dhcp.order_reply_options_loop1 prl options1 seen1 has1 has3 dst1 i3) = ok options' ∧ _
          rw [bind_ok]
          simp only [hi3, bind_ok]
          obtain ⟨options', hrec, ho'v⟩ := ih options seen2 dst i3 (by omega) (by omega) hdst
          refine ⟨options', hrec, ?_⟩
          rw [ho'v, hseen2_fun, hi3v']
          refine Eq.trans ?_ (congrArg (fun l => (List.foldl (fun st c => emitCode st.1 st.2 c) (options.val, dst.val) l).1)
            ((ite_eq_right hc3).trans (ite_eq_left hc1)).symm)
          rfl
        · rename_i hcond1
          have hc1 : ¬ (code = 1#u8 ∧ has3 = true ∧
              (if 3#u8 = code then true else seen.val[(3#u8).val]'(by rw [seen.property]; simp)) = true) := by
            rintro ⟨h1, h2, h3⟩
            apply hcond1
            rw [hb3_eq]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨h1, h2⟩, h3⟩
          obtain ⟨o2, d2, hemit, hemitv⟩ := find_move_eq_emitCode options dst (prl.val[i.val]'hlt) hdst
          have hd2_le : d2.val ≤ o2.val.length := by
            unfold emitCode at hemitv
            split at hemitv
            · obtain ⟨h1, h2⟩ := Prod.mk.inj hemitv; rw [h1, h2]; exact hdst
            · split at hemitv
              · obtain ⟨h1, h2⟩ := Prod.mk.inj hemitv; rw [h1, h2, moveTo_length _ _ _ (by omega) _]; omega
              · obtain ⟨h1, h2⟩ := Prod.mk.inj hemitv; rw [h1, h2]; exact hdst
          rw [hemit, bind_ok]
          change ∃ options', (do
            let (options1, seen1, dst1) ← ok (o2, seen2, d2)
            let i3 ← i + 1#usize
            dhcp.order_reply_options_loop1 prl options1 seen1 has1 has3 dst1 i3) = ok options' ∧ _
          rw [bind_ok]
          simp only [hi3, bind_ok]
          obtain ⟨options', hrec, ho'v⟩ := ih o2 seen2 d2 i3 (by omega) (by omega) hd2_le
          refine ⟨options', hrec, ?_⟩
          rw [ho'v, hseen2_fun, hi3v']
          refine Eq.trans ?_ (congrArg (fun l => (List.foldl (fun st c => emitCode st.1 st.2 c) (options.val, dst.val) l).1)
            ((ite_eq_right (fun h => absurd h hc3)).trans (ite_eq_right (fun h => absurd h hc1))).symm)
          rw [List.foldl_cons, ← hemitv]; rfl

/-- Relating `loop1Codes` (starting from empty `seen`) to `Dhcp.normalizePrl`. -/
private theorem loop1Codes_eq_normalizePrl (prl : List U8) :
    (loop1Codes prl (prl.contains 1#u8) (prl.contains 3#u8) (fun _ => false) prl).map ofW =
      Dhcp.normalizePrl (prl.map ofW) := by
  have hdedup_step : ∀ (rem : List U8) (has1 has3 : Bool) (seen : U8 → Bool),
      (has1 = true → seen 1#u8 = true ∨ 1#u8 ∈ rem) →
      (has1 = true → seen 3#u8 = true → seen 1#u8 = true) →
      (seen 1#u8 = false → 1#u8 ∈ rem → has1 = true) →
      loop1Codes prl has1 has3 seen rem =
        let d := (rem.filter (fun x => !seen x)).eraseDups
        if has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ d then
          match d.idxOf? 1#u8, d.idxOf? 3#u8 with
          | some i1, some i3 =>
            if i3 < i1 then
              let w1 := d.filter (· != 1#u8)
              let p3 := w1.idxOf 3#u8
              w1.take p3 ++ [1#u8] ++ w1.drop p3
            else d
          | _, _ => d
        else d := by
    intro rem
    induction rem with
    | nil =>
      intro has1 has3 seen _ _ _
      simp [loop1Codes]
    | cons c rest ih =>
      intro has1 has3 seen hhas1 h31 hmem1
      unfold loop1Codes
      by_cases hsc : seen c = true
      · simp only [hsc, ↓reduceIte]
        have hhas1' : has1 = true → seen 1#u8 = true ∨ 1#u8 ∈ rest := by
          intro h; rcases hhas1 h with hs | hm
          · exact Or.inl hs
          · rcases List.mem_cons.mp hm with rfl | hm'
            · exact Or.inl hsc
            · exact Or.inr hm'
        rw [ih has1 has3 seen hhas1' h31 (fun hs hm => hmem1 hs (List.mem_cons_of_mem _ hm))]
        simp [hsc]
      · have hsc_f : seen c = false := Bool.eq_false_iff.mpr hsc
        simp only [hsc_f, Bool.false_eq_true, ↓reduceIte]
        set seen1 := fun x => if x = c then true else seen x
        have hd_cons : (((c :: rest).filter (fun x => !seen x)).eraseDups) =
            c :: (rest.filter (fun x => !seen1 x)).eraseDups := by
          have hf_cons : (c :: rest).filter (fun x => !seen x) = c :: rest.filter (fun x => !seen x) := by
            simp [hsc_f]
          rw [hf_cons, List.eraseDups_cons]
          congr 1
          rw [List.filter_filter]
          congr 1
          apply List.filter_congr; intro x _
          by_cases hx : x = c <;> simp [seen1, hx]
        set d' := (rest.filter (fun x => !seen1 x)).eraseDups
        have hc_not_d' : c ∉ d' := by
          intro hm
          have hf := List.mem_filter.mp (List.mem_eraseDups.mp hm)
          simp [seen1] at hf
        by_cases hc3 : c = 3#u8 ∧ has1 = true ∧ (!seen1 1#u8) = true
        · obtain ⟨rfl, rfl, hc3_s⟩ := hc3
          have h1ne3 : (1#u8 : U8) ≠ 3#u8 := by decide
          have hs1_f : seen 1#u8 = false := by
            have := hc3_s; simp [seen1, h1ne3] at this; exact this
          conv_lhs => simp only [h1ne3, hs1_f, Bool.not_false, and_self, ↓reduceIte]
          have h1_in_rest : 1#u8 ∈ rest := by
            rcases hhas1 rfl with hs | hm
            · rw [hs1_f] at hs; cases hs
            · rcases List.mem_cons.mp hm with heq | hm'
              · exact absurd heq h1ne3
              · exact hm'
          have h1_in_d' : 1#u8 ∈ d' := by
            rw [List.mem_eraseDups, List.mem_filter]
            exact ⟨h1_in_rest, by simp [seen1, h1ne3, hs1_f]⟩
          set seen2 := fun x => if x = 1#u8 then true else seen1 x
          have hih := ih true has3 seen2 (fun _ => Or.inl (by simp [seen2]))
            (fun _ _ => by simp [seen2]) (fun hs _ => by simp [seen2] at hs)
          dsimp only at hih
          split at hih
          · exfalso; rename_i hbad; simp [seen2] at hbad
          rw [hih, hd_cons]
          have h3_in_cd : 3#u8 ∈ 3#u8 :: d' := List.mem_cons_self
          have hcond_rhs : true = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ 3#u8 :: d' := ⟨rfl, by simp [hs1_f], h3_in_cd⟩
          split
          swap
          · exfalso; rename_i hno; exact hno hcond_rhs
          have hi3 : (3#u8 :: d').idxOf? 3#u8 = some 0 := by simp [List.idxOf?_cons]
          obtain ⟨i1, hi1⟩ := idxOf?_eq_some_of_mem (List.mem_cons_of_mem (3#u8) h1_in_d')
          have hi1_pos : 0 < i1 := by
            simp only [List.idxOf?_cons, beq_eq_false_iff_ne.mpr (Ne.symm h1ne3), Bool.false_eq_true, ↓reduceIte] at hi1
            cases hq : d'.idxOf? 1#u8 with
            | none => simp [hq] at hi1
            | some j => simp [hq] at hi1; omega
          rw [hi1, hi3]
          simp only [hi1_pos, ↓reduceIte]
          have hw1 : (3#u8 :: d').filter (· != 1#u8) = 3#u8 :: d'.filter (· != 1#u8) := by
            simp [Ne.symm h1ne3]
          rw [hw1]
          have hp3 : (3#u8 :: d'.filter (· != 1#u8)).idxOf 3#u8 = 0 := by simp
          rw [hp3]
          simp only [List.take_zero, List.nil_append, List.singleton_append, List.drop_zero, List.cons.injEq, true_and]
          have hfilt : (rest.filter (fun x => !seen2 x)) = (rest.filter (fun x => !seen1 x)).filter (· != 1#u8) := by
            rw [List.filter_filter]; apply List.filter_congr; intro x _
            by_cases hx : x = 1#u8 <;> simp [seen2, hx]
          have her_filt : ∀ (l : List U8) (p : U8 → Bool), (l.filter p).eraseDups = l.eraseDups.filter p := by
            intro l p
            induction hlen : l.length using Nat.strongRecOn generalizing l with
            | ind n ihn =>
              cases l with
              | nil => rfl
              | cons y ys =>
                cases hp : p y with
                | true =>
                  simp only [List.filter_cons, hp, ↓reduceIte, List.eraseDups_cons]
                  congr 1
                  rw [← ihn (ys.filter (fun b => !(b == y))).length
                    (by simp at hlen; have := List.length_filter_le (fun b => !(b == y)) ys; omega) _ rfl]
                  congr 1
                  rw [List.filter_filter, List.filter_filter]
                  apply List.filter_congr; intro z _; exact Bool.and_comm _ _
                | false =>
                  simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.eraseDups_cons]
                  rw [← ihn (ys.filter (fun b => !(b == y))).length
                    (by simp at hlen; have := List.length_filter_le (fun b => !(b == y)) ys; omega) _ rfl]
                  congr 1
                  rw [List.filter_filter]
                  apply List.filter_congr; intro z _
                  by_cases hzy : z = y
                  · subst hzy; simp [hp]
                  · simp [hzy]
          rw [hfilt, her_filt]
        · have hc3_lhs : ¬ (c = 3#u8 ∧ has1 = true ∧ (!(if 1#u8 = c then true else seen 1#u8)) = true) := hc3
          simp only [hc3_lhs, ↓reduceIte]
          have hnot_hc1 : ¬ (c = 1#u8 ∧ has3 = true ∧ seen1 3#u8 = true) := by
            rintro ⟨rfl, -, hs3⟩
            have h1ne3 : (3#u8 : U8) ≠ 1#u8 := by decide
            have hs3' : seen 3#u8 = true := by simpa [seen1, h1ne3] using hs3
            have hh1 : has1 = true := hmem1 hsc_f List.mem_cons_self
            have hs1 : seen 1#u8 = true := h31 hh1 hs3'
            rw [hsc_f] at hs1; cases hs1
          dsimp only [seen1] at hnot_hc1
          simp only [hnot_hc1, ↓reduceIte]
          have hhas1' : has1 = true → seen1 1#u8 = true ∨ 1#u8 ∈ rest := by
            intro h; rcases hhas1 h with hs | hm
            · exact Or.inl (by by_cases h1 : (1#u8 : U8) = c <;> simp [seen1, h1, hs])
            · rcases List.mem_cons.mp hm with rfl | hm'
              · exact Or.inl (by simp [seen1])
              · exact Or.inr hm'
          have h31' : has1 = true → seen1 3#u8 = true → seen1 1#u8 = true := by
            intro hh1 hs3
            by_cases hceq3 : c = 3#u8
            · subst hceq3
              by_contra h1f
              have : !seen1 1#u8 = true := by
                cases h : seen1 1#u8 with | true => exact absurd h h1f | false => rfl
              exact hc3 ⟨rfl, hh1, this⟩
            · have hs3' : seen 3#u8 = true := by simpa [seen1, Ne.symm hceq3] using hs3
              have hs1 := h31 hh1 hs3'
              by_cases h1 : (1#u8 : U8) = c <;> simp [seen1, h1, hs1]
          have hmem1' : seen1 1#u8 = false → 1#u8 ∈ rest → has1 = true := by
            intro hs1 hm
            have hs1' : seen 1#u8 = false := by
              by_cases h1 : (1#u8 : U8) = c
              · simp [seen1, h1] at hs1
              · simpa [seen1, h1] using hs1
            exact hmem1 hs1' (List.mem_cons_of_mem _ hm)
          rw [ih has1 has3 seen1 hhas1' h31' hmem1', hd_cons]
          dsimp only
          have hd'_eq : (rest.filter (fun x => !seen1 x)).eraseDups = d' := rfl
          rw [hd'_eq]
          by_cases hc1 : c = 1#u8
          · subst hc1
            have hnot_s1 : ¬ (has1 = true ∧ !seen1 1#u8 = true ∧ 3#u8 ∈ d') := by simp [seen1]
            simp only [hnot_s1, ↓reduceIte]
            by_cases hcond : has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ 1#u8 :: d'
            · simp only [hcond]
              have hi1 : (1#u8 :: d').idxOf? 1#u8 = some 0 := by simp [List.idxOf?_cons]
              rw [hi1]
              cases (1#u8 :: d').idxOf? 3#u8 with
              | none => rfl
              | some i3 => simp
            · simp only [hcond, ↓reduceIte]
          · have hs1_eq : seen1 1#u8 = seen 1#u8 := by simp [seen1, Ne.symm hc1]
            have hne3 : c = 3#u8 → ¬ (has1 = true ∧ !seen 1#u8 = true) := by
              intro h3 ⟨h1, hs1⟩
              have hs1b : (!seen1 1#u8) = true := by
                rw [hs1_eq]; cases h : seen 1#u8 with | true => simp [h] at hs1 | false => rfl
              exact hc3 ⟨h3, h1, hs1b⟩
            by_cases hcond : has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ d'
            · have hcne3 : c ≠ 3#u8 := fun h3 => hne3 h3 ⟨hcond.1, hcond.2.1⟩
              have hcond' : has1 = true ∧ !seen1 1#u8 = true ∧ 3#u8 ∈ d' := by
                rw [hs1_eq]; exact hcond
              have hcond_c : has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ c :: d' :=
                ⟨hcond.1, hcond.2.1, List.mem_cons_of_mem _ hcond.2.2⟩
              simp only [hcond', hcond_c]
              have hi1_cons : (c :: d').idxOf? 1#u8 = (d'.idxOf? 1#u8).map (· + 1) := by
                simp [List.idxOf?_cons, beq_eq_false_iff_ne.mpr hc1]
              have hi3_cons : (c :: d').idxOf? 3#u8 = (d'.idxOf? 3#u8).map (· + 1) := by
                simp [List.idxOf?_cons, beq_eq_false_iff_ne.mpr hcne3]
              rw [hi1_cons, hi3_cons]
              cases h1q : d'.idxOf? 1#u8 with
              | none => rfl
              | some i1 =>
                cases h3q : d'.idxOf? 3#u8 with
                | none => rfl
                | some i3 =>
                  simp only [Option.map_some, Nat.add_lt_add_iff_right]
                  by_cases hlt : i3 < i1
                  · simp only [hlt, ↓reduceIte]
                    have hw1 : (c :: d').filter (· != 1#u8) = c :: d'.filter (· != 1#u8) := by
                      simp [hc1]
                    rw [hw1]
                    have hp3 : (c :: d'.filter (· != 1#u8)).idxOf 3#u8 = (d'.filter (· != 1#u8)).idxOf 3#u8 + 1 := by
                      simp only [List.idxOf_cons, beq_eq_false_iff_ne.mpr hcne3, Bool.false_eq_true, ↓reduceIte]
                    rw [hp3]
                    simp [List.take_succ_cons, List.drop_succ_cons]
                  · simp [hlt]
            · have hcond' : ¬ (has1 = true ∧ !seen1 1#u8 = true ∧ 3#u8 ∈ d') := by
                rw [hs1_eq]; exact hcond
              have hcond_c : ¬ (has1 = true ∧ !seen 1#u8 = true ∧ 3#u8 ∈ c :: d') := by
                rintro ⟨h1, hs1, hm⟩
                rcases List.mem_cons.mp hm with h3 | hm'
                · exact hne3 h3.symm ⟨h1, hs1⟩
                · exact hcond ⟨h1, hs1, hm'⟩
              simp only [hcond', hcond_c, ↓reduceIte]
  have hmain := hdedup_step prl (prl.contains 1#u8) (prl.contains 3#u8) (fun _ => false)
    (fun h => Or.inr (List.elem_iff.mp h)) (fun _ h => by cases h)
    (fun _ hm => List.elem_iff.mpr hm)
  have htf : ((!decide (false = true)) = true) = True := by decide
  simp only [Bool.not_false, List.filter_true, htf, true_and] at hmain
  rw [hmain]
  -- Now map `ofW` through `eraseDups`, `idxOf?`, `filter`, `take`, `drop` (using `ofW` injectivity!)
  have hofW_inj : Function.Injective ofW := fun a b h => UScalar.eq_of_val_eq (by simpa [ofW, UInt8.ext_iff] using h)
  have hmap_er : ∀ (l : List U8), (l.map ofW).eraseDups = l.eraseDups.map ofW := by
    intro l
    induction hlen : l.length using Nat.strongRecOn generalizing l with
    | ind n ih =>
      cases l with
      | nil => rfl
      | cons x xs =>
        simp only [List.map_cons, List.eraseDups_cons]
        congr 1
        rw [List.filter_map]
        have hf : xs.filter ((fun b => !(b == ofW x)) ∘ ofW) = xs.filter (fun b => !(b == x)) := by
          apply List.filter_congr; intro y _; simp only [Function.comp_apply]
          rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          exact ⟨fun h he => h (congrArg ofW he), fun h he => h (hofW_inj he)⟩
        rw [hf]
        exact ih _ (by simp at hlen; have := List.length_filter_le (fun b => !(b == x)) xs; omega) _ rfl
  have hmap_idx : ∀ (l : List U8) (x : U8), (l.map ofW).idxOf? (ofW x) = l.idxOf? x := by
    intro l x
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.idxOf?_cons]
      have hbeq : (ofW y == ofW x) = (y == x) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => hofW_inj h, congrArg ofW⟩
      rw [hbeq, ih]
  have hmap_idxN : ∀ (l : List U8) (x : U8), (l.map ofW).idxOf (ofW x) = l.idxOf x := by
    intro l x
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons]
      by_cases h : y = x
      · subst h; simp
      · have h' : ofW y ≠ ofW x := fun he => h (hofW_inj he)
        simp only [List.idxOf_cons, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h',
          Bool.false_eq_true, ↓reduceIte, ih]
  have hmap_filt : ∀ (l : List U8) (x : U8),
      (l.map ofW).filter (· != ofW x) = (l.filter (· != x)).map ofW := by
    intro l x
    rw [List.filter_map]
    exact congrArg (List.map ofW) (List.filter_congr fun y _ => by
      simp only [Function.comp_apply]
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]
      exact ⟨fun h he => h (congrArg ofW he), fun h he => h (hofW_inj he)⟩)
  unfold Dhcp.normalizePrl
  rw [hmap_er prl]
  dsimp only
  have h1of : ofW 1#u8 = 1 := rfl
  have h3of : ofW 3#u8 = 3 := rfl
  rw [← h1of, ← h3of, hmap_idx, hmap_idx]
  by_cases hcond : prl.contains 1#u8 = true ∧ 3#u8 ∈ prl.eraseDups
  · simp only [hcond, and_self, ↓reduceIte]
    cases hi1 : prl.eraseDups.idxOf? 1#u8 with
    | none => rfl
    | some i1 =>
      cases hi3 : prl.eraseDups.idxOf? 3#u8 with
      | none => rfl
      | some i3 =>
        by_cases hlt : i3 < i1
        · dsimp only
          simp only [hlt, ↓reduceIte, hmap_filt, hmap_idxN, List.map_append, List.map_take,
            List.map_drop, List.map_singleton]
        · simp [hlt]
  · simp only [hcond, ↓reduceIte]
    cases hi1 : prl.eraseDups.idxOf? 1#u8 with
    | none => rfl
    | some i1 =>
      cases hi3 : prl.eraseDups.idxOf? 3#u8 with
      | none => rfl
      | some i3 =>
        exfalso
        apply hcond
        have hm1 : 1#u8 ∈ prl.eraseDups := mem_of_idxOf?_eq_some hi1
        have hm3 : 3#u8 ∈ prl.eraseDups := mem_of_idxOf?_eq_some hi3
        exact ⟨List.elem_iff.mpr (List.mem_eraseDups.mp hm1), hm3⟩

/-- Running `emitCode` across a `Nodup` sequence of target codes `cs` places all matching
elements of `l` (whose codes are `Nodup`) at the front in `cs` order. -/
private theorem foldl_emitCode_spec :
    ∀ (cs : List U8) (l : List dhcp.OptionEntry) (dst : Nat),
      cs.Nodup → (l.map (·.code)).Nodup → dst ≤ l.length →
      (∀ c ∈ cs, ∀ e ∈ l.take dst, e.code ≠ c) →
      let (l', dst') := cs.foldl (fun st c => emitCode st.1 st.2 c) (l, dst)
      l'.Perm l ∧ dst ≤ dst' ∧ dst' ≤ l'.length ∧
      l'.take dst = l.take dst ∧
      ((l'.drop dst).take (dst' - dst)).map (·.code) = cs.filter (fun c => (l.drop dst).any (fun e => e.code == c)) ∧
      (∀ c ∈ cs, ∀ e ∈ l'.drop dst', e.code ≠ c) := by
  intro cs
  induction cs with
  | nil =>
    intro l dst _ _ hdst _
    simp [List.Perm.refl, hdst]
  | cons c rest ih =>
    intro l dst hnd_cs hnd_l hdst hdisj
    simp only [List.nodup_cons] at hnd_cs
    simp only [List.foldl_cons]
    have hstep : emitCode l dst c =
        match (l.drop dst).findIdx? (fun e => e.code == c) with
        | none => (l, dst)
        | some rel => if h : dst + rel < l.length then (moveTo l dst (dst + rel) h, dst + 1) else (l, dst) := rfl
    rw [hstep]
    cases hf : (l.drop dst).findIdx? (fun e => e.code == c) with
    | none =>
      have hc_not_drop : (l.drop dst).any (fun e => e.code == c) = false := by
        rw [List.any_eq_false]
        intro x hx; simp [List.findIdx?_eq_none_iff.mp hf x hx]
      have hdisj' : ∀ x ∈ rest, ∀ e ∈ l.take dst, e.code ≠ x :=
        fun x hx e he => hdisj x (List.mem_cons_of_mem _ hx) e he
      have hih := ih l dst hnd_cs.2 hnd_l hdst hdisj'
      simp only [List.filter_cons, hc_not_drop, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, fun x hx e he => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hm : e ∈ l := hih.1.subset (List.mem_of_mem_drop he)
        have hsp : l = l.take dst ++ l.drop dst := (List.take_append_drop _ _).symm
        rw [hsp] at hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hdisj x List.mem_cons_self e h1
        · exact fun heq => by
            have := List.findIdx?_eq_none_iff.mp hf e h2
            simp [heq] at this
      · exact hih.2.2.2.2.2 x hx' e he
    | some rel =>
      have hrel_lt : rel < (l.drop dst).length := (List.findIdx?_eq_some_iff_getElem.mp hf).1
      have hidx_lt : dst + rel < l.length := by rw [List.length_drop] at hrel_lt; omega
      have hcode_eq : (l[dst + rel]'hidx_lt).code = c := by
        have h1 := (List.findIdx?_eq_some_iff_getElem.mp hf).2.1
        simpa [List.getElem_drop] using h1
      simp only [hidx_lt, ↓reduceDIte]
      set l1 := moveTo l dst (dst + rel) hidx_lt
      have hperm1 : l1.Perm l := moveTo_perm l dst (dst + rel) (by omega) hidx_lt
      have hlen1 : l1.length = l.length := moveTo_length l dst (dst + rel) (by omega) hidx_lt
      have hnd1 : (l1.map (·.code)).Nodup := (hperm1.map (·.code)).nodup_iff.mpr hnd_l
      have htake1 : l1.take dst = l.take dst := by
        unfold l1 moveTo
        rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take]
        simp
      have hget_dst : l1[dst]'(by omega) = l[dst + rel]'hidx_lt := by
        rw [getElem_moveTo l dst (dst + rel) (by omega) hidx_lt dst (by omega)]
        simp
      have htake1_succ : l1.take (dst + 1) = l.take dst ++ [l[dst + rel]'hidx_lt] := by
        rw [List.take_succ_eq_append_getElem (by omega), htake1, hget_dst]
      have hdisj' : ∀ x ∈ rest, ∀ e ∈ l1.take (dst + 1), e.code ≠ x := by
        intro x hx e he
        rw [htake1_succ] at he
        rcases List.mem_append.mp he with h1 | h2
        · exact hdisj x (List.mem_cons_of_mem _ hx) e h1
        · simp only [List.mem_singleton] at h2; subst h2
          rw [hcode_eq]; exact fun heq => hnd_cs.1 (heq ▸ hx)
      have hih := ih l1 (dst + 1) hnd_cs.2 hnd1 (by omega) hdisj'
      dsimp only at hih
      have hc_in_drop : (l.drop dst).any (fun e => e.code == c) = true := by
        rw [List.any_eq_true]
        refine ⟨l[dst + rel]'hidx_lt, ?_, by simp [hcode_eq]⟩
        have : l[dst + rel]'hidx_lt = (l.drop dst)[rel]'hrel_lt := by simp [List.getElem_drop]
        rw [this]; exact List.getElem_mem hrel_lt
      have hdrop_any_eq : ∀ x ∈ rest,
          (l1.drop (dst + 1)).any (fun e => e.code == x) = (l.drop dst).any (fun e => e.code == x) := by
        intro x hx
        have hdrop_perm : l1.drop dst |>.Perm (l.drop dst) := by
          have h1 : l1.take dst ++ l1.drop dst = l1 := List.take_append_drop _ _
          have h2 : l.take dst ++ l.drop dst = l := List.take_append_drop _ _
          rw [← h1, ← h2, htake1] at hperm1
          exact (List.perm_append_left_iff _).mp hperm1
        have hdrop_cons : l1.drop dst = l[dst + rel]'hidx_lt :: l1.drop (dst + 1) := by
          rw [List.drop_eq_getElem_cons (by omega), hget_dst]
        have hxne : c ≠ x := fun heq => hnd_cs.1 (heq ▸ hx)
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨e, he, hbe⟩
          exact ⟨e, hdrop_perm.subset (by rw [hdrop_cons]; exact List.mem_cons_of_mem _ he), hbe⟩
        · rintro ⟨e, he, hbe⟩
          have hm := hdrop_perm.symm.subset he
          rw [hdrop_cons] at hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp only [beq_iff_eq, hcode_eq] at hbe; exact absurd hbe hxne
          · exact ⟨e, hm', hbe⟩
      have hfilt_eq : rest.filter (fun x => (l1.drop (dst + 1)).any (fun e => e.code == x)) =
          rest.filter (fun x => (l.drop dst).any (fun e => e.code == x)) :=
        List.filter_congr (fun x hx => hdrop_any_eq x hx)
      set st' := rest.foldl (fun st c => emitCode st.1 st.2 c) (l1, dst + 1)
      have hst'_take_dst : st'.1.take dst = l.take dst := by
        have h1 := hih.2.2.2.1
        have := congrArg (List.take dst) h1
        rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), htake1] at this
        exact this
      have hst'_get_dst : st'.1[dst]'(by have := hih.2.1; have := hih.2.2.1; omega) = l[dst + rel]'hidx_lt := by
        have h1 := hih.2.2.2.1
        have := congrArg (fun xs => xs[dst]?) h1
        have hlen_st : dst < st'.1.length := by have := hih.2.1; have := hih.2.2.1; omega
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega),
          List.getElem?_eq_getElem hlen_st, List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
        rw [this, hget_dst]
      have hsplit_mid : (st'.1.drop dst).take (st'.2 - dst) =
          (l[dst + rel]'hidx_lt) :: (st'.1.drop (dst + 1)).take (st'.2 - (dst + 1)) := by
        have h1 : st'.2 - dst = (st'.2 - (dst + 1)) + 1 := by have := hih.2.1; omega
        rw [List.drop_eq_getElem_cons (by have := hih.2.1; have := hih.2.2.1; omega),
          hst'_get_dst, h1, List.take_succ_cons]
      refine ⟨hih.1.trans hperm1, by have := hih.2.1; omega, hih.2.2.1, hst'_take_dst, ?_, ?_⟩
      · rw [hsplit_mid, List.map_cons, hcode_eq, hih.2.2.2.2.1, hfilt_eq]
        simp [hc_in_drop]
      · intro x hx e he
        rcases List.mem_cons.mp hx with rfl | hx'
        · -- e is in st'.1.drop st'.2, while st'.1[dst] has code c and st'.1 has Nodup codes!
          intro heq
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          rw [List.length_drop] at hj
          rw [List.getElem_drop] at heq
          have hnd_st : (st'.1.map (·.code)).Nodup := (hih.1.map (·.code)).nodup_iff.mpr hnd1
          rw [List.nodup_iff_injective_getElem] at hnd_st
          have hpos := hih.2.1
          have hinj := @hnd_st ⟨st'.2 + j, by simp; omega⟩ ⟨dst, by simp; omega⟩ (by
            simp only [List.getElem_map, hst'_get_dst, hcode_eq]; exact heq)
          simp at hinj; omega
        · exact hih.2.2.2.2.2 x hx' e he

/-- Main specification of `order_reply_options`: returns a permutation of `options` with
code 1 before code 3 (when both exist) and requested options in `Dhcp.normalizePrl (wire prl)`
order. -/
theorem order_reply_options_spec (prl : Slice U8) (options : Slice dhcp.OptionEntry)
    (hnodup : (options.val.map (·.code)).Nodup) :
    ∃ options', dhcp.order_reply_options prl options = ok options' ∧
      options'.val.Perm options.val ∧
      ((options'.val.map (fun e => ofW e.code)).filter (fun c => (Dhcp.normalizePrl (wire prl)).contains c) =
        (Dhcp.normalizePrl (wire prl)).filter (fun c => (options'.val.map (fun e => ofW e.code)).contains c)) ∧
      (∀ i1 i3 (h1 : i1 < options'.val.length) (h3 : i3 < options'.val.length),
        options'.val[i1].code = 1#u8 → options'.val[i3].code = 3#u8 → i1 < i3) := by
  unfold dhcp.order_reply_options
  rw [order_loop0_spec prl prl.val.length false false 0#usize (by simp) (by simp), bind_ok₂]
  have h0u : (0#usize).val = 0 := rfl
  simp only [Bool.false_or, h0u, List.drop_zero]
  set has1 := prl.val.contains 1#u8
  set has3 := prl.val.contains 3#u8
  obtain ⟨o1, ho1, ho1v⟩ := loop1_exec prl has1 has3 prl.val.length options
    (Array.repeat 256#usize false) 0#usize 0#usize (by simp) (by simp) (by simp)
  rw [ho1, bind_ok]
  have hseen0 : (fun c : U8 => (Array.repeat 256#usize false).val[c.val]'(by rw [(Array.repeat 256#usize false).property]; have := u8_lt c; simp; omega)) =
      (fun _ => false) := by
    funext c; simp only [Array.repeat_val, List.getElem_replicate]
  rw [hseen0, h0u, List.drop_zero] at ho1v
  set cs := loop1Codes prl.val has1 has3 (fun _ => false) prl.val
  have hcs_map : cs.map ofW = Dhcp.normalizePrl (wire prl) := loop1Codes_eq_normalizePrl prl.val
  have hnorm_nd : (Dhcp.normalizePrl (wire prl)).Nodup := normalizePrl_nodup (wire prl)
  have hcs_nd : cs.Nodup := by
    have hnd : (cs.map ofW).Nodup := by rw [hcs_map]; exact hnorm_nd
    exact List.Nodup.of_map ofW hnd
  have hfold := foldl_emitCode_spec cs options.val 0 hcs_nd hnodup (Nat.zero_le _) (by simp)
  set st := cs.foldl (fun st c => emitCode st.1 st.2 c) (options.val, 0)
  have ho1_eq : o1.val = st.1 := ho1v
  have ho1_perm : o1.val.Perm options.val := ho1_eq ▸ hfold.1
  have ho1_nd : (o1.val.map (·.code)).Nodup := (ho1_perm.map (·.code)).nodup_iff.mpr hnodup
  have hst_dst : st.2 ≤ o1.val.length := by rw [ho1_eq]; exact hfold.2.2.1
  have hst_pre : (o1.val.take st.2).map (·.code) = cs.filter (fun c => options.val.any (fun e => e.code == c)) := by
    simpa [ho1_eq] using hfold.2.2.2.2.1
  have hst_suf : ∀ c ∈ cs, ∀ e ∈ o1.val.drop st.2, e.code ≠ c := by
    simpa [ho1_eq] using hfold.2.2.2.2.2
  have ho1_filter_eq :
      (o1.val.map (·.code)).filter (fun c => cs.contains c) =
        cs.filter (fun c => (o1.val.map (·.code)).contains c) := by
    have hsp : o1.val = o1.val.take st.2 ++ o1.val.drop st.2 := (List.take_append_drop _ _).symm
    have hpre_all : ((o1.val.take st.2).map (·.code)).filter (fun c => cs.contains c) = (o1.val.take st.2).map (·.code) := by
      apply List.filter_eq_self.mpr
      intro c hc; rw [hst_pre, List.mem_filter] at hc; exact List.elem_iff.mpr hc.1
    have hsuf_nil : ((o1.val.drop st.2).map (·.code)).filter (fun c => cs.contains c) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      rw [List.mem_map] at hc; obtain ⟨e, he, rfl⟩ := hc
      intro hmem
      exact hst_suf e.code (List.elem_iff.mp hmem) e he rfl
    conv_lhs => rw [hsp, List.map_append, List.filter_append, hpre_all, hsuf_nil, List.append_nil]
    rw [hst_pre]
    apply List.filter_congr
    intro c _
    rw [Bool.eq_iff_iff, List.any_eq_true, List.elem_iff, List.mem_map]
    constructor
    · rintro ⟨e, he, hbe⟩
      exact ⟨e, ho1_perm.symm.subset he, by simpa using hbe⟩
    · rintro ⟨e, he, hce⟩
      exact ⟨e, ho1_perm.subset he, by simp [hce]⟩
  -- Helper: lift filter equation across `ofW`
  have lift_filter : ∀ (l : List dhcp.OptionEntry),
      (l.map (·.code)).filter (fun c => cs.contains c) = cs.filter (fun c => (l.map (·.code)).contains c) →
      (l.map (fun e => ofW e.code)).filter (fun c => (Dhcp.normalizePrl (wire prl)).contains c) =
        (Dhcp.normalizePrl (wire prl)).filter (fun c => (l.map (fun e => ofW e.code)).contains c) := by
    intro l heq
    have hofW_inj : Function.Injective ofW := fun a b h => UScalar.eq_of_val_eq (by simpa [ofW, UInt8.ext_iff] using h)
    have h1 : (l.map (fun e => ofW e.code)).filter (fun c => (Dhcp.normalizePrl (wire prl)).contains c) =
        ((l.map (·.code)).filter (fun c => cs.contains c)).map ofW := by
      have hm : l.map (fun e => ofW e.code) = (l.map (·.code)).map ofW := by simp [List.map_map]
      rw [hm, ← hcs_map, List.filter_map]
      exact congrArg (List.map ofW) (List.filter_congr fun x _ => by
        simp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff, List.mem_map]
        exact ⟨fun ⟨y, hy, hyx⟩ => hofW_inj hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩)
    have h2 : (Dhcp.normalizePrl (wire prl)).filter (fun c => (l.map (fun e => ofW e.code)).contains c) =
        (cs.filter (fun c => (l.map (·.code)).contains c)).map ofW := by
      rw [← hcs_map, List.filter_map]
      exact congrArg (List.map ofW) (List.filter_congr fun x _ => by
        simp only [Function.comp_apply]
        rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff, List.mem_map, List.mem_map]
        exact ⟨fun ⟨e, he, heq⟩ => ⟨e, he, hofW_inj heq⟩, fun ⟨e, he, heq⟩ => ⟨e, he, congrArg ofW heq⟩⟩)
    rw [h1, h2, heq]
  -- Final 1-before-3 adjustment
  obtain ⟨idx1, hidx1, -, hle1, hne1, hfound1⟩ := find_option_spec o1 0#usize 1#u8 (by simp)
  obtain ⟨idx3, hidx3, -, hle3, hne3, hfound3⟩ := find_option_spec o1 0#usize 3#u8 (by simp)
  rw [hidx1, bind_ok, hidx3, bind_ok]
  by_cases hswap_cond : ((idx1 < Slice.len o1) && (idx3 < Slice.len o1)) && (idx3 < idx1)
  · have hlt1 : idx1.val < o1.val.length := by
      have h1 := (Bool.and_eq_true _ _).mp hswap_cond
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      exact decide_eq_true_eq.mp h2.1
    have hlt3 : idx3.val < o1.val.length := by
      have h1 := (Bool.and_eq_true _ _).mp hswap_cond
      have h2 := (Bool.and_eq_true _ _).mp h1.1
      exact decide_eq_true_eq.mp h2.2
    have h3lt1 : idx3.val < idx1.val := by
      have h1 := (Bool.and_eq_true _ _).mp hswap_cond
      exact decide_eq_true_eq.mp h1.2
    simp only [hswap_cond, ↓reduceIte]
    obtain ⟨o2, ho2, ho2v⟩ := move_option_to_spec o1 idx3 idx1 (by omega) hlt1
    have ho2_perm : o2.val.Perm o1.val := ho2v ▸ moveTo_perm o1.val idx3.val idx1.val (by omega) hlt1
    have ho2_nd : (o2.val.map (·.code)).Nodup := (ho2_perm.map (·.code)).nodup_iff.mpr ho1_nd
    have h1_not_cs : 1#u8 ∉ cs := by
      -- If both 1 ∈ cs and 3 ∈ cs, then 1 precedes 3 in `normalizePrl` so in `o1`, contradicting `idx3 < idx1`!
      -- If 1 ∈ cs and 3 ∉ cs, then 1 is in `o1.take st.2` and 3 is in `o1.drop st.2`, so `idx1 < st.2 ≤ idx3`, contradicting `idx3 < idx1`!
      intro h1in
      have h1_lt_dst : idx1.val < st.2 := by
        by_contra hge
        have hm : o1.val[idx1.val]'hlt1 ∈ o1.val.drop st.2 := by
          have : o1.val[idx1.val]'hlt1 = (o1.val.drop st.2)[idx1.val - st.2]'(by rw [List.length_drop]; omega) := by
            simp [List.getElem_drop, (by omega : st.2 + (idx1.val - st.2) = idx1.val)]
          rw [this]; exact List.getElem_mem _
        exact hst_suf 1#u8 h1in _ hm (hfound1 hlt1)
      by_cases h3in : 3#u8 ∈ cs
      · -- Both 1 and 3 are in cs, and 1 precedes 3 in `Dhcp.normalizePrl`, so `idx1 < idx3`!
        have h1_before_3_norm :
            (Dhcp.normalizePrl (wire prl)).idxOf 1 < (Dhcp.normalizePrl (wire prl)).idxOf 3 := by
          unfold Dhcp.normalizePrl
          dsimp only
          have h1m : (1 : UInt8) ∈ (wire prl).eraseDups := by
            have h1' : (1 : UInt8) ∈ Dhcp.normalizePrl (wire prl) := by
              rw [← hcs_map]; exact List.mem_map.mpr ⟨1#u8, h1in, rfl⟩
            unfold Dhcp.normalizePrl at h1'; dsimp only at h1'
            cases ha : (wire prl).eraseDups.idxOf? 1 with
            | none => simp [ha] at h1'; exact List.mem_eraseDups.mpr h1'
            | some _ => exact mem_of_idxOf?_eq_some ha
          have h3m : (3 : UInt8) ∈ (wire prl).eraseDups := by
            have h3' : (3 : UInt8) ∈ Dhcp.normalizePrl (wire prl) := by
              rw [← hcs_map]; exact List.mem_map.mpr ⟨3#u8, h3in, rfl⟩
            unfold Dhcp.normalizePrl at h3'; dsimp only at h3'
            cases ha : (wire prl).eraseDups.idxOf? 1 with
            | none => simp [ha] at h3'; exact List.mem_eraseDups.mpr h3'
            | some i1 =>
              cases hb : (wire prl).eraseDups.idxOf? 3 with
              | none => simp [ha, hb] at h3'; exact List.mem_eraseDups.mpr h3'
              | some _ => exact mem_of_idxOf?_eq_some hb
          obtain ⟨i1, hi1⟩ := idxOf?_eq_some_of_mem h1m
          obtain ⟨i3, hi3⟩ := idxOf?_eq_some_of_mem h3m
          rw [hi1, hi3]
          have h1ne3 : (1 : UInt8) ≠ 3 := by decide
          by_cases hlt : i3 < i1
          · simp only [hlt, ↓reduceIte]
            set w1 := (wire prl).eraseDups.filter (· != 1)
            have h3w1 : (3 : UInt8) ∈ w1 := List.mem_filter.mpr ⟨h3m, by decide⟩
            have h1nw1 : (1 : UInt8) ∉ w1 := by simp [w1]
            have hp3_lt : w1.idxOf 3 < w1.length := List.idxOf_lt_length_iff.mpr h3w1
            have hidx1_eq : (w1.take (w1.idxOf 3) ++ [1] ++ w1.drop (w1.idxOf 3)).idxOf 1 = w1.idxOf 3 := by
              rw [List.append_assoc, idxOf_append_not_mem _ _ 1 (fun h => h1nw1 (List.mem_of_mem_take h))]
              simp [List.length_take, Nat.min_eq_left (by omega : w1.idxOf 3 ≤ w1.length)]
            have hidx3_eq : (w1.take (w1.idxOf 3) ++ [1] ++ w1.drop (w1.idxOf 3)).idxOf 3 = w1.idxOf 3 + 1 := by
              have h3nt : (3 : UInt8) ∉ w1.take (w1.idxOf 3) := by
                intro hm
                obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
                rw [List.length_take, Nat.min_eq_left (by omega)] at hj
                rw [List.getElem_take] at hje
                have := idxOf_le_getElem (l := w1) (a := (3 : UInt8)) (i := j) (by omega) hje
                omega
              rw [List.append_assoc, idxOf_append_not_mem _ _ 3 h3nt, List.singleton_append,
                List.idxOf_cons_ne _ h1ne3]
              have hhead : w1.drop (w1.idxOf 3) = 3 :: w1.drop (w1.idxOf 3 + 1) := by
                rw [List.drop_eq_getElem_cons hp3_lt, List.getElem_idxOf]
              rw [hhead]
              simp [List.length_take, Nat.min_eq_left (by omega : w1.idxOf 3 ≤ w1.length)]
            omega
          · simp only [hlt, ↓reduceIte]
            have heq1 : (wire prl).eraseDups.idxOf 1 = i1 := idxOf_of_idxOf?_some hi1
            have heq3 : (wire prl).eraseDups.idxOf 3 = i3 := idxOf_of_idxOf?_some hi3
            have hne : i1 ≠ i3 := by
              intro h; subst h
              obtain ⟨_, g1⟩ := getElem_of_idxOf?_some hi1
              obtain ⟨_, g3⟩ := getElem_of_idxOf?_some hi3
              rw [g1] at g3; exact h1ne3 g3
            omega
        -- In `o1.val.take st.2`, both `idx3 < idx1 < st.2` have codes 3 and 1, so in `(o1.val.take st.2).map (·.code) = cs.filter ...`, 3 appears BEFORE 1!
        -- Contradicting `h1_before_3_norm`!
        have h3_in_take : (o1.val.take st.2).map (fun e => ofW e.code) =
            (Dhcp.normalizePrl (wire prl)).filter (fun c => (options.val.map (fun e => ofW e.code)).contains c) := by
          have h1 := congrArg (List.map ofW) hst_pre
          rw [List.map_map] at h1
          have h2 : (cs.filter (fun c => options.val.any (fun e => e.code == c))).map ofW =
              (Dhcp.normalizePrl (wire prl)).filter (fun c => (options.val.map (fun e => ofW e.code)).contains c) := by
            rw [← hcs_map, List.filter_map]
            exact congrArg (List.map ofW) (List.filter_congr fun x _ => by
              simp only [Function.comp_apply]
              rw [Bool.eq_iff_iff, List.any_eq_true, List.elem_iff, List.mem_map]
              exact ⟨fun ⟨e, he, hbe⟩ => ⟨e, he, congrArg ofW (by simpa using hbe)⟩,
                fun ⟨e, he, heq⟩ => ⟨e, he, by
                  have : e.code = x := UScalar.eq_of_val_eq (by simpa [ofW, UInt8.ext_iff] using heq)
                  simp [this]⟩⟩)
          exact h1.trans h2
        -- In `l = (Dhcp.normalizePrl (wire prl))`, `idxOf 1 < idxOf 3`, so in any sublist `l.filter p` containing both 1 and 3, `idxOf 1 < idxOf 3`!
        have hfilt_order : ∀ (l : List UInt8) (p : UInt8 → Bool),
            l.Nodup → (1 : UInt8) ∈ l.filter p → (3 : UInt8) ∈ l.filter p →
            l.idxOf 1 < l.idxOf 3 → (l.filter p).idxOf 1 < (l.filter p).idxOf 3 := by
          intro l p
          induction l with
          | nil => intro _ h1; simp at h1
          | cons x xs ih =>
            intro hnd hm1 hm3 hlt
            simp only [List.nodup_cons] at hnd
            by_cases hx1 : x = 1
            · subst hx1
              have hp1 : p 1 = true := (List.mem_filter.mp hm1).2
              simp only [List.filter_cons, hp1, ↓reduceIte, List.idxOf_cons_self]
              rw [List.idxOf_cons_ne _ (by decide : (1 : UInt8) ≠ 3)]; omega
            · by_cases hx3 : x = 3
              · subst hx3; simp [List.idxOf_cons_self] at hlt
              · rw [List.idxOf_cons_ne _ hx1, List.idxOf_cons_ne _ hx3] at hlt
                have hm1' : (1 : UInt8) ∈ xs.filter p := by
                  simp only [List.filter_cons] at hm1
                  split at hm1
                  · rcases List.mem_cons.mp hm1 with h | h
                    · exact absurd h.symm hx1
                    · exact h
                  · exact hm1
                have hm3' : (3 : UInt8) ∈ xs.filter p := by
                  simp only [List.filter_cons] at hm3
                  split at hm3
                  · rcases List.mem_cons.mp hm3 with h | h
                    · exact absurd h.symm hx3
                    · exact h
                  · exact hm3
                have hrec := ih hnd.2 hm1' hm3' (by omega)
                simp only [List.filter_cons]
                split
                · rw [List.idxOf_cons_ne _ hx1, List.idxOf_cons_ne _ hx3]; omega
                · exact hrec
        set mlist := (o1.val.take st.2).map (fun e => ofW e.code)
        have hlen_m : mlist.length = st.2 := by simp [mlist, List.length_take, Nat.min_eq_left hst_dst]
        have hm_1 : mlist[idx1.val]'(by omega) = 1 := by
          simp [mlist, List.getElem_take, hfound1 hlt1]; rfl
        have hm_3 : mlist[idx3.val]'(by omega) = 3 := by
          simp [mlist, List.getElem_take, hfound3 hlt3]; rfl
        have hnd_m : mlist.Nodup := by
          rw [h3_in_take]; exact hnorm_nd.filter _
        have hidx1_m : mlist.idxOf 1 = idx1.val := by
          have := idxOf_getElem_of_nodup hnd_m idx1.val (by omega)
          simpa [hm_1] using this
        have hidx3_m : mlist.idxOf 3 = idx3.val := by
          have := idxOf_getElem_of_nodup hnd_m idx3.val (by omega)
          simpa [hm_3] using this
        have hord := hfilt_order (Dhcp.normalizePrl (wire prl))
          (fun c => (options.val.map (fun e => ofW e.code)).contains c) hnorm_nd
          (by rw [← h3_in_take, ← hm_1]; exact List.getElem_mem _)
          (by rw [← h3_in_take, ← hm_3]; exact List.getElem_mem _) h1_before_3_norm
        rw [← h3_in_take, hidx1_m, hidx3_m] at hord
        omega
      · -- 1 ∈ cs and 3 ∉ cs: impossible because `idx3 < idx1 < st.2` means `o1[idx3].code = 3 ∈ (o1.take st.2).map code ⊆ cs`!
        have hm : 3#u8 ∈ (o1.val.take st.2).map (·.code) := by
          rw [List.mem_map]
          refine ⟨o1.val[idx3.val]'hlt3, ?_, hfound3 hlt3⟩
          have : o1.val[idx3.val]'hlt3 = (o1.val.take st.2)[idx3.val]'(by rw [List.length_take, Nat.min_eq_left hst_dst]; omega) := by
            simp [List.getElem_take]
          rw [this]; exact List.getElem_mem _
        rw [hst_pre, List.mem_filter] at hm
        exact h3in hm.1
    -- Since `1#u8 ∉ cs`, moving `o1[idx1]` (whose code is 1) does not change `(map code).filter (cs.contains ·)`!
    have ho2_filt : (o2.val.map (·.code)).filter (fun c => cs.contains c) =
        (o1.val.map (·.code)).filter (fun c => cs.contains c) := by
      have h1f : cs.contains 1#u8 = false := by
        cases h : cs.contains 1#u8
        · rfl
        · exact absurd (List.elem_iff.mp h) h1_not_cs
      have hsp1 : o1.val = o1.val.take idx3.val ++ (o1.val.drop idx3.val).take (idx1.val - idx3.val) ++
          [o1.val[idx1.val]'hlt1] ++ o1.val.drop (idx1.val + 1) := by
        have ha : (o1.val.drop idx3.val).take (idx1.val - idx3.val) ++ (o1.val.drop idx3.val).drop (idx1.val - idx3.val) = o1.val.drop idx3.val :=
          List.take_append_drop _ _
        have hb : (o1.val.drop idx3.val).drop (idx1.val - idx3.val) = o1.val[idx1.val]'hlt1 :: o1.val.drop (idx1.val + 1) := by
          rw [List.drop_drop, (by omega : idx3.val + (idx1.val - idx3.val) = idx1.val), List.drop_eq_getElem_cons hlt1]
        rw [List.append_assoc, List.append_assoc, List.singleton_append, ← hb, ha, List.take_append_drop]
      rw [ho2v]
      conv_rhs => rw [hsp1]
      unfold moveTo
      simp only [List.map_append, List.map_singleton, List.filter_append, List.filter_cons,
        List.filter_nil, hfound1 hlt1, h1f, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.append_assoc]
    have ho2_contains_eq : ∀ c, (o2.val.map (·.code)).contains c = (o1.val.map (·.code)).contains c := by
      intro c; rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff]
      exact (ho2_perm.map (·.code)).mem_iff
    refine ⟨o2, ho2, ho2_perm.trans ho1_perm, ?_, ?_⟩
    · apply lift_filter
      rw [ho2_filt, ho1_filter_eq]
      exact List.filter_congr (fun c _ => (ho2_contains_eq c).symm)
    · -- In o2, index `idx3` holds code 1, and index `idx3 + 1` holds code 3!
      intro i1 i3 hi1 hi3 hc1 hc3
      have hlen2 : o2.val.length = o1.val.length := by rw [ho2v]; exact moveTo_length _ _ _ (by omega) hlt1
      have ho2_1 : (o2.val[idx3.val]'(by omega)).code = 1#u8 := by
        have : o2.val[idx3.val]'(by omega) = o1.val[idx1.val]'hlt1 := by
          simp only [ho2v, getElem_moveTo o1.val idx3.val idx1.val (by omega) hlt1 idx3.val (by omega),
            Nat.lt_irrefl, ↓reduceIte]
        rw [this]; exact hfound1 hlt1
      have ho2_3 : (o2.val[idx3.val + 1]'(by omega)).code = 3#u8 := by
        have : o2.val[idx3.val + 1]'(by omega) = o1.val[idx3.val]'hlt3 := by
          simp only [ho2v, getElem_moveTo o1.val idx3.val idx1.val (by omega) hlt1 (idx3.val + 1) (by omega),
            (by omega : idx3.val + 1 ≤ idx1.val), ↓reduceIte, Nat.add_sub_cancel]
          split <;> [omega; (split <;> [omega; rfl])]
        rw [this]; exact hfound3 hlt3
      rw [List.nodup_iff_injective_getElem] at ho2_nd
      have he1 := @ho2_nd ⟨i1, by simp; omega⟩ ⟨idx3.val, by simp; omega⟩ (by simp [hc1, ho2_1])
      have he3 := @ho2_nd ⟨i3, by simp; omega⟩ ⟨idx3.val + 1, by simp; omega⟩ (by simp [hc3, ho2_3])
      simp at he1 he3; omega
  · simp only [hswap_cond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨o1, rfl, ho1_perm, lift_filter o1.val ho1_filter_eq, ?_⟩
    intro i1 i3 hi1 hi3 hc1 hc3
    have hlt1 : idx1.val < o1.val.length := by
      by_contra hge
      exact hne1 i1 hi1 (Nat.zero_le _) (by omega) hc1
    have hlt3 : idx3.val < o1.val.length := by
      by_contra hge
      exact hne3 i3 hi3 (Nat.zero_le _) (by omega) hc3
    have hnot3lt1 : ¬ idx3.val < idx1.val := by
      intro hlt
      apply hswap_cond
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hlt1, hlt3⟩, hlt⟩
    rw [List.nodup_iff_injective_getElem] at ho1_nd
    have he1 := @ho1_nd ⟨i1, by simp; omega⟩ ⟨idx1.val, by simp; omega⟩ (by simp [hc1, hfound1 hlt1])
    have he3 := @ho1_nd ⟨i3, by simp; omega⟩ ⟨idx3.val, by simp; omega⟩ (by simp [hc3, hfound3 hlt3])
    simp at he1 he3
    have hne : i1 ≠ i3 := by intro h; subst h; rw [hc1] at hc3; cases hc3
    omega

/-! ## Combining `order_reply_options` with `encode_message` -/

private theorem directInsts_codes_eraseDups (es : List dhcp.OptionEntry) (values : Slice U8)
    (hnodup : (es.map (·.code)).Nodup) (p : UInt8 → Bool) :
    (((directInsts es values).map (·.1)).filter p).eraseDups =
      (es.map (fun e => ofW e.code)).filter p := by
  induction es with
  | nil => simp [directInsts]
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hne_rest : ofW e.code ∉ (rest.map (fun x => ofW x.code)) := by
      intro hm; rw [List.mem_map] at hm; obtain ⟨x, hx, heq⟩ := hm
      exact hnodup.1 (List.mem_map.mpr ⟨x, hx, UScalar.eq_of_val_eq (by simpa [ofW, UInt8.ext_iff] using heq)⟩)
    have hchunk_map : (chunksInsts (ofW e.code) (entryBytes e values)).map (·.1) =
        List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact (chunksInsts_codes _ _ _ (List.getElem_mem (by simpa using hi1))).1
    have hlen_pos : 0 < (chunksInsts (ofW e.code) (entryBytes e values)).length :=
      List.length_pos_iff.mpr (chunksInsts_nonempty _ _)
    have hdir_cons : directInsts (e :: rest) values = chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values := rfl
    rw [hdir_cons, List.map_append, List.filter_append, hchunk_map]
    by_cases hp : p (ofW e.code) = true
    · have hfilt_rep : (List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code)).filter p =
          List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code) := by
        rw [List.filter_replicate, hp]; rfl
      rw [hfilt_rep]
      have hrep_cons : List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code) =
          ofW e.code :: List.replicate ((chunksInsts (ofW e.code) (entryBytes e values)).length - 1) (ofW e.code) := by
        cases h : (chunksInsts (ofW e.code) (entryBytes e values)).length with
        | zero => omega
        | succ m => simp [List.replicate_succ]
      rw [hrep_cons, List.cons_append, List.eraseDups_cons]
      have hfilt_rem :
          (List.replicate ((chunksInsts (ofW e.code) (entryBytes e values)).length - 1) (ofW e.code) ++
            ((directInsts rest values).map (·.1)).filter p).filter (fun x => !(x == ofW e.code)) =
          ((directInsts rest values).map (·.1)).filter p := by
        rw [List.filter_append]
        have h1 : (List.replicate ((chunksInsts (ofW e.code) (entryBytes e values)).length - 1) (ofW e.code)).filter
            (fun x => !(x == ofW e.code)) = [] := by
          rw [List.filter_replicate]; simp
        have h2 : (((directInsts rest values).map (·.1)).filter p).filter (fun x => !(x == ofW e.code)) =
            ((directInsts rest values).map (·.1)).filter p := by
          apply List.filter_eq_self.mpr
          intro x hx
          have hx1 := (List.mem_filter.mp hx).1
          rw [List.mem_map] at hx1; obtain ⟨q, hq, rfl⟩ := hx1
          rw [directInsts, List.mem_flatMap] at hq
          obtain ⟨y, hy, hqy⟩ := hq
          rw [(chunksInsts_codes _ _ q hqy).1]
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
          intro heq; exact hne_rest (List.mem_map.mpr ⟨y, hy, heq⟩)
        rw [h1, h2, List.nil_append]
      rw [hfilt_rem, ih hnodup.2]
      simp [hp]
    · have hp_f : p (ofW e.code) = false := Bool.eq_false_iff.mpr hp
      have hfilt_rep : (List.replicate (chunksInsts (ofW e.code) (entryBytes e values)).length (ofW e.code)).filter p = [] := by
        rw [List.filter_replicate, hp_f]; rfl
      rw [hfilt_rep, List.nil_append, ih hnodup.2]
      simp [hp_f]

private theorem directInsts_findIdx_lt (es : List dhcp.OptionEntry) (values : Slice U8)
    (i1 i3 : Nat) (h1 : i1 < es.length) (h3 : i3 < es.length)
    (hc1 : es[i1].code = 1#u8) (hc3 : es[i3].code = 3#u8) (hlt : i1 < i3)
    (hnodup : (es.map (·.code)).Nodup) :
    (directInsts es values).findIdx (fun p => p.1 == 1) <
      (directInsts es values).findIdx (fun p => p.1 == 3) := by
  induction es generalizing i1 i3 with
  | nil => simp at h1
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hdir_cons : directInsts (e :: rest) values = chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values := rfl
    rw [hdir_cons]
    have hne_c : chunksInsts (ofW e.code) (entryBytes e values) ≠ [] := chunksInsts_nonempty _ _
    cases i1 with
    | zero =>
      have he1 : e.code = 1#u8 := hc1
      have hfirst1 : (chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values).findIdx (fun p => p.1 == 1) = 0 := by
        cases h : chunksInsts (ofW e.code) (entryBytes e values) with
        | nil => exact absurd h hne_c
        | cons q qs =>
          have hq1 : q.1 = 1 := by
            have := (chunksInsts_codes (ofW e.code) (entryBytes e values) q (by rw [h]; exact List.mem_cons_self)).1
            rw [this, he1]; rfl
          simp only [List.cons_append, List.findIdx_cons, hq1, beq_self_eq_true, ↓reduceIte]
      have hno3 : ∀ q ∈ chunksInsts (ofW e.code) (entryBytes e values), (q.1 == 3) = false := by
        intro q hq
        rw [(chunksInsts_codes _ _ q hq).1, he1]; decide
      have hpos3 : 0 < (chunksInsts (ofW e.code) (entryBytes e values) ++ directInsts rest values).findIdx (fun p => p.1 == 3) := by
        cases h : chunksInsts (ofW e.code) (entryBytes e values) with
        | nil => exact absurd h hne_c
        | cons q qs =>
          have hq3 := hno3 q (by rw [h]; exact List.mem_cons_self)
          simp only [List.cons_append, List.findIdx_cons, hq3, Bool.false_eq_true, ↓reduceIte]
          omega
      omega
    | succ j1 =>
      cases i3 with
      | zero => omega
      | succ j3 =>
        have he_ne1 : e.code ≠ 1#u8 := fun he => hnodup.1 (List.mem_map.mpr ⟨rest[j1]'(by simp at h1; omega),
          List.getElem_mem _, by simpa [he] using hc1⟩)
        have he_ne3 : e.code ≠ 3#u8 := fun he => hnodup.1 (List.mem_map.mpr ⟨rest[j3]'(by simp at h3; omega),
          List.getElem_mem _, by simpa [he] using hc3⟩)
        have hfind_app : ∀ (c : UInt8) (xs ys : List (UInt8 × Dhcp.Bytes)),
            (∀ q ∈ xs, (q.1 == c) = false) → (xs ++ ys).findIdx (fun p => p.1 == c) = xs.length + ys.findIdx (fun p => p.1 == c) := by
          intro c xs ys hno
          induction xs with
          | nil => simp
          | cons q qs ihq =>
            have hq := hno q List.mem_cons_self
            simp only [List.cons_append, List.findIdx_cons, hq, Bool.false_eq_true, ↓reduceIte,
              ihq (fun r hr => hno r (List.mem_cons_of_mem _ hr)), List.length_cons]
            omega
        rw [hfind_app 1 _ _ (fun q hq => by
            rw [beq_eq_false_iff_ne, (chunksInsts_codes _ _ q hq).1]
            exact fun h => he_ne1 ((ofW_eq _ _).mp h)),
          hfind_app 3 _ _ (fun q hq => by
            rw [beq_eq_false_iff_ne, (chunksInsts_codes _ _ q hq).1]
            exact fun h => he_ne3 ((ofW_eq _ _).mp h))]
        have hrec := ih j1 j3 (by simp at h1; omega) (by simp at h3; omega) hc1 hc3 (by omega) hnodup.2
        omega

/-- Encoding options ordered by `order_reply_options` with `encode_message` (when
`fixed.overload = .None`) satisfies `Dhcp.InRequestedOrder`, `Dhcp.ServerBytesMust`,
`Dhcp.ServerOrderMust`, and `Dhcp.ReplyOk`. -/
theorem reply_encode_sound
    (s : Dhcp.ServerSend)
    (fixed : dhcp.Fixed) (sname file prl : Slice U8)
    (options options' : Slice dhcp.OptionEntry) (values out out' : Slice U8) (len : Usize)
    (hov : fixed.overload = .None)
    (hord : dhcp.order_reply_options prl options = ok options')
    (henc : dhcp.encode_message fixed sname file options' values out = ok (.Ok len, out'))
    (hprl : s.req.prl = some (wire prl))
    (hsize : match s.req.u16Opt 57 with
      | some n => min out.val.length 65507 + Dhcp.ipUdpHeaders ≤ n.toNat
      | none => min out.val.length 65507 + Dhcp.ipUdpHeaders ≤ 576) :
    let b := (out'.val.take len.val).map ofW
    let m := targetMessage fixed sname file options values
    Dhcp.Conforms b m ∧
    Dhcp.InRequestedOrder (Dhcp.normalizePrl (wire prl)) b ∧
    Dhcp.ServerBytesMust s b ∧
    Dhcp.ServerOrderMust s m b ∧
    Dhcp.ReplyOk s m b := by
  intro b m
  obtain ⟨hl, h240, hlim, hval', hconf', -, -, -, hdir⟩ :=
    encode_message_sound fixed sname file options' values out out' len henc
  obtain ⟨rd, hrd, hmsg', hinsts', -, -, -⟩ := hdir hov
  -- Wait: we know `options'` has Nodup codes (from `hval'.nodup`), and `order_reply_options` preserves permutation!
  -- First show `options.val.map (·.code)` is also `Nodup` from `order_reply_options` always producing a permutation:
  have hperm_raw : options'.val.Perm options.val := by
    unfold dhcp.order_reply_options at hord
    rw [order_loop0_spec prl prl.val.length false false 0#usize (by simp) (by simp), bind_ok₂] at hord
    obtain ⟨o1, ho1, ho1v⟩ := loop1_exec prl _ _ prl.val.length options
      (Array.repeat 256#usize false) 0#usize 0#usize (by simp) (by simp) (by simp)
    rw [ho1, bind_ok] at hord
    have hfold_perm : ∀ (cs : List U8) (l : List dhcp.OptionEntry) (dst : Nat),
        dst ≤ l.length → (cs.foldl (fun st c => emitCode st.1 st.2 c) (l, dst)).1.Perm l := by
      intro cs
      induction cs with
      | nil => intro l dst _; exact List.Perm.refl _
      | cons c rest ih =>
        intro l dst hd
        simp only [List.foldl_cons]
        have hstep : emitCode l dst c =
            match (l.drop dst).findIdx? (fun e => e.code == c) with
            | none => (l, dst)
            | some rel => if h : dst + rel < l.length then (moveTo l dst (dst + rel) h, dst + 1) else (l, dst) := rfl
        rw [hstep]
        cases hf : (l.drop dst).findIdx? (fun e => e.code == c) with
        | none => exact ih l dst hd
        | some rel =>
          by_cases hlt : dst + rel < l.length
          · simp only [hlt, ↓reduceDIte]
            have hp1 := moveTo_perm l dst (dst + rel) (by omega) hlt
            have hl1 := moveTo_length l dst (dst + rel) (by omega) hlt
            exact (ih _ (dst + 1) (by omega)).trans hp1
          · simp only [hlt, ↓reduceDIte]
            exact ih l dst hd
    have hp1 : o1.val.Perm options.val := by rw [ho1v]; exact hfold_perm _ _ 0 (Nat.zero_le _)
    obtain ⟨idx1, hidx1, -, hle1, -, -⟩ := find_option_spec o1 0#usize 1#u8 (by simp)
    obtain ⟨idx3, hidx3, -, hle3, -, -⟩ := find_option_spec o1 0#usize 3#u8 (by simp)
    rw [hidx1, bind_ok, hidx3, bind_ok] at hord
    by_cases hsw : ((idx1 < Slice.len o1) && (idx3 < Slice.len o1)) && (idx3 < idx1)
    · have hlt1 : idx1.val < o1.val.length := by
        have h1 := (Bool.and_eq_true _ _).mp hsw; exact decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp h1.1).1
      have h31 : idx3.val < idx1.val := by
        have h1 := (Bool.and_eq_true _ _).mp hsw; exact decide_eq_true_eq.mp h1.2
      simp only [hsw, ↓reduceIte] at hord
      obtain ⟨o2, ho2, ho2v⟩ := move_option_to_spec o1 idx3 idx1 (by omega) hlt1
      rw [ho2, Result.ok.injEq] at hord; subst hord
      exact (ho2v ▸ moveTo_perm o1.val idx3.val idx1.val (by omega) hlt1).trans hp1
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hord
      subst hord; exact hp1
  have hnodup : (options.val.map (·.code)).Nodup := (hperm_raw.map (·.code)).nodup_iff.mp hval'.nodup
  obtain ⟨o_sp, ho_sp, hperm, hfilt_eq, h13_ord⟩ := order_reply_options_spec prl options hnodup
  rw [hord, Result.ok.injEq] at ho_sp; subst ho_sp
  -- targetMessage is invariant under permutations of Nodup options!
  have hm_eq : targetMessage fixed sname file options' values = m := by
    simp only [m, targetMessage]
    congr 1
    funext c
    cases hf1 : options'.val.find? (fun e => ofW e.code == c) with
    | none =>
      have hf2 : options.val.find? (fun e => ofW e.code == c) = none := by
        rw [List.find?_eq_none] at hf1 ⊢
        intro e he; exact hf1 e (hperm.symm.subset he)
      rw [hf2]
    | some e1 =>
      rw [List.find?_eq_some_iff_getElem] at hf1
      obtain ⟨hc1, j1, hj1, rfl, -⟩ := hf1
      have hmem : options'.val[j1]'hj1 ∈ options.val := hperm.subset (List.getElem_mem hj1)
      obtain ⟨j2, hj2, heq2⟩ := List.getElem_of_mem hmem
      have hf2 : options.val.find? (fun e => ofW e.code == c) = some (options.val[j2]'hj2) := by
        rw [List.find?_eq_some_iff_getElem]
        refine ⟨by rw [heq2]; exact hc1, j2, hj2, rfl, fun k hk => ?_⟩
        simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hck
        have hceq : options.val[k].code = options.val[j2].code :=
          UScalar.eq_of_val_eq (by
            have h1 : ofW options.val[k].code = ofW options.val[j2].code := by
              rw [hck, heq2]; exact (beq_iff_eq.mp hc1).symm
            simpa [ofW, UInt8.ext_iff] using h1)
        rw [List.nodup_iff_injective_getElem] at hnodup
        have hinj := @hnodup ⟨k, by simp; omega⟩ ⟨j2, by simp; omega⟩ (by simpa using hceq)
        simp at hinj; omega
      rw [hf2, heq2]
  have hconf : Dhcp.Conforms b m := hm_eq ▸ hconf'
  have hnorm_nd : (Dhcp.normalizePrl (wire prl)).Nodup := normalizePrl_nodup (wire prl)
  have hinreq : Dhcp.InRequestedOrder (Dhcp.normalizePrl (wire prl)) b := by
    intro rd1 hrd1
    rw [hrd, Except.ok.injEq] at hrd1; subst hrd1
    dsimp only
    rw [hinsts', directInsts_codes_eraseDups options'.val values hval'.nodup, hfilt_eq]
    rw [eraseDups_of_nodup (hnorm_nd.filter _)]
    apply List.filter_congr
    intro c hc
    rw [Bool.eq_iff_iff, List.elem_iff, List.elem_iff, List.mem_filter]
    exact ⟨fun hm => ⟨hc, List.elem_iff.mpr hm⟩, fun h => List.elem_iff.mp h.2⟩
  have hbytes_must : Dhcp.ServerBytesMust s b := by
    refine ⟨?_, ?_⟩
    · intro rd1 hrd1 hh1 hh3
      rw [hrd, Except.ok.injEq] at hrd1; subst hrd1
      rw [hmsg'] at hh1 hh3
      unfold Dhcp.Message.has at hh1 hh3
      simp only [targetMessage, Option.isSome_map] at hh1 hh3
      obtain ⟨e1, hf1⟩ := Option.isSome_iff_exists.mp hh1
      obtain ⟨e3, hf3⟩ := Option.isSome_iff_exists.mp hh3
      rw [List.find?_eq_some_iff_getElem] at hf1 hf3
      obtain ⟨hc1b, i1, hi1, rfl, -⟩ := hf1
      obtain ⟨hc3b, i3, hi3, rfl, -⟩ := hf3
      have hc1 : options'.val[i1].code = 1#u8 := (ofW_eq _ _).mp (beq_iff_eq.mp hc1b)
      have hc3 : options'.val[i3].code = 3#u8 := (ofW_eq _ _).mp (beq_iff_eq.mp hc3b)
      rw [hinsts']
      exact directInsts_findIdx_lt options'.val values i1 i3 hi1 hi3 hc1 hc3
        (h13_ord i1 i3 hi1 hi3 hc1 hc3) hval'.nodup
    · have hblen : b.length = len.val := by
        simp [b, List.length_take, Nat.min_eq_left (by omega : len.val ≤ out'.val.length)]
      rw [hblen]
      cases h57 : s.req.u16Opt 57 with
      | none => rw [h57] at hsize; omega
      | some n => rw [h57] at hsize; omega
  have hord_must : Dhcp.ServerOrderMust s m b := by
    intro l hl hnot
    rw [hprl, Option.some.injEq] at hl; subst hl
    exact absurd hinreq hnot
  exact ⟨hconf, hinreq, hbytes_must, hord_must, ⟨hconf, hbytes_must, hord_must⟩⟩

end DhcpOrder

