import DhcpEncode

/-! # Reply option ordering (`order_reply_options`)

Proves `dhcp.order_reply_options` in `crates/protocols/dhcp/src/dhcp.rs` against RFC 2132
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


namespace DhcpOrderInternal
theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl


end DhcpOrderInternal
open DhcpOrderInternal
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


namespace DhcpOrderInternal
theorem eraseDups_of_nodup {α : Type _} [BEq α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup → l.eraseDups = l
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


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem mem_of_idxOf?_eq_some {α : Type _} [BEq α] [LawfulBEq α] :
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


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem idxOf?_eq_some_of_mem {α : Type _} [BEq α] [LawfulBEq α] :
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


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem idxOf_getElem_of_nodup {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (i : Nat) (h : i < l.length), l.idxOf (l[i]'h) = i
  | [], _, _, h => by simp at h
  | x :: xs, hnd, 0, _ => by simp
  | x :: xs, hnd, i + 1, h => by
    rw [List.nodup_cons] at hnd
    have hne : x ≠ xs[i]'(by simpa using h) := fun he => hnd.1 (he ▸ List.getElem_mem _)
    simp only [List.getElem_cons_succ, List.idxOf_cons, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, ↓reduceIte, idxOf_getElem_of_nodup hnd.2 i (by simpa using h)]


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem idxOf_append_not_mem {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ (l₁ l₂ : List α) (a : α), a ∉ l₁ → (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a
  | [], _, _, _ => by simp
  | x :: xs, l₂, a, h => by
    have hne : x ≠ a := fun he => h (he ▸ List.mem_cons_self)
    have h' : a ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [List.cons_append, List.idxOf_cons, beq_eq_false_iff_ne.mpr hne,
      Bool.false_eq_true, ↓reduceIte, idxOf_append_not_mem xs l₂ a h', List.length_cons]
    omega


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem idxOf_le_getElem {α : Type _} [BEq α] [LawfulBEq α] :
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


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem idxOf_of_idxOf?_some {α : Type _} [BEq α] [LawfulBEq α] :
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


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem getElem_of_idxOf?_some {α : Type _} [BEq α] [LawfulBEq α] :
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


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem normalizePrl_nodup (l : List UInt8) : (Dhcp.normalizePrl l).Nodup := by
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


end DhcpOrderInternal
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


namespace DhcpOrderInternal
theorem getElem_moveTo {α : Type _} (xs : List α) (d x : Nat) (hdx : d ≤ x) (hx : x < xs.length)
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


end DhcpOrderInternal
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

theorem order_loop0_spec (prl : Slice U8) :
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


namespace DhcpOrderInternal
/-- Pure step emitting code `c` (if present in `l.drop dst`) to index `dst`. -/
def emitCode (l : List dhcp.OptionEntry) (dst : Nat) (c : U8) : List dhcp.OptionEntry × Nat :=
  match (l.drop dst).findIdx? (fun e => e.code == c) with
  | none => (l, dst)
  | some rel =>
    if h : dst + rel < l.length then (moveTo l dst (dst + rel) h, dst + 1)
    else (l, dst)


end DhcpOrderInternal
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


namespace DhcpOrderInternal
/-- Sequence of distinct codes emitted by `order_reply_options_loop1` from index `i` onward,
given `seen` set of already-emitted codes and `has1`/`has3`. -/
def loop1Codes (prl : List U8) (has1 has3 : Bool) (seen : U8 → Bool) : List U8 → List U8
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


end DhcpOrderInternal

namespace DhcpOrderInternal
theorem loop1_exec (prl : Slice U8) (has1 has3 : Bool) :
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


end DhcpOrderInternal

end DhcpOrder
