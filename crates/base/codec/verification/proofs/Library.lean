module

public import Aeneas
import all Aeneas.Std.Primitives
import all Aeneas.Std.Scalar.SaturatingOps

/-! Facts about the Aeneas library and Lean's lists that proofs in several
crates use: reading and building `Result` binds, the `ok` a scalar step
answers, saturating steps, and list writes. Each has one home, here. This
file imports no translation. -/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Library

/-- A program that meets a specification returns a value that meets it. -/
theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- A bind answers `ok` exactly when its first step answered a value and
the rest answered from it. -/
theorem bind_eq_ok {α β : Type _} {x : Result α} {f : α → Result β} {r : β} :
    Aeneas.Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩
    simpa using h

/-- A bind that answered `ok` ran its first step to a value. -/
theorem bind_ok_inv {α β : Type _} {x : Result α} {f : α → Result β} {r : β}
    (h : Aeneas.Std.bind x f = ok r) : ∃ a, x = ok a ∧ f a = ok r :=
  bind_eq_ok.mp h

/-- Two binds of one call are equal when their rests agree on every value the call answers. A call
that fails or never answers gives the rest nothing to read. -/
theorem bind_congr_of_ok {α β : Type _} {x : Result α} {f g : α → Result β}
    (same : ∀ a, x = ok a → f a = g a) : Aeneas.Std.bind x f = Aeneas.Std.bind x g := by
  cases x with
  | ret a => simpa only [bind_ok] using same a rfl
  | vis i k =>
    cases i with
    | fail e =>
      simp only [bind_vis]
      congr 1
      funext o
      exact nomatch o
  | div => simp only [bind_div]

theorem ok_inj {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  rw [Result.ok.injEq] at h
  exact h

theorem ok_pair_inj {α β : Type _} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' :=
  Prod.mk.inj (ok_inj h)

/-- Read the fields of equal successful triples. -/
theorem ok_triple_inj {α β γ : Type _} {a a' : α} {b b' : β} {c c' : γ}
    (h : (ok (a, b, c) : Result (α × β × γ)) = ok (a', b', c')) :
    a = a' ∧ b = b' ∧ c = c' := by
  simpa only [Prod.mk.injEq] using Result.ok_injective h

/-- Compose a known first result with the rest of a two-step bind. -/
theorem bind_bind_eq_of_ok {α β γ : Type _}
    {m : Result α} {f : α → Result β} {g : β → Result γ} {a : α} {res : Result γ}
    (hm : m = ok a) (hf : Std.bind (f a) g = res) :
    Std.bind (Std.bind m f) g = res := by
  rw [hm, bind_ok, hf]

/-- A bind of a pair that answered `ok`: the pair, and the rest from it. -/
theorem bind_pair_ok_inv {α β γ : Type _} {m : Result (α × β)} {f : α → β → Result γ} {y : γ}
    (h : (do let (a, b) ← m; f a b) = ok y) : ∃ a b, m = ok (a, b) ∧ f a b = ok y := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := bind_ok_inv h
  exact ⟨a, b, hm, hf⟩

/-- A bind of a triple that answered `ok`: the triple, and the rest from it. -/
theorem bind_triple_ok_inv {α β γ δ : Type _} {m : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {y : δ}
    (h : (do let (a, b, c) ← m; f a b c) = ok y) :
    ∃ a b c, m = ok (a, b, c) ∧ f a b c = ok y := by
  obtain ⟨⟨a, b, c⟩, hm, hf⟩ := bind_ok_inv h
  exact ⟨a, b, c, hm, hf⟩

/-- A bind of a pair that is already a value. -/
theorem bind_ok_pair {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← (ok (a, b) : Result (α × β)); f x y) = f a b := by
  rw [bind_ok]
  rfl

/-- A bind of a triple that is already a value. -/
theorem bind_ok_triple {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← (ok (a, b, c) : Result (α × β × γ)); f x y z) = f a b c := by
  rw [bind_ok]
  rfl

/-- An addition that answered: the sum. -/
theorem add_val {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h, Result.match.ok] at e
  exact e.2.1

/-- A subtraction that answered: the difference, as a sum. -/
theorem sub_val {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    x.val = z.val + y.val := by
  have e := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at e
  exact e.2.1

/-- A subtraction that answered: it did not go below zero, and the difference. -/
theorem sub_ok_val {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have e := UScalar.sub_equiv x y
  rw [h, Result.match.ok] at e
  exact ⟨e.1, by omega⟩

/-- An addition answers `z` exactly when `z` is the sum. -/
theorem add_iff {ty : UScalarTy} (x y z : UScalar ty) :
    x + y = ok z ↔ z.val = x.val + y.val := by
  constructor
  · exact add_val
  · intro sum
    have e := UScalar.add_equiv x y
    cases hr : x + y with
    | ret r =>
      rw [hr] at e
      simp only [Result.match.ok] at e
      exact congrArg ok (UScalar.eq_of_val_eq (e.2.1.trans sum.symm))
    | vis i k =>
      rw [hr] at e
      cases i with
      | fail err =>
        simp only [Result.match.vis] at e
        exact absurd (by have := z.hBounds; simp only [UScalar.inBounds]; omega) e
    | div =>
      rw [hr] at e
      simp only [Result.match.div] at e
      exact e.elim

/-- A subtraction answers `z` exactly when `z` added back gives `x`. -/
theorem sub_iff {ty : UScalarTy} (x y z : UScalar ty) :
    x - y = ok z ↔ x.val = z.val + y.val := by
  constructor
  · exact sub_val
  · intro diff
    have e := UScalar.sub_equiv x y
    cases hr : x - y with
    | ret r =>
      rw [hr] at e
      simp only [Result.match.ok] at e
      exact congrArg ok (UScalar.eq_of_val_eq (by omega))
    | vis i k =>
      rw [hr] at e
      cases i with
      | fail err =>
        simp only [Result.match.vis] at e
        omega
    | div =>
      rw [hr] at e
      simp only [Result.match.div] at e
      exact e.elim

/-- A multiplication that answered: the product. -/
theorem mul_val {ty : UScalarTy} {x y z : UScalar ty} (h : x * y = ok z) :
    z.val = x.val * y.val := by
  have e := UScalar.mul_equiv x y
  change x.mul y = ok z at h
  rw [h, Result.match.ok] at e
  exact e.2.1

/-- A multiplication answers `z` exactly when `z` is the product. -/
theorem mul_iff {ty : UScalarTy} (x y z : UScalar ty) :
    x * y = ok z ↔ z.val = x.val * y.val := by
  constructor
  · exact mul_val
  · intro prod
    have e := UScalar.mul_equiv x y
    change x.mul y = ok z
    cases hr : x.mul y with
    | ret r =>
      rw [hr] at e
      simp only [Result.match.ok] at e
      exact congrArg ok (UScalar.eq_of_val_eq (e.2.1.trans prod.symm))
    | vis i k =>
      rw [hr] at e
      cases i with
      | fail err =>
        simp only [Result.match.vis] at e
        have := z.hBounds
        scalar_tac
    | div =>
      rw [hr] at e
      simp only [Result.match.div] at e

/-- An addition whose sum fits answers it. -/
theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

/-- A `usize` addition whose sum fits answers it. -/
theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  add_ok x y (by rw [UScalar.max_USize_eq]; exact h)

/-- A subtraction that does not go below zero answers the difference. -/
theorem sub_ok {ty : UScalarTy} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z : UScalar ty, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

theorem usize_saturating_sub_val (a b : Usize) :
    (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have h := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem u64_saturating_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.bv.isLt)

theorem u64_saturating_add_val (a b : U64) :
    (core.num.U64.saturating_add a b).val = min U64.max (a.val + b.val) := by
  have hmax : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
  rw [core.num.U64.saturating_add_val_eq, hmax]

/-- A `U64` widened to `U128` keeps its value. -/
theorem cast_u64_u128_val (x : U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le x.bv.isLt (by decide)

/-- Casting a `Usize` to `U64` preserves its value. -/
theorem cast_usize_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_greater_numBits_eq .U64 x (by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])

/-- The `U128` bound as `UScalar.max`. -/
theorem u128_max_eq : UScalar.max .U128 = U128.max := by
  rw [UScalar.max_def]
  simp [U128.max, U128.numBits, UScalarTy.numBits]

/-- The first `n` bytes of a slice, as `s[..n]` answers them. -/
theorem index_to_ok {s r : Slice U8} {n : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := n } = ok r) : r.val = s.val.take n.val := by
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · rw [← Result.ok_injective h]
    simp
  · exact absurd h fail_not_ok

theorem option_take {α : Type} (value : Option α) :
    core.option.Option.take value = (value, none) := rfl

theorem option_is_some {α : Type} (value : Option α) :
    core.option.Option.is_some value = value.isSome := rfl

theorem result_branch_ok {T E : Type} (value : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok value) =
      ok (.Continue value) := by
  obtain ⟨result, call, valid⟩ := ok_of_spec
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := E) value)
  exact valid ▸ call

theorem result_branch_err {T E : Type} (error : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err error) =
      ok (.Break (.Err error)) := by
  obtain ⟨result, call, valid⟩ := ok_of_spec
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := T) error)
  exact valid ▸ call

theorem result_residual_same (T : Type) {E : Type} (error : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) (.Err error) = ok (.Err error) := by
  obtain ⟨result, call, valid⟩ := ok_of_spec
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      T (core.convert.FromSame E) error error rfl)
  exact valid ▸ call

theorem usize_sat_add_val (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min Usize.max (a.val + b.val) := by
  rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]

/-- Writing position `w` and keeping the first `w + 1` elements appends the
new element to the first `w`. -/
theorem take_set_succ {α : Type} (l : List α) (w : Nat) (y : α) (h : w < l.length) :
    (l.set w y).take (w + 1) = l.take w ++ [y] := by
  rw [List.set_eq_take_append_cons_drop]
  simp only [h, ↓reduceIte]
  rw [List.take_append]
  have hl : (l.take w).length = w := List.length_take_of_le (Nat.le_of_lt h)
  rw [hl, show w + 1 - w = 1 by omega, List.take_take]
  simp

/-- An empty `ChunksExact` iterator answers no chunk and stays as it is. -/
theorem chunks_exact_next_nil {α : Type} (it : core.slice.iter.ChunksExact α)
    (h : it.chunks = []) :
    core.slice.iter.IteratorChunksExact.next it = ok (none, it) := by
  cases it
  simp only at h
  subst h
  rfl

/-- A `ChunksExact` iterator with chunks left answers the first and keeps the rest. -/
theorem chunks_exact_next_cons {α : Type} (it : core.slice.iter.ChunksExact α)
    (x : Slice α) (rest : List (Slice α)) (h : it.chunks = x :: rest) :
    core.slice.iter.IteratorChunksExact.next it = ok (some x, { it with chunks := rest }) := by
  cases it
  simp only at h
  subst h
  rfl

/-- Writing `w` at `i` leaves the first `i` elements and puts `w` after them. -/
theorem take_setSlice {α : Type _} (l w : List α) (i : Nat) (h : i + w.length ≤ l.length) :
    (l.setSlice! i w).take (i + w.length) = l.take i ++ w := by
  have hn : min w.length (l.length - i) = w.length := by omega
  have hi : (l.take i).length = i := by simp; omega
  have e : l.setSlice! i w = l.take i ++ (w ++ l.drop (i + w.length)) := by
    simp only [List.setSlice!, hn, List.take_length, List.append_assoc]
  rw [e, List.take_append, hi, List.take_take, Nat.min_eq_right (by omega), Nat.add_sub_cancel_left,
    List.take_left' rfl]

/-- Widening a `U32` to `Usize` preserves its value. -/
theorem cast_u32_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx := x.hBounds
  have hbits : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hbits
  simp only [UScalarTy.numBits] at hx ⊢
  omega

/-- Widening a `U8` to `Usize` preserves its value. -/
theorem cast_u8_usize_val (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hx := x.hBounds
  have hbits : 8 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hpow : 2 ^ 8 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by decide) hbits
  simp only [UScalarTy.numBits] at hx ⊢
  omega

/-- Replacing element `j` in a list changes `countP p` by `-1`, `0`, or `+1`. -/
theorem countP_set_eq {α : Type _} (l : List α) (p : α → Bool) (j : Nat) (hj : j < l.length)
    (v : α) :
    (l.set j v).countP p + (if p l[j] then 1 else 0) =
      l.countP p + (if p v then 1 else 0) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]
      omega
    | succ j' =>
      simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ]
      have h := ih j' (by simpa using hj)
      omega

/-- A list whose element at `j` fails `p` has `countP p + 1 ≤ l.length`. -/
theorem countP_le_sub_one_of_false {α : Type _} (l : List α) (p : α → Bool)
    (j : Nat) (hj : j < l.length) (hf : p l[j] = false) :
    l.countP p + 1 ≤ l.length := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hf
      simp only [List.countP_cons, hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := List.countP_le_length (l := xs) (p := p)
      omega
    | succ j' =>
      simp only [List.getElem_cons_succ] at hf
      have h := ih j' (by simp only [List.length_cons] at hj; omega) hf
      simp only [List.countP_cons, List.length_cons]
      split <;> omega

end Library

namespace CodecMeaning

/-- `layout!` rules match on literal patterns, `v#uscalar`. -/
theorem uscalar_mk_val {ty : UScalarTy} (b : BitVec ty.numBits) :
    (UScalar.mk b : UScalar ty).val = b.toNat := rfl

end CodecMeaning
