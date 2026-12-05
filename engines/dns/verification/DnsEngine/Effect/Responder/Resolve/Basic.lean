import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # Small facts the effect files of `responder::resolve` share

Reading a `do` block that answered `ok`, the `?` operator on a
`Result<_, Full>`, and machine-word sums. Nothing here names a function of
`responder::resolve`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem spec_ok {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem bind_inv {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-- A bound step that returns a result, a server and a reply, read by name:
the step ran to `(a, b, c)` and the rest ran from there. -/
structure Bound3 {α β γ δ : Type _} (m : Result (α × β × γ)) (f : α × β × γ → Result δ) (y : δ)
    (a : α) (b : β) (c : γ) : Prop where
  run : m = ok (a, b, c)
  rest : f (a, b, c) = ok y

theorem bind_inv3 {α β γ δ : Type _} {m : Result (α × β × γ)} {f : α × β × γ → Result δ} {y : δ}
    (h : (m >>= f) = ok y) : ∃ a b c, Bound3 m f y a b c := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x.1, x.2.1, x.2.2, { run := rfl, rest := h }⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result δ) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result δ) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

theorem triple_inj {α β γ : Type _} {a a' : α} {b b' : β} {c c' : γ}
    (h : (ok (a, b, c) : Result (α × β × γ)) = ok (a', b', c')) : a = a' ∧ b = b' ∧ c = c' := by
  simpa using h

theorem pair_inj {α β : Type _} {a a' : α} {b b' : β}
    (h : (ok (a, b) : Result (α × β)) = ok (a', b')) : a = a' ∧ b = b' := by
  simpa using h

theorem add_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y; simp only [h] at this; exact this.2.1

theorem sub_val {ty} {x y z : UScalar ty} (h : x - y = ok z) : x.val = z.val + y.val := by
  have := UScalar.sub_equiv x y; simp only [h] at this; exact this.2.1

/-- A sum of words that fits is answered. -/
theorem add_fits (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := spec_ok (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- A sum whose value is known is that word. -/
theorem add_eq_of_val {x y z : Usize} (h : z.val = x.val + y.val) : x + y = ok z := by
  obtain ⟨w, hw, hwv⟩ := add_fits x y (by have := z.hBounds; scalar_tac)
  rw [hw]; congr 1; scalar_tac

/-- A difference that does not go below zero is answered. -/
theorem sub_eq_of_val {x y z : Usize} (h : x.val = z.val + y.val) : x - y = ok z := by
  obtain ⟨w, hw, hwv⟩ := spec_ok (UScalar.sub_spec (x := x) (y := y) (by scalar_tac))
  rw [hw]; congr 1; scalar_tac

/-- A sum of 32-bit signed words whose value is known is that word. -/
theorem i32_add_eq_of_val {x y z : I32} (h : z.val = x.val + y.val) : x + y = ok z := by
  obtain ⟨w, hw, hwv⟩ := spec_ok (IScalar.add_spec (x := x) (y := y) (by scalar_tac) (by scalar_tac))
  rw [hw]; congr 1; scalar_tac

theorem i32_add_val {x y z : I32} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := IScalar.add_equiv x y; simp only [h] at this; exact this.2.1

/-! ## The `?` operator on a `Result<_, Full>` -/

theorem branch_ok {T : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T responder.resolve.Full) =
      ok (.Continue v) := rfl

theorem branch_err {T : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err () : core.result.Result T responder.resolve.Full) =
      ok (.Break (.Err ())) := rfl

theorem residual_err (T : Type) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame responder.resolve.Full) (.Err ()) = ok (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

/-- What `?` answers on a result: the value goes on, an error stops. -/
theorem branch_cases {T : Type} {r : core.result.Result T responder.resolve.Full}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never responder.resolve.Full) T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (r = .Err () ∧ cf = .Break (.Err ())) := by
  cases r with
  | Ok v => exact Or.inl ⟨v, rfl, (DnsEffect.Lib.ok_inj h).symm⟩
  | Err e => exact Or.inr ⟨rfl, (DnsEffect.Lib.ok_inj h).symm⟩

theorem residual_cases {T : Type} {res : core.result.Result Never responder.resolve.Full}
    {r : core.result.Result T responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame responder.resolve.Full) res = ok r) (he : res = .Err ()) :
    r = .Err () := by
  subst he; rw [residual_err] at h; exact (DnsEffect.Lib.ok_inj h).symm

/-- The step a lookup answers after a call that ends the answer: `Done`, or
the call's `Full`. -/
def doneOr (r : core.result.Result Unit responder.resolve.Full) :
    core.result.Result responder.resolve.Step responder.resolve.Full :=
  match r with
  | .Ok _ => .Ok .Done
  | .Err _ => .Err ()

/-! ## The octet `names::octet` reads -/

/-- The octet `names::octet` reads at `i`: the slice's, or 0 past its end. -/
def octetAt (x : Slice U8) (i : Nat) : Nat := if i < x.val.length then (x.val[i]!).val else 0

/-- `names::octet` answers the slice's octet, or 0 past its end. -/
theorem octet_eq (x : Slice U8) (i : Usize) :
    responder.names.octet x i = ok (if i.val < x.val.length then x.val[i.val]! else 0#u8) := by
  unfold responder.names.octet
  by_cases h : i.val < x.val.length
  · have hlt : i < Slice.len x := by scalar_tac
    rw [getElem!_pos x.val i.val h]
    simp [hlt, h, Slice.index_usize]
  · have hlt : ¬ i < Slice.len x := by scalar_tac
    simp [hlt, h]

theorem octet_val (x : Slice U8) (i : Nat) (b : U8)
    (hb : b = if i < x.val.length then x.val[i]! else 0#u8) : b.val = octetAt x i := by
  unfold octetAt; subst hb; split <;> rfl

end DnsEffect.Responder.Resolve
