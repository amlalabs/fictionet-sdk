module
public import FictionetEngineHttp1
import all Init.Internal.Order.Basic
import all Aeneas.Std.Primitives
@[expose] public section

/-! # Partial-correctness monad helpers and queue push relation

Pure infrastructure shared by all `Effect/` files and downstream proofs:
`Ok`, `Pushed`, `qpos`, and bind/return inversion lemmas. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

/-! ## Results -/

theorem bind_eq_ok {α β : Type _} {x : Result α} {f : α → Result β} {r : β} :
    Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

theorem bind_tc_eq_ok {α β : Type _} {x : Result α} {f : α → Result β} {r : β} :
    (x >>= f) = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := bind_eq_ok

unseal Result in
theorem itree_bind_eq_ok {α β : Type _} {x : Aeneas.Data.Coinductive.ITree RustEffect α}
    {f : α → Aeneas.Data.Coinductive.ITree RustEffect β} {r : β} :
    Aeneas.Data.Coinductive.ITree.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r :=
  bind_eq_ok (x := x) (f := f)

/-- The inversion lemmas for `simp ... at h`. -/
theorem ok_eq_ok {α : Type _} {a b : α} : (ok a : Result α) = ok b ↔ a = b :=
  ⟨fun h => Result.ok_injective h, fun h => h ▸ rfl⟩

/-- Every `ok` result of `x` meets `P`. -/
def Ok {α : Type _} (x : Result α) (P : α → Prop) : Prop := ∀ a, x = ok a → P a

theorem Ok.bind {α β : Type _} {x : Result α} {f : α → Result β} {P : β → Prop} :
    Ok (Std.bind x f) P ↔ Ok x (fun a => Ok (f a) P) := by
  constructor
  · intro h a ha b hb; exact h b (bind_eq_ok.mpr ⟨a, ha, hb⟩)
  · intro h b hb
    obtain ⟨a, ha, hb⟩ := bind_eq_ok.mp hb
    exact h a ha b hb

theorem Ok.bind_tc {α β : Type _} {x : Result α} {f : α → Result β} {P : β → Prop} :
    Ok (x >>= f) P ↔ Ok x (fun a => Ok (f a) P) := Ok.bind

@[simp] theorem Ok.ret {α : Type _} {a : α} {P : α → Prop} : Ok (Result.ok a) P ↔ P a := by
  constructor
  · intro h; exact h a rfl
  · intro h b hb
    have e : a = b := Result.ok_injective hb
    exact e ▸ h

@[simp] theorem Ok.fail {α : Type _} {e : Std.Error} {P : α → Prop} : Ok (Result.fail e) P := by
  intro a h; exact absurd h fail_not_ok

@[simp] theorem Ok.div {α : Type _} {P : α → Prop} : Ok (Result.div : Result α) P := by
  intro a h; exact absurd h div_not_ok

theorem Ok.mono {α : Type _} {x : Result α} {P Q : α → Prop} (h : Ok x P)
    (w : ∀ a, P a → Q a) : Ok x Q := fun a ha => w a (h a ha)

theorem Ok.ite {α : Type _} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop}
    (hx : c → Ok x P) (hy : ¬ c → Ok y P) : Ok (if c then x else y) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem Ok.massert {c : Prop} [Decidable c] {P : Unit → Prop} (h : c → P ()) :
    Ok (Std.massert c) P := by
  unfold Std.massert
  split
  · exact Ok.ret.mpr (h ‹_›)
  · exact Ok.fail

section
unseal Result

theorem returns_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

/-- `Ok` is admissible: the property of a call's results that partial
fixpoint induction carries through a loop. -/
theorem Ok.admissible {α : Type} (P : α → Prop) :
    Lean.Order.admissible (fun call : Result α => Ok call P) := by
  apply Lean.Order.admissible_pi
  intro a
  exact returns_admissible a (P a)

theorem Ok.admissible1 {α : Sort _} {γ : Type} (P : α → γ → Prop) :
    Lean.Order.admissible (fun f : α → Result γ => ∀ a, Ok (f a) (P a)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (call : Result γ) => Ok call (P a)) a
    (Ok.admissible (P a))

theorem Ok.admissible2 {α β : Sort _} {γ : Type} (P : α → β → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → Result γ => ∀ a b, Ok (f a b) (P a b)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → Result γ) => ∀ b, Ok (g b) (P a b)) a
    (Ok.admissible1 (P a))

theorem Ok.admissible3 {α β δ : Sort _} {γ : Type} (P : α → β → δ → γ → Prop) :
    Lean.Order.admissible (fun f : α → β → δ → Result γ => ∀ a b d, Ok (f a b d) (P a b d)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply (fun a (g : β → δ → Result γ) => ∀ b d, Ok (g b d) (P a b d)) a
    (Ok.admissible2 (P a))

/-- A call's result named. -/
theorem Ok.of_eq {α : Type _} {x : Result α} {a : α} {P : α → Prop} (h : Ok x P) (e : x = ok a) :
    P a := h a e

/-! ## Queues -/

/-- The slot `k` places after `head`, wrapping once at `N`: where `push`
puts the item that becomes the `k`-th. -/
def qpos (N head k : Nat) : Nat := if head + k < N then head + k else head + k - N

/-- `q'` is `q` with `es` put after its newest item. -/
structure Pushed {T : Type _} {N : Usize} (q q' : fictionet_core.queue.Queue T N) (es : List T) :
    Prop where
  head : q'.head = q.head
  len : q'.len.val = q.len.val + es.length
  fits : es = [] ∨ (q.head.val ≤ N.val ∧ q.len.val + es.length ≤ N.val)
  slots : ∀ j (hj : j < es.length),
    q'.slots.val[qpos N.val q.head.val (q.len.val + j)]? = some (some es[j])
  others : ∀ i, (∀ j, j < es.length → i ≠ qpos N.val q.head.val (q.len.val + j)) →
    q'.slots.val[i]? = q.slots.val[i]?

theorem Pushed.refl {T : Type _} {N : Usize} (q : fictionet_core.queue.Queue T N) :
    Pushed q q [] where
  head := rfl
  len := by simp
  fits := Or.inl rfl
  slots j hj := by simp at hj
  others _ _ := rfl

theorem Pushed.nil {T : Type _} {N : Usize} {q q' : fictionet_core.queue.Queue T N}
    (h : Pushed q q' []) : q' = q := by
  obtain ⟨slots, head, len⟩ := q
  obtain ⟨slots', head', len'⟩ := q'
  have hh := h.head
  have hl := h.len
  simp only [List.length_nil, Nat.add_zero] at hl hh
  subst hh
  have hlen : len' = len := UScalar.eq_of_val_eq hl
  subst hlen
  have hs : slots' = slots := by
    rw [Array.eq_iff]
    apply List.ext_getElem?
    intro i
    exact h.others i (fun j hj => by simp at hj)
  subst hs
  rfl

theorem qpos_lt {N head k : Nat} (_hh : head ≤ N) (hk : k < N) : qpos N head k < N := by
  unfold qpos; split <;> omega

theorem qpos_inj {N head a b : Nat} (_hh : head ≤ N) (ha : a < N) (hb : b < N)
    (e : qpos N head a = qpos N head b) : a = b := by
  unfold qpos at e; split at e <;> split at e <;> omega

theorem Pushed.trans {T : Type _} {N : Usize} {q q1 q2 : fictionet_core.queue.Queue T N}
    {es1 es2 : List T} (h1 : Pushed q q1 es1) (h2 : Pushed q1 q2 es2) :
    Pushed q q2 (es1 ++ es2) := by
  by_cases ne1 : es1 = []
  · subst ne1; have := h1.nil; subst this; simpa using h2
  by_cases ne2 : es2 = []
  · subst ne2; have := h2.nil; subst this; simpa using h1
  have f1 := h1.fits.resolve_left ne1
  have f2 := h2.fits.resolve_left ne2
  have hd1 := h1.head
  have hl1 := h1.len
  refine {
    head := ?_
    len := ?_
    fits := Or.inr ⟨f1.1, ?_⟩
    slots := ?_
    others := ?_
  }
  · rw [h2.head, h1.head]
  · rw [h2.len, h1.len]; simp; omega
  · have := f2.2; rw [hl1] at this; simpa [Nat.add_assoc] using this
  · intro j hj
    by_cases hj1 : j < es1.length
    · rw [h2.others]
      · rw [List.getElem_append_left hj1]; exact h1.slots j hj1
      · intro j' hj' e
        rw [hd1, hl1] at e
        have := f2.2; rw [hl1] at this
        have := qpos_inj f1.1 (by omega) (by omega) e
        omega
    · have hj2 : j - es1.length < es2.length := by simp at hj; omega
      have := h2.slots (j - es1.length) hj2
      rw [hd1, hl1] at this
      rw [List.getElem_append_right (by omega)]
      rwa [show q.len.val + es1.length + (j - es1.length) = q.len.val + j by omega] at this
  · intro i hi
    rw [h2.others, h1.others]
    · intro j hj; exact hi j (by simp; omega)
    · intro j hj e
      rw [hd1, hl1] at e
      exact hi (es1.length + j) (by simp; omega) (by rw [e, Nat.add_assoc])

/-- None of the events that report a message head, body content, message end,
or an `Incomplete` error. -/
def Benign {B : Type} (e : Event B) : Prop :=
  match e with
  | Event.RequestHead _ => False
  | Event.RequestRejected .. => False
  | Event.ResponseHead _ _ _ => False
  | Event.Content _ _ => False
  | Event.EndMessage _ _ => False
  | Event.Error _ Error.Incomplete => False
  | _ => True

end Http1EngineLengthBody
