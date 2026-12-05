module
public import FictionetEngineHttp1
import all Init.Internal.Order.Basic
import all Aeneas.Std.Primitives
@[expose] public section

/-! # What a call of the engine keeps, and what it queues

Partial correctness throughout: `Ok x P` says every `ok` result of `x`
meets `P`; a call that fails or does not return is not constrained.

`Pushed q q' es`: the queue `q'` is `q` with `es` put after its newest
item, in order, in the slots `push` writes, and no other slot changed.
`Calm s s' es`: a call from `s` to `s'` kept the reading state (the
carry, the held segment, the decoder, the reading flags, the stream's end,
the side and the configuration), moved `read` only to `Discard` or
`Ended` (or from `Paused` to `Head`), never brought the connection back,
and queued exactly `es` for the application. `Benign e`: `e` is none of the
events the length-body reading reads (a head, content, the end of a
message, an `Incomplete` error). -/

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
  refine ⟨?_, ?_, Or.inr ⟨f1.1, ?_⟩, ?_, ?_⟩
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

/-! ## The reading state -/

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}

/-- How a call may move `read`. -/
def ReadStep (a b : Read) : Prop :=
  b = a ∨ b = Read.Discard ∨ b = Read.Ended ∨ (a = Read.Paused ∧ b = Read.Head)

theorem ReadStep.refl (a : Read) : ReadStep a a := Or.inl rfl

theorem ReadStep.trans {a b c : Read} (h1 : ReadStep a b) (h2 : ReadStep b c) : ReadStep a c := by
  unfold ReadStep at *
  rcases h2 with rfl | rfl | rfl | ⟨rfl, rfl⟩
  · exact h1
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases h1 with rfl | h | h | ⟨_, h⟩
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · cases h
    · cases h
    · cases h

/-- A call kept the reading state and queued `es`. -/
structure Calm (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (es : List (Event B)) :
    Prop where
  config : s'.config = s.config
  server : s'.server = s.server
  carry : s'.carry = s.carry
  segment : s'.segment = s.segment
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  below : s'.below = s.below
  read : ReadStep s.read s'.read
  live : s'.connection.live = true → s.connection.live = true
  user : Pushed s.user s'.user es

theorem Calm.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Calm s s [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ReadStep.refl _, id, Pushed.refl _⟩

theorem Calm.trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE} {es1 es2 : List (Event B)}
    (h1 : Calm s s1 es1) (h2 : Calm s1 s2 es2) : Calm s s2 (es1 ++ es2) :=
  ⟨h2.config.trans h1.config, h2.server.trans h1.server, h2.carry.trans h1.carry,
    h2.segment.trans h1.segment, h2.decoder.trans h1.decoder, h2.reading.trans h1.reading,
    h2.below.trans h1.below, h1.read.trans h2.read, fun h => h1.live (h2.live h),
    h1.user.trans h2.user⟩

/-- A state built from `s` by changing only fields outside the reading state. -/
theorem Calm.same {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hc : s'.config = s.config) (hs : s'.server = s.server) (hca : s'.carry = s.carry)
    (hse : s'.segment = s.segment) (hd : s'.decoder = s.decoder) (hr : s'.reading = s.reading)
    (hb : s'.below = s.below) (hrd : s'.read = s.read)
    (hl : s'.connection.live = s.connection.live) (hu : s'.user = s.user) : Calm s s' [] :=
  ⟨hc, hs, hca, hse, hd, hr, hb, Or.inl hrd, fun h => hl ▸ h, hu ▸ Pushed.refl _⟩

/-- None of the events the length-body reading reads. -/
def Benign (e : Event B) : Prop :=
  match e with
  | Event.RequestHead _ => False
  | Event.ResponseHead _ _ _ => False
  | Event.Content _ _ => False
  | Event.EndMessage _ _ => False
  | Event.Error _ Error.Incomplete => False
  | _ => True

/-- A call kept the reading state and queued only benign events. -/
def Quiet (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  ∃ es, Calm s s' es ∧ ∀ e ∈ es, Benign e

theorem Quiet.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Quiet s s :=
  ⟨[], Calm.refl s, by simp⟩

theorem Quiet.trans {s s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : Quiet s s1) (h2 : Quiet s1 s2) : Quiet s s2 := by
  obtain ⟨e1, c1, b1⟩ := h1
  obtain ⟨e2, c2, b2⟩ := h2
  exact ⟨e1 ++ e2, c1.trans c2, by
    intro e he; rcases List.mem_append.mp he with h | h
    · exact b1 e h
    · exact b2 e h⟩

theorem Quiet.of_calm {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} (h : Calm s s' []) :
    Quiet s s' := ⟨[], h, by simp⟩

/-- Continue a quiet run: a quiet prefix, then a call quiet from where it starts. -/
theorem Ok.quiet {α : Type _} {s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {x : Result α} {st : α → Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : Quiet s s1) (h : Ok x (fun a => Quiet s1 (st a))) : Ok x (fun a => Quiet s (st a)) :=
  h.mono fun _ h2 => h1.trans h2

end Http1EngineLengthBody
