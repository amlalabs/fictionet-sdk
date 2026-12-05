module
public import Http1Engine.Effect.Http1.Drive
public import Http1Engine.Effect.Http1.Command
public import Http1Engine.Effect.Http1.New
public import Http1Engine.Effect.Http1.Time
public import Http1Engine.Effect.Http1.TakeBelow
public import Http1Engine.Effect.Http1.SourceDown
public import Http1Engine.Effect.Http1.Pull
public import Http1Engine.Effect.Http1.Advance
@[expose] public section

/-! # Effect lemma for `Http1.settle` / `Http1.settle_loop` and shared trace types -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineLengthBody

/-! ## Runs -/

section Runs

variable {S X : Type}

/-- A run of the step relation `R` from `s` to `s'`: each entry is a step's
kind, its payload and the state after it. -/
inductive Run (R : S → Nat → X → S → Prop) : S → List (Nat × X × S) → S → Prop
  | nil (s : S) : Run R s [] s
  | cons {s s1 s' : S} {k : Nat} {x : X} {l : List (Nat × X × S)} :
      R s k x s1 → Run R s1 l s' → Run R s ((k, x, s1) :: l) s'

/-- Two runs, one after the other. -/
theorem Run.append {R : S → Nat → X → S → Prop} {s s1 s2 : S} {l1 l2 : List (Nat × X × S)}
    (h1 : Run R s l1 s1) (h2 : Run R s1 l2 s2) : Run R s (l1 ++ l2) s2 := by
  revert h2
  induction h1 with
  | nil => exact id
  | cons r _ ih => intro h2; exact .cons r (ih h2)

/-- The `i`-th item of a list, `d` past its end. -/
def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth d l i

/-- The state before the `i`-th step of a run from `s`. -/
def stOf (s : S) : List (Nat × X × S) → Nat → S
  | _, 0 => s
  | [], _ + 1 => s
  | e :: l, i + 1 => stOf e.2.2 l i

/-- A run read as functions: step `i` goes from `stOf s l i` to
`stOf s l (i + 1)`, with the kind and payload of entry `i`. -/
theorem Run.steps {R : S → Nat → X → S → Prop} (d : Nat × X × S) {s s' : S}
    {l : List (Nat × X × S)} (h : Run R s l s') :
    (∀ i < l.length, R (stOf s l i) (nth d l i).1 (nth d l i).2.1 (stOf s l (i + 1))) ∧
      stOf s l l.length = s' := by
  induction h with
  | nil => exact ⟨fun i hi => by simp at hi, rfl⟩
  | cons r _ ih =>
    refine ⟨fun i hi => ?_, ih.2⟩
    cases i with
    | zero => simpa only [stOf, nth, Nat.zero_add] using r
    | succ i => simpa only [stOf, nth] using ih.1 i (by simpa using hi)

/-- The indices of a list's items that meet `p`, mapped through `nth`, are
the list filtered by `p`. -/
theorem range_filter_map {α β : Type} (d : α) (p : α → Bool) (g : α → β) :
    ∀ l : List α,
      ((List.range l.length).filter (fun i => p (nth d l i))).map (fun i => g (nth d l i)) =
        (l.filter p).map g
  | [] => by simp
  | a :: l => by
    have ih := range_filter_map d p g l
    have hs : ∀ i, nth d (a :: l) (i + 1) = nth d l i := fun _ => rfl
    have h0 : nth d (a :: l) 0 = a := rfl
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, h0, List.filter_map,
      Function.comp_def, hs]
    cases hp : p a <;> simp [List.map_map, Function.comp_def, hs, h0, ih]

end Runs

/-! ## Sources -/

/-- `next` handed out the items `l` from `i`, in order, and ended at `i'`. -/
inductive Feeds {I α : Type} (next : I → Result (Option α × I)) : I → List α → I → Prop
  | nil (i : I) : Feeds next i [] i
  | cons {i i1 i' : I} {a : α} {l : List α} :
      next i = ok (some a, i1) → Feeds next i1 l i' → Feeds next i (a :: l) i'

/-- What a source handed out, read as the sequence of its positions. -/
structure FeedsSeq {I α : Type} (next : I → Result (Option α × I)) (i i' : I) (l : List α)
    (ss : Nat → I) : Prop where
  start : ss 0 = i
  finish : ss l.length = i'
  step : ∀ k (hk : k < l.length), next (ss k) = ok (some l[k], ss (k + 1))

theorem Feeds.fn {I α : Type} {next : I → Result (Option α × I)} {i i' : I} {l : List α}
    (h : Feeds next i l i') :
    ∃ ss : Nat → I, FeedsSeq next i i' l ss := by
  induction h with
  | nil i => exact ⟨fun _ => i, { start := rfl, finish := rfl, step := fun k hk => by simp at hk }⟩
  | @cons i i1 i' a l hn _ ih =>
    obtain ⟨ss, hseq⟩ := ih
    refine ⟨fun k => match k with | 0 => i | k + 1 => ss k, {
      start := rfl
      finish := by simpa using hseq.finish
      step := fun k hk => by
        cases k with
        | zero => simpa [hseq.start] using hn
        | succ k => simpa using hseq.step k (by simpa using hk)
    }⟩

theorem entry_admissible4 {α β δ ε : Sort _} {γ : Type} (P : α → β → δ → ε → γ → Prop) :
    Lean.Order.admissible
      (fun f : α → β → δ → ε → Result γ => ∀ a b d e, Ok (f a b d e) (P a b d e)) := by
  apply Lean.Order.admissible_pi
  intro a
  exact Lean.Order.admissible_apply
    (fun a (g : β → δ → ε → Result γ) => ∀ b d e, Ok (g b d e) (P a b d e)) a
    (Ok.admissible3 (P a))

/-! ## The engine's steps -/

/-- Payload of a step on the input side. -/
structure BelowPay (B : Type) where
  now : fictionet_core.Time
  ev : fictionet_interface_byte_stream.Event B
  did : Bool

/-- Payload of a step on the application side. -/
structure AbovePay (B H : Type) where
  now : fictionet_core.Time
  cmd : Command B H
  did : Bool

section Engine

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The steps of a call on the input side: `time` (kind 0), `take_below`
under `room_below` (kind 1), `advance` (kind 2). -/
def StepBelow (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (k : Nat)
    (x : BelowPay B) (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  match k with
  | 0 => rules.Http1.time aR aM cB hH kK cC s x.now = ok s'
  | 1 => rules.Http1.room_below aR aM cB hH kK cC s = ok true ∧
         rules.Http1.take_below aR aM cB hH kK cC s x.ev = ok s'
  | 2 => rules.Http1.advance aR aM cB hH kK cC s = ok (x.did, s')
  | _ => False

/-- The steps of a call on the application side: `time` (kind 0), `advance`
(kind 2), `command` under `takes_command` (kind 3). -/
def StepAbove (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (k : Nat)
    (x : AbovePay B H) (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  match k with
  | 0 => rules.Http1.time aR aM cB hH kK cC s x.now = ok s'
  | 2 => rules.Http1.advance aR aM cB hH kK cC s = ok (x.did, s')
  | 3 => rules.Http1.takes_command aR aM cB hH kK cC s = ok true ∧
         rules.Http1.command aR aM cB hH kK cC s x.cmd = ok s'
  | _ => False

/-- Exact equation for `Http1.settle`. -/
theorem settle_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Http1.settle aR aM cB hH kK cC s = Http1.settle_loop aR aM cB hH kK cC s false := rfl

/-- `settle_loop` is a run of `advance` steps, for any step relation that
counts an `advance` as a step of kind 2. -/
theorem settle_loop_run {X : Type}
    (R : Http1 B H K C HEAD LINES PENDING USER WIRE → Nat → X →
      Http1 B H K C HEAD LINES PENDING USER WIRE → Prop)
    (mk : Bool → X)
    (hR : ∀ s d s', rules.Http1.advance aR aM cB hH kK cC s = ok (d, s') → R s 2 (mk d) s') :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (did : Bool),
      Ok (Http1.settle_loop aR aM cB hH kK cC s did)
        (fun r => ∃ l, Run R s l r.2 ∧ ∀ e ∈ l, e.1 = 2) := by
  apply Http1.settle_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s did, Ok (f s did)
      (fun (r : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) =>
        ∃ l, Run R s l r.2 ∧ ∀ e ∈ l, e.1 = 2))
  · exact Ok.admissible2 (fun s _ (r : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) =>
      ∃ l, Run R s l r.2 ∧ ∀ e ∈ l, e.1 = 2)
  · intro f ih s did r h
    dsimp only at h
    simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair] at h
    obtain ⟨b, h⟩ := h
    obtain ⟨s1, ha, h⟩ := h
    split at h
    · obtain ⟨l, hl, hk⟩ := ih s1 true r h
      exact ⟨(2, mk b, s1) :: l, .cons (hR _ _ _ ha) hl, by
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact hk e he⟩
    · rw [ok_eq_ok] at h
      subst h
      exact ⟨[(2, mk b, s1)], .cons (hR _ _ _ ha) (.nil _), by simp⟩

end Engine

end Http1EngineLengthBody
