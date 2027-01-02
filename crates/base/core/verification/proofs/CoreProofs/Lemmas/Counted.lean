module

public import Aeneas
import all Init.Internal.Order.Basic

@[expose] public section

/-! # Counted twins of translated functions

`C α` is `Result (α × Nat)`: a run and the steps it took. A twin of a
translated function is the same text in `C`: plain `Result` actions are lifted
with count 0, `tick` adds one step, `storage` runs a caller callback as one
step. `Erases f t` says the twin `t` returns `ok (r, c)` for some `c` exactly
when `f` returns `ok r`. -/

open Aeneas Aeneas.Std Result Lean.Order

namespace Counted

universe u v w

/-- A run with its step count. -/
@[irreducible] def C (α : Type u) : Type u := Result (α × Nat)
unseal C
attribute [local implicit_reducible] C

/-- The run under `C`. -/
def C.run {α : Type u} (m : C α) : Result (α × Nat) := m

def C.pure {α : Type u} (a : α) : C α := (Result.ok (a, 0) : Result (α × Nat))

def C.bind {α : Type u} {β : Type v} (m : C α) (k : α → C β) : C β :=
  (Std.bind (m : Result (α × Nat)) fun p =>
    Std.bind (k p.1 : Result (β × Nat)) fun q => Result.ok (q.1, p.2 + q.2) : Result (β × Nat))

instance : Monad C where
  pure := C.pure
  bind := C.bind

/-! Lower the translated subset of do notation to explicit counted binds.
Unlike the ordinary Monad notation, a counted bind may connect different
universes. The existing parser supplies the sequence and branch syntax. -/

open Lean in
syntax (name := countedDo) "counted_do " doSeq : term

section CountedSyntax
open Lean Parser Term

mutual

private meta partial def lowerCountedSeq (seq : TSyntax ``doSeq) : MacroM (TSyntax `term) := do
  match seq with
  | `(doSeq| $[$elems $[;]?]*) => lowerCountedElems elems.toList
  | _ => Macro.throwErrorAt seq "unsupported counted sequence"

private meta partial def lowerCountedElems (elems : List (TSyntax `doElem)) : MacroM (TSyntax `term) := do
  match elems with
  | [] => Macro.throwError "empty counted sequence"
  | elem :: rest =>
    match elem with
    | `(doElem| let $x:ident $[: $ty?]? ← $rhs) =>
      let action ← lowerCountedElems [rhs]
      let next ← lowerCountedElems rest
      if let some ty := ty? then
        `(_root_.Counted.C.bind $action (fun ($x : $ty) => $next))
      else
        `(_root_.Counted.C.bind $action (fun $x => $next))
    | `(doElem| let (_, _, $x:ident) ← $rhs) =>
      let action ← lowerCountedElems [rhs]
      let next ← lowerCountedElems rest
      -- The discarded fields need not be elaborated as pattern variables.
      `(_root_.Counted.C.bind $action (fun countedValue => let $x := countedValue.2.2; $next))
    | `(doElem| let $pat:term ← $rhs) =>
      let action ← lowerCountedElems [rhs]
      let next ← lowerCountedElems rest
      `(_root_.Counted.C.bind $action (fun countedValue => match countedValue with | $pat => $next))
    | `(doElem| let $x:ident $[: $ty?]? := $rhs) =>
      let next ← lowerCountedElems rest
      if let some ty := ty? then `(let $x : $ty := $rhs; $next)
      else `(let $x := $rhs; $next)
    | `(doElem| let $pat:term := $rhs) =>
      let next ← lowerCountedElems rest
      `(match $rhs:term with | $pat => $next)
    | `(doElem| if $cond:doIfCond then $thenSeq:doSeq
          $[else if $econds:doIfCond then $eseqs:doSeq]* else $elseSeq:doSeq) =>
      let branches := (#[(cond, thenSeq)] ++ econds.zip eseqs).toList
      let mut action ← lowerCountedSeq elseSeq
      for (c, branch) in branches.reverse do
        let yes ← lowerCountedSeq branch
        match c with
        | `(doIfCond| $p:term) => action ← `(if $p then $yes else $action)
        | `(doIfCond| $h : $p) =>
          let binder : TSyntax `Lean.binderIdent := ⟨h.raw⟩
          action ← `(if $binder : $p then $yes else $action)
        | _ => Macro.throwErrorAt c "unsupported counted condition"
      lowerCountedRest action rest
    | `(doElem| match $[(generalizing := $gen?)]? $[$motive?:motive]? $discrs,* with $alts:matchAlt*) =>
      let arms : Array (TSyntax ``Term.matchAlt) ← alts.mapM fun alt => do
        match alt with
        | `(matchAltExpr| | $pats,* => $body) =>
          let rhs ← lowerCountedSeq ⟨body.raw⟩
          `(matchAltExpr| | $pats,* => $rhs)
        | _ => Macro.throwErrorAt alt "unsupported counted match arm"
      let action ← `(match $[(generalizing := $gen?)]? $[$motive?]? $[$discrs],* with $arms:matchAlt*)
      lowerCountedRest action rest
    | `(doElem| do $seq:doSeq) =>
      let action ← lowerCountedSeq seq
      lowerCountedRest action rest
    | `(doElem| $expr:term) => lowerCountedRest expr rest
    | _ => Macro.throwErrorAt elem "unsupported counted element"

private meta partial def lowerCountedRest (action : TSyntax `term)
    (rest : List (TSyntax `doElem)) : MacroM (TSyntax `term) := do
  match rest with
  | [] => pure action
  | _ =>
    let next ← lowerCountedElems rest
    `(_root_.Counted.C.bind $action (fun _ => $next))

end

macro_rules
  | `(counted_do $seq:doSeq) => lowerCountedSeq seq

end CountedSyntax

/-- A `Result` action, counted 0. -/
def lift {α : Type u} (m : Result α) : C α :=
  (Std.bind m fun a => Result.ok (a, 0) : Result (α × Nat))

instance : MonadLift Result C where
  monadLift := lift

/-- One step. -/
def tick : C PUnit.{u+1} := (Result.ok (PUnit.unit, 1) : Result (PUnit × Nat))

/-- A `Result` action that costs `n` steps. -/
def costed {α : Type u} (m : Result α) (n : Nat) : C α :=
  (Std.bind m fun a => Result.ok (a, n) : Result (α × Nat))

/-- A caller callback (storage), counted 1. -/
def storage {α : Type u} (m : Result α) : C α := costed m 1

/-- `copy_from_slice`: one step and one per octet copied. -/
def copy_from_slice {T : Type u} (i : core.marker.Copy T) (s src : Slice T) : C (Slice T) :=
  costed (core.slice.Slice.copy_from_slice i s src) (1 + src.length)

/-- `fill`: one step and one per element filled. -/
def fill {T : Type u} (i : core.clone.Clone T) (s : Slice T) (v : T) : C (Slice T) :=
  costed (core.slice.Slice.fill i s v) (1 + s.length)

instance {α : Type u} : Lean.Order.PartialOrder (C α) :=
  inferInstanceAs (Lean.Order.PartialOrder (Result (α × Nat)))
noncomputable instance {α : Type u} : CCPO (C α) := inferInstanceAs (CCPO (Result (α × Nat)))

noncomputable instance : MonoBind C where
  bind_mono_left := by
    intro α β a₁ a₂ f h
    exact MonoBind.bind_mono_left (m := Result) h
  bind_mono_right := by
    intro α β a f₁ f₂ h
    apply MonoBind.bind_mono_right (m := Result)
    intro p
    exact MonoBind.bind_mono_left (m := Result) (h p.1)

/-- Explicit counted binds are monotone, including across universe levels. -/
@[partial_fixpoint_monotone]
theorem C.bind_mono {α : Type u} {β : Type v} {γ : Sort w} [PartialOrder γ]
    (f : γ → C α) (g : γ → α → C β) (hf : monotone f) (hg : monotone g) :
    monotone (fun x => C.bind (f x) (g x)) := by
  unfold C.bind
  apply Std.bind_mono
  · exact hf
  · intro x y h p
    have hm : monotone (fun z => (g z p.1 : Result (β × Nat))) := by
      intro a b hab
      exact hg a b hab p.1
    have hk : monotone (fun (_ : γ) (q : β × Nat) =>
        (ok (q.1, p.2 + q.2) : Result (β × Nat))) := monotone_const _
    exact Std.bind_mono _ _ hm hk x y h

-- An explicit bind under a recursive call must use the same monotone order
-- for either universe.
private def countedLoopFixture {α : Type u} {β : Type v}
    (m : Result α) (n : Result β) (i : Nat) : C β := counted_do
  if i = 0 then Counted.storage n
  else
    let _ ← Counted.storage m
    countedLoopFixture m n (i - 1)
partial_fixpoint

-- So must a recursive call under a pattern `let` of a plain value.
private def countedPairFixture (m : Result Nat) (o : Option Nat) : C Nat := counted_do
  let (o1, o2) := core.option.Option.take o
  match o1 with
  | none => Counted.storage m
  | some _ => countedPairFixture m o2
partial_fixpoint

/-- Binds of the original nest to the right, and a bind after an `if` goes
into its branches; the same for the twin. The walk normalizes both sides with
these when their shapes differ (the twin's `do` pushes the rest of a block
into the branches of an `if` it binds). -/
theorem result_bind_ite {α β : Type u} (c : Prop) [Decidable c] (a b : Result α)
    (k : α → Result β) : ((if c then a else b) >>= k) = if c then a >>= k else b >>= k := by
  split <;> rfl

theorem result_bind_ite' {α : Type u} {β : Type v} (c : Prop) [Decidable c] (a b : Result α)
    (k : α → Result β) :
    Std.bind (if c then a else b) k = if c then Std.bind a k else Std.bind b k := by
  split <;> rfl

/-- The original's typeclass bind is `Std.bind`: the walk writes every
bind of the original in one form, so a block bound by `>>=` inside one bound
by `Std.bind` (or the other way) still reassociates. -/
theorem result_bind_std {α β : Type u} (e : Result α) (g : α → Result β) :
    (e >>= g) = Std.bind e g := rfl

/-- The ordinary monad bind is the same-universe case of the counted bind. -/
theorem c_bind_std {α β : Type u} (m : C α) (k : α → C β) :
    (m >>= k) = C.bind m k := rfl

theorem c_bind_ite {α : Type u} {β : Type v} (c : Prop) [Decidable c] (a b : C α) (k : α → C β) :
    C.bind (if c then a else b) k = if c then C.bind a k else C.bind b k := by
  split <;> rfl

theorem c_bind_assoc {α : Type u} {β : Type v} {γ : Type w}
    (m : C α) (f : α → C β) (g : β → C γ) :
    C.bind (C.bind m f) g = C.bind m (fun x => C.bind (f x) g) := by
  simp only [C.bind, Std.bind_assoc, bind_ok, Nat.add_assoc]

/-- Returning the value of a counted action preserves both value and count. -/
theorem c_bind_pure {α : Type u} (m : C α) : C.bind m Pure.pure = m := by
  show Std.bind m (fun p => Std.bind (ok (p.1, 0))
    (fun q => ok (q.1, p.2 + q.2))) = m
  simp only [bind_ok, Nat.add_zero, Prod.mk.eta, Std.bind_pure]

/-- The same right identity with the explicit counted value constructor. -/
theorem c_bind_pure_value {α : Type u} (m : C α) : C.bind m C.pure = m :=
  c_bind_pure m

/-- A pattern `let (a, b) := p` of the original, read by projections as the
twin's `do` reads it. -/
theorem uncurry_proj {α β γ : Type _} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by
  cases p; rfl

theorem bind_ok_inv {α : Type u} {β : Type v} {m : Result α} {k : α → Result β} {r : β}
    (h : Std.bind m k = ok r) : ∃ a, m = ok a ∧ k a = ok r := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k' => simp at h
  | div => simp at h

/-- Every `ok r` of `f` is an `ok (r, c)` of the twin. -/
@[irreducible] def Up {α : Type u} (f : Result α) (t : C α) : Prop :=
  ∀ r, f = ok r → ∃ c, t.run = ok (r, c)

/-- Every `ok (r, c)` of the twin is an `ok r` of `f`. -/
@[irreducible] def Down {α : Type u} (f : Result α) (t : C α) : Prop :=
  ∀ r c, t.run = ok (r, c) → f = ok r

unseal Up Down

/-- The twin `t` returns `ok (r, c)` for some `c` exactly when `f` returns `ok r`. -/
def Erases {α : Type u} (f : Result α) (t : C α) : Prop :=
  ∀ r, f = ok r ↔ ∃ c, t.run = ok (r, c)

theorem Erases.of {α : Type u} {f : Result α} {t : C α} (up : Up f t) (down : Down f t) :
    Erases f t :=
  fun r => ⟨up r, fun ⟨c, h⟩ => down r c h⟩

theorem Up.pure {α : Type u} (a : α) : Up (ok a) (Pure.pure a : C α) := by
  intro r h
  simp only [ok.injEq] at h
  subst h
  exact ⟨0, rfl⟩

theorem Up.pure_of_eq {α : Type u} {a b : α} (h : a = b) : Up (ok a) (Pure.pure b : C α) := by
  subst h; exact Up.pure a

theorem Down.pure {α : Type u} (a : α) : Down (ok a) (Pure.pure a : C α) := by
  intro r c h
  simp only [C.run, Pure.pure, C.pure, ok.injEq, Prod.mk.injEq] at h
  rw [h.1]

theorem Down.pure_of_eq {α : Type u} {a b : α} (h : a = b) : Down (ok a) (Pure.pure b : C α) := by
  subst h; exact Down.pure a

theorem Up.lift {α : Type u} (m : Result α) : Up m (MonadLift.monadLift m : C α) := by
  intro r h
  subst h
  exact ⟨0, by simp [C.run, MonadLift.monadLift, Counted.lift]⟩

theorem Down.lift {α : Type u} (m : Result α) : Down m (MonadLift.monadLift m : C α) := by
  intro r c h
  simp only [C.run, MonadLift.monadLift, Counted.lift] at h
  obtain ⟨a, ha, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  rw [ha, e.1]

theorem Up.lift' {α : Type u} (m : Result α) : Up m (Counted.lift m) := Up.lift m
theorem Down.lift' {α : Type u} (m : Result α) : Down m (Counted.lift m) := Down.lift m
theorem Up.liftT {α : Type u} (m : Result α) : Up m (MonadLiftT.monadLift m : C α) := Up.lift m
theorem Down.liftT {α : Type u} (m : Result α) : Down m (MonadLiftT.monadLift m : C α) :=
  Down.lift m

theorem Up.costed {α : Type u} (m : Result α) (n : Nat) : Up m (Counted.costed m n) := by
  intro r h
  subst h
  exact ⟨n, by simp [C.run, Counted.costed]⟩

theorem Down.costed {α : Type u} (m : Result α) (n : Nat) : Down m (Counted.costed m n) := by
  intro r c h
  simp only [C.run, Counted.costed] at h
  obtain ⟨a, ha, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  rw [ha, e.1]

theorem Up.storage {α : Type u} (m : Result α) : Up m (Counted.storage m) := Up.costed m 1
theorem Down.storage {α : Type u} (m : Result α) : Down m (Counted.storage m) := Down.costed m 1

theorem Up.copy_from_slice {T : Type u} (i : core.marker.Copy T) (s src : Slice T) :
    Up (core.slice.Slice.copy_from_slice i s src) (Counted.copy_from_slice i s src) :=
  Up.costed _ _
theorem Down.copy_from_slice {T : Type u} (i : core.marker.Copy T) (s src : Slice T) :
    Down (core.slice.Slice.copy_from_slice i s src) (Counted.copy_from_slice i s src) :=
  Down.costed _ _
theorem Up.fill {T : Type u} (i : core.clone.Clone T) (s : Slice T) (v : T) :
    Up (core.slice.Slice.fill i s v) (Counted.fill i s v) := Up.costed _ _
theorem Down.fill {T : Type u} (i : core.clone.Clone T) (s : Slice T) (v : T) :
    Down (core.slice.Slice.fill i s v) (Counted.fill i s v) := Down.costed _ _

theorem Up.bind {α : Type u} {β : Type v} {m : Result α} {t : C α} {k : α → Result β} {u : α → C β}
    (hm : Up m t) (hk : ∀ a, Up (k a) (u a)) : Up (Std.bind m k) (C.bind t u) := by
  intro r h
  obtain ⟨a, ha, hka⟩ := bind_ok_inv h
  obtain ⟨c₁, h₁⟩ := hm a ha
  obtain ⟨c₂, h₂⟩ := hk a r hka
  simp only [C.run] at h₁ h₂
  exact ⟨c₁ + c₂, by
    simp only [C.run, C.bind]
    rw [h₁, bind_ok]; dsimp only; rw [h₂, bind_ok]⟩

theorem Down.bind {α : Type u} {β : Type v} {m : Result α} {t : C α} {k : α → Result β} {u : α → C β}
    (hm : Down m t) (hk : ∀ a, Down (k a) (u a)) : Down (Std.bind m k) (C.bind t u) := by
  intro r c h
  simp only [C.run, C.bind] at h
  obtain ⟨p, hp, h'⟩ := bind_ok_inv h
  obtain ⟨q, hq, e⟩ := bind_ok_inv h'
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, _⟩ := e
  rw [hm p.1 p.2 hp, bind_ok, hk p.1 q.1 q.2 hq]

theorem Up.bind' {α β : Type u} {m : Result α} {t : C α} {k : α → Result β} {u : α → C β}
    (hm : Up m t) (hk : ∀ a, Up (k a) (u a)) : Up (m >>= k) (t >>= u) := Up.bind hm hk

theorem Down.bind' {α β : Type u} {m : Result α} {t : C α} {k : α → Result β} {u : α → C β}
    (hm : Down m t) (hk : ∀ a, Down (k a) (u a)) : Down (m >>= k) (t >>= u) := Down.bind hm hk

theorem Up.tick {α : Type u} {m : Result α} {t : PUnit.{v+1} → C α} (h : Up m (t PUnit.unit)) :
    Up m (C.bind Counted.tick t) := by
  intro r hr
  obtain ⟨c, hc⟩ := h r hr
  simp only [C.run] at hc
  exact ⟨1 + c, by simp only [C.run, C.bind, Counted.tick, bind_ok]; rw [hc, bind_ok]⟩

theorem Down.tick {α : Type u} {m : Result α} {t : PUnit.{v+1} → C α} (h : Down m (t PUnit.unit)) :
    Down m (C.bind Counted.tick t) := by
  intro r c hc
  simp only [C.run, C.bind, Counted.tick, bind_ok] at hc
  obtain ⟨q, hq, e⟩ := bind_ok_inv hc
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, _⟩ := e
  exact h q.1 q.2 hq

theorem Up.ite {α : Type u} {p : Prop} [Decidable p] {a b : Result α} {t u : C α}
    (ha : p → Up a t) (hb : ¬ p → Up b u) : Up (if p then a else b) (if p then t else u) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem Down.ite {α : Type u} {p : Prop} [Decidable p] {a b : Result α} {t u : C α}
    (ha : p → Down a t) (hb : ¬ p → Down b u) : Down (if p then a else b) (if p then t else u) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

/-! A bind after an `if` goes into its branches, at the head of one side
only: the walk uses these when the other side does not bind the same `if`. -/

theorem Up.bind_ite_left {α : Type u} {β : Type v} {p : Prop} [Decidable p] {a b : Result α}
    {k : α → Result β} {t : C β} (h : Up (if p then Std.bind a k else Std.bind b k) t) :
    Up (Std.bind (if p then a else b) k) t := by
  rw [result_bind_ite']; exact h

theorem Down.bind_ite_left {α : Type u} {β : Type v} {p : Prop} [Decidable p] {a b : Result α}
    {k : α → Result β} {t : C β} (h : Down (if p then Std.bind a k else Std.bind b k) t) :
    Down (Std.bind (if p then a else b) k) t := by
  rw [result_bind_ite']; exact h

theorem Up.bind_ite_right {α : Type u} {β : Type v} {p : Prop} [Decidable p] {m : Result β}
    {a b : C α} {u : α → C β} (h : Up m (if p then C.bind a u else C.bind b u)) :
    Up m (C.bind (if p then a else b) u) := by
  rw [c_bind_ite]; exact h

theorem Down.bind_ite_right {α : Type u} {β : Type v} {p : Prop} [Decidable p] {m : Result β}
    {a b : C α} {u : α → C β} (h : Down m (if p then C.bind a u else C.bind b u)) :
    Down m (C.bind (if p then a else b) u) := by
  rw [c_bind_ite]; exact h

/-! ## Loops: the partial correctness the fixpoint inductions use -/

unseal Result

/-- The WP that lets a run fail: `OkThen m q` says that if `m` returns
`ok a` then `q a`. -/
def okWP : Aeneas.Data.Coinductive.EffectWP RustEffect where
  State := Unit
  wp _ _ _ := True

instance : okWP.Monotonic := ⟨fun _ _ h => h⟩
instance : okWP.Conjunctive := ⟨fun _ _ _ => trivial⟩

def OkThen {α : Type u} (m : Result α) (q : α → Prop) : Prop :=
  Aeneas.Data.Coinductive.DWLP okWP m (fun v _ => q v) ()

theorem okThen_iff {α : Type u} (m : Result α) (q : α → Prop) :
    OkThen m q ↔ ∀ a, m = ok a → q a := by
  constructor
  · intro h a e
    subst e
    exact (Aeneas.Data.Coinductive.DWLP.ret_iff (θ := okWP)).mp h
  · intro h
    unfold OkThen
    cases m with
    | ret a => exact (Aeneas.Data.Coinductive.DWLP.ret_iff (θ := okWP)).mpr (h a rfl)
    | vis i k => exact Aeneas.Data.Coinductive.DWLP.vis (θ := okWP) trivial
    | div => exact Aeneas.Data.Coinductive.DWLP.div

theorem up_iff_okThen {α : Type u} (f : Result α) (t : C α) :
    Up f t ↔ OkThen f (fun r => ∃ c, t.run = ok (r, c)) := (okThen_iff _ _).symm

theorem down_iff_okThen {α : Type u} (f : Result α) (t : C α) :
    Down f t ↔ OkThen (t.run) (fun p => f = ok p.1) := by
  rw [okThen_iff]
  exact ⟨fun h p e => h p.1 p.2 e, fun h r c e => h (r, c) e⟩

theorem okThen_func_admissible {α : Sort v} {β : Type u} (arg : α) (q : β → Prop) :
    admissible (fun f : α → Result β => OkThen (f arg) q) :=
  admissible_apply (fun _ m => OkThen m q) arg
    (Aeneas.Data.Coinductive.DWLP.admissible okWP (fun v _ => q v) ())

theorem okThen_run_func_admissible {α : Sort v} {β : Type u} (arg : α) (q : β × Nat → Prop) :
    admissible (fun f : α → C β => OkThen (f arg).run q) :=
  okThen_func_admissible (β := β × Nat) arg q

/-! ## Loops Aeneas writes with `loop` -/

/-- The twin of Aeneas's `loop`: the same rounds in `C`. -/
def loop {α β : Type u} (body : α → C (ControlFlow α β)) (x : α) : C β := do
  let r ← body x
  match r with
  | ControlFlow.cont y => loop body y
  | ControlFlow.done b => pure b
partial_fixpoint

theorem Up.loop {α β : Type u} {f : α → Result (ControlFlow α β)} {g : α → C (ControlFlow α β)}
    (h : ∀ x, Up (f x) (g x)) : ∀ x, Up (Aeneas.Std.loop f x) (Counted.loop g x) := by
  intro x
  apply (up_iff_okThen _ _).mpr
  revert x
  apply Aeneas.Std.loop.fixpoint_induct (motive := fun F => ∀ x,
    OkThen (F x) (fun r => ∃ c, (Counted.loop g x).run = ok (r, c)))
  · repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro F ih x
    rw [okThen_iff]
    intro r hr
    obtain ⟨cf, hf, hk⟩ := bind_ok_inv hr
    obtain ⟨c₁, h₁⟩ := h x cf hf
    rw [Counted.loop]
    simp only [C.run, Bind.bind, C.bind] at h₁ ⊢
    rw [h₁, bind_ok]
    cases cf with
    | cont y =>
      obtain ⟨c₂, h₂⟩ := (okThen_iff _ _).mp (ih y) r hk
      simp only [C.run] at h₂
      exact ⟨c₁ + c₂, by dsimp only; rw [h₂, bind_ok]⟩
    | done b =>
      simp only [ok.injEq] at hk
      subst hk
      exact ⟨c₁ + 0, by simp only [Pure.pure, C.pure, bind_ok]⟩

theorem Down.loop {α β : Type u} {f : α → Result (ControlFlow α β)} {g : α → C (ControlFlow α β)}
    (h : ∀ x, Down (f x) (g x)) : ∀ x, Down (Aeneas.Std.loop f x) (Counted.loop g x) := by
  intro x
  apply (down_iff_okThen _ _).mpr
  revert x
  apply Counted.loop.fixpoint_induct (motive := fun G => ∀ x,
    OkThen (G x).run (fun p => Aeneas.Std.loop f x = ok p.1))
  · repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_run_func_admissible
  · intro G ih x
    rw [okThen_iff]
    intro p hp
    simp only [C.run, Bind.bind, C.bind] at hp
    obtain ⟨q, hq, hk⟩ := bind_ok_inv hp
    obtain ⟨q', hq', e⟩ := bind_ok_inv hk
    simp only [ok.injEq] at e
    subst e
    rw [Aeneas.Std.loop, h x q.1 q.2 hq, bind_ok]
    obtain ⟨cf, c₁⟩ := q
    cases cf with
    | cont y => exact (okThen_iff _ _).mp (ih y) q' hq'
    | done b =>
      simp only [Pure.pure, C.pure, ok.injEq] at hq'
      subst hq'
      rfl

/-- The ordinary result order used by generated fixpoint inductions. -/
noncomputable abbrev resultCurryOrder (α : Type u) : CCPO (Result α) := inferInstance

/-- The counted result order used by generated fixpoint inductions. -/
noncomputable abbrev countedCurryOrder (α : Type u) : CCPO (C α) := inferInstance

open Lean Meta in
/-- Build a function-space order from its result order, one binder at a time.
This avoids asking typeclass search to rediscover a long curried instance. -/
private meta partial def curriedCCPO (ty : Expr) : MetaM Expr := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  match ty with
  | .forallE n dom body _ =>
    withLocalDeclD n dom fun x => do
      let tail := body.instantiate1 x
      let orderInst ← curriedCCPO tail
      let family ← mkLambdaFVars #[x] tail
      let instances ← mkLambdaFVars #[x] orderInst
      mkAppOptM ``Lean.Order.instCCPOPi #[some dom, some family, some instances]
  | _ =>
    if ty.isAppOfArity ``Aeneas.Std.Result 1 then
      mkAppM ``resultCurryOrder #[ty.getAppArgs[0]!]
    else if ty.isAppOfArity ``Counted.C 1 then
      mkAppM ``countedCurryOrder #[ty.getAppArgs[0]!]
    else
      throwError "curriedCCPO: expected an original or counted result order"

open Lean Meta Elab Tactic in
/-- Curry one pair of arguments of an admissibility goal, supplying the
remaining function-space order structurally. -/
elab "count_curry_admissible" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let_expr Lean.Order.admissible ty _ P := tgt
    | throwError "count_curry_admissible: not an admissibility goal"
  let .forallE _ a1 rest _ := ty
    | throwError "count_curry_admissible: not a curried function"
  let .forallE _ a2 a3 _ := rest
    | throwError "count_curry_admissible: fewer than two arguments"
  if a2.hasLooseBVars || a3.hasLooseBVars then
    throwError "count_curry_admissible: dependent argument type"
  let inst ← curriedCCPO a3
  let thm ← mkConstWithFreshMVarLevels ``Aeneas.DspecInduction.curry_admissible
  replaceMainGoal (← g.apply (mkAppN thm #[a1, a2, a3, P, inst]))

example : Lean.Order.admissible (fun (_ : Nat → Nat → Nat → Nat → Result Nat) => True) := by
  iterate 3 count_curry_admissible
  unfold Lean.Order.admissible
  intros
  exact True.intro

example : Lean.Order.admissible (fun (_ : Nat → Nat → Nat → Nat → C Nat) => True) := by
  iterate 3 count_curry_admissible
  unfold Lean.Order.admissible
  intros
  exact True.intro

/-! ## Simplifying near the head

The walk takes a body one action at a time, so it needs only the head of each
side simplified; the rest is simplified when the walk reaches it. A `simp`
over a whole long body nests a few calls per level of the body and runs out of
recursion depth on a long function. `count_simp` and `count_dsimp` are `simp`
and `dsimp` that do not enter a long lambda (a bind's continuation, a match
arm), and `countFind?` searches the same part of a term; their recursion depth
is bounded by the head's nesting, not by the length of the body. -/

/-- The depth (`Expr.approxDepth`) past which a lambda is a body's rest. -/
meta def countShallow : UInt32 := 64

/-- A lambda the simplifications near the head leave alone. -/
meta def countDeep (e : Lean.Expr) : Bool := e.isLambda && e.approxDepth > countShallow

open Lean Meta Simp in
/-- Simp methods that leave a long lambda as it is. -/
meta def countMethods (m : Methods) : Methods :=
  { m with
    pre := fun e => if countDeep e then return .done { expr := e } else m.pre e
    dpre := fun e => if countDeep e then return .done e else m.dpre e }

open Lean in
/-- `Expr.find?` that does not enter a long lambda. -/
meta partial def countFind? (p : Expr → Bool) (e : Expr) : Option Expr :=
  if p e then some e else
  match e with
  | .app f a => (countFind? p f).orElse fun _ => countFind? p a
  | .lam _ t b _ => if countDeep e then none else
      (countFind? p t).orElse fun _ => countFind? p b
  | .forallE _ t b _ => (countFind? p t).orElse fun _ => countFind? p b
  | .letE _ t v b _ => ((countFind? p t).orElse fun _ => countFind? p v).orElse
      fun _ => countFind? p b
  | .mdata _ b => countFind? p b
  | .proj _ _ b => countFind? p b
  | _ => none

open Lean Meta Elab Tactic in
/-- `count_simp simp only [...]`: the `simp` call on the goal, near the head. -/
elab "count_simp " s:tactic : tactic => withMainContext do
  unless s.raw.isOfKind ``Lean.Parser.Tactic.simp do throwError "count_simp: not a simp call"
  let { ctx, simprocs, dischargeWrapper, .. } ← mkSimpContext s (eraseLocal := false)
  dischargeWrapper.with fun discharge? => do
    let g ← getMainGoal
    let tgt ← instantiateMVars (← g.getType)
    let methods := match discharge? with
      | none => Simp.mkDefaultMethodsCore simprocs
      | some d => Simp.mkMethods simprocs d (wellBehavedDischarge := false)
    let (r, _) ← Simp.main tgt ctx (methods := countMethods methods)
    if r.expr.isTrue then
      g.assign (← mkOfEqTrue (← r.getProof))
      replaceMainGoal []
    else
      let g' ← applySimpResultToTarget g tgt r
      if g' == g then throwError "count_simp: no progress"
      replaceMainGoal [g']

open Lean Meta Elab Tactic in
/-- `count_dsimp dsimp only [...]`: the `dsimp` call on the goal, near the head. -/
elab "count_dsimp " s:tactic : tactic => withMainContext do
  unless s.raw.isOfKind ``Lean.Parser.Tactic.dsimp do throwError "count_dsimp: not a dsimp call"
  let { ctx, simprocs, .. } ← mkSimpContext s (eraseLocal := false) (kind := .dsimp)
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let (e, _) ← Simp.dsimpMain tgt ctx (methods := countMethods (Simp.mkDefaultMethodsCore simprocs))
  if e.isTrue then
    g.assign (mkConst ``True.intro)
    replaceMainGoal []
  else
    if e == tgt then throwError "count_dsimp: no progress"
    replaceMainGoal [← g.replaceTargetDefEq e]

open Lean Meta Elab Tactic in
/-- A plain `Result` action lifted with count 0. Refuses a translated
function (a name under a `fictionet_` namespace): that call must go through
its twin, and a missing twin would be counted 0. -/
elab "count_lift" : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← getMainTarget))
  unless tgt.isAppOf ``Counted.Up || tgt.isAppOf ``Counted.Down do
    throwError "count_lift: not an Up or Down goal"
  let m := tgt.getAppArgs[1]!
  if let .const n _ := m.getAppFn then
    if n.getRoot.toString.startsWith "fictionet_" then
      throwError "count_lift: {n} is translated and has no twin here"
  let thms := if tgt.isAppOf ``Counted.Up then [``Counted.Up.lift, ``Counted.Up.lift', ``Counted.Up.liftT]
    else [``Counted.Down.lift, ``Counted.Down.lift', ``Counted.Down.liftT]
  for thm in thms do
    let s ← saveState
    try
      let gs ← withReducible <| (← getMainGoal).apply (← mkConstWithFreshMVarLevels thm)
      replaceMainGoal gs
      return
    catch _ => s.restore
  throwError "count_lift: not a lifted action"

open Lean Meta Elab Tactic in
/-- Close the goal with a hypothesis that states `Up` or `Down` of a callee
(or of the recursive call, in a fixpoint induction). -/
elab "count_hyp" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let head ← forallTelescope ty fun _ b => do
      if b.isAppOf ``Counted.Up || b.isAppOf ``Counted.Down then
        return some (b.getAppFn.constName!, b.getAppArgs[1]!.getAppFn)
      return none
    let some (rel, origHead) := head | continue
    unless tgt.isAppOf rel do continue
    let goalHead := tgt.getAppArgs[1]!.getAppFn
    let sameHead := match origHead, goalHead with
      | .const a _, .const b _ => a == b
      | _, _ => false
    unless origHead.isFVar || sameHead do continue
    let s ← saveState
    try
      let gs ← withReducible <| g.apply (mkFVar d.fvarId)
      if gs.isEmpty then
        replaceMainGoal []
        return
      s.restore
    catch _ => s.restore
  throwError "count_hyp: no hypothesis closes the goal"

open Lean Meta Elab Tactic in
/-- Case on the first discriminant of the first `match` in the goal, on
both sides at once (the original and its twin match on the same term). When
casing leaves that match unreduced (a match on literals), split it with
`split` instead and reduce the twin's match with the equation `split` adds. -/
elab "count_cases" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  -- A `match`, or a pattern `let (a, b) := p` (elaborated as `Function.uncurry f p`).
  let isUncurry (e : Expr) : Bool := e.isAppOfArity ``Function.uncurry 5
  let some m := countFind? (fun e =>
      if isUncurry e then !e.getAppArgs[4]!.hasLooseBVars else
      match isMatcherAppCore? env e with
      | some info => !(e.getAppArgs[info.getFirstDiscrPos]?.getD e).hasLooseBVars
      | none => false) tgt
    | throwError "count_cases: no match in the goal"
  let (d, matcher?) ← if isUncurry m then pure (m.getAppArgs[4]!, none) else do
    let some info := isMatcherAppCore? env m | throwError "count_cases: not a matcher"
    pure (m.getAppArgs[info.getFirstDiscrPos]!, some m.getAppFn.constName!)
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let s ← saveState
  let byCases : TacticM (Option (List MVarId)) := do
    let (fv, g) ← if d.isFVar then pure (d.fvarId!, g) else do
      let (fvs, g') ← g.generalize #[{ expr := d, xName? := `d }]
      pure (fvs[0]!, g')
    let subgoals ← g.cases fv
    let mut out := []
    for sg in subgoals.toList do
      setGoals [sg.mvarId]
      try evalTactic (← `(tactic| count_simp simp only [Aeneas.Std.uncurry_apply_pair, Function.uncurry_apply_pair])) catch _ => pure ()
      try evalTactic (← `(tactic| count_dsimp dsimp only)) catch _ => pure ()
      for g' in (← getGoals) do
        let t ← instantiateMVars (← g'.getType)
        if let some matcher := matcher? then
          if (countFind? (fun e => e.isAppOf matcher) t).isSome then return none
      out := out ++ (← getGoals)
    return some out
  match (← try byCases catch _ => pure none) with
  | some out => setGoals (out ++ rest)
  | none =>
    s.restore
    setGoals [g]
    evalTactic (← `(tactic| split <;> (try (count_simp simp only [*])) <;> (try split) <;>
      (try contradiction) <;> (try (count_simp simp only [*]))))
    setGoals ((← getGoals) ++ rest)

open Lean Meta Elab Tactic in
/-- Take apart a pair variable that a `match` (or a pattern `let`) in the
goal reads. The original reads the pair by `match` where the twin's `do`
reads it by projections; with the pair taken apart both sides read the
same components, and the walk pairs their binds again. -/
elab "count_pair" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let fv := mkFVar d.fvarId
    let read := tgt.find? (fun e =>
      ((e.isAppOfArity ``Function.uncurry 5 || e.isAppOfArity ``Aeneas.Std.uncurry 5) &&
        e.getAppArgs[4]! == fv) ||
      (match isMatcherAppCore? env e with
       | some info => (e.getAppArgs[info.getFirstDiscrPos]?.getD e) == fv
       | none => false))
    if read.isNone then continue
    let ty ← whnfR (← instantiateMVars d.type)
    unless ty.isAppOfArity ``Prod 2 do continue
    let rest := (← getGoals).drop 1
    let subgoals ← (← getMainGoal).cases d.fvarId
    let mut out := []
    for sg in subgoals.toList do
      setGoals [sg.mvarId]
      try evalTactic (← `(tactic| count_simp simp only [Aeneas.Std.uncurry_apply_pair, Function.uncurry_apply_pair])) catch _ => pure ()
      try evalTactic (← `(tactic| count_dsimp dsimp only)) catch _ => pure ()
      out := out ++ (← getGoals)
    setGoals (out ++ rest)
    return
  throwError "count_pair: no pair variable read by a match"

open Lean Meta Elab Tactic in
/-- Split on the condition of the first `if` in the goal, and reduce every
`if` on it near the head of both sides. A condition an earlier split already
decided (a hypothesis states it or its negation) is reduced without a split. -/
elab "count_ite" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some e := countFind? (fun e => (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) &&
      !e.getAppArgs[1]!.hasLooseBVars) tgt
    | throwError "count_ite: no if in the goal"
  let cond := e.getAppArgs[1]!
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty == cond || ty == mkNot cond then
      let h ← Lean.Elab.Term.exprToSyntax (mkFVar d.fvarId)
      evalTactic (← `(tactic| count_simp simp only [$h:term, ↓reduceIte, ↓reduceDIte,
        eq_self_iff_true, Bool.true_eq_false, Bool.false_eq_true]))
      return
  let c ← Lean.Elab.Term.exprToSyntax cond
  evalTactic (← `(tactic| by_cases countedH : $c <;>
    count_simp simp only [countedH, ↓reduceIte, ↓reduceDIte, eq_self_iff_true, Bool.true_eq_false,
      Bool.false_eq_true]))

open Lean Meta Elab Tactic in
/-- Decompose explicit binds when their first actions share a callee
certificate. Other goals use the ordinary normalization walk. -/
elab "count_direct_bind" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOf ``Counted.Up || tgt.isAppOf ``Counted.Down do
    throwError "count_direct_bind: not an erasure goal"
  let orig := tgt.getAppArgs[1]!
  let twin := tgt.getAppArgs[2]!
  unless orig.isAppOf ``Aeneas.Std.bind && twin.isAppOf ``Counted.C.bind do
    throwError "count_direct_bind: not explicit binds"
  let thm := if tgt.isAppOf ``Counted.Up then ``Counted.Up.bind else ``Counted.Down.bind
  let rest := (← getGoals).drop 1
  let [action, cont] ← withReducible <| (← getMainGoal).apply (← mkConstWithFreshMVarLevels thm)
    | throwError "count_direct_bind: unexpected bind premises"
  setGoals [action]
  evalTactic (← `(tactic| count_hyp))
  setGoals (cont :: rest)
  evalTactic (← `(tactic| intro; beta_reduce))

open Lean Meta Elab Tactic in
/-- The head constant of `e` when no reducible unfolding can change it: not
reducible and not a projection (a class method such as `Bind.bind`). -/
meta def rigidHead (e : Expr) : MetaM (Option Name) := do
  let .const n _ := (← instantiateMVars e).cleanupAnnotations.getAppFn | return none
  if (← getReducibilityStatus n) == .reducible then return none
  if (← getEnv).isProjectionFn n then return none
  return some n

open Lean Meta Elab Tactic in
/-- `with_reducible apply l`, refused at once when a side of the goal and the
same side of `l`'s conclusion have different rigid heads, which reducible
unification cannot match. On a large body, trying each lemma against the
whole goal costs more than the walk itself. -/
elab "count_apply " l:ident : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let c ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverloadWithInfo l)
  let (_, _, concl) ← forallMetaTelescope (← inferType c)
  let concl := concl.cleanupAnnotations
  let a := tgt.getAppArgs
  let b := concl.getAppArgs
  if let (some x, some y) := (← rigidHead tgt, ← rigidHead concl) then
    if x != y || a.size != b.size then throwError "count_apply: {l} does not apply"
    for i in [0:a.size] do
      if let (some p, some q) := (← rigidHead a[i]!, ← rigidHead b[i]!) then
        if p != q then throwError "count_apply: {l} does not apply"
  evalTactic (← `(tactic| with_reducible apply $l))

open Lean Elab Tactic in
/-- One step of the side-by-side walk: the first of these that applies. They
are tried in a loop rather than through `first`, whose nesting grows with each
alternative, so that a `simp` over a long body keeps its recursion depth. -/
elab "count_step" : tactic => do
  let steps : Array (TSyntax `tactic) := #[
    ← `(tactic| count_hyp),
    ← `(tactic| count_direct_bind),
    ← `(tactic| count_pair),
    ← `(tactic| with_reducible count_apply Counted.Up.tick),
    ← `(tactic| with_reducible count_apply Counted.Down.tick),
    ← `(tactic| (with_reducible count_apply Counted.Up.loop; intro; beta_reduce)),
    ← `(tactic| (with_reducible count_apply Counted.Down.loop; intro; beta_reduce)),
    ← `(tactic| with_reducible count_apply Counted.Up.pure),
    ← `(tactic| with_reducible count_apply Counted.Down.pure),
    ← `(tactic| with_reducible count_apply Counted.Up.storage),
    ← `(tactic| with_reducible count_apply Counted.Down.storage),
    ← `(tactic| with_reducible count_apply Counted.Up.copy_from_slice),
    ← `(tactic| with_reducible count_apply Counted.Down.copy_from_slice),
    ← `(tactic| with_reducible count_apply Counted.Up.fill),
    ← `(tactic| with_reducible count_apply Counted.Down.fill),
    ← `(tactic| count_lift),
    ← `(tactic| (apply Counted.Up.pure_of_eq; first | rfl | (funext; split <;> rfl) | grind)),
    ← `(tactic| (apply Counted.Down.pure_of_eq; first | rfl | (funext; split <;> rfl) | grind)),
    ← `(tactic| (count_simp simp only [Counted.result_bind_std, Std.bind_pure, Std.bind_assoc_eq,
      Std.bind_assoc, Counted.c_bind_std, Counted.c_bind_assoc, Counted.c_bind_pure,
      Counted.c_bind_pure_value])),
    ← `(tactic| (with_reducible count_apply Counted.Up.bind' <;> (try intro) <;> (try beta_reduce))),
    ← `(tactic| (with_reducible count_apply Counted.Down.bind' <;> (try intro) <;> (try beta_reduce))),
    ← `(tactic| (with_reducible count_apply Counted.Up.bind <;> (try intro) <;> (try beta_reduce))),
    ← `(tactic| (with_reducible count_apply Counted.Down.bind <;> (try intro) <;> (try beta_reduce))),
    ← `(tactic| (with_reducible count_apply Counted.Up.ite <;> intro)),
    ← `(tactic| (with_reducible count_apply Counted.Down.ite <;> intro)),
    ← `(tactic| (count_dsimp dsimp only)),
    ← `(tactic| (count_simp simp only [Counted.uncurry_proj])),
    -- A bind after an `if` goes into its branches only at the head of a
    -- side whose shape differs from the other's; where both bind the same
    -- `if`, `bind` above pairs them once, rather than walking the rest of
    -- the body once per branch.
    ← `(tactic| with_reducible count_apply Counted.Up.bind_ite_left),
    ← `(tactic| with_reducible count_apply Counted.Down.bind_ite_left),
    ← `(tactic| with_reducible count_apply Counted.Up.bind_ite_right),
    ← `(tactic| with_reducible count_apply Counted.Down.bind_ite_right),
    ← `(tactic| count_cases),
    ← `(tactic| count_ite),
    -- A split on a parameter writes its value into the goal, and a hypothesis still names the parameter.
    ← `(tactic| (subst_vars; count_hyp))]
  for step in steps do
    let s ← saveState
    try
      evalTactic step
      return
    catch _ => s.restore
  throwError "count_step: no step applies"

open Lean Elab Tactic in
/-- Walk an original body and its twin side by side: `count_step` on each
goal and then on the goals it leaves, as `repeat'` does, but over a work
list, so a long body does not nest one call per step. -/
elab "count_walk" : tactic => do
  let step ← `(tactic| count_step)
  let mut work := (← getGoals)
  let mut stuck : Array MVarId := #[]
  let mut fuel := 100000
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := work.head!
    work := work.tail
    if ← g.isAssigned then continue
    let s ← saveState
    setGoals [g]
    try
      evalTactic step
      work := (← getGoals) ++ work
    catch _ =>
      s.restore
      stuck := stuck.push g
  setGoals (stuck.toList ++ work)

-- An original action may return its value through a redundant bind, while
-- the elaborated counted action returns it directly.
example {α : Type u} (m : Result α) :
    Up (do let a ← m; ok a) (Counted.lift m) := by
  count_walk

example {α : Type u} (m : Result α) :
    Down (do let a ← m; ok a) (Counted.lift m) := by
  count_walk

example {α : Type u} (m : Result α) (t : C α) (h : Up m t) :
    Up m (do let a ← t; pure a) := by
  count_walk

example {α : Type u} (m : Result α) (t : C α) (h : Down m t) :
    Down m (do let a ← t; pure a) := by
  count_walk

-- The explicit counted bind admits either order of independent universes.
example {α : Type u} {β : Type v} (m : Result α) (n : Result β) :
    Up (Std.bind m (fun _ => n)) (C.bind (Counted.storage m) (fun _ => Counted.storage n)) := by
  count_walk

example {α : Type u} {β : Type v} (m : Result α) (n : Result β) :
    Down (Std.bind n (fun _ => m)) (C.bind (Counted.storage n) (fun _ => Counted.storage m)) := by
  count_walk
-- The generated notation admits both orders of independent universes.
example {α : Type u} {β : Type v} (m : Result α) (n : Result β) :
    Up (Std.bind m (fun _ => n)) (counted_do
      let _ ← Counted.storage m
      Counted.storage n) := by
  count_walk

example {α : Type u} {β : Type v} (m : Result α) (n : Result β) :
    Down (Std.bind n (fun _ => m)) (counted_do
      let _ ← Counted.storage n
      Counted.storage m) := by
  count_walk

-- A pattern bind and a branch retain their result types across the bind.
example {α : Type u} {β : Type v} (m : Result (α × β)) (choice : Option α)
    (flag : Bool) :
    Up (Std.bind m (fun p => match p with
      | (a, _) => match choice with
        | none => ok a
        | some b => if flag then ok b else ok a)) (show C α from counted_do
      let (a, _) ← Counted.storage m
      match choice with
      | none => C.pure a
      | some b => if flag then C.pure b else C.pure a) := by
  count_walk

-- A tuple projection does not constrain the universes of discarded fields.
example {α : Type u} {β : Type v} {γ : Type w} (m : Result (α × β × γ)) :
    Up (Std.bind m (fun p => ok p.2.2)) (show C γ from counted_do
      let (_, _, c) ← Counted.storage m
      C.pure c) := by
  count_walk

end Counted
