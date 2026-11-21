module
public import Machine
public import Fork
@[expose] public section

/-! # A step of a tower is a run of each inner machine

A step of a stack is one `Talk.settle`, so an inner machine has no moments of
its own. What it does in one step of the tower is a finite run of its own
moves, every step of it at the tower's `now` (`Spec.RunAt`). This file proves
that for `Spec.stack`, for `Spec.aside`, and for both faces of the fork, and
that every such step ends at rest: no inner wake is due at the `now` it ran at
(`Spec.Rests`).

* `Spec.settle_runs`: a step of a stack at `now` is a run of each machine at
  `now`, and after it neither machine's wake is due at `now`.
* `Spec.aside_settle_runs`: the same for a pair seen from its lower machine's
  other face. The lower machine's run uses moves of both of its faces
  (`Spec.RunAt₂`).
* `Spec.forkSecond_settle_runs`, `Spec.forkFirst_settle_runs`: the same for
  the three machines of a fork, from above either upper machine.

Spec level only: nothing here reads a translation. -/

open Aeneas.Std

namespace Machines

/-! ## Finite runs -/

/-- A finite run of moves `M`. -/
inductive Steps {S : Type} (M : S → S → Prop) : S → S → Prop
  | refl (a : S) : Steps M a a
  | tail {a b c : S} : Steps M a b → M b c → Steps M a c

namespace Steps

variable {S T : Type} {M M' : S → S → Prop}

theorem single {a b : S} (h : M a b) : Steps M a b := .tail (.refl a) h

theorem trans {a b c : S} (h₁ : Steps M a b) (h₂ : Steps M b c) : Steps M a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact .tail ih h

theorem mono (hm : ∀ {a b}, M a b → M' a b) {a b : S} (h : Steps M a b) : Steps M' a b := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .tail ih (hm h)

/-- When each move of `M` is, seen through `p`, a run of `N`, so is a run of `M`. -/
theorem proj {N : T → T → Prop} (p : S → T) (hm : ∀ {a b}, M a b → Steps N (p a) (p b))
    {a b : S} (h : Steps M a b) : Steps N (p a) (p b) := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans (hm h)

/-- A fact every move keeps holds at the end of a run that starts with it. -/
theorem keeps (P : S → Prop) (hm : ∀ {a b}, M a b → P a → P b) {a b : S} (h : Steps M a b)
    (p : P a) : P b := by
  induction h with
  | refl => exact p
  | tail _ m ih => exact hm m ih

end Steps

/-! ## Moves at one moment -/

section One

variable {A B U W D Xo Yo : Type}

/-- One move of a machine at `now`: a step from below or from above at `now`,
or a pull of one of its outputs. -/
def Spec.MoveAt (Sp : Spec A B U W D) (now : U64) (a a' : A) : Prop :=
  (∃ xs did, Sp.takeBelow a now xs did a') ∨ (∃ ws did, Sp.takeAbove a now ws did a') ∨
    (∃ o, Sp.up.give a o a') ∨ (∃ o, Sp.down.give a o a')

/-- A finite run of a machine's own moves, every step of it at `now`. -/
abbrev Spec.RunAt (Sp : Spec A B U W D) (now : U64) : A → A → Prop :=
  Steps (Sp.MoveAt now)

/-- A finite run of a machine with two faces, `Sp` and `So`: each move is a
move of one face, every step at `now`. -/
abbrev Spec.RunAt₂ (Sp : Spec A B U W D) (So : Spec A B Xo Yo D) (now : U64) : A → A → Prop :=
  Steps fun a a' => Sp.MoveAt now a a' ∨ So.MoveAt now a a'

/-- A step at `now`, from below or from above. -/
def Spec.StepAt (Sp : Spec A B U W D) (now : U64) (a a' : A) : Prop :=
  (∃ xs did, Sp.takeBelow a now xs did a') ∨ (∃ ws did, Sp.takeAbove a now ws did a')

/-- A machine rests after every step: no wake is due at the moment it stepped. -/
def Spec.Rests (Sp : Spec A B U W D) : Prop :=
  ∀ {now : U64} {a a' : A}, Sp.StepAt now a a' → ¬ Due (Sp.wake a') now

theorem Spec.StepAt.moveAt {Sp : Spec A B U W D} {now : U64} {a a' : A}
    (h : Sp.StepAt now a a') : Sp.MoveAt now a a' := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

section Moves

variable {Sp : Spec A B U W D} {now : U64} {a a' : A}

theorem Spec.MoveAt.below {xs : List B} {did : Bool} (h : Sp.takeBelow a now xs did a') :
    Sp.MoveAt now a a' :=
  Or.inl ⟨xs, did, h⟩

theorem Spec.MoveAt.above {ws : List W} {did : Bool} (h : Sp.takeAbove a now ws did a') :
    Sp.MoveAt now a a' :=
  Or.inr (Or.inl ⟨ws, did, h⟩)

theorem Spec.MoveAt.up {o : Option U} (h : Sp.up.give a o a') : Sp.MoveAt now a a' :=
  Or.inr (Or.inr (Or.inl ⟨o, h⟩))

theorem Spec.MoveAt.down {o : Option D} (h : Sp.down.give a o a') : Sp.MoveAt now a a' :=
  Or.inr (Or.inr (Or.inr ⟨o, h⟩))

theorem Spec.RunAt.one (h : Sp.MoveAt now a a') : Sp.RunAt now a a' :=
  Steps.single h

theorem Spec.RunAt₂.ofFirst {So : Spec A B Xo Yo D} (h : Sp.MoveAt now a a') :
    Sp.RunAt₂ So now a a' :=
  Steps.single (M := fun a a' => Sp.MoveAt now a a' ∨ So.MoveAt now a a') (Or.inl h)

theorem Spec.RunAt₂.ofSecond {So : Spec A B Xo Yo D} (h : So.MoveAt now a a') :
    Sp.RunAt₂ So now a a' :=
  Steps.single (M := fun a a' => Sp.MoveAt now a a' ∨ So.MoveAt now a a') (Or.inr h)

end Moves

/-- A run of one face is a run of the machine with two faces. -/
theorem Spec.RunAt.first {Sp : Spec A B U W D} {So : Spec A B Xo Yo D} {now : U64} {a a' : A}
    (h : Sp.RunAt now a a') : Sp.RunAt₂ So now a a' :=
  Steps.mono Or.inl h

/-- So is a run of the other face. -/
theorem Spec.RunAt.second {Sp : Spec A B U W D} {So : Spec A B Xo Yo D} {now : U64} {a a' : A}
    (h : So.RunAt now a a') : Sp.RunAt₂ So now a a' :=
  Steps.mono Or.inr h

/-- Pulls upward are moves at any moment. -/
theorem Spec.gives_up_runAt {Sp : Spec A B U W D} (now : U64) {a a' : A} {xs : List U}
    (h : Gives Sp.up.give a xs a') : Sp.RunAt now a a' := by
  induction h with
  | nil b => exact .refl b
  | some hg _ ih => exact Steps.trans (Spec.RunAt.one (Spec.MoveAt.up hg)) ih
  | none hg _ ih => exact Steps.trans (Spec.RunAt.one (Spec.MoveAt.up hg)) ih

/-- Pulls downward are moves at any moment. -/
theorem Spec.gives_down_runAt {Sp : Spec A B U W D} (now : U64) {a a' : A} {xs : List D}
    (h : Gives Sp.down.give a xs a') : Sp.RunAt now a a' := by
  induction h with
  | nil b => exact .refl b
  | some hg _ ih => exact Steps.trans (Spec.RunAt.one (Spec.MoveAt.down hg)) ih
  | none hg _ ih => exact Steps.trans (Spec.RunAt.one (Spec.MoveAt.down hg)) ih

theorem Spec.gives_upMap_runAt {U' : Type} {Sp : Spec A B U W D} {f : U → U'} (now : U64)
    {a a' : A} {xs : List U'} (h : Gives (Sp.up.map f).give a xs a') : Sp.RunAt now a a' := by
  obtain ⟨_, -, hm⟩ := Outlet.gives_of_map h
  exact Spec.gives_up_runAt now hm

theorem Spec.gives_downMap_runAt {D' : Type} {Sp : Spec A B U W D} {g : D → D'} (now : U64)
    {a a' : A} {xs : List D'} (h : Gives (Sp.down.map g).give a xs a') : Sp.RunAt now a a' := by
  obtain ⟨_, -, hm⟩ := Outlet.gives_of_map h
  exact Spec.gives_down_runAt now hm

end One

/-! ## The passes of a talk -/

/-- The passes of a talk at `now` are runs of the two machines, when each part
of a pass is: the first machine's pulls and steps on what it is given back
are moves of `MF`, the second's of `MG`. -/
theorem Talk.Passes.runs {F G I T R : Type} {t : Talk F G I T R} {now : U64}
    {MF : F → F → Prop} {MG : G → G → Prop}
    (onGive : ∀ {f ts f'}, Gives t.give.give f ts f' → Steps MF f f')
    (onHear : ∀ {g ts did g'}, t.hear g now ts did g' → MG g g')
    (onReply : ∀ {g rs g'}, Gives t.reply.give g rs g' → Steps MG g g')
    (onBack : ∀ {f rs did f'}, t.back f now rs did f' → MF f f')
    {a a' : F × G} {e : Bool} (h : t.Passes now a e a') :
    Steps MF a.1 a'.1 ∧ Steps MG a.2 a'.2 := by
  induction h with
  | rest => exact ⟨.refl _, .refl _⟩
  | across _ hg hh _ ih => exact ⟨(onGive hg).trans ih.1, (Steps.single (onHear hh)).trans ih.2⟩
  | back _ hg hb _ ih => exact ⟨(Steps.single (onBack hb)).trans ih.1, (onReply hg).trans ih.2⟩

/-! ## The stack -/

section Pair

variable {A₁ A₂ B X X' U W Y Y' D : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' U W Y'} {f : X → X'} {g : Y' → Y}

/-- The passes of a step from below are runs of both machines. -/
theorem Spec.talkUp_runs {now : U64} {a a' : A₁ × A₂} {e : Bool}
    (h : (Sp₁.talkUp Sp₂ f g).Passes now a e a') :
    Sp₁.RunAt now a.1 a'.1 ∧ Sp₂.RunAt now a.2 a'.2 :=
  Talk.Passes.runs (MF := Sp₁.MoveAt now) (MG := Sp₂.MoveAt now)
    (fun hg => Spec.gives_upMap_runAt now hg) (fun hh => Or.inl ⟨_, _, hh⟩)
    (fun hg => Spec.gives_downMap_runAt now hg) (fun hb => Or.inr (Or.inl ⟨_, _, hb⟩)) h

/-- The passes of a step from above are runs of both machines. -/
theorem Spec.talkDown_runs {now : U64} {a a' : A₂ × A₁} {e : Bool}
    (h : (Sp₁.talkDown Sp₂ f g).Passes now a e a') :
    Sp₂.RunAt now a.1 a'.1 ∧ Sp₁.RunAt now a.2 a'.2 :=
  Talk.Passes.runs (MF := Sp₂.MoveAt now) (MG := Sp₁.MoveAt now)
    (fun hg => Spec.gives_downMap_runAt now hg) (fun hh => Or.inr (Or.inl ⟨_, _, hh⟩))
    (fun hg => Spec.gives_upMap_runAt now hg) (fun hb => Or.inl ⟨_, _, hb⟩) h

/-- A move of the pair at `now` is a run of each machine at `now`. -/
theorem Spec.stack_moveAt (J : Joint Sp₁ Sp₂ f g) {now : U64} {a a' : A₁ × A₂}
    (h : (Spec.stack J).MoveAt now a a') :
    Sp₁.RunAt now a.1 a'.1 ∧ Sp₂.RunAt now a.2 a'.2 := by
  rcases h with ⟨xs, -, f₁, d, e, ht, hp, -⟩ | ⟨ws, -, f₂, d, e, ht, hp, -⟩ |
    ⟨o, a₂', hg, rfl⟩ | ⟨o, a₁', hg, rfl⟩
  · obtain ⟨r₁, r₂⟩ := Spec.talkUp_runs hp
    exact ⟨Steps.trans (Spec.RunAt.one (Spec.MoveAt.below ht)) r₁, r₂⟩
  · obtain ⟨r₂, r₁⟩ := Spec.talkDown_runs hp
    exact ⟨r₁, Steps.trans (Spec.RunAt.one (Spec.MoveAt.above ht)) r₂⟩
  · exact ⟨.refl _, Spec.RunAt.one (Spec.MoveAt.up hg)⟩
  · exact ⟨Spec.RunAt.one (Spec.MoveAt.down hg), .refl _⟩

/-- A run of the pair at `now` is a run of each machine at `now`. So a stack
of stacks reaches its innermost machines. -/
theorem Spec.stack_runs (J : Joint Sp₁ Sp₂ f g) {now : U64} {a a' : A₁ × A₂}
    (h : (Spec.stack J).RunAt now a a') :
    Sp₁.RunAt now a.1 a'.1 ∧ Sp₂.RunAt now a.2 a'.2 :=
  ⟨Steps.proj Prod.fst (fun m => (Spec.stack_moveAt J m).1) h,
    Steps.proj Prod.snd (fun m => (Spec.stack_moveAt J m).2) h⟩

/-- The pair rests after every step: its passes run to rest, and at rest the
pair's wake has not come (`Spec.rest_up`, `Spec.rest_down`). -/
theorem Spec.stack_rests (J : Joint Sp₁ Sp₂ f g) : (Spec.stack J).Rests := by
  intro now a a' h
  rcases h with ⟨xs, did, f₁, d, e, -, hp, -⟩ | ⟨ws, did, f₂, d, e, -, hp, -⟩
  · exact Spec.rest_up.mp hp.rests
  · exact Spec.rest_down.mp hp.rests

/-- With the pair's wake not come, neither machine's has. -/
theorem Spec.rest_both {a : A₁ × A₂} {now : U64} (h : ¬ Due (Sp₁.stackWake Sp₂ f g a) now) :
    ¬ Due (Sp₁.wake a.1) now ∧ ¬ Due (Sp₂.wake a.2) now :=
  ⟨fun d => h (Spec.due_stackWake.mpr (Or.inr (Or.inl d))),
    fun d => h (Spec.due_stackWake.mpr (Or.inr (Or.inr d)))⟩

/-- A pair whose wake is never has two machines whose wakes are never. -/
theorem Spec.stackWake_none {a : A₁ × A₂} (h : Sp₁.stackWake Sp₂ f g a = none) :
    Sp₁.wake a.1 = none ∧ Sp₂.wake a.2 = none := by
  refine ⟨?_, ?_⟩
  · by_contra n
    exact Spec.stackWake_set (Or.inr (Or.inl n)) h
  · by_contra n
    exact Spec.stackWake_set (Or.inr (Or.inr n)) h

/-- `settle_runs`. A step of the pair at `now` is a run of each machine's own
steps at `now`, and it ends with neither machine's wake due at `now`. -/
theorem Spec.settle_runs (J : Joint Sp₁ Sp₂ f g) {now : U64} {a a' : A₁ × A₂}
    (h : (Spec.stack J).StepAt now a a') :
    Sp₁.RunAt now a.1 a'.1 ∧ Sp₂.RunAt now a.2 a'.2 ∧
      ¬ Due (Sp₁.wake a'.1) now ∧ ¬ Due (Sp₂.wake a'.2) now :=
  ⟨(Spec.stack_moveAt J h.moveAt).1, (Spec.stack_moveAt J h.moveAt).2,
    Spec.rest_both (Spec.stack_rests J h)⟩

end Pair

/-! ## A pair seen from its lower machine's other face -/

section Aside

variable {A₁ A₂ B X X' U W Y Y' D Xo Yo : Type}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' U W Y'} {f : X → X'} {g : Y' → Y}
  {So : Spec A₁ B Xo Yo D}

/-- A move of the pair seen from the other face is a run of the lower machine,
on either of its faces, and of the upper machine, at `now`. -/
theorem Spec.aside_moveAt {now : U64} {a a' : A₁ × A₂}
    (h : (Sp₁.aside Sp₂ f g So).MoveAt now a a') :
    Sp₁.RunAt₂ So now a.1 a'.1 ∧ Sp₂.RunAt now a.2 a'.2 := by
  rcases h with ⟨xs, -, f₁, d, e, ht, hp, -⟩ | ⟨ws, -, f₁, d, e, ht, hp, -⟩ |
    ⟨o, a₁', hg, rfl⟩ | ⟨o, a₁', hg, rfl⟩
  · obtain ⟨r₁, r₂⟩ := Spec.talkUp_runs hp
    exact ⟨Steps.trans (Spec.RunAt₂.ofFirst (Spec.MoveAt.below ht)) r₁.first, r₂⟩
  · obtain ⟨r₁, r₂⟩ := Spec.talkUp_runs (Spec.passes_aside.mp hp)
    exact ⟨Steps.trans (Spec.RunAt₂.ofSecond (Spec.MoveAt.above ht)) r₁.first, r₂⟩
  · exact ⟨Spec.RunAt₂.ofSecond (Spec.MoveAt.up hg), .refl _⟩
  · exact ⟨Spec.RunAt₂.ofSecond (Spec.MoveAt.down hg), .refl _⟩

/-- A run of the pair seen from the other face is a run of each machine. -/
theorem Spec.aside_runs {now : U64} {a a' : A₁ × A₂}
    (h : (Sp₁.aside Sp₂ f g So).RunAt now a a') :
    Sp₁.RunAt₂ So now a.1 a'.1 ∧ Sp₂.RunAt now a.2 a'.2 :=
  ⟨Steps.proj Prod.fst (fun m => (Spec.aside_moveAt m).1) h,
    Steps.proj Prod.snd (fun m => (Spec.aside_moveAt m).2) h⟩

/-- The pair seen from the other face rests after every step: its passes are
the pair's own. -/
theorem Spec.aside_rests : (Sp₁.aside Sp₂ f g So).Rests := by
  intro now a a' h
  rcases h with ⟨xs, did, f₁, d, e, -, hp, -⟩ | ⟨ws, did, f₁, d, e, -, hp, -⟩
  · exact Spec.rest_up.mp hp.rests
  · exact Spec.rest_up.mp (Spec.passes_aside.mp hp).rests

/-- `settle_runs` for the pair seen from the other face. -/
theorem Spec.aside_settle_runs {now : U64} {a a' : A₁ × A₂}
    (h : (Sp₁.aside Sp₂ f g So).StepAt now a a') :
    Sp₁.RunAt₂ So now a.1 a'.1 ∧ Sp₂.RunAt now a.2 a'.2 ∧
      ¬ Due (Sp₁.wake a'.1) now ∧ ¬ Due (Sp₂.wake a'.2) now :=
  ⟨(Spec.aside_moveAt h.moveAt).1, (Spec.aside_moveAt h.moveAt).2,
    Spec.rest_both (Spec.aside_rests h)⟩

end Aside

/-! ## The fork -/

section Fork

variable {A Ap Aq B D X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' U₁ W₁ U₂ W₂ : Type}
  {Sp₁ : Spec A B X₁ Y₁ D} {Sp₂ : Spec A B X₂ Y₂ D}
  {SpP : Spec Ap X₁' U₁ W₁ Y₁'} {SpQ : Spec Aq X₂' U₂ W₂ Y₂'}
  {f₁ : X₁ → X₁'} {g₁ : Y₁' → Y₁} {f₂ : X₂ → X₂'} {g₂ : Y₂' → Y₂}

/-- A run of the lower pair of a fork, on either face, is a run of the lower
machine on either of its faces and a run of the first upper machine. -/
theorem Spec.fork_pair_runs (J₁ : Joint Sp₁ SpP f₁ g₁) {now : U64} {a a' : A × Ap}
    (h : (Sp₁.aside SpP f₁ g₁ Sp₂).RunAt₂ (Spec.stack J₁) now a a') :
    Sp₁.RunAt₂ Sp₂ now a.1 a'.1 ∧ SpP.RunAt now a.2 a'.2 := by
  have each : ∀ {b b' : A × Ap}, ((Sp₁.aside SpP f₁ g₁ Sp₂).MoveAt now b b' ∨
      (Spec.stack J₁).MoveAt now b b') →
      Sp₁.RunAt₂ Sp₂ now b.1 b'.1 ∧ SpP.RunAt now b.2 b'.2 := by
    intro b b' m
    rcases m with m | m
    · exact Spec.aside_moveAt m
    · obtain ⟨r₁, r₂⟩ := Spec.stack_moveAt J₁ m
      exact ⟨r₁.first, r₂⟩
  exact ⟨Steps.proj Prod.fst (fun m => (each m).1) h, Steps.proj Prod.snd (fun m => (each m).2) h⟩

/-- With the fork's wake not come, none of its three machines' wakes has. -/
theorem Spec.fork_rest_three {a : (A × Ap) × Aq} {now : U64}
    (h : ¬ Due ((Sp₁.aside SpP f₁ g₁ Sp₂).stackWake SpQ f₂ g₂ a) now) :
    ¬ Due (Sp₁.wake a.1.1) now ∧ ¬ Due (SpP.wake a.1.2) now ∧ ¬ Due (SpQ.wake a.2) now := by
  obtain ⟨hl, hq⟩ := Spec.rest_both h
  obtain ⟨h₁, hp⟩ := Spec.rest_both (Sp₁ := Sp₁) (Sp₂ := SpP) (f := f₁) (g := g₁) hl
  exact ⟨h₁, hp, hq⟩

/-- The fork's wake is set when any of its three machines' wakes is. -/
theorem Spec.fork_wake_set {a : (A × Ap) × Aq}
    (h : Sp₁.wake a.1.1 ≠ none ∨ SpP.wake a.1.2 ≠ none ∨ SpQ.wake a.2 ≠ none) :
    (Sp₁.aside SpP f₁ g₁ Sp₂).stackWake SpQ f₂ g₂ a ≠ none := by
  rcases h with h | h | h
  · exact Spec.stackWake_set (Or.inr (Or.inl (Spec.stackWake_set (Or.inr (Or.inl h)))))
  · exact Spec.stackWake_set (Or.inr (Or.inl (Spec.stackWake_set (Or.inr (Or.inr h)))))
  · exact Spec.stackWake_set (Or.inr (Or.inr h))

/-- A fork whose wake is never has three machines whose wakes are never. -/
theorem Spec.fork_wake_none {a : (A × Ap) × Aq}
    (h : (Sp₁.aside SpP f₁ g₁ Sp₂).stackWake SpQ f₂ g₂ a = none) :
    Sp₁.wake a.1.1 = none ∧ SpP.wake a.1.2 = none ∧ SpQ.wake a.2 = none := by
  obtain ⟨hl, hq⟩ := Spec.stackWake_none h
  obtain ⟨h₁, hp⟩ := Spec.stackWake_none (Sp₁ := Sp₁) (Sp₂ := SpP) (f := f₁) (g := g₁) hl
  exact ⟨h₁, hp, hq⟩

/-- A run of the fork from above its second upper machine is a run of each of
its three machines. -/
theorem Spec.forkSecond_runs (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂) {now : U64}
    {a a' : (A × Ap) × Aq} (h : (Spec.forkSecond J₂).RunAt now a a') :
    Sp₁.RunAt₂ Sp₂ now a.1.1 a'.1.1 ∧ SpP.RunAt now a.1.2 a'.1.2 ∧ SpQ.RunAt now a.2 a'.2 := by
  obtain ⟨rl, rq⟩ := Spec.stack_runs J₂ h
  obtain ⟨r₁, rp⟩ := Spec.aside_runs rl
  exact ⟨r₁, rp, rq⟩

/-- A run of the fork from above its first upper machine is a run of each of
its three machines. -/
theorem Spec.forkFirst_runs (J₁ : Joint Sp₁ SpP f₁ g₁) {now : U64} {a a' : (A × Ap) × Aq}
    (h : (Spec.forkFirst J₁ Sp₂ SpQ f₂ g₂).RunAt now a a') :
    Sp₁.RunAt₂ Sp₂ now a.1.1 a'.1.1 ∧ SpP.RunAt now a.1.2 a'.1.2 ∧ SpQ.RunAt now a.2 a'.2 := by
  obtain ⟨rl, rq⟩ := Spec.aside_runs h
  obtain ⟨r₁, rp⟩ := Spec.fork_pair_runs J₁ rl
  exact ⟨r₁, rp, rq⟩

theorem Spec.forkSecond_rests (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂) :
    (Spec.forkSecond J₂).Rests :=
  Spec.stack_rests J₂

theorem Spec.forkFirst_rests (J₁ : Joint Sp₁ SpP f₁ g₁) :
    (Spec.forkFirst J₁ Sp₂ SpQ f₂ g₂).Rests :=
  Spec.aside_rests

/-- `settle_runs` for the fork from above its second upper machine. -/
theorem Spec.forkSecond_settle_runs (J₂ : Joint (Sp₁.aside SpP f₁ g₁ Sp₂) SpQ f₂ g₂)
    {now : U64} {a a' : (A × Ap) × Aq} (h : (Spec.forkSecond J₂).StepAt now a a') :
    (Sp₁.RunAt₂ Sp₂ now a.1.1 a'.1.1 ∧ SpP.RunAt now a.1.2 a'.1.2 ∧ SpQ.RunAt now a.2 a'.2) ∧
      ¬ Due (Sp₁.wake a'.1.1) now ∧ ¬ Due (SpP.wake a'.1.2) now ∧ ¬ Due (SpQ.wake a'.2) now :=
  ⟨Spec.forkSecond_runs J₂ ((Spec.RunAt.one h.moveAt)),
    Spec.fork_rest_three (Spec.forkSecond_rests J₂ h)⟩

/-- `settle_runs` for the fork from above its first upper machine. -/
theorem Spec.forkFirst_settle_runs (J₁ : Joint Sp₁ SpP f₁ g₁)
    {now : U64} {a a' : (A × Ap) × Aq} (h : (Spec.forkFirst J₁ Sp₂ SpQ f₂ g₂).StepAt now a a') :
    (Sp₁.RunAt₂ Sp₂ now a.1.1 a'.1.1 ∧ SpP.RunAt now a.1.2 a'.1.2 ∧ SpQ.RunAt now a.2 a'.2) ∧
      ¬ Due (Sp₁.wake a'.1.1) now ∧ ¬ Due (SpP.wake a'.1.2) now ∧ ¬ Due (SpQ.wake a'.2) now :=
  ⟨Spec.forkFirst_runs J₁ ((Spec.RunAt.one h.moveAt)),
    Spec.fork_rest_three (Spec.forkFirst_rests J₁ h)⟩

end Fork

#print axioms Spec.settle_runs
#print axioms Spec.aside_settle_runs
#print axioms Spec.forkSecond_settle_runs
#print axioms Spec.forkFirst_settle_runs

end Machines
