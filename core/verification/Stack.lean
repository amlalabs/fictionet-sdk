module
public import FictionetCore
public import Machine
@[expose] public section

/-! A translated two-way machine refines its spec, and a `Stack` of two
machines that refine theirs refines the spec of the pair (`stack_refines`).
The pair is again a two-way machine, so the theorem applies to a stack of
any depth. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines

/-! ## Refinement -/

/-- A translated source meets an outlet: every pull is one the outlet
allows, and the items `ready` shows are the ones that many pulls would give. -/
structure SourceRefines {S B T : Type} (src : Source S T) (O : Outlet B T)
    (R : S → B → Prop) : Prop where
  next : ∀ s b, R s b → ∃ o s' b', src.next s = ok (o, s') ∧ O.give b o b' ∧ R s' b'
  ready : ∀ s b, R s b → ∃ sl, src.ready s = ok sl ∧
    ∀ n : Usize, n.val ≤ sl.val.length → ∃ s' b', src.skip s n = ok s' ∧
      Gives O.give b (sl.val.take n.val) b' ∧ R s' b'

/-- A translated step meets a spec's step. From any source that meets its
outlet, the step returns, takes `xs` from the source in order, and is the
spec's step on `xs`. The spec's flag is whether the step answered `now`. -/
def StepRefines {S A In : Type} (sm : SM S In)
    (take : A → U64 → List In → Bool → A → Prop) (R : S → A → Prop) : Prop :=
  ∀ {I B : Type} (src : Source I In) (O : Outlet B In) (Rs : I → B → Prop),
    SourceRefines src O Rs → ∀ (now : Time) s a i b, R s a → Rs i b →
    ∃ w s' i' xs a' b', sm.step src s now i = ok (w, s', i') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧ take a now xs (decide (w = some now)) a' ∧ R s' a'

/-- A translated two-way machine refines its spec: both of its steps and
both of its outputs. -/
structure Refines {S A B U W D : Type} (below : SM S (stack.Up B)) (above : SM S (stack.Down W))
    (up : Source S (stack.Up U)) (down : Source S (stack.Down D))
    (Sp : Spec A B U W D) (R : S → A → Prop) : Prop where
  below : StepRefines below Sp.takeBelow R
  above : StepRefines above Sp.takeAbove R
  up : SourceRefines up Sp.up R
  down : SourceRefines down Sp.down R

/-- A translated adapter is the two functions `f` and `g`. -/
structure AdapterRefines {Ad X X' Y' Y : Type} (ad : stack.Adapter Ad X X' Y' Y)
    (f : X → X') (g : Y' → Y) : Prop where
  up : ∀ x, ad.up x = ok (f x)
  down : ∀ y, ad.down y = ok (g y)

/-! ## The translated functions -/

theorem busy_spec (w : Option Time) (now : Time) :
    stack.busy w now = ok (decide (w = some now)) := by
  cases w <;> simp [stack.busy]

theorem earliest_spec (a b : Option Time) :
    ∃ c, stack.earliest a b = ok c ∧ (c = a ∨ c = b) := by
  unfold stack.earliest
  cases a with
  | none => exact ⟨b, rfl, Or.inr rfl⟩
  | some x =>
    cases b with
    | none => exact ⟨some x, rfl, Or.inl rfl⟩
    | some y =>
      by_cases h : x ≤ y
      · exact ⟨some x, by simp [h], Or.inl rfl⟩
      · exact ⟨some y, by simp [h], Or.inr rfl⟩

/-- The standard `From` of a type to itself is the identity. -/
theorem convert_same (T : Type) (x : T) : (core.convert.FromSame T).«from» x = ok x := rfl

/-- `Convert` is the two `From` instances it is built from. -/
theorem convert_refines {LG UT UG LT : Type} {up : core.convert.From UT LG}
    {down : core.convert.From LT UG} {f : LG → UT} {g : UG → LT}
    (hu : ∀ x, up.«from» x = ok (f x)) (hd : ∀ y, down.«from» y = ok (g y)) :
    AdapterRefines (stack.Convert.Insts.Fictionet_coreStackAdapter up down) f g :=
  ⟨hu, hd⟩

section Side

variable {M Ad X X' Y' Y B : Type} {ad : stack.Adapter Ad X X' Y' Y} {R : M → B → Prop}

/-- A default `ready` shows nothing, so it agrees with any outlet. -/
theorem ready_default {S T : Type} {src : Source S T} {O : Outlet B T} {Rs : S → B → Prop}
    (hr : src.ready = Source.ready.default T) (hk : src.skip = Source.skip.default T)
    (s : S) (b : B) (r : Rs s b) :
    ∃ sl, src.ready s = ok sl ∧
      ∀ n : Usize, n.val ≤ sl.val.length → ∃ s' b', src.skip s n = ok s' ∧
        Gives O.give b (sl.val.take n.val) b' ∧ Rs s' b' := by
  refine ⟨_, by rw [hr]; rfl, fun n hn => ⟨s, b, by rw [hk]; rfl, ?_, r⟩⟩
  simp [Array.to_slice] at hn
  simp [hn]
  exact Gives.nil _

/-- One machine of a stack, pulled from upward: what it gives up, through
the adapter's `up`. -/
theorem side_up_refines {src : Source M (stack.Up X)} {O : Outlet B X} {f : X → X'}
    (hs : SourceRefines src O R) (hu : ∀ x, ad.up x = ok (f x)) :
    SourceRefines (stack.Side.Insts.Fictionet_coreSourceUp ad src) (O.map f)
      (fun (v : stack.Side M Ad) a => R v.machine a) := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s b r
  obtain ⟨o, m', b', e, g, r'⟩ := hs.next s.machine b r
  cases o with
  | none =>
    exact ⟨none, { s with machine := m' }, b',
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.next, e], ⟨none, g, rfl⟩, r'⟩
  | some x =>
    exact ⟨some (f x), { s with machine := m' }, b',
      by simp [stack.Side.Insts.Fictionet_coreSourceUp.next, e, hu x], ⟨some x, g, rfl⟩, r'⟩

/-- One machine of a stack, pulled from downward: what it gives down,
through the adapter's `down`. -/
theorem side_down_refines {src : Source M (stack.Down Y')} {O : Outlet B Y'} {g : Y' → Y}
    (hs : SourceRefines src O R) (hd : ∀ y, ad.down y = ok (g y)) :
    SourceRefines (stack.Side.Insts.Fictionet_coreSourceDown ad src) (O.map g)
      (fun (v : stack.Side M Ad) a => R v.machine a) := by
  refine ⟨?_, ready_default rfl rfl⟩
  intro s b r
  obtain ⟨o, m', b', e, k, r'⟩ := hs.next s.machine b r
  cases o with
  | none =>
    exact ⟨none, { s with machine := m' }, b',
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.next, e], ⟨none, k, rfl⟩, r'⟩
  | some y =>
    exact ⟨some (g y), { s with machine := m' }, b',
      by simp [stack.Side.Insts.Fictionet_coreSourceDown.next, e, hd y], ⟨some y, k, rfl⟩, r'⟩

end Side

/-! ## `settle`

Stated once for a first and a second machine, and used for both directions. -/

section Settle

variable {F G Ad I T Bk SI Bs Af Ag K : Type}
  {smI : SM F I} {smB : SM F Bk} {srcT : Source (stack.Side F Ad) T} {smT : SM G T}
  {srcB : Source (stack.Side G Ad) Bk} {src : Source SI I}
  {t : Talk Af Ag I T Bk} {Rf : F → Af → Prop} {Rg : G → Ag → Prop}
  {O : Outlet Bs I} {Rs : SI → Bs → Prop}

/-- One round is a round of the talk. -/
theorem round_spec (hI : StepRefines smI t.take Rf) (hB : StepRefines smB t.back Rf)
    (hT : SourceRefines srcT t.give (fun v a => Rf v.machine a))
    (hH : StepRefines smT t.hear Rg)
    (hR : SourceRefines srcB t.reply (fun v a => Rg v.machine a))
    (hs : SourceRefines src O Rs) (now : Time) (i : SI) (b : Bs)
    (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag)
    (hi : Rs i b) (rf : Rf v₁.machine af) (rg : Rg v₂.machine ag) :
    ∃ w i' v₁' v₂' xs b' af' ag',
      stack.round src smI smB srcT smT srcB now i v₁ v₂ = ok (w, i', v₁', v₂') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      t.round now (af, ag) xs (decide (w = some now)) (af', ag') ∧
      Rf v₁'.machine af' ∧ Rg v₂'.machine ag' := by
  obtain ⟨w₁, m₁, i', xs, af₁, b', e₁, g, hi', t₁, q₁⟩ :=
    hI src O Rs hs now v₁.machine af i b rf hi
  obtain ⟨w₂, n₁, v₁', ts, ag₁, af₂, e₂, g₂, q₁', t₂, q₂⟩ :=
    hH srcT t.give (fun v a => Rf v.machine a) hT now v₂.machine ag
      { v₁ with machine := m₁ } af₁ rg q₁
  obtain ⟨w₃, m₂, v₂', rs, af₃, ag₂, e₃, g₃, q₂', t₃, q₃⟩ :=
    hB srcB t.reply (fun v a => Rg v.machine a) hR now v₁'.machine af₂
      { v₂ with machine := n₁ } ag₁ q₁' q₂
  obtain ⟨c₁, ec₁, hc₁⟩ := earliest_spec w₁ w₂
  obtain ⟨c₂, ec₂, hc₂⟩ := earliest_spec c₁ w₃
  have result : stack.round src smI smB srcT smT srcB now i v₁ v₂ =
      ok (if w₁ = some now ∨ w₂ = some now ∨ w₃ = some now then some now else c₂, i',
        { v₁' with machine := m₂ }, v₂') := by
    unfold stack.round
    by_cases b₁ : w₁ = some now <;> by_cases b₂ : w₂ = some now <;>
      by_cases b₃ : w₃ = some now <;>
      simp [e₁, e₂, e₃, busy_spec, ec₁, ec₂, b₁, b₂, b₃]
  refine ⟨_, i', { v₁' with machine := m₂ }, v₂', xs, b', af₃, ag₂, result, g, hi',
    ⟨af₁, _, ts, af₂, _, ag₁, rs, _, t₁, g₂, t₂, g₃, t₃, ?_⟩, q₃, q₂'⟩
  by_cases b₁ : w₁ = some now
  · simp [b₁]
  by_cases b₂ : w₂ = some now
  · simp [b₂]
  by_cases b₃ : w₃ = some now
  · simp [b₃]
  have quiet : c₂ ≠ some now := by
    rcases hc₂ with rfl | rfl
    · rcases hc₁ with rfl | rfl
      · exact b₁
      · exact b₂
    · exact b₃
  simp [b₁, b₂, b₃, quiet]

variable {rank : Rank K} {μ : Af × Ag → K}

/-- The loop: rounds until one says it did nothing. It returns, and what it
did is a run of the talk's rounds. -/
theorem settle_loop_spec (E : t.Ends rank μ)
    (hI : StepRefines smI t.take Rf) (hB : StepRefines smB t.back Rf)
    (hT : SourceRefines srcT t.give (fun v a => Rf v.machine a))
    (hH : StepRefines smT t.hear Rg)
    (hR : SourceRefines srcB t.reply (fun v a => Rg v.machine a))
    (hs : SourceRefines src O Rs) (now : Time) (i : SI) (b : Bs)
    (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag)
    (hi : Rs i b) (rf : Rf v₁.machine af) (rg : Rg v₂.machine ag) :
    ∃ i' v₁' v₂' xs b' af' ag' did,
      stack.settle_loop src smI smB srcT smT srcB now i v₁ v₂ = ok (i', v₁', v₂') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      Rounds (t.round now) (af, ag) xs did (af', ag') ∧
      Rf v₁'.machine af' ∧ Rg v₂'.machine ag' := by
  let whole := Rank.lex O.rank rank
  suffices H : ∀ k, ∀ (i : SI) (b : Bs) (v₁ : stack.Side F Ad) (af : Af)
      (v₂ : stack.Side G Ad) (ag : Ag),
      (O.measure b, μ (af, ag)) = k → Rs i b → Rf v₁.machine af → Rg v₂.machine ag →
      ∃ i' v₁' v₂' xs b' af' ag' did,
        stack.settle_loop src smI smB srcT smT srcB now i v₁ v₂ = ok (i', v₁', v₂') ∧
        Gives O.give b xs b' ∧ Rs i' b' ∧
        Rounds (t.round now) (af, ag) xs did (af', ag') ∧
        Rf v₁'.machine af' ∧ Rg v₂'.machine ag' from
    H _ i b v₁ af v₂ ag rfl hi rf rg
  intro k
  induction k using whole.wf.induction with
  | _ k ih =>
  intro i b v₁ af v₂ ag ek hi rf rg
  obtain ⟨w, i', v₁', v₂', xs, b', af', ag', e, g, hi', tr, q₁, q₂⟩ :=
    round_spec hI hB hT hH hR hs now i b v₁ af v₂ ag hi rf rg
  have unfolded : stack.settle_loop src smI smB srcT smT srcB now i v₁ v₂ =
      if w = some now then stack.settle_loop src smI smB srcT smT srcB now i' v₁' v₂'
      else ok (i', v₁', v₂') := by
    have once : stack.settle_loop src smI smB srcT smT srcB now i v₁ v₂ =
        Aeneas.Std.bind (stack.settle_loop.body src smI smB srcT smT srcB now i v₁ v₂)
          (fun r =>
            match r with
            | .cont x => stack.settle_loop src smI smB srcT smT srcB now x.1 x.2.1 x.2.2
            | .done x => ok x) := by
      conv => lhs; unfold stack.settle_loop; rw [loop]
      congr 1
      funext r
      cases r with
      | cont x => obtain ⟨_, _, _⟩ := x; rfl
      | done x => rfl
    rw [once]
    by_cases bw : w = some now <;>
      simp [stack.settle_loop.body, e, busy_spec, bw]
  by_cases bw : w = some now
  · have down : whole.lt (O.measure b', μ (af', ag')) k := by
      rw [← ek]
      by_cases nil : xs = []
      · subst nil
        have fall := E.round tr
        have src_le := (O.gives_falls g).1
        rcases src_le with lt | eq
        · exact Rank.lex_lt_of_fst lt
        · exact Rank.lex_lt_of_snd eq (fall.2 (by simp [bw]))
      · exact Rank.lex_lt_of_fst ((O.gives_falls g).2 nil)
    obtain ⟨i'', v₁'', v₂'', ys, b'', af'', ag'', did, e', g', hi'', tr', q₁', q₂'⟩ :=
      ih _ down i' b' v₁' af' v₂' ag' rfl hi' q₁ q₂
    refine ⟨i'', v₁'', v₂'', xs ++ ys, b'', af'', ag'', _, ?_, g.append g', hi'',
      Rounds.cons tr tr', q₁', q₂'⟩
    rw [unfolded]; simp [bw, e']
  · refine ⟨i', v₁', v₂', xs, b', af', ag', (decide (w = some now) || false), ?_, g, hi', ?_, q₁, q₂⟩
    · rw [unfolded]; simp [bw]
    · have one := Rounds.cons tr (Rounds.nil (af', ag'))
      rw [List.append_nil] at one
      exact one

/-- `settle` returns, and what it did is a run of the talk's rounds whose
flag is whether `settle` answered `now`. -/
theorem settle_spec (E : t.Ends rank μ)
    (hI : StepRefines smI t.take Rf) (hB : StepRefines smB t.back Rf)
    (hT : SourceRefines srcT t.give (fun v a => Rf v.machine a))
    (hH : StepRefines smT t.hear Rg)
    (hR : SourceRefines srcB t.reply (fun v a => Rg v.machine a))
    (hs : SourceRefines src O Rs) (now : Time) (i : SI) (b : Bs)
    (v₁ : stack.Side F Ad) (af : Af) (v₂ : stack.Side G Ad) (ag : Ag)
    (hi : Rs i b) (rf : Rf v₁.machine af) (rg : Rg v₂.machine ag) :
    ∃ w i' v₁' v₂' xs b' af' ag',
      stack.settle src smI smB srcT smT srcB now i v₁ v₂ = ok (w, i', v₁', v₂') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      Rounds (t.round now) (af, ag) xs (decide (w = some now)) (af', ag') ∧
      Rf v₁'.machine af' ∧ Rg v₂'.machine ag' := by
  obtain ⟨w, i', v₁', v₂', xs, b', af', ag', e, g, hi', tr, q₁, q₂⟩ :=
    round_spec hI hB hT hH hR hs now i b v₁ af v₂ ag hi rf rg
  by_cases bw : w = some now
  · obtain ⟨i'', v₁'', v₂'', ys, b'', af'', ag'', did, e', g', hi'', tr', q₁', q₂'⟩ :=
      settle_loop_spec E hI hB hT hH hR hs now i' b' v₁' af' v₂' ag' hi' q₁ q₂
    refine ⟨some now, i'', v₁'', v₂'', xs ++ ys, b'', af'', ag'', ?_, g.append g', hi'',
      ?_, q₁', q₂'⟩
    · unfold stack.settle
      simp [e, busy_spec, bw, e']
    · have all := Rounds.cons tr tr'
      simpa [bw] using all
  · refine ⟨w, i', v₁', v₂', xs, b', af', ag', ?_, g, hi', ?_, q₁, q₂⟩
    · unfold stack.settle
      simp [e, busy_spec, bw]
    · have one := Rounds.cons tr (Rounds.nil (af', ag'))
      simpa using one

end Settle

/-! ## The stack -/

section Stack

variable {L U Ad A₁ A₂ B X X' Uo W Y Y' D : Type}
  {lb : SM L (stack.Up B)} {la : SM L (stack.Down Y)}
  {lu : Source L (stack.Up X)} {ld : Source L (stack.Down D)}
  {ub : SM U (stack.Up X')} {ua : SM U (stack.Down W)}
  {uu : Source U (stack.Up Uo)} {ud : Source U (stack.Down Y')}
  {ad : stack.Adapter Ad X X' Y' Y}
  {Sp₁ : Spec A₁ B X Y D} {Sp₂ : Spec A₂ X' Uo W Y'} {f : X → X'} {g : Y' → Y}
  {R₁ : L → A₁ → Prop} {R₂ : U → A₂ → Prop}

/-- A stack's state against the pair's: each machine against its own. -/
def stackR (R₁ : L → A₁ → Prop) (R₂ : U → A₂ → Prop) (s : stack.Stack L U Ad) (a : A₁ × A₂) :
    Prop :=
  R₁ s.lower.machine a.1 ∧ R₂ s.upper.machine a.2

/-- `with_adapter` holds the two machines it is given. -/
theorem with_adapter_spec (lower : L) (upper : U) (adapter : Ad) :
    ∃ s, stack.Stack.with_adapter lower upper adapter = ok s ∧
      s.lower.machine = lower ∧ s.upper.machine = upper :=
  ⟨_, rfl, rfl, rfl⟩

/-- `new` holds the two machines it is given. -/
theorem new_spec (LG UT UG LT : Type) (lower : L) (upper : U) :
    ∃ s, stack.StackLUConvert.new LG UT UG LT lower upper = ok s ∧
      s.lower.machine = lower ∧ s.upper.machine = upper :=
  ⟨_, rfl, rfl, rfl⟩

theorem lower_spec (s : stack.Stack L U Ad) : stack.Stack.impl.lower s = ok s.lower.machine :=
  rfl

theorem upper_spec (s : stack.Stack L U Ad) : stack.Stack.impl.upper s = ok s.upper.machine :=
  rfl

/-- A step of the stack from below is a step of the pair's spec from below. -/
theorem step_below_spec (h₁ : Refines lb la lu ld Sp₁ R₁) (h₂ : Refines ub ua uu ud Sp₂ R₂)
    (ha : AdapterRefines ad f g) (J : Joint Sp₁ Sp₂ f g) :
    StepRefines (stack.Stack.Insts.Fictionet_coreSMUp ad lb lu la ub ud)
      (Spec.stack J).takeBelow (stackR R₁ R₂) := by
  intro SI Bs src O Rs hs now s a i b r hi
  obtain ⟨w, i', v₁', v₂', xs, b', af', ag', e, k, hi', tr, q₁, q₂⟩ :=
    settle_spec (t := Sp₁.talkUp Sp₂ f g) J.up h₁.below h₁.above
      (side_up_refines h₁.up ha.up) h₂.below (side_down_refines h₂.down ha.down)
      hs now i b s.lower a.1 s.upper a.2 hi r.1 r.2
  exact ⟨w, { lower := v₁', upper := v₂' }, i', xs, (af', ag'), b',
    by simp [stack.Stack.Insts.Fictionet_coreSMUp.step, e], k, hi', tr, q₁, q₂⟩

/-- A step of the stack from above is a step of the pair's spec from above. -/
theorem step_above_spec (h₁ : Refines lb la lu ld Sp₁ R₁) (h₂ : Refines ub ua uu ud Sp₂ R₂)
    (ha : AdapterRefines ad f g) (J : Joint Sp₁ Sp₂ f g) :
    StepRefines (stack.Stack.Insts.Fictionet_coreSMDown ad ua ud ub la lu)
      (Spec.stack J).takeAbove (stackR R₁ R₂) := by
  intro SI Bs src O Rs hs now s a i b r hi
  obtain ⟨w, i', v₂', v₁', xs, b', ag', af', e, k, hi', tr, q₂, q₁⟩ :=
    settle_spec (t := Sp₁.talkDown Sp₂ f g) J.down h₂.above h₂.below
      (side_down_refines h₂.down ha.down) h₁.above (side_up_refines h₁.up ha.up)
      hs now i b s.upper a.2 s.lower a.1 hi r.2 r.1
  exact ⟨w, { lower := v₁', upper := v₂' }, i', xs, (af', ag'), b',
    by simp [stack.Stack.Insts.Fictionet_coreSMDown.step, e], k, hi', tr, q₁, q₂⟩

theorem gives_stack_up (J : Joint Sp₁ Sp₂ f g) (c : A₁) {a₂ a₂' : A₂} {xs : List Uo}
    (h : Gives Sp₂.up.give a₂ xs a₂') : Gives (Spec.stack J).up.give (c, a₂) xs (c, a₂') := by
  induction h with
  | nil => exact Gives.nil _
  | @some d d' _ _ _ hg _ ih =>
    exact Gives.some (show (Spec.stack J).up.give (c, d) _ (c, d') from ⟨d', hg, rfl⟩) ih
  | @none d d' _ _ hg _ ih =>
    exact Gives.none (show (Spec.stack J).up.give (c, d) _ (c, d') from ⟨d', hg, rfl⟩) ih

theorem gives_stack_down (J : Joint Sp₁ Sp₂ f g) (c : A₂) {a₁ a₁' : A₁} {xs : List D}
    (h : Gives Sp₁.down.give a₁ xs a₁') :
    Gives (Spec.stack J).down.give (a₁, c) xs (a₁', c) := by
  induction h with
  | nil => exact Gives.nil _
  | @some d d' _ _ _ hg _ ih =>
    exact Gives.some (show (Spec.stack J).down.give (d, c) _ (d', c) from ⟨d', hg, rfl⟩) ih
  | @none d d' _ _ hg _ ih =>
    exact Gives.none (show (Spec.stack J).down.give (d, c) _ (d', c) from ⟨d', hg, rfl⟩) ih

/-- The stack's upward outputs are the pair's: the upper machine's. -/
theorem up_refines (h₂ : SourceRefines uu Sp₂.up R₂) (J : Joint Sp₁ Sp₂ f g) :
    SourceRefines (stack.Stack.Insts.Fictionet_coreSourceUp L Ad uu) (Spec.stack J).up
      (stackR (Ad := Ad) R₁ R₂) := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨o, m', a₂', e, k, r₂'⟩ := h₂.next s.upper.machine a₂ r₂
    exact ⟨o, { s with upper := { s.upper with machine := m' } }, (a₁, a₂'),
      by simp [stack.Stack.Insts.Fictionet_coreSourceUp.next, e], ⟨a₂', k, rfl⟩, r₁, r₂'⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨sl, e, k⟩ := h₂.ready s.upper.machine a₂ r₂
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨m', a₂', e', gv, r₂'⟩ := k n hn
    exact ⟨{ s with upper := { s.upper with machine := m' } }, (a₁, a₂'),
      by simp [stack.Stack.Insts.Fictionet_coreSourceUp.skip, e'], gives_stack_up J a₁ gv,
      r₁, r₂'⟩

/-- The stack's downward outputs are the pair's: the lower machine's. -/
theorem down_refines (h₁ : SourceRefines ld Sp₁.down R₁) (J : Joint Sp₁ Sp₂ f g) :
    SourceRefines (stack.Stack.Insts.Fictionet_coreSourceDown U Ad ld) (Spec.stack J).down
      (stackR (Ad := Ad) R₁ R₂) := by
  refine ⟨?_, ?_⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨o, m', a₁', e, k, r₁'⟩ := h₁.next s.lower.machine a₁ r₁
    exact ⟨o, { s with lower := { s.lower with machine := m' } }, (a₁', a₂),
      by simp [stack.Stack.Insts.Fictionet_coreSourceDown.next, e], ⟨a₁', k, rfl⟩, r₁', r₂⟩
  · rintro s ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨sl, e, k⟩ := h₁.ready s.lower.machine a₁ r₁
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨m', a₁', e', gv, r₁'⟩ := k n hn
    exact ⟨{ s with lower := { s.lower with machine := m' } }, (a₁', a₂),
      by simp [stack.Stack.Insts.Fictionet_coreSourceDown.skip, e'], gives_stack_down J a₂ gv,
      r₁', r₂⟩

/-- Composition. If each machine refines its spec and the adapter is `f` and
`g`, then for any joint rank of the two specs the `Stack` of the two machines
refines the pair's spec. Every step of the stack, from below or from above,
returns: that is the joint rank's work. The stack is a two-way machine like
its parts, so this theorem applies again with the stack as the lower or the
upper machine. -/
theorem stack_refines (h₁ : Refines lb la lu ld Sp₁ R₁) (h₂ : Refines ub ua uu ud Sp₂ R₂)
    (ha : AdapterRefines ad f g) (J : Joint Sp₁ Sp₂ f g) :
    Refines (stack.Stack.Insts.Fictionet_coreSMUp ad lb lu la ub ud)
      (stack.Stack.Insts.Fictionet_coreSMDown ad ua ud ub la lu)
      (stack.Stack.Insts.Fictionet_coreSourceUp L Ad uu)
      (stack.Stack.Insts.Fictionet_coreSourceDown U Ad ld)
      (Spec.stack J) (stackR R₁ R₂) :=
  ⟨step_below_spec h₁ h₂ ha J, step_above_spec h₁ h₂ ha J, up_refines h₂.up J,
    down_refines h₁.down J⟩

end Stack

/-! ## Runs

What a world can do to a machine, and that every state it reaches is one
the spec reaches. -/

/-- The states a machine reaches from `s` by steps from below and from above
on sources that meet an outlet, and by pulls and skips of its outputs. -/
inductive Reach {S B U W D : Type} (smB : SM S (stack.Up B)) (smW : SM S (stack.Down W))
    (outU : Source S (stack.Up U)) (outD : Source S (stack.Down D)) : S → S → Prop
  | start (s : S) : Reach smB smW outU outD s s
  | fromBelow {s s₁ s₂ : S} {I Bs : Type} {now : Time} {w : Option Time} {i i' : I}
      (src : Source I (stack.Up B)) (O : Outlet Bs B) (Rs : I → Bs → Prop) (b : Bs) :
      Reach smB smW outU outD s s₁ → SourceRefines src O Rs → Rs i b →
      smB.step src s₁ now i = ok (w, s₂, i') → Reach smB smW outU outD s s₂
  | fromAbove {s s₁ s₂ : S} {I Bs : Type} {now : Time} {w : Option Time} {i i' : I}
      (src : Source I (stack.Down W)) (O : Outlet Bs W) (Rs : I → Bs → Prop) (b : Bs) :
      Reach smB smW outU outD s s₁ → SourceRefines src O Rs → Rs i b →
      smW.step src s₁ now i = ok (w, s₂, i') → Reach smB smW outU outD s s₂
  | giveUp {s s₁ s₂ : S} {o : Option U} :
      Reach smB smW outU outD s s₁ → outU.next s₁ = ok (o, s₂) → Reach smB smW outU outD s s₂
  | giveDown {s s₁ s₂ : S} {o : Option D} :
      Reach smB smW outU outD s s₁ → outD.next s₁ = ok (o, s₂) → Reach smB smW outU outD s s₂
  | skipUp {s s₁ s₂ : S} {sl : Slice (stack.Up U)} {n : Usize} :
      Reach smB smW outU outD s s₁ → outU.ready s₁ = ok sl → n.val ≤ sl.val.length →
      outU.skip s₁ n = ok s₂ → Reach smB smW outU outD s s₂
  | skipDown {s s₁ s₂ : S} {sl : Slice (stack.Down D)} {n : Usize} :
      Reach smB smW outU outD s s₁ → outD.ready s₁ = ok sl → n.val ≤ sl.val.length →
      outD.skip s₁ n = ok s₂ → Reach smB smW outU outD s s₂

/-- Every state a refining machine reaches is related to a spec state in
which the spec's invariant holds. -/
theorem Refines.reach {S A B U W D : Type} {below : SM S (stack.Up B)}
    {above : SM S (stack.Down W)} {up : Source S (stack.Up U)} {down : Source S (stack.Down D)}
    {Sp : Spec A B U W D} {R : S → A → Prop} (h : Refines below above up down Sp R)
    (L : Sp.Laws) {s s' : S} {a : A} (r : R s a) (inv : Sp.Inv a)
    (run : Reach below above up down s s') : ∃ a', R s' a' ∧ Sp.Inv a' := by
  induction run with
  | start => exact ⟨a, r, inv⟩
  | fromBelow src O Rs b _ hs hi e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨w', s', i'', xs, a', b', e', _, _, tk, r'⟩ := h.below src O Rs hs _ _ a₁ _ b r₁ hi
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    exact ⟨a', r', L.inv_takeBelow i₁ tk⟩
  | fromAbove src O Rs b _ hs hi e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨w', s', i'', xs, a', b', e', _, _, tk, r'⟩ := h.above src O Rs hs _ _ a₁ _ b r₁ hi
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl, -⟩ := e'
    exact ⟨a', r', L.inv_takeAbove i₁ tk⟩
  | giveUp _ e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨o', s', a', e', gv, r'⟩ := h.up.next _ a₁ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl⟩ := e'
    exact ⟨a', r', L.inv_giveUp i₁ gv⟩
  | giveDown _ e ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨o', s', a', e', gv, r'⟩ := h.down.next _ a₁ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl⟩ := e'
    exact ⟨a', r', L.inv_giveDown i₁ gv⟩
  | skipUp _ er hn ek ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨sl', er', k⟩ := h.up.ready _ a₁ r₁
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    obtain ⟨s', a', ek', gv, r'⟩ := k _ hn
    rw [ek] at ek'
    simp only [ok.injEq] at ek'
    subst ek'
    exact ⟨a', r', (L.givesUp gv).2 i₁⟩
  | skipDown _ er hn ek ih =>
    obtain ⟨a₁, r₁, i₁⟩ := ih
    obtain ⟨sl', er', k⟩ := h.down.ready _ a₁ r₁
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    obtain ⟨s', a', ek', gv, r'⟩ := k _ hn
    rw [ek] at ek'
    simp only [ok.injEq] at ek'
    subst ek'
    exact ⟨a', r', (L.givesDown gv).2 i₁⟩

end Machines
