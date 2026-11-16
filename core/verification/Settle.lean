module
public import FictionetCore
public import Machine
@[expose] public section

/-! A translated machine refines its spec, and `settle` over two machines
that refine theirs refines the spec of the pair (`settle_refines`). -/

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

/-- A translated machine refines its spec. From any source that meets its
outlet, a step returns, takes `xs` from it in order, and is a step of the
spec. A step that says it did something without taking an input lowers the
rank. Its outputs meet the spec's outlet. -/
structure Refines {S A In Out : Type} (sm : SM S In) (out : Source S Out)
    (Sp : Spec A In Out) (R : S → A → Prop) : Prop where
  source : SourceRefines out Sp.out R
  step : ∀ {I B : Type} (src : Source I In) (O : Outlet B In) (Rs : I → B → Prop),
    SourceRefines src O Rs → ∀ (now : Time) s a i b, R s a → Rs i b →
    ∃ w s' i' xs a' b', sm.step src s now i = ok (w, s', i') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧ Sp.take a now xs a' ∧ R s' a' ∧
      (xs = [] → w = some now → Sp.out.rank.lt (Sp.out.measure a') (Sp.out.measure a))

/-! ## The pair as a machine

Conversion only: the pair's state is the two states, its step is `settle`,
and its outputs are the upper machine's. -/

variable {In Mid Out S₁ S₂ : Type}

def settleSM (sm₁ : SM S₁ In) (out₁ : Source S₁ Mid) (sm₂ : SM S₂ Mid) :
    SM (S₁ × S₂) In where
  step src s now i := do
    let (w, i', s₁', s₂') ← settle.settle src sm₁ out₁ sm₂ now i s.1 s.2
    ok (w, (s₁', s₂'), i')

def settleOut (out₂ : Source S₂ Out) : Source (S₁ × S₂) Out where
  next s := do
    let (o, s₂') ← out₂.next s.2
    ok (o, (s.1, s₂'))
  ready s := out₂.ready s.2
  skip s n := do
    let s₂' ← out₂.skip s.2 n
    ok (s.1, s₂')

/-! ## The translated functions -/

theorem busy_spec (w : Option Time) (now : Time) :
    settle.busy w now = ok (decide (w = some now)) := by
  cases w <;> simp [settle.busy]

theorem earliest_spec (a b : Option Time) :
    ∃ c, settle.earliest a b = ok c ∧ (c = a ∨ c = b) := by
  unfold settle.earliest
  cases a with
  | none => exact ⟨b, rfl, Or.inr rfl⟩
  | some x =>
    cases b with
    | none => exact ⟨some x, rfl, Or.inl rfl⟩
    | some y =>
      by_cases h : x ≤ y
      · exact ⟨some x, by simp [h], Or.inl rfl⟩
      · exact ⟨some y, by simp [h], Or.inr rfl⟩

section Pair

variable {A₁ A₂ : Type} {sm₁ : SM S₁ In} {out₁ : Source S₁ Mid} {sm₂ : SM S₂ Mid}
  {out₂ : Source S₂ Out} {Sp₁ : Spec A₁ In Mid} {Sp₂ : Spec A₂ Mid Out}
  {R₁ : S₁ → A₁ → Prop} {R₂ : S₂ → A₂ → Prop}

theorem lex_lt_of_le_of_lt {K₁ K₂ : Type} {r₁ : Rank K₁} {r₂ : Rank K₂} {x y : K₁ × K₂}
    (h₁ : r₁.le x.1 y.1) (h₂ : r₂.lt x.2 y.2) : (Rank.lex r₁ r₂).lt x y := by
  rcases h₁ with h₁ | e
  · exact Rank.lex_lt_of_fst h₁
  · exact Rank.lex_lt_of_snd e h₂

/-- One round: the lower steps on the inputs, then the upper on the lower.
It is a round of the pair's spec, and if it says it did something without
taking an input, the pair's rank went down. -/
theorem round_spec (h₁ : Refines sm₁ out₁ Sp₁ R₁) (h₂ : Refines sm₂ out₂ Sp₂ R₂)
    (L₁ : Sp₁.Laws) {SI B : Type} {src : Source SI In} {O : Outlet B In}
    {Rs : SI → B → Prop} (hs : SourceRefines src O Rs) (now : Time)
    (i : SI) (b : B) (s₁ : S₁) (a₁ : A₁) (s₂ : S₂) (a₂ : A₂)
    (hi : Rs i b) (r₁ : R₁ s₁ a₁) (r₂ : R₂ s₂ a₂) :
    ∃ w i' s₁' s₂' xs b' a₁' a₂',
      settle.round src sm₁ out₁ sm₂ now i s₁ s₂ = ok (w, i', s₁', s₂') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧ Sp₁.round Sp₂ now (a₁, a₂) xs (a₁', a₂') ∧
      R₁ s₁' a₁' ∧ R₂ s₂' a₂' ∧
      (xs = [] → w = some now → (Sp₁.overOut Sp₂).rank.lt
        ((Sp₁.overOut Sp₂).measure (a₁', a₂')) ((Sp₁.overOut Sp₂).measure (a₁, a₂))) := by
  obtain ⟨w₁, m₁', i', xs, m₁, b', e₁, g, hi', t₁, q₁, p₁⟩ :=
    h₁.step src O Rs hs now s₁ a₁ i b r₁ hi
  obtain ⟨w₂, s₂', s₁', mids, a₂', a₁', e₂, g₂, q₁', t₂, q₂, p₂⟩ :=
    h₂.step out₁ Sp₁.out R₁ h₁.source now s₂ a₂ m₁' m₁ r₂ q₁
  obtain ⟨c, ec, hc⟩ := earliest_spec w₁ w₂
  have result : settle.round src sm₁ out₁ sm₂ now i s₁ s₂ =
      ok (if w₁ = some now ∨ w₂ = some now then some now else c, i', s₁', s₂') := by
    unfold settle.round
    by_cases b₁ : w₁ = some now <;> by_cases b₂ : w₂ = some now <;>
      simp [e₁, e₂, busy_spec, ec, b₁, b₂]
  refine ⟨_, i', s₁', s₂', xs, b', a₁', a₂', result, g, hi', ⟨m₁, mids, t₁, g₂, t₂⟩,
    q₁', q₂, ?_⟩
  intro nil busy
  have low : Sp₁.out.rank.le (Sp₁.out.measure m₁) (Sp₁.out.measure a₁) :=
    L₁.take_nil (nil ▸ t₁)
  by_cases b₁ : w₁ = some now
  · exact Rank.lex_lt_of_fst
      (Rank.lt_of_le_of_lt (Sp₁.out.gives_le g₂) (p₁ nil b₁))
  · have b₂ : w₂ = some now := by
      by_cases b₂ : w₂ = some now
      · exact b₂
      · simp only [b₁, b₂, or_self, ite_false] at busy
        rcases hc with rfl | rfl
        · exact absurd busy b₁
        · exact absurd busy b₂
    cases mids with
    | nil =>
      exact lex_lt_of_le_of_lt (Rank.le_trans (Sp₁.out.gives_le g₂) low) (p₂ rfl b₂)
    | cons x xs' =>
      exact Rank.lex_lt_of_fst
        (Rank.lt_of_lt_of_le (Sp₁.out.gives_lt g₂ (List.cons_ne_nil _ _)) low)

/-- The loop: rounds until one says it did nothing. It returns, and what it
did is a run of the pair's rounds. -/
theorem settle_loop_spec (h₁ : Refines sm₁ out₁ Sp₁ R₁) (h₂ : Refines sm₂ out₂ Sp₂ R₂)
    (L₁ : Sp₁.Laws) {SI B : Type} {src : Source SI In} {O : Outlet B In}
    {Rs : SI → B → Prop} (hs : SourceRefines src O Rs) (now : Time)
    (i : SI) (b : B) (s₁ : S₁) (a₁ : A₁) (s₂ : S₂) (a₂ : A₂)
    (hi : Rs i b) (r₁ : R₁ s₁ a₁) (r₂ : R₂ s₂ a₂) :
    ∃ i' s₁' s₂' xs b' a₁' a₂',
      settle.settle_loop src sm₁ out₁ sm₂ now i s₁ s₂ = ok (i', s₁', s₂') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧
      Rounds (Sp₁.round Sp₂ now) (a₁, a₂) xs (a₁', a₂') ∧ R₁ s₁' a₁' ∧ R₂ s₂' a₂' := by
  let P := Sp₁.overOut Sp₂
  let rank := Rank.lex O.rank P.rank
  let μ : B → A₁ → A₂ → O.K × P.K := fun b a₁ a₂ => (O.measure b, P.measure (a₁, a₂))
  suffices H : ∀ k, ∀ (i : SI) (b : B) (s₁ : S₁) (a₁ : A₁) (s₂ : S₂) (a₂ : A₂),
      μ b a₁ a₂ = k → Rs i b → R₁ s₁ a₁ → R₂ s₂ a₂ →
      ∃ i' s₁' s₂' xs b' a₁' a₂',
        settle.settle_loop src sm₁ out₁ sm₂ now i s₁ s₂ = ok (i', s₁', s₂') ∧
        Gives O.give b xs b' ∧ Rs i' b' ∧
        Rounds (Sp₁.round Sp₂ now) (a₁, a₂) xs (a₁', a₂') ∧ R₁ s₁' a₁' ∧ R₂ s₂' a₂' from
    H _ i b s₁ a₁ s₂ a₂ rfl hi r₁ r₂
  intro k
  induction k using rank.wf.induction with
  | _ k ih =>
  intro i b s₁ a₁ s₂ a₂ ek hi r₁ r₂
  obtain ⟨w, i', s₁', s₂', xs, b', a₁', a₂', e, g, hi', t, q₁, q₂, p⟩ :=
    round_spec h₁ h₂ L₁ hs now i b s₁ a₁ s₂ a₂ hi r₁ r₂
  have unfolded : settle.settle_loop src sm₁ out₁ sm₂ now i s₁ s₂ =
      if w = some now then settle.settle_loop src sm₁ out₁ sm₂ now i' s₁' s₂'
      else ok (i', s₁', s₂') := by
    have once : settle.settle_loop src sm₁ out₁ sm₂ now i s₁ s₂ =
        Aeneas.Std.bind (settle.settle_loop.body src sm₁ out₁ sm₂ now i s₁ s₂) (fun r =>
          match r with
          | .cont x => settle.settle_loop src sm₁ out₁ sm₂ now x.1 x.2.1 x.2.2
          | .done x => ok x) := by
      conv => lhs; unfold settle.settle_loop; rw [loop]
      congr 1
      funext r
      cases r with
      | cont x => obtain ⟨_, _, _⟩ := x; rfl
      | done x => rfl
    rw [once]
    by_cases bw : w = some now <;>
      simp [settle.settle_loop.body, e, busy_spec, bw]
  by_cases bw : w = some now
  · have down : rank.lt (μ b' a₁' a₂') k := by
      rw [← ek]
      by_cases nil : xs = []
      · exact lex_lt_of_le_of_lt (O.gives_le g) (p nil bw)
      · exact Rank.lex_lt_of_fst (O.gives_lt g nil)
    obtain ⟨i'', s₁'', s₂'', ys, b'', a₁'', a₂'', e', g', hi'', t', q₁', q₂'⟩ :=
      ih _ down i' b' s₁' a₁' s₂' a₂' rfl hi' q₁ q₂
    refine ⟨i'', s₁'', s₂'', xs ++ ys, b'', a₁'', a₂'', ?_, g.append g', hi'',
      Rounds.cons t t', q₁', q₂'⟩
    rw [unfolded]; simp [bw, e']
  · refine ⟨i', s₁', s₂', xs, b', a₁', a₂', ?_, g, hi', ?_, q₁, q₂⟩
    · rw [unfolded]; simp [bw]
    · have one := Rounds.cons t (Rounds.nil (a₁', a₂'))
      rw [List.append_nil] at one
      exact one

/-- `settle`: the pair as one machine step meets the step obligation of
`Refines` for the pair's spec. -/
theorem settle_spec (h₁ : Refines sm₁ out₁ Sp₁ R₁) (h₂ : Refines sm₂ out₂ Sp₂ R₂)
    (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) {SI B : Type} {src : Source SI In} {O : Outlet B In}
    {Rs : SI → B → Prop} (hs : SourceRefines src O Rs) (now : Time)
    (i : SI) (b : B) (s₁ : S₁) (a₁ : A₁) (s₂ : S₂) (a₂ : A₂)
    (hi : Rs i b) (r₁ : R₁ s₁ a₁) (r₂ : R₂ s₂ a₂) :
    ∃ w i' s₁' s₂' xs b' a₁' a₂',
      settle.settle src sm₁ out₁ sm₂ now i s₁ s₂ = ok (w, i', s₁', s₂') ∧
      Gives O.give b xs b' ∧ Rs i' b' ∧ (Sp₁.over Sp₂).take (a₁, a₂) now xs (a₁', a₂') ∧
      R₁ s₁' a₁' ∧ R₂ s₂' a₂' ∧
      (xs = [] → w = some now → (Sp₁.overOut Sp₂).rank.lt
        ((Sp₁.overOut Sp₂).measure (a₁', a₂')) ((Sp₁.overOut Sp₂).measure (a₁, a₂))) := by
  obtain ⟨w, i', s₁', s₂', xs, b', a₁', a₂', e, g, hi', t, q₁, q₂, p⟩ :=
    round_spec h₁ h₂ L₁ hs now i b s₁ a₁ s₂ a₂ hi r₁ r₂
  by_cases bw : w = some now
  · obtain ⟨i'', s₁'', s₂'', ys, b'', a₁'', a₂'', e', g', hi'', t', q₁', q₂'⟩ :=
      settle_loop_spec h₁ h₂ L₁ hs now i' b' s₁' a₁' s₂' a₂' hi' q₁ q₂
    refine ⟨some now, i'', s₁'', s₂'', xs ++ ys, b'', a₁'', a₂'', ?_, g.append g', hi'',
      Rounds.cons t t', q₁', q₂', ?_⟩
    · unfold settle.settle
      simp [e, busy_spec, bw, e']
    · intro nil _
      obtain ⟨nx, ny⟩ := List.append_eq_nil_iff.mp nil
      exact Rank.lt_of_le_of_lt (Spec.rounds_nil_le L₁ L₂ t' ny) (p nx bw)
  · refine ⟨w, i', s₁', s₂', xs, b', a₁', a₂', ?_, g, hi', ?_, q₁, q₂, ?_⟩
    · unfold settle.settle
      simp [e, busy_spec, bw]
    · have one := Rounds.cons t (Rounds.nil (a₁', a₂'))
      rw [List.append_nil] at one
      exact one
    · intro _ busy
      exact absurd busy bw

theorem gives_over {c : A₁} {a₂ a₂' : A₂} {xs : List Out}
    (h : Gives Sp₂.out.give a₂ xs a₂') :
    Gives (Sp₁.overOut Sp₂).give (c, a₂) xs (c, a₂') := by
  induction h with
  | nil => exact Gives.nil _
  | @some d d' _ _ _ hg _ ih =>
    exact Gives.some (show (Sp₁.overOut Sp₂).give (c, d) _ (c, d') from ⟨rfl, hg⟩) ih
  | @none d d' _ _ hg _ ih =>
    exact Gives.none (show (Sp₁.overOut Sp₂).give (c, d) _ (c, d') from ⟨rfl, hg⟩) ih

/-- Composition. If each machine refines its spec and what the lower
guarantees is what the upper assumes, the two machines stepped by `settle`
refine the pair's spec, and that spec keeps the laws: in every state it
reaches, everything the upper has taken is what the lower gave and meets the
upper's assumptions. -/
theorem settle_refines (h₁ : Refines sm₁ out₁ Sp₁ R₁) (h₂ : Refines sm₂ out₂ Sp₂ R₂)
    (L₁ : Sp₁.Laws) (L₂ : Sp₂.Laws) (fit : ∀ tr, Sp₁.Guarantees tr → Sp₂.Assumes tr) :
    Refines (settleSM sm₁ out₁ sm₂) (settleOut out₂) (Sp₁.over Sp₂)
      (fun s a => R₁ s.1 a.1 ∧ R₂ s.2 a.2) ∧ (Sp₁.over Sp₂).Laws := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Spec.over_laws L₁ L₂ fit⟩
  · rintro ⟨s₁, s₂⟩ ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨o, s₂', a₂', e, g, r₂'⟩ := h₂.source.next s₂ a₂ r₂
    exact ⟨o, (s₁, s₂'), (a₁, a₂'), by simp [settleOut, e], ⟨rfl, g⟩, r₁, r₂'⟩
  · rintro ⟨s₁, s₂⟩ ⟨a₁, a₂⟩ ⟨r₁, r₂⟩
    obtain ⟨sl, e, k⟩ := h₂.source.ready s₂ a₂ r₂
    refine ⟨sl, e, fun n hn => ?_⟩
    obtain ⟨s₂', a₂', e', g, r₂'⟩ := k n hn
    exact ⟨(s₁, s₂'), (a₁, a₂'), by simp [settleOut, e'], gives_over g, r₁, r₂'⟩
  · intro I B src O Rs hs now s a i b ⟨r₁, r₂⟩ hi
    obtain ⟨w, i', s₁', s₂', xs, b', a₁', a₂', e, g, hi', t, q₁, q₂, p⟩ :=
      settle_spec h₁ h₂ L₁ L₂ hs now i b s.1 a.1 s.2 a.2 hi r₁ r₂
    exact ⟨w, (s₁', s₂'), i', xs, (a₁', a₂'), b', by simp [settleSM, e], g, hi', t,
      ⟨q₁, q₂⟩, p⟩

end Pair

end Machines
