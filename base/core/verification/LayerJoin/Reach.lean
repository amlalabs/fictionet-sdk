module
public import LayerJoin.Pair
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## Every state the calls bring a join to -/

section ReachJoin

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

open Classical in
/-- The times of the deferrals a call of kind `k` at `now` from `s` made: a
`deferred` call's own, at `now`; for a call that runs `prepare`, the one a
join made inside it, when it did (`inside s now`); none for any other call. -/
noncomputable def CallKind.made (inside : S → U64 → Prop) (s : S) (now : U64) : CallKind → List Nat
  | .plain => []
  | .prepares => if inside s now then [callTime now] else []
  | .defers => [callTime now]

section Made

variable {inside : S → U64 → Prop} {s : S} {now : U64}
  {h h' xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

@[simp] theorem deferreds_answer (a : layer.Arrival Ab Rf) :
    deferreds (answer (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Q := Q) (A := A) (N := N) a) = [] := by
  cases a <;> rfl

@[simp] theorem deferreds_pulled (p : layer.Pulled Ab) :
    deferreds (pulled (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q) (A := A) (N := N)
      p) = [] := by
  cases p <;> rfl

theorem made_plain (hx : deferreds xs = []) :
    deferreds (h ++ xs) ⊆ deferreds h ++ CallKind.plain.made inside s now := by
  simp [hx, CallKind.made]

theorem made_prepares (g : GrownOnly (inside s now) (callTime now) h h') (hx : deferreds xs = []) :
    deferreds (h' ++ xs) ⊆ deferreds h ++ CallKind.prepares.made inside s now := by
  intro n hn
  simp only [deferreds_append, hx, List.append_nil] at hn
  rcases g.deferreds_sub n hn with hn | ⟨rfl, p⟩
  · exact List.mem_append_left _ hn
  · exact List.mem_append_right _ (by simp [CallKind.made, p])

theorem made_defers (g : GrownOnly (inside s now) (callTime now) h h') :
    deferreds (h' ++ [.deferred (callTime now)]) ⊆ deferreds h ++ CallKind.defers.made inside s now := by
  intro n hn
  simp only [deferreds_append, deferreds_cons, asDeferred_deferred, deferreds_nil,
    List.mem_append] at hn
  rcases hn with hn | hn
  · rcases g.deferreds_sub n hn with hn | ⟨rfl, -⟩
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (by simp [CallKind.made])
  · exact List.mem_append_right _ (by simpa [CallKind.made, Option.toList] using hn)

end Made

/-- One call at a time the invariant admits (`okT`), on a lawful layer that
takes refusals of what it handed up, keeps its invariant; what crossed
grows, and every deferral it gains is one the call made (`CallKind.made`). -/
theorem Lawful.oneCall {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop} {okT : U64 → Prop}
    {inside : S → U64 → Prop}
    (hm : Lawful m api bound back backUp Inv sized sizedDown okT inside)
    (ha : Answers m backUp Inv okT) {now : U64} (hn : okT now) {s s' : S} {k : CallKind}
    (call : OneCall m api backUp sized now s s' k) {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (i : Inv s h) :
    ∃ h', h <+: h' ∧ deferreds h' ⊆ deferreds h ++ k.made inside s now ∧ Inv s' h' := by
  cases call with
  | arrive e hne =>
    obtain ⟨a, s', e', -, j⟩ := hm.arrive now hn _ trivial i
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases j with ⟨ls, j, -⟩ | ⟨-, j⟩
    · refine ⟨_, (by simp only [List.append_assoc]; exact List.prefix_append _ _), ?_, j hne⟩
      simp only [List.append_assoc]
      exact made_plain (by simp)
    · exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | refused ea hb er =>
    obtain ⟨s₂, er', j⟩ := ha.refused now hn _ _ _ trivial i ea hb
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | pull e =>
    obtain ⟨p, s', e', j⟩ := hm.pull now hn i
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | pulledRefused ep hb er =>
    obtain ⟨s₂, er', j⟩ := ha.pulled now hn _ _ i ep hb
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | release ea er =>
    obtain ⟨a, s', e', -, j⟩ := hm.arrive now hn _ trivial i
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases j with ⟨ls, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', er', j'⟩ := (k rfl).drop
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, (by simp only [List.append_assoc]; exact List.prefix_append _ _), ?_, j'⟩
      simp only [List.append_assoc]
      exact made_plain (by simp [answer])
    · cases c
  | heldRefused ea eh hb ek er =>
    obtain ⟨a, s', e', -, j⟩ := hm.arrive now hn _ trivial i
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases j with ⟨ls, -, k⟩ | ⟨c, -⟩
    · obtain ⟨o, eo, ko⟩ := (k rfl).held
      rw [eh] at eo
      simp only [ok.injEq] at eo
      subst eo
      obtain ⟨-, kr⟩ := ko _ rfl
      obtain ⟨k', ek', s'', er', j'⟩ := kr _ hb
      rw [ek] at ek'
      simp only [ok.injEq] at ek'
      subst ek'
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, (by simp only [List.append_assoc]; exact List.prefix_append _ _), ?_, j'⟩
      simp only [List.append_assoc]
      exact made_plain (by simp [answer])
    · cases c
  | call ha' e =>
    obtain ⟨x, s', e', j⟩ := hm.call now hn _ ha' i
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩
  | want e =>
    obtain ⟨s', e', j⟩ := hm.want now hn _ i
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨_, (List.prefix_refl _), by simp [CallKind.made], j⟩
  | prepare e =>
    obtain ⟨o, s', h', e', g, j, -⟩ := hm.prepare now hn i
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, g.grown.isPrefix, by simpa using made_prepares (xs := []) g rfl, j⟩
  | emit ep hl ee =>
    obtain ⟨o, s', h', e', g, -, k⟩ := hm.prepare now hn i
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, k, -, -⟩ := k _ rfl
    obtain ⟨s'', out', ee', -, j⟩ := k _ hl
    rw [ee] at ee'
    simp only [ok.injEq, Prod.mk.injEq] at ee'
    obtain ⟨rfl, rfl⟩ := ee'
    exact ⟨_, g.grown.isPrefix.trans (List.prefix_append _ _), made_prepares g (by simp), j⟩
  | unsent ep eu =>
    obtain ⟨o, s', h', e', g, -, k⟩ := hm.prepare now hn i
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, k, -⟩ := k _ rfl
    obtain ⟨s'', eu', j⟩ := k _
    rw [eu] at eu'
    simp only [ok.injEq] at eu'
    subst eu'
    exact ⟨_, g.grown.isPrefix.trans (List.prefix_append _ _), made_prepares g (by simp), j⟩
  | deferred ep ed =>
    obtain ⟨o, s', h', e', g, -, k⟩ := hm.prepare now hn i
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, -, k⟩ := k _ rfl
    obtain ⟨s'', ed', j⟩ := k
    rw [ed] at ed'
    simp only [ok.injEq] at ed'
    subst ed'
    exact ⟨_, g.grown.isPrefix.trans (List.prefix_append _ _), made_defers g, j⟩
  | wrap eh hl hsz ew =>
    obtain ⟨o, prepared, eh', _, _, k, -⟩ := hm.header _ i
    rw [eh] at eh'
    simp only [ok.injEq, Prod.mk.injEq] at eh'
    obtain ⟨rfl, rfl⟩ := eh'
    obtain ⟨-, -, k, -⟩ := k _ rfl
    obtain ⟨s', out', ew', -, -, -, j⟩ := k now hn _ hl hsz
    rw [ew] at ew'
    simp only [ok.injEq, Prod.mk.injEq] at ew'
    obtain ⟨rfl, rfl⟩ := ew'
    exact ⟨_, (List.prefix_append _ _), made_plain (by simp), j⟩

/-- A lawful layer that takes refusals of what it handed up keeps its
invariant in every state the calls bring it to. -/
theorem Lawful.reach {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A} {bound : Nat}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Inv : S → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {inside : S → U64 → Prop}
    (hm : Lawful m api bound back backUp Inv sized sizedDown (fun _ => True) inside)
    (ha : Answers m backUp Inv (fun _ => True)) {s₀ s : S} (run : Reach m api backUp s₀ sized s)
    {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (i : Inv s₀ h) : ∃ h', Inv s h' :=
  run.oneCall (P := fun s => ∃ h', Inv s h') ⟨h, i⟩ fun _ _ ⟨_, j⟩ c =>
    let ⟨h', _, _, j'⟩ := hm.oneCall ha trivial c j
    ⟨h', j'⟩

/-- `PadsNothing` on the states related to some log and what crossed, as
the joins read it. -/
theorem PadsNothing.ofRel {E : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    (p : PadsNothing m (fun t => ∃ l h, Rel t l h)) :
    PadsNothing m (fun t => ∃ h, ∃ l, Rel t l h) :=
  fun s prepared rq hd ⟨h, l, r⟩ e => p s prepared rq hd ⟨l, h, r⟩ e

end ReachJoin

section Whole

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ N : Type}

/-- Two parts joined by calls, each meeting its own RFC spec: each part's
log is allowed by its own RFC spec, took exactly what crossed its sides,
read, and made exactly what it handed over, and the parts are linked. -/
structure Joined {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' : Type} (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (r₂ : Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur))
    (l₁ : List E₁) (h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (l₂ : List E₂)
    (h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)) : Prop where
  lower : Kept r₁ rd₁ l₁ h₁
  upper : Kept r₂ rd₂ l₂ h₂
  linked : LinkedRecords h₁ h₂

/-- A lower part joined by calls to a pair of upper parts, each meeting its
own RFC spec: each part's log is allowed by its own RFC spec, took exactly
what crossed its sides, read, and made exactly what it handed over; the
records the lower part handed up are what was offered to the pair, what it
took from above is what the pair handed down, refusals included, and what
crossed the pair is a merge of what crossed its two parts by the numbers
`n₁` and `n₂`. -/
structure JoinedPair {Bl Ab Ab₁ Ab₂ Rq Rq₁ Rq₂ Rd Rf Rf' Ur₁ Ur₂ Q A Q₃ X₃ Q₄ X₄ : Type}
    (r : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq (layer.PairRefusal Ab Rf') Q)
      (Item Rd Rf))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf'))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf'))
    (num : layer.Routed Ab) (n₁ n₂ : U8) (l : List E₁)
    (h : List (Ev Bl Ab Rq (layer.PairRefusal Ab Rf') Rd Rf Q A N)) (l₃ : List E₃)
    (h₃ : List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N)) (l₄ : List E₄)
    (h₄ : List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N))
    (H : List (Ev Ab (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rq
      (layer.PairRefusal Ab Rf') (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N)) : Prop where
  lower : Kept r rd l h
  first : Kept r₃ rd₃ l₃ h₃
  second : Kept r₄ rd₄ l₄ h₄
  linked : LinkedRecords h H
  merge : Merge num n₁ n₂ H h₃ h₄

/-- Read in RFC terms: what the upper part's events took from below is its
reading of the records it took, which the lower part's events made up (the
lower part's outputs up are exactly the records offered to the upper part);
and what the lower part's events took from above is its reading of the very
items the upper part's events made down. -/
theorem Joined.rfc {Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' : Type} {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {l₁ : List E₁} {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {l₂ : List E₂}
    {h₂ : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)} (j : Joined r₁ rd₁ r₂ rd₂ l₁ h₁ l₂ h₂) :
    (l₂.flatMap r₂.below = tookBelow rd₂ [] h₂ ∧
      List.Forall₂ rd₁.up ((came h₂).map Took.told) (r₁.madeUp l₁)) ∧
    (l₁.flatMap r₁.above = tookAbove rd₁ [] h₁ ∧ aboves h₁ = (downs h₂).map Item.asked ∧
      List.Forall₂ rd₂.down (downs h₂) (r₂.madeDown l₂)) := by
  refine ⟨⟨j.upper.below, ?_⟩, ⟨j.lower.above, j.linked.down, j.upper.down⟩⟩
  rw [← j.linked.up]; exact j.lower.up

variable {L U Bl Ab Ab' Rq Rq' Rd Rf Ur Ur' Q A Q' A' N KL KU : Type}

/-- **Two layers chained.** A lower and an upper layer, each meeting its own
RFC spec, the upper refusing with refusals the lower reads by the same
relation, chained: every state the calls bring the chain to, from two layers
just built, has the two parts joined. -/
theorem chain_reach_joined {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁ szM szD)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂ szU szM)
    (p₂ : PadsNothing up (fun t => ∃ l h, Rel₂ t l h)) (hb : b₁ + b₂ ≤ Usize.max)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons lo up t rx
      (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      backM backU (fun _ => True) v)
    (retries : join.Operations)
    (res : JoinResolution lo up (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    {s₀ s : layer.Chain L U Rq' Rq N}
    (run : Reach (chainT up lo t rx) (chainApi (L := L) api₂) backU
      s₀ szU s)
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper [] []) :
    ∃ l₁ h₁ l₂ h₂, Rel₁ s.lower l₁ h₁ ∧ Rel₂ s.upper l₂ h₂ ∧
      Joined r₁ rd₁ r₂ rd₂ l₁ h₁ l₂ h₂ := by
  have hc := chain_lawful join.toHeldLessons retries res m₁.lawful m₁.answers m₂.lawful p₂.ofRel hb
    (fun _ _ _ _ _ => trivial)
  have ha := chain_answers join res m₁.lawful m₁.answers m₂.lawful m₂.answers (fun _ _ _ _ _ => trivial)
  obtain ⟨H, h₁, h₂, ⟨l₁, rel₁⟩, ⟨l₂, rel₂⟩, lk, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, Linked.nil, rfl, rfl, rfl, rfl,
      rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  exact ⟨l₁, h₁, l₂, h₂, rel₁, rel₂, m₁.kept rel₁, m₂.kept rel₂, lk.records⟩

variable {A₀ B₀ Ab₁ Ab₂ Rq₁ Rq₂ Rf' Ur₁ Ur₂ Q₃ X₃ Q₄ X₄ KA KB : Type}

/-- **A layer under a pair.** A lower layer and two upper layers side by
side over it, each meeting its own RFC spec, the two upper layers refusing
with refusals the lower reads by one relation: every state the calls bring
`Chain lower (Pair first second)` to, from layers just built, has the three
parts joined, each upper layer having been offered exactly the records whose
number is its own (`Merge.arrivals_first`, `Merge.arrivals_second`). -/
theorem chain_pair_reach_joined
    {lo : layer.Takes L Bl Ab Rf (layer.PairRefusal Ab Rf') Rq Rd N KL}
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA} {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {api : Api L Q A} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab} {r : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq (layer.PairRefusal Ab Rf') Q)
      (Item Rd Rf)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b b₃ b₄ : Nat} {back : Rf → Bl → Prop} {backT : Rf' → Ab → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel : L → List E₁ → List (Ev Bl Ab Rq (layer.PairRefusal Ab Rf') Rd Rf Q A N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m : MeetsRfc lo api r rd b back (pairBack backT) Rel szM szD)
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM)
    (p₃ : PadsNothing la (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing lb (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, la.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, lb.LayerInst.forward_refusal t f = ok f)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons lo (pairT num lb la) t rx
      (fun s h => ∃ l, Rel s l h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack backT) (pairBackUp u₃ u₄) (fun _ => True) v)
    (retries : join.Operations)
    (res : JoinResolution lo (pairT num lb la) (fun s h => ∃ l, Rel s l h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (pairT num lb la) lo t rx)
      (chainApi (L := L) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start : Rel s₀.lower [] []) (start₃ : Rel₃ s₀.upper.first [] [])
    (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ l h l₃ h₃ l₄ h₄ H, Rel s.lower l h ∧ Rel₃ s.upper.first l₃ h₃ ∧ Rel₄ s.upper.second l₄ h₄ ∧
      JoinedPair r rd r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        l h l₃ h₃ l₄ h₄ H := by
  have hp := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  have hc := chain_lawful join.toHeldLessons retries res m.lawful m.answers hp (pair_padsNothing p₃.ofRel p₄.ofRel) hb
    (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
  have ha := chain_answers join res m.lawful m.answers hp
    (pair_answers m₃.lawful m₄.lawful m₃.answers m₄.answers total) (fun _ _ _ _ _ => ⟨trivial, trivial⟩)
  obtain ⟨-, h, H, ⟨l, rel⟩, ⟨h₃, h₄, ⟨l₃, rel₃⟩, ⟨l₄, rel₄⟩, mg⟩, lk, -⟩ :=
    hc.reach ha run (h := [])
      ⟨[], [], ⟨[], start⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl,
        rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  exact ⟨l, h, l₃, h₃, l₄, h₄, H, rel, rel₃, rel₄, m.kept rel, m₃.kept rel₃, m₄.kept rel₄, lk.records, mg⟩

variable {L₂ Ab' Rq₀ Q₂ A₂ KL₂ : Type}

/-- **The four-layer stack, nested right.** A link-like layer `l₁`, a
network-like layer `l₂` over it, and two transport-like layers `u₁` and
`u₂` side by side over `l₂`, each meeting its own RFC spec (with its API),
stacked as `Chain l₁ (Chain l₂ (Pair u₁ u₂))`: every state the calls bring
the stack to (arrivals, refusals of what it handed up, the transports' API
calls, sends), from layers just built, has every part's log allowed by its
own RFC spec, taking exactly what crossed its sides, read, and making
exactly what it handed over; `l₁` and `l₂` joined; `l₂` joined to the pair,
each of `u₁` and `u₂` having been offered exactly the records whose number
is its own. Adjacent layers read the refusals they exchange by one relation
on the record exchanged (`bk₁`, `pairBack bk₂`). Nothing here names a
protocol, and nothing relates two RFC specs.
Either transport may state its arrivals only for the records with the
evidence it declares (`arrivalEvidence`), given that every record the
network layer hands up has both transports' evidence (`hand₂`). -/
theorem stack_reach_joined_ev {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    {al₁ al₂ al₃ al₄ : Bool}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ al₁)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ al₃ ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ al₄ ev₄)
    (hand₂ : HandsOff (fun s h => ∃ l, Rel₂ s l h) (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₂ (pairT num u₂ u₁) ti rix
      (fun s h => ∃ l, Rel₂ s l h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) t rx
      (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁) (fun s h => ∃ l, Rel₂ s l h) (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      bk₁ (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₂ (pairT num u₂ u₁) (fun s h => ∃ l, Rel₂ s l h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    (res : JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁) (fun s h => ∃ l, Rel₂ s l h)
        (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (chainT (pairT num u₂ u₁) l₂ ti rix) l₁ t rx)
      (chainApi (L := L)
        (chainApi (L := L₂) (pairApi a₃ a₄)))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower g₁ h₁ ∧ Rel₂ s.upper.lower g₂ h₂ ∧ Rel₃ s.upper.upper.first g₃ h₃ ∧
      Rel₄ s.upper.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hp := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  have hap := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have pp := pair_padsNothing (num := num) p₃.ofRel p₄.ofRel
  have hi := chain_lawful joini.toHeldLessons insideRetry resi m₂.lawful m₂.answers hp pp (by omega)
    hand₂
  have hai := chain_answers joini resi m₂.lawful m₂.answers hp hap hand₂
  have hc := chain_lawful join.toHeldLessons retries res m₁.lawful m₁.answers hi
    (chain_padsNothing m₂.lawful hp (by omega) p₂.ofRel pp) hb (fun _ _ _ _ _ => trivial)
  have ha := chain_answers join res m₁.lawful m₁.answers hi hai (fun _ _ _ _ _ => trivial)
  obtain ⟨-, h₁, hI, ⟨g₁, rel₁⟩, ⟨h₂, H, ⟨g₂, rel₂⟩, ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk₂,
      eb, ev, ed, -, -, -⟩, lk₁, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], start₁⟩,
        ⟨[], [], ⟨[], start₂⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil, rfl, rfl,
          rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩,
        Linked.nil, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, ⟨lk₁.up.trans (by rw [ev]), lk₁.down.trans (by rw [ed])⟩⟩,
    m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, lk₂.records, mg⟩

/-- **The four-layer stack, nested right.** A link-like layer `l₁`, a
network-like layer `l₂` over it, and two transport-like layers `u₁` and
`u₂` side by side over `l₂`, each meeting its own RFC spec (with its API),
stacked as `Chain l₁ (Chain l₂ (Pair u₁ u₂))`: every state the calls bring
the stack to (arrivals, refusals of what it handed up, the transports' API
calls, sends), from layers just built, has every part's log allowed by its
own RFC spec, taking exactly what crossed its sides, read, and making
exactly what it handed over; `l₁` and `l₂` joined; `l₂` joined to the pair,
each of `u₁` and `u₂` having been offered exactly the records whose number
is its own. Adjacent layers read the refusals they exchange by one relation
on the record exchanged (`bk₁`, `pairBack bk₂`). Nothing here names a
protocol, and nothing relates two RFC specs. -/
theorem stack_reach_joined {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₂ (pairT num u₂ u₁) ti rix
      (fun s h => ∃ l, Rel₂ s l h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) t rx
      (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁) (fun s h => ∃ l, Rel₂ s l h) (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)))
      bk₁ (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₂ (pairT num u₂ u₁) (fun s h => ∃ l, Rel₂ s l h)
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    (res : JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ ti rix) (fun s h => ∃ l, Rel₁ s l h)
      (ChainInv l₂ (pairT num u₂ u₁) (fun s h => ∃ l, Rel₂ s l h)
        (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (chainT (pairT num u₂ u₁) l₂ ti rix) l₁ t rx)
      (chainApi (L := L)
        (chainApi (L := L₂) (pairApi a₃ a₄)))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower g₁ h₁ ∧ Rel₂ s.upper.lower g₂ h₂ ∧ Rel₃ s.upper.upper.first g₃ h₃ ∧
      Rel₄ s.upper.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H :=
  stack_reach_joined_ev m₁ m₂ m₃ m₄ (fun _ _ _ _ _ => ⟨trivial, trivial⟩) p₂ p₃ p₄ total hb fwd₃ fwd₄ joini join insideRetry retries resi res run start₁ start₂ start₃ start₄

/-- `iface_reach_joined_ev` with the handoff fact stated over the network
chain `Chain l₁ l₂`: every record the chain hands up, in every state the
chain's invariant relates (both layers' relations and the join between
them), has both transports' evidence. A fact that needs the lower layer
(for instance, that a link of small MTU hands IP no IPv6 packet) is stated
here. -/
theorem iface_reach_joined_chain_ev {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    {al₁ al₂ al₃ al₄ : Bool}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ al₁)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ al₃ ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ al₄ ev₄)
    (hand : HandsOff (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (nh₁ : ∀ t now b t', l₁.arrive t now b ≠ ok (.Held, t'))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₁ l₂ ti rix
      (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainApi (L := layer.Chain L L₂ Rq₀ Rq N) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hC := chain_lawful joini.toHeldLessons insideRetry resi m₁.lawful m₁.answers m₂.lawful p₂.ofRel (by omega)
    (fun _ _ _ _ _ => trivial)
  have haC := chain_answers joini resi m₁.lawful m₁.answers m₂.lawful m₂.answers (fun _ _ _ _ _ => trivial)
  have hP := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  have haP := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have hc := chain_lawful join.toHeldLessons retries res hC haC hP (pair_padsNothing p₃.ofRel p₄.ofRel) hb
    hand
  have ha := chain_answers join res hC haC hP haP hand
  obtain ⟨_, hC', H, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea, eh₁, -, -⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -, -, -, -, -, -⟩ :=
    hc.reach ha run (h := []) ⟨[], [], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, Linked.nil, rfl, rfl,
        rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl,
        rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, lk₁.records⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, ⟨?_, ea.symm.trans lk.down⟩, mg⟩⟩
  have nl : losts hC' = [] := by
    rcases eh₁ with e | ⟨⟨t, n, b, t', e⟩, -⟩
    · exact e
    · exact absurd e (nh₁ t n b t')
  rw [← eu, outs_of_losts _ nl, lk.up]

/-- **The four-layer stack as the interface builds it.** The same four
layers stacked as `Chain (Chain l₁ l₂) (Pair u₁ u₂)`, the shape
`net/src/iface.rs` builds: every state the calls bring it to (arrivals,
refusals of what it handed up, the transports' API calls, sends), from
layers just built, has every part's log allowed by its own RFC spec, taking
exactly what crossed its sides, read, and making exactly what it handed
over; `l₁` and `l₂` joined; `l₂` joined to the pair, refusals included: the
records `l₂` handed up are what was offered to the pair, what `l₂` took from
above is what the pair handed down (every unit, and every refusal: an upper
layer's, or the pair's own `Neither`, which `Chain l₁ l₂` gives to `l₂`, the
layer that handed up the record it holds), and each of `u₁` and `u₂` was
offered exactly the records whose number is its own. Nothing here names a
protocol, and nothing relates two RFC specs.
Either transport may state its arrivals only for the records with the
evidence it declares (`arrivalEvidence`), given that every record the
network layer hands up has both transports' evidence (`hand₂`). -/
theorem iface_reach_joined_ev {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    {al₁ al₂ al₃ al₄ : Bool}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ al₁)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ al₃ ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ al₄ ev₄)
    (hand₂ : HandsOff (fun s h => ∃ l, Rel₂ s l h) (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (nh₁ : ∀ t now b t', l₁.arrive t now b ≠ ok (.Held, t'))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₁ l₂ ti rix
      (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainApi (L := layer.Chain L L₂ Rq₀ Rq N) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H :=
  iface_reach_joined_chain_ev m₁ m₂ m₃ m₄ (ChainInv.handsOff hand₂) p₂ p₃ p₄ nh₁ total hb fwd₃ fwd₄
    joini join insideRetry retries resi res run start₁ start₂ start₃ start₄

/-- **The four-layer stack as the interface builds it.** The same four
layers stacked as `Chain (Chain l₁ l₂) (Pair u₁ u₂)`, the shape
`net/src/iface.rs` builds: every state the calls bring it to (arrivals,
refusals of what it handed up, the transports' API calls, sends), from
layers just built, has every part's log allowed by its own RFC spec, taking
exactly what crossed its sides, read, and making exactly what it handed
over; `l₁` and `l₂` joined; `l₂` joined to the pair, refusals included: the
records `l₂` handed up are what was offered to the pair, what `l₂` took from
above is what the pair handed down (every unit, and every refusal: an upper
layer's, or the pair's own `Neither`, which `Chain l₁ l₂` gives to `l₂`, the
layer that handed up the record it holds), and each of `u₁` and `u₂` was
offered exactly the records whose number is its own. Nothing here names a
protocol, and nothing relates two RFC specs. -/
theorem iface_reach_joined {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA} {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂)
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (nh₁ : ∀ t now b t', l₁.arrive t now b ≠ ok (.Held, t'))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₁ l₂ ti rix
      (fun s h => ∃ l, Rel₁ s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainApi (L := layer.Chain L L₂ Rq₀ Rq N) (pairApi a₃ a₄))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.first_number s.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ H :=
  iface_reach_joined_ev m₁ m₂ m₃ m₄ (fun _ _ _ _ _ => ⟨trivial, trivial⟩) p₂ p₃ p₄ nh₁ total hb fwd₃ fwd₄ joini join insideRetry retries resi res run start₁ start₂ start₃ start₄

/-! ## Compositional liveness: wake deadlines, quiet `Finished`, and `pull` progress -/

/-- A chain's `wake` is the minimum of its two layers' wakes, so it wakes
strictly before every unrecoverable deadline of EITHER layer's RFC spec. -/
theorem chain_wake_deadlines {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁ szM szD)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂ szU szM)
    {Lesson : Type} {t : layer.Told L Lesson} {rx : layer.Learns U Lesson}
    {s : layer.Chain L U Rq' Rq N}
    {l₁ h₁ l₂ h₂} (rel₁ : Rel₁ s.lower l₁ h₁) (rel₂ : Rel₂ s.upper l₂ h₂) :
    ∃ w : U64, (chainT up lo t rx).LayerInst.wake s = ok w ∧
      (r₁.Recoverable l₁ (r₁.latest l₁) → ∀ t, ¬ r₁.Recoverable l₁ t → w.val ≠ U64.max ∧ w.val < t) ∧
      (r₂.Recoverable l₂ (r₂.latest l₂) → ∀ t, ¬ r₂.Recoverable l₂ t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w₁, e₁, hw₁⟩ := m₁.wake rel₁
  obtain ⟨w₂, e₂, hw₂⟩ := m₂.wake rel₂
  have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
  have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
  by_cases c : w₁.val < w₂.val
  · refine ⟨w₁, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c], hw₁, ?_⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₂ hr t hnr
    exact ⟨by omega, by omega⟩
  · refine ⟨w₂, by simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, e₁, e₂, c], ?_, hw₂⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₁ hr t hnr
    exact ⟨by omega, by omega⟩

/-- A pair's `wake` is the minimum of its two layers' wakes, so it wakes
strictly before every unrecoverable deadline of EITHER layer's RFC spec. -/
theorem pair_wake_deadlines
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM)
    {s : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂}
    {l₃ h₃ l₄ h₄} (rel₃ : Rel₃ s.first l₃ h₃) (rel₄ : Rel₄ s.second l₄ h₄) :
    ∃ w : U64, (pairT num lb la).LayerInst.wake s = ok w ∧
      (r₃.Recoverable l₃ (r₃.latest l₃) → ∀ t, ¬ r₃.Recoverable l₃ t → w.val ≠ U64.max ∧ w.val < t) ∧
      (r₄.Recoverable l₄ (r₄.latest l₄) → ∀ t, ¬ r₄.Recoverable l₄ t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨w₁, e₁, hw₁⟩ := m₃.wake rel₃
  obtain ⟨w₂, e₂, hw₂⟩ := m₄.wake rel₄
  have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
  have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
  by_cases c : w₁.val < w₂.val
  · refine ⟨w₁, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c], hw₁, ?_⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₂ hr t hnr
    exact ⟨by omega, by omega⟩
  · refine ⟨w₂, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c], ?_, hw₂⟩
    intro hr t hnr
    obtain ⟨hne, hlt⟩ := hw₁ hr t hnr
    exact ⟨by omega, by omega⟩

/-- A quiet pair (`prepare = none`, `wake = U64.max`, `pull = .Nothing`)
finishes BOTH layers' RFC logs (whenever each is recoverable). -/
theorem pair_quiet_finished
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM)
    {s s' s'' : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂}
    {now w : U64} {l₃ h₃ l₄ h₄} (rel₃ : Rel₃ s.first l₃ h₃) (rel₄ : Rel₄ s.second l₄ h₄)
    (hprep : (pairT num lb la).LayerInst.prepare s now = ok (none, s'))
    (hwake : (pairT num lb la).LayerInst.wake s' = ok w) (hmax : w.val = U64.max)
    (hpull : (pairT num lb la).pull s' now = ok (.Nothing, s'')) :
    ∃ es₃ es₄, Rel₃ s'.first (l₃ ++ es₃) h₃ ∧ Rel₄ s'.second (l₄ ++ es₄) h₄ ∧
      (r₃.Recoverable (l₃ ++ es₃) (r₃.latest (l₃ ++ es₃)) → r₃.Finished (l₃ ++ es₃)) ∧
      (r₄.Recoverable (l₄ ++ es₄) (r₄.latest (l₄ ++ es₄)) → r₄.Finished (l₄ ++ es₄)) := by
  obtain ⟨o₃, s₃', es₃, ep₃, r₃', -, -, hn₃⟩ := m₃.prepare now rel₃
  obtain ⟨o₄, s₄', es₄, ep₄, r₄', -, -, hn₄⟩ := m₄.prepare now rel₄
  have hparts : o₃ = none ∧ o₄ = none ∧ s'.first = s₃' ∧ s'.second = s₄' := by
    cases ht : s.turn <;>
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare,
        ht, ep₃, ep₄] at hprep
    · cases o₃ with
      | some _ => simp at hprep
      | none =>
        cases o₄ with
        | some _ => simp at hprep
        | none => simp at hprep; obtain ⟨rfl⟩ := hprep; exact ⟨rfl, rfl, rfl, rfl⟩
    · cases o₄ with
      | some _ => simp at hprep
      | none =>
        cases o₃ with
        | some _ => simp at hprep
        | none => simp at hprep; obtain ⟨rfl⟩ := hprep; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, hf, hs⟩ := hparts
  obtain ⟨w₃, ew₃, -⟩ := m₃.wake r₃'
  obtain ⟨w₄, ew₄, -⟩ := m₄.wake r₄'
  have hwboth : w₃.val = U64.max ∧ w₄.val = U64.max := by
    have hb₃ : w₃.val ≤ U64.max := by have := w₃.hmax; simp [U64.max, U64.numBits] at *; omega
    have hb₄ : w₄.val ≤ U64.max := by have := w₄.hmax; simp [U64.max, U64.numBits] at *; omega
    simp only [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
      hf, hs, ew₃, ew₄] at hwake
    by_cases c : w₃.val < w₄.val
    · simp [c] at hwake; subst hwake; omega
    · simp [c] at hwake; subst hwake; omega
  obtain ⟨p₃, t₃, -, epu₃, -⟩ := m₃.pull now r₃'
  obtain ⟨p₄, t₄, -, epu₄, -⟩ := m₄.pull now r₄'
  have hpboth : p₃ = .Nothing ∧ p₄ = .Nothing := by
    simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull,
      hf, hs, epu₃] at hpull
    cases p₃ with
    | Up _ => simp at hpull
    | Taken => simp at hpull
    | Nothing =>
      simp only [epu₄] at hpull
      cases p₄ with
      | Up _ => simp at hpull
      | Taken => simp at hpull
      | Nothing => exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hpboth
  refine ⟨es₃, es₄, hf ▸ r₃', hs ▸ r₄', ?_, ?_⟩
  · exact ((hn₃ rfl).2 ⟨t₃, epu₃⟩).2 w₃ ew₃ hwboth.1
  · exact ((hn₄ rfl).2 ⟨t₄, epu₄⟩).2 w₄ ew₄ hwboth.2

/-- A pair preserves well-founded `pull = .Taken` progress from its two layers,
directly from `MeetsRfc.progress` with no extra hypotheses. -/
theorem pair_pull_progress
    {la : layer.Takes A₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA}
    {lb : layer.Takes B₀ Ab Ab₂ Rf' Ur₂ Rq₂ Rq N KB}
    {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄} {num : layer.Routed Ab}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq Rf')}
    {b₃ b₄ : Nat} {backT : Rf' → Ab → Prop} {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab Ab₁ Rq₁ Ur₁ Rq Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab Ab₂ Rq₂ Ur₂ Rq Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {szM : Rq → Nat → Prop}
    (m₃ : MeetsRfc la a₃ r₃ rd₃ b₃ backT u₃ Rel₃ sz₃ szM)
    (m₄ : MeetsRfc lb a₄ r₄ rd₄ b₄ backT u₄ Rel₄ sz₄ szM) :
    ∃ rank : layer.Pair A₀ B₀ Ab Ab₁ Rf' Ur₁ Rq₁ Rq N KA Ab₂ Ur₂ Rq₂ Rq N KB Rq₂ → Nat,
      ∀ {s s'} (now : U64) {l₃ h₃ l₄ h₄}, Rel₃ s.first l₃ h₃ → Rel₄ s.second l₄ h₄ →
        (pairT num lb la).pull s now = ok (.Taken, s') → rank s' < rank s := by
  obtain ⟨rk₃, -, hrk₃_t, hrk₃_n, -, -, -, -⟩ := m₃.progress
  obtain ⟨rk₄, -, hrk₄_t, -, -, -, -, -⟩ := m₄.progress
  refine ⟨fun s => rk₃ s.first + rk₄ s.second, fun {s s'} now {l₃ h₃ l₄ h₄} rel₃ rel₄ ep => ?_⟩
  obtain ⟨p₃, t₃, -, ep₃, -⟩ := m₃.pull now rel₃
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull,
    ep₃] at ep
  cases p₃ with
  | Up _ => simp at ep
  | Taken =>
    simp at ep; subst ep
    have hlt := hrk₃_t now t₃ rel₃ ep₃
    dsimp only; omega
  | Nothing =>
    obtain ⟨p₄, t₄, -, ep₄, -⟩ := m₄.pull now rel₄
    simp only [ep₄] at ep
    cases p₄ with
    | Up _ => simp at ep
    | Taken =>
      simp at ep; subst ep
      have hle := hrk₃_n now t₃ rel₃ ep₃
      have hlt := hrk₄_t now t₄ rel₄ ep₄
      dsimp only; omega
    | Nothing => simp at ep

/-- A quiescent chain whose combined `prepare` returns `none`, whose combined
`wake` is `U64.max`, and whose combined `pull` returns `.Nothing` finishes
BOTH layers' RFC logs (whenever each is recoverable), provided `prepare_through`
did not just drop an unsendable upper unit via `Sending::Never` without
re-polling `upper` (a known single-step limitation of `base/core/src/layer.rs:461-464`).
Both `lower.prepare = none` and the `Sending::Later` branch are handled
automatically without extra hypotheses. -/
theorem chain_quiet_finished {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {api₁ : Api L Q A} {api₂ : Api U Q' A'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A' N) (Asked Rq' Ur' Q') (Item Rq Ur)}
    {b₁ b₂ : Nat} {back : Rf → Bl → Prop} {backM : Ur → Ab → Prop} {backU : Ur' → Ab' → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : U → List E₂ → List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N) → Prop}
    {szU : Rq' → Nat → Prop} {szM : Rq → Nat → Prop} {szD : Rd → Nat → Prop}
    (m₁ : MeetsRfc lo api₁ r₁ rd₁ b₁ back backM Rel₁ szM szD)
    (m₂ : MeetsRfc up api₂ r₂ rd₂ b₂ backM backU Rel₂ szU szM)
    (retries : JoinCalls lo.LayerInst up.LayerInst (fun s h => ∃ l, Rel₂ s l h))
    (res : JoinResolution lo up (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (hread : ∀ l q o l', lo.LayerInst.resolving_v6 l q = ok (o, l') → l' = l)
    {Lesson : Type} {t : layer.Told L Lesson} {rx : layer.Learns U Lesson}
    {s s' s'' : layer.Chain L U Rq' Rq N}
    {now w : U64} {l₁ h₁ l₂ h₂}
    (rel₁ : Rel₁ s.lower l₁ h₁) (rel₂ : Rel₂ s.upper l₂ h₂)
    (hprep : (chainT up lo t rx).LayerInst.prepare s now = ok (none, s'))
    (hwake : (chainT up lo t rx).LayerInst.wake s' = ok w) (hmax : w.val = U64.max)
    (hpull : (chainT up lo t rx).pull s' now = ok (.Nothing, s''))
    (hnoNever : ∀ s₁ unit s₂, lo.LayerInst.prepare s.lower now = ok (none, s₁) →
      up.LayerInst.prepare s.upper now = ok (some unit, s₂) →
      ∀ f prepared, lo.LayerInst.header s₁ unit.requested ≠ ok (.Never f, prepared)) :
    ∃ es₁ es₂, Rel₁ s'.lower (l₁ ++ es₁) h₁ ∧ Rel₂ s'.upper (l₂ ++ es₂) h₂ ∧
      (r₁.Recoverable (l₁ ++ es₁) (r₁.latest (l₁ ++ es₁)) → r₁.Finished (l₁ ++ es₁)) ∧
      (r₂.Recoverable (l₂ ++ es₂) (r₂.latest (l₂ ++ es₂)) → r₂.Finished (l₂ ++ es₂)) := by
  obtain ⟨o₁, t₁, es₁, ep₁, r₁', -, -, hn₁⟩ := m₁.prepare now rel₁
  have prepared := hprep
  simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare, layer.prepare_through, ep₁] at hprep
  cases o₁ with
  | some own => simp at hprep
  | none =>
    obtain ⟨o₂, t₂, es₂, ep₂, r₂', -, hs₂, hn₂⟩ := m₂.prepare now rel₂
    simp [ep₂] at hprep
    cases o₂ with
    | some unit =>
      obtain ⟨-, hszU, -, -, -, t₂d, es₂d, ed₂, r₂d, -, -⟩ := hs₂ unit rfl
      obtain ⟨so, prepared₁, ehd, r₁p, _, -, hlater, -⟩ := m₁.header unit.requested r₁'
      cases so with
      | Now outer =>
        simp [ehd] at hprep
        cases hadd : outer.len + unit.len with
        | ret en => simp [hadd] at hprep; split at hprep <;> simp at hprep
        | vis _ _ => simp [hadd] at hprep
        | div => simp [hadd] at hprep
      | Never f => exact absurd ehd (hnoNever t₁ unit t₂ ep₁ ep₂ f prepared₁)
      | Later =>
        obtain ⟨t₁w, esw, ewant, r₁w, -, -⟩ := m₁.want now unit.requested r₁p
        obtain ⟨o, l₂', eres, -⟩ := res.resolving unit.requested ⟨_, r₁w⟩
        obtain rfl : t₁w = l₂' := (hread _ _ _ _ eres).symm
        obtain ⟨uw, u₂, hsw, hg, hh, hi⟩ : ∃ uw u₂, (match o with
            | none => ok t₂
            | some tk => up.LayerInst.waiting_for_v6 t₂ tk) = ok uw ∧
            up.LayerInst.deferred uw now = ok u₂ ∧ ∃ hh, ∃ l, Rel₂ u₂ l hh := by
          cases o with
          | none => exact ⟨t₂, t₂d, rfl, ed₂, _, _, r₂d.1⟩
          | some tk =>
            obtain ⟨w, d, ew, ed, idd⟩ := res.waiting unit.requested tk ⟨_, r₁w⟩ eres ed₂ ⟨_, r₂d.1⟩ ⟨_, rel₂⟩ ep₂ ⟨_, r₂'⟩
            exact ⟨w, d, ew, ed, _, idd⟩
        obtain ⟨o₁', t₁', es₁', ep₁', r₁'', -, -, -⟩ := m₁.prepare now r₁w
        obtain ⟨w₀, we₀, -⟩ := m₁.wake r₁w
        obtain ⟨_, er⟩ := retries.want ewant we₀
        obtain ⟨w₃, we₃, -⟩ := m₁.wake r₁''
        have ready : ∃ p, layer.prepare_lower lo.LayerInst t₁w s.pending now =
            ok (o₁',t₁',p) := by
          cases o₁' with
          | none => exact ⟨.Nothing,by simp [layer.prepare_lower,ep₁']⟩
          | some x => exact ⟨.Lower,by simp [layer.prepare_lower,ep₁']⟩
        obtain ⟨p,prep⟩ := ready
        obtain ⟨v,run,log,j⟩ := retries.later ep₁ ep₂ ehd er hsw eres prep we₃ hg hi
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.prepare,run] at prepared
        obtain ⟨rfl,rfl⟩ := prepared
        have hbusy := (hlater rfl now t₁w ewant (Or.inl ⟨s.lower, ep₁⟩)).2 t₁' ep₁'
        obtain ⟨w₁, ew₁, hne⟩ := hbusy
        obtain ⟨w₂, ew₂, -⟩ := m₂.wake j
        have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
        have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, ew₁, ew₂] at hwake
        by_cases c : w₁.val < w₂.val
        · simp [c] at hwake; subst hwake; exact absurd hmax hne
        · simp [c] at hwake; subst hwake; omega
    | none =>
      simp at hprep
      obtain ⟨-, rfl⟩ := hprep
      obtain ⟨w₁, ew₁, -⟩ := m₁.wake r₁'
      obtain ⟨w₂, ew₂, -⟩ := m₂.wake r₂'
      have hwboth : w₁.val = U64.max ∧ w₂.val = U64.max := by
        have hb₁ : w₁.val ≤ U64.max := by have := w₁.hmax; simp [U64.max, U64.numBits] at *; omega
        have hb₂ : w₂.val ≤ U64.max := by have := w₂.hmax; simp [U64.max, U64.numBits] at *; omega
        simp [layer.Chain.Insts.Fictionet_coreLayerLayer.wake, ew₁, ew₂] at hwake
        by_cases c : w₁.val < w₂.val
        · simp [c] at hwake; subst hwake; omega
        · simp [c] at hwake; subst hwake; omega
      obtain ⟨p₁, u₁, -, epu₁, -⟩ := m₁.pull now r₁'
      obtain ⟨p₂, u₂, -, epu₂, -⟩ := m₂.pull now r₂'
      have hpboth : p₁ = .Nothing ∧ p₂ = .Nothing := by
        simp [layer.Chain.Insts.Fictionet_coreLayerTakes.pull, layer.pull_through, epu₁] at hpull
        cases p₁ with
        | Up x =>
          obtain ⟨a₂, s₂', ea₂, hb₂, h2⟩ := m₂.lawful.arrive now trivial x trivial ⟨_, r₂'⟩
          simp [layer.pulled_up, ea₂] at hpull
          cases a₂ with
          | Done =>
            cases et : layer.teach rx t u₁ s₂' now <;> simp [et] at hpull
            rename_i pair
            cases pair
            simp at hpull
          | Up _ =>
            cases et : layer.teach rx t u₁ s₂' now <;> simp [et] at hpull
            rename_i pair
            cases pair
            simp at hpull
          | Held =>
            rcases h2 with ⟨_, _, hk₂⟩ | ⟨c, _⟩
            · obtain ⟨s₂'', er₂, -⟩ := (hk₂ rfl).drop
              cases et : layer.teach rx t u₁ s₂'' now <;> simp [er₂, et] at hpull
              rename_i pair
              cases pair
              simp at hpull
            · cases c
          | Refused why =>
            obtain ⟨u₁', er₁, -⟩ := m₁.answers.pulled now trivial x why ⟨_, r₁'⟩ epu₁ hb₂
            cases et : layer.teach rx t u₁' s₂' now <;> simp [er₁, et] at hpull
            rename_i pair
            cases pair
            simp at hpull
        | Taken =>
          cases read : lo.LayerInst.take_failed_v6 u₁ <;> simp [read] at hpull
          rename_i result
          obtain ⟨notice, _⟩ := result
          cases notice with
          | none =>
            obtain ⟨_, eu, -⟩ := m₂.lawful.unblocked ⟨_, r₂'⟩
            simp [eu] at hpull
          | some token =>
            cases report : up.LayerInst.failed_v6 t₂ now token <;> simp [report] at hpull
            rename_i upperWaiting
            cases unblocked : up.LayerInst.unblocked upperWaiting <;> simp [unblocked] at hpull
        | Nothing =>
          simp [epu₂] at hpull
          cases p₂ with
          | Up _ => simp at hpull
          | Taken => simp at hpull
          | Nothing => exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := hpboth
      exact ⟨es₁, es₂, r₁', r₂', ((hn₁ rfl).2 ⟨u₁, epu₁⟩).2 w₁ ew₁ hwboth.1,
        ((hn₂ rfl).2 ⟨u₂, epu₂⟩).2 w₂ ew₂ hwboth.2⟩

end Whole

#print axioms MeetsRfc.lawful
#print axioms ChainInv.handsOff
#print axioms stack_reach_joined_ev
#print axioms iface_reach_joined_ev
#print axioms MeetsRfc.answers
#print axioms chain_lawful
#print axioms chain_answers
#print axioms pair_lawful
#print axioms pair_answers
#print axioms Merge.arrivals_first
#print axioms Merge.arrivals_second
#print axioms Lawful.oneCall
#print axioms Lawful.reach
#print axioms Joined.rfc
#print axioms chain_reach_joined
#print axioms chain_pair_reach_joined
#print axioms stack_reach_joined
#print axioms iface_reach_joined
#print axioms chain_wake_deadlines
#print axioms pair_wake_deadlines
#print axioms pair_quiet_finished
#print axioms pair_pull_progress
#print axioms chain_quiet_finished

end Calls
end Machines
