module
public import LayerRfc.Form
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## What `Kept` says of one call -/

section Step

variable {E B U W D Bl Ab Rq Rd Rf Ur Q A N : Type} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}

/-- What crossed handed over what a log the RFC allows shows each side
(`Rfc.Gave`): `Kept` is `Layer.MeetsRfc`'s `given`, with the order fixed. -/
theorem Kept.gave {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (k : Kept r rd l h) :
    r.Gave rd l (ups h) (downs h) :=
  ⟨r.madeUp l, r.madeDown l, k.up, k.down,
    Rfc.Shows.inOrder k.allowed (List.prefix_refl _) (List.prefix_refl _)⟩

theorem forall₂_append_cancel {α β : Type} {R : α → β → Prop} {a a' : List α} {b b' : List β}
    (h : List.Forall₂ R (a ++ a') (b ++ b')) (h₀ : List.Forall₂ R a b) : List.Forall₂ R a' b' := by
  induction h₀ with
  | nil => simpa using h
  | cons _ _ ih =>
    simp only [List.cons_append] at h
    cases h with
    | cons _ rest => exact ih rest

/-- `Kept` before and after a call: the call's events `es` took exactly
the call's inputs `xs`, read, and made exactly its outputs. -/
theorem Kept.step {l es : List E} {h xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (k : Kept r rd l h)
    (k' : Kept r rd (l ++ es) (h ++ xs)) :
    es.flatMap r.below = tookBelow rd h xs ∧ es.flatMap r.above = tookAbove rd h xs ∧
      List.Forall₂ rd.up (ups xs) (es.flatMap r.up) ∧
      List.Forall₂ rd.down (downs xs) (es.flatMap r.down) := by
  have b' := k'.below
  have a' := k'.above
  rw [List.flatMap_append, k.below, tookBelow_append] at b'
  rw [List.flatMap_append, k.above, tookAbove_append] at a'
  refine ⟨by simpa using b', by simpa using a', ?_, ?_⟩
  · have u := k'.up
    simp only [ups_append, Rfc.madeUp, List.flatMap_append] at u
    exact forall₂_append_cancel u k.up
  · have d := k'.down
    simp only [downs_append, Rfc.madeDown, List.flatMap_append] at d
    exact forall₂_append_cancel d k.down

end Step

/-! ## Every state a run reaches -/

section Reach

variable {S Bl Ab Rq Rd Rf Ur Q A N K : Type}

/-- The states the calls a stack makes bring a layer to, from `s₀`: an
arrival; an arrival handed up and refused above by a refusal that holds the
record handed up, as `arrive_through` does; a call of the API; `want`;
`prepare`, alone or followed by `emit` on a buffer of the length it
answered; `wrap` on a buffer that holds the header `header` answered. -/
inductive Reach (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A)
    (backUp : Ur → Ab → Prop) (s₀ : S) (sized : Rq → Nat → Prop := fun _ _ => True) : S → Prop
  | start : Reach m api backUp s₀ sized s₀
  | arrive {s s' : S} {now : U64} {b : Bl} {a : layer.Arrival Ab Rf} :
      Reach m api backUp s₀ sized s → m.arrive s now b = ok (a, s') → a ≠ .Held →
      Reach m api backUp s₀ sized s'
  | refused {s s' s'' : S} {now : U64} {b : Bl} {x : Ab} {why : Ur} :
      Reach m api backUp s₀ sized s → m.arrive s now b = ok (.Up x, s') → backUp why x →
      m.refused s' now why = ok s'' → Reach m api backUp s₀ sized s''
  | release {s s' s'' : S} {now : U64} {b : Bl} :
      Reach m api backUp s₀ sized s → m.arrive s now b = ok (.Held, s') →
      m.HoldsInst.release s' now none = ok s'' → Reach m api backUp s₀ sized s''
  | heldRefused {s s' s'' : S} {now : U64} {b : Bl} {x : Ab} {why : Ur} {k : K} :
      Reach m api backUp s₀ sized s → m.arrive s now b = ok (.Held, s') → m.held s' = ok (some x) →
      backUp why x → m.held_refused s' why = ok k →
      m.HoldsInst.release s' now (some k) = ok s'' → Reach m api backUp s₀ sized s''
  | call {s s' : S} {now : U64} {q : Q} {x : A} :
      Reach m api backUp s₀ sized s → api.admits s q → api.call s now q = ok (x, s') →
      Reach m api backUp s₀ sized s'
  | pull {s s' : S} {now : U64} {p : layer.Pulled Ab} :
      Reach m api backUp s₀ sized s → m.pull s now = ok (p, s') → Reach m api backUp s₀ sized s'
  | pulledRefused {s s' s'' : S} {now : U64} {x : Ab} {why : Ur} :
      Reach m api backUp s₀ sized s → m.pull s now = ok (.Up x, s') → backUp why x →
      m.refused s' now why = ok s'' → Reach m api backUp s₀ sized s''
  | want {s s' : S} {now : U64} {rq : Rq} :
      Reach m api backUp s₀ sized s → m.LayerInst.want s now rq = ok s' → Reach m api backUp s₀ sized s'
  | prepare {s s' : S} {now : U64} {o : Option (layer.Header Rd)} :
      Reach m api backUp s₀ sized s → m.LayerInst.prepare s now = ok (o, s') →
      Reach m api backUp s₀ sized s'
  | emit {s s' s'' : S} {now : U64} {hd : layer.Header Rd} {out out' : Slice U8} :
      Reach m api backUp s₀ sized s → m.LayerInst.prepare s now = ok (some hd, s') →
      out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
      Reach m api backUp s₀ sized s''
  | unsent {s s' s'' : S} {now : U64} {hd : layer.Header Rd} {f : N} :
      Reach m api backUp s₀ sized s → m.LayerInst.prepare s now = ok (some hd, s') →
      m.LayerInst.unsent s' now f = ok s'' → Reach m api backUp s₀ sized s''
  | deferred {s s' s'' : S} {now : U64} {hd : layer.Header Rd} :
      Reach m api backUp s₀ sized s → m.LayerInst.prepare s now = ok (some hd, s') →
      m.LayerInst.deferred s' now = ok s'' → Reach m api backUp s₀ sized s''
  | wrap {s prepared s' : S} {now : U64} {rq : Rq} {hd : layer.Header Rd} {out out' : Slice U8} :
      Reach m api backUp s₀ sized s → m.LayerInst.header s rq = ok (.Now hd, prepared) →
      hd.len.val ≤ out.length → sized rq (out.length - hd.len.val) →
      m.LayerInst.wrap prepared now rq out = ok (s', out') →
      Reach m api backUp s₀ sized s'

/-- What a call does about deferrals: nothing (`plain`); calls `prepare`,
inside which a join may defer one of its parts' outputs (`prepares`); or is
the `deferred` call after a `prepare` (`defers`). -/
inductive CallKind where
  | plain
  | prepares
  | defers

/-- One call the stack makes on a layer at `now`, from `s` to `s'`: one of
the steps of `Reach`, alone, with its time and its kind. -/
inductive OneCall (m : layer.Takes S Bl Ab Rf Ur Rq Rd N K) (api : Api S Q A)
    (backUp : Ur → Ab → Prop) (sized : Rq → Nat → Prop) (now : U64) : S → S → CallKind → Prop
  | arrive {s s' : S} {b : Bl} {a : layer.Arrival Ab Rf} :
      m.arrive s now b = ok (a, s') → a ≠ .Held → OneCall m api backUp sized now s s' .plain
  | refused {s s' s'' : S} {b : Bl} {x : Ab} {why : Ur} :
      m.arrive s now b = ok (.Up x, s') → backUp why x → m.refused s' now why = ok s'' →
      OneCall m api backUp sized now s s'' .plain
  | release {s s' s'' : S} {b : Bl} :
      m.arrive s now b = ok (.Held, s') → m.HoldsInst.release s' now none = ok s'' →
      OneCall m api backUp sized now s s'' .plain
  | heldRefused {s s' s'' : S} {b : Bl} {x : Ab} {why : Ur} {k : K} :
      m.arrive s now b = ok (.Held, s') → m.held s' = ok (some x) → backUp why x →
      m.held_refused s' why = ok k → m.HoldsInst.release s' now (some k) = ok s'' →
      OneCall m api backUp sized now s s'' .plain
  | call {s s' : S} {q : Q} {x : A} :
      api.admits s q → api.call s now q = ok (x, s') → OneCall m api backUp sized now s s' .plain
  | pull {s s' : S} {p : layer.Pulled Ab} :
      m.pull s now = ok (p, s') → OneCall m api backUp sized now s s' .plain
  | pulledRefused {s s' s'' : S} {x : Ab} {why : Ur} :
      m.pull s now = ok (.Up x, s') → backUp why x → m.refused s' now why = ok s'' →
      OneCall m api backUp sized now s s'' .plain
  | want {s s' : S} {rq : Rq} :
      m.LayerInst.want s now rq = ok s' → OneCall m api backUp sized now s s' .plain
  | prepare {s s' : S} {o : Option (layer.Header Rd)} :
      m.LayerInst.prepare s now = ok (o, s') → OneCall m api backUp sized now s s' .prepares
  | emit {s s' s'' : S} {hd : layer.Header Rd} {out out' : Slice U8} :
      m.LayerInst.prepare s now = ok (some hd, s') → out.length = hd.len.val →
      m.LayerInst.emit s' now out = ok (s'', out') → OneCall m api backUp sized now s s'' .prepares
  | unsent {s s' s'' : S} {hd : layer.Header Rd} {f : N} :
      m.LayerInst.prepare s now = ok (some hd, s') → m.LayerInst.unsent s' now f = ok s'' →
      OneCall m api backUp sized now s s'' .prepares
  | deferred {s s' s'' : S} {hd : layer.Header Rd} :
      m.LayerInst.prepare s now = ok (some hd, s') → m.LayerInst.deferred s' now = ok s'' →
      OneCall m api backUp sized now s s'' .defers
  | wrap {s prepared s' : S} {rq : Rq} {hd : layer.Header Rd} {out out' : Slice U8} :
      m.LayerInst.header s rq = ok (.Now hd, prepared) → hd.len.val ≤ out.length →
      sized rq (out.length - hd.len.val) → m.LayerInst.wrap prepared now rq out = ok (s', out') →
      OneCall m api backUp sized now s s' .plain

/-- A property every call keeps holds in every state the calls reach: each
step of `Reach` is one call at its time. -/
theorem Reach.oneCall {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {backUp : Ur → Ab → Prop} {sized : Rq → Nat → Prop} {s₀ s : S} {P : S → Prop}
    (run : Reach m api backUp s₀ sized s) (start : P s₀)
    (step : ∀ {t t' : S} (now : U64) (k : CallKind), P t → OneCall m api backUp sized now t t' k → P t') :
    P s := by
  induction run with
  | start => exact start
  | arrive _ e hne ih => exact step _ _ ih (.arrive e hne)
  | refused _ ea hb er ih => exact step _ _ ih (.refused ea hb er)
  | release _ ea er ih => exact step _ _ ih (.release ea er)
  | heldRefused _ ea eh hb ek er ih => exact step _ _ ih (.heldRefused ea eh hb ek er)
  | call _ ha e ih => exact step _ _ ih (.call ha e)
  | pull _ e ih => exact step _ _ ih (.pull e)
  | pulledRefused _ ep hb er ih => exact step _ _ ih (.pulledRefused ep hb er)
  | want _ e ih => exact step _ _ ih (.want e)
  | prepare _ e ih => exact step _ _ ih (.prepare e)
  | emit _ ep hl ee ih => exact step _ _ ih (.emit ep hl ee)
  | unsent _ ep eu ih => exact step _ _ ih (.unsent ep eu)
  | deferred _ ep ed ih => exact step _ _ ih (.deferred ep ed)
  | wrap _ eh hl hsz ew ih => exact step _ _ ih (.wrap eh hl hsz ew)

variable {E B U W D : Type} {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
  {r : Rfc E B U W D} {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
  {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
  {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}

/-- Every state the calls bring a layer to, from a state that meets the
RFC spec, meets it, with the log and what crossed grown. -/
theorem MeetsRfc.reach (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown) {s₀ s : S}
    (run : Reach m api backUp s₀ sized s) {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (rel : Rel s₀ l h) : ∃ l' h', Rel s l' h' ∧ l <+: l' ∧ h <+: h' := by
  induction run with
  | start => exact ⟨l, h, rel, List.prefix_refl _, List.prefix_refl _⟩
  | arrive _ e hne ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', e', -, k⟩ := hm.arrive _ _ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases k with ⟨es, r', -⟩ | ⟨-, -, -, es, r', -⟩
    · exact ⟨_, _, r' hne, pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
    · exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
  | refused _ ea hb er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', e', -, k⟩ := hm.arrive _ _ r₁
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases k with ⟨es, -, -, -, -, k⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er', r'', -⟩ := k _ rfl _ hb
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, _, r'', pl.trans ?_, ph.trans ?_⟩
      · rw [List.append_assoc]; exact List.prefix_append _ _
      · rw [List.append_assoc]; exact List.prefix_append _ _
    · cases c
  | release _ ea er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', e', -, k⟩ := hm.arrive _ _ r₁
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases k with ⟨es, -, -, -, k, -⟩ | ⟨c, -⟩
    · obtain ⟨s'', es', er', r'', -⟩ := (k rfl).drop
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, _, r'', pl.trans ?_, ph.trans ?_⟩
      · rw [List.append_assoc]; exact List.prefix_append _ _
      · rw [List.append_assoc]; exact List.prefix_append _ _
    · cases c
  | heldRefused _ ea eh hb ek er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨a, s', e', -, k⟩ := hm.arrive _ _ r₁
    rw [ea] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rcases k with ⟨es, -, -, -, k, -⟩ | ⟨c, -⟩
    · obtain ⟨o, eo, ko⟩ := (k rfl).held
      rw [eh] at eo
      simp only [ok.injEq] at eo
      subst eo
      obtain ⟨-, kr⟩ := ko _ rfl
      obtain ⟨k', ek', s'', es', er', r'', -⟩ := kr _ hb
      rw [ek] at ek'
      simp only [ok.injEq] at ek'
      subst ek'
      rw [er] at er'
      simp only [ok.injEq] at er'
      subst er'
      refine ⟨_, _, r'', pl.trans ?_, ph.trans ?_⟩
      · rw [List.append_assoc]; exact List.prefix_append _ _
      · simp only [List.append_assoc]; exact List.prefix_append _ _
    · cases c
  | call _ ha e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨x, s', es, e', r', -⟩ := hm.call _ _ ha r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
  | pull _ e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨p, s', es, e', r', -⟩ := hm.pull _ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩
  | pulledRefused _ ep hb er ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨p, s', es, e', -, -, -, k⟩ := hm.pull _ r₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨s'', es', er', r'', -⟩ := k _ rfl _ hb
    rw [er] at er'
    simp only [ok.injEq] at er'
    subst er'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
  | want _ e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨s', es, e', r', -⟩ := hm.want _ _ r₁
    rw [e] at e'
    simp only [ok.injEq] at e'
    subst e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph⟩
  | prepare _ e ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, s', es, e', r', -⟩ := hm.prepare _ r₁
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph⟩
  | emit _ ep hl ee ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, s', es, e', -, -, k, -⟩ := hm.prepare _ r₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, k, -⟩ := k _ rfl
    obtain ⟨s'', out', es', ee', -, r'', -⟩ := k _ hl
    rw [ee] at ee'
    simp only [ok.injEq, Prod.mk.injEq] at ee'
    obtain ⟨rfl, rfl⟩ := ee'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
  | unsent _ ep eu ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, s', es, e', -, -, k, -⟩ := hm.prepare _ r₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, -, k, -⟩ := k _ rfl
    obtain ⟨s'', es', eu', r'', -⟩ := k _
    rw [eu] at eu'
    simp only [ok.injEq] at eu'
    subst eu'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
  | deferred _ ep ed ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, s', es, e', -, -, k, -⟩ := hm.prepare _ r₁
    rw [ep] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    obtain ⟨-, -, -, -, -, k⟩ := k _ rfl
    obtain ⟨s'', es', ed', ⟨r'', -⟩, -⟩ := k
    rw [ed] at ed'
    simp only [ok.injEq] at ed'
    subst ed'
    refine ⟨_, _, r'', pl.trans ?_, ph.trans (List.prefix_append _ _)⟩
    rw [List.append_assoc]; exact List.prefix_append _ _
  | wrap _ eh hl hsz ew ih =>
    obtain ⟨l₁, h₁, r₁, pl, ph⟩ := ih
    obtain ⟨o, prepared, eh', _, _, k, -⟩ := hm.header _ r₁
    rw [eh] at eh'
    simp only [ok.injEq, Prod.mk.injEq] at eh'
    obtain ⟨rfl, rfl⟩ := eh'
    obtain ⟨-, -, k, -⟩ := k _ rfl
    obtain ⟨s', out', es, ew', -, -, -, r', -⟩ := k _ _ hl hsz
    rw [ew] at ew'
    simp only [ok.injEq, Prod.mk.injEq] at ew'
    obtain ⟨rfl, rfl⟩ := ew'
    exact ⟨_, _, r', pl.trans (List.prefix_append _ _), ph.trans (List.prefix_append _ _)⟩

/-- Every state the calls bring a layer to, from what its constructor builds
for a valid configuration, has an RFC log the RFC allows, whose events took
exactly what crossed, read, and made exactly what was handed over: a
statement in the RFC spec's own items. -/
theorem RefinesRfc.reach {Cfg : Type} {new : Cfg → Result (Option S)} {r : Cfg → Rfc E B U W D}
    {Valid : Cfg → Prop} (hr : RefinesRfc new m api r rd bound back backUp Valid sized sizedDown)
    {cfg : Cfg} (valid : Valid cfg) : ∃ s₀, new cfg = ok (some s₀) ∧
      ∀ s, Reach m api backUp s₀ sized s →
      ∃ (l : List E) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)), Kept (r cfg) rd l h := by
  obtain ⟨Rel, meets, starts⟩ := hr
  obtain ⟨result, e, start⟩ := starts cfg
  cases result with
  | none => exact absurd valid start
  | some s₀ =>
    refine ⟨s₀, e, fun s run => ?_⟩
    obtain ⟨l, h, rel, -, -⟩ := (meets cfg).reach run start
    exact ⟨l, h, (meets cfg).kept rel⟩

end Reach

/-! ## Time -/

section Time

variable {E B U W D : Type} {r : Rfc E B U W D}

theorem latest_append (l es : List E) : r.latest (l ++ es) = max (r.latest l) (r.latest es) := by
  induction l with
  | nil => simp [Rfc.latest]
  | cons e l ih => simp only [List.cons_append, Rfc.latest, ih]; omega

theorem latest_le_of_at {t : Nat} {es : List E} (h : r.At t es) : r.latest es ≤ t ∨ es = [] := by
  induction es with
  | nil => exact Or.inr rfl
  | cons e es ih =>
    left
    have rest : r.At t es := fun e' he' t' ht' => h e' (List.mem_cons_of_mem _ he') t' ht'
    have hd : (r.time e).getD 0 ≤ t := by
      cases ht : r.time e with
      | none => simp
      | some t' => simp [h e List.mem_cons_self t' ht]
    simp only [Rfc.latest]
    rcases ih rest with le | rfl
    · omega
    · simp [Rfc.latest]; omega

/-- Events timed at a call leave the call's clock where it was. -/
theorem clock_append_at {l es : List E} {now : U64} (h : r.At (r.clock l now) es) :
    r.clock (l ++ es) now = r.clock l now := by
  simp only [Rfc.clock, latest_append]
  rcases latest_le_of_at h with le | rfl
  · simp only [Rfc.clock] at le; omega
  · simp [Rfc.latest]

end Time

/-! ## Doing nothing fails -/

section Nothing

variable {S Bl Ab Rq Rd Rf Ur N K : Type}

/-- The layer that does nothing: every call leaves the state as it is,
`arrive` answers `Done`, `header` answers `Later`, `prepare` `none`,
`pull` `Nothing`, `emit` and
`wrap` leave the buffer as it is, and the wake is `wake`. -/
def nothing (S Bl Ab Rf Ur Rq Rd N : Type) (wake : U64) : layer.Takes S Bl Ab Rf Ur Rq Rd N Unit where
  LayerInst := {
    header := fun s _ => ok (.Later, s)
    want := fun s _ _ => ok s
    prepare := fun s _ => ok (none, s)
    emit := fun s _ out => ok (s, out)
    unsent := fun s _ _ => ok s
    deferred := fun s _ => ok s
    unblocked := fun s => ok s
    wrap := fun s _ _ out => ok (s, out)
    wake := fun _ => ok wake
    forward_refusal := fun _ why => ok why
    forward_prepared_refusal := fun _ why _ => ok why
    want_retry := fun s _ _ => ok (none, s)
    resolving_v6 := fun s _ => ok (none, s)
    deferred_for := fun s _ _ => ok s
    waiting_for_v6 := fun s _ => ok s
    take_failed_v6 := fun s => ok (none, s)
    failed_v6 := fun s _ _ => ok s
    lower_progress := fun s => ok s }
  HoldsInst := { release := fun s _ _ => ok s }
  arrive s _ _ := ok (.Done, s)
  refused s _ _ := ok s
  held _ := ok none
  held_refused _ _ := ok ()
  pull s _ := ok (.Nothing, s)

variable {E B U W D Q A : Type}

/-- The layer that does nothing, with the wake never, meets no RFC spec,
with any API, read with any reading, on any relation that relates some
state, with any bound, when the layer above can ask it to send something:
its `header` answers `Later`, and it has no work. -/
theorem nothing_fails [Nonempty Rq] (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) (wake : U64)
    (never : wake.val = U64.max) :
    ¬ MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rq⟩ := ‹Nonempty Rq›
  obtain ⟨o, prepared, e, -, -, -, busy, -⟩ := hm.header rq rel
  simp only [nothing, ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases (busy rfl 0#u64 s rfl (Or.inr ⟨s, rfl⟩)).1 with ⟨w, ew, hw⟩ | ⟨hd, s', ep⟩
  · simp only [nothing, ok.injEq] at ew
    subst ew
    exact hw never
  · simp [nothing] at ep

/-- With any wake, the layer that does nothing meets only an RFC spec under
which every input from below can be taken by allowed events that hand
nothing over, after which the log can still be finished from the next
moment: every arrival is dropped and nothing is owed for it. It owes no
output, so it never has the room exception to leave an arrival untaken. An
RFC spec that requires an answer to some input by the time it arrives is
met by no layer that does nothing. -/
theorem nothing_only_drops (wake : U64) {api : Api S Q A} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {bound : Nat}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    (hm : MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown)
    {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (rel : Rel s l h)
    (now : U64) (b : Bl) :
    ∃ es es', r.Allowed (l ++ es ++ es') ∧
      es.flatMap r.below = [rd.below (downs h) (.record b)] ∧ es.flatMap r.above = [] ∧
      es.flatMap r.up = [] ∧ es.flatMap r.down = [] ∧
      es'.flatMap r.below = [] ∧ es'.flatMap r.above = [] ∧
      es'.flatMap r.up = [] ∧ es'.flatMap r.down = [] ∧
      (r.Recoverable l (r.clock l now) → r.Recoverable (l ++ es ++ es') (r.clock l now + 1)) := by
  obtain ⟨a, s', e, -, k⟩ := hm.arrive now b rel
  simp only [nothing, ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rcases k with ⟨es, r', at', onA, -⟩ | ⟨-, owes, -⟩
  swap
  · rcases owes with ⟨hd, s₁, ep⟩ | ⟨s₁, eu, hd, s₂, ep⟩
    · simp [nothing] at ep
    · simp only [nothing, ok.injEq] at eu
      subst eu
      simp [nothing] at ep
  have r' := r' (by intro c; cases c)
  obtain ⟨o', s'', es', e', r'', -, -, none'⟩ := hm.prepare now r'
  simp only [nothing, ok.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  obtain ⟨onP, -⟩ := none' rfl
  have k := hm.kept rel
  have k' := hm.kept r'
  have k'' := hm.kept r''
  obtain ⟨tb, ta, tu, td⟩ := Kept.step k k'
  obtain ⟨tb', ta', tu', td'⟩ := Kept.step (es := es') (xs := []) k' (by rw [List.append_nil]; exact k'')
  simp only [answer] at tb ta tu td
  simp only [tookBelow, tookAbove, List.append_nil] at tb ta
  refine ⟨es, es', k''.allowed, ?_, ta, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [tookBelow] using tb
  · simpa [ups] using (List.forall₂_nil_left_iff.mp tu)
  · simpa [downs] using (List.forall₂_nil_left_iff.mp td)
  · simpa [tookBelow] using tb'
  · simpa [tookAbove] using ta'
  · simpa [ups] using (List.forall₂_nil_left_iff.mp tu')
  · simpa [downs] using (List.forall₂_nil_left_iff.mp td')
  · intro rec
    have same := clock_append_at at'
    have rec' := onA rec
    rw [← same] at rec' ⊢
    exact onP rec'

/-- A layer that returns `pull = .Taken` without advancing state meets no RFC
spec on any relation that relates some state: `progress` rules out infinite
`.Taken` loops. -/
def takenLoop (S Bl Ab Rf Ur Rq Rd N : Type) (wake : U64) : layer.Takes S Bl Ab Rf Ur Rq Rd N Unit :=
  { nothing S Bl Ab Rf Ur Rq Rd N wake with pull := fun s _ => ok (.Taken, s) }

theorem taken_loop_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) (wake : U64) :
    ¬ MeetsRfc (takenLoop S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rank, -, hdec, -⟩ := hm.progress
  exact Nat.lt_irrefl (rank s) (hdec 0#u64 s rel rfl)

/-- The layer that does nothing with `wake = 0` meets no RFC spec from any
related state whose clock at `0` is below `U64.max / 2`. -/
theorem wake_zero_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h)
    (hclk : r.clock l 0#u64 < U64.max / 2) :
    ¬ MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N 0#u64) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rank, -, -, -, -, hprog, -⟩ := hm.progress
  have hlt := (hprog 0#u64 s s 0#u64 rel rfl rfl rfl (by simp [U64.max, U64.numBits]) hclk).1
  exact Nat.not_lt_zero _ hlt

/-- The layer that does nothing with ANY finite constant `wake ≠ U64.max`
meets no RFC spec from any related state whose clock at `0` is below
`U64.max / 2`. -/
theorem wake_const_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) (wake : U64)
    (hfin : wake.val ≠ U64.max) (hclk : r.clock l 0#u64 < U64.max / 2) :
    ¬ MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rank, -, -, -, -, hprog, -⟩ := hm.progress
  obtain ⟨-, o'', s3, ep, hcase⟩ := hprog 0#u64 s s wake rel rfl rfl rfl hfin hclk
  simp only [nothing, ok.injEq, Prod.mk.injEq] at ep
  obtain ⟨rfl, rfl⟩ := ep
  rcases hcase with hs | ⟨x, s4, hp⟩ | ⟨w'', s4, ew, hmax, -⟩ | hlt
  · simp at hs
  · simp [nothing] at hp
  · simp only [nothing, ok.injEq] at ew; subst ew; exact hfin hmax
  · exact Nat.lt_irrefl _ hlt

/-- A 2-state flip-flop that alternates `prepare = none` and `pull = .Taken`. -/
def flipFlop (Bl Ab Rf Ur Rq Rd N : Type) (d : U64) : layer.Takes Bool Bl Ab Rf Ur Rq Rd N Unit where
  LayerInst :=
    { (nothing Bool Bl Ab Rf Ur Rq Rd N d).LayerInst with
      want := fun _ _ _ => ok true
      want_retry := fun _ _ _ => ok (none, true)
      prepare := fun armed now =>
        if armed && decide (d.val ≤ now.val) then ok (none, false) else ok (none, true)
      wake := fun armed => ok (if armed then d else core.num.U64.MAX) }
  HoldsInst := { release := fun s _ _ => ok s }
  arrive := fun s _ _ => ok (.Done, s)
  refused := fun s _ _ => ok s
  held := fun _ => ok none
  held_refused := fun _ _ => ok ()
  pull := fun armed _ => if armed then ok (.Nothing, true) else ok (.Taken, true)

/-- The 2-state `prepare <-> pull = .Taken` flip-flop meets no RFC spec from
an armed state with a future finite wake. -/
theorem flipFlop_fails (api : Api Bool Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : Bool → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel true l h) (d : U64)
    (hpos : 0 < d.val) (hfin : d.val ≠ U64.max) (hclk : r.clock l 0#u64 < U64.max / 2) :
    ¬ MeetsRfc (flipFlop Bl Ab Rf Ur Rq Rd N d) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨rank, -, htaken, -, -, hprog, -⟩ := hm.progress
  have hprep0 : (flipFlop Bl Ab Rf Ur Rq Rd N d).LayerInst.prepare true 0#u64 = ok (none, true) := by
    simp [flipFlop]; omega
  obtain ⟨-, o'', s3, ep, hcase⟩ := hprog 0#u64 true true d rel hprep0 rfl rfl hfin hclk
  have hep_val : (flipFlop Bl Ab Rf Ur Rq Rd N d).LayerInst.prepare true d = ok (none, false) := by
    simp [flipFlop]
  rw [hep_val] at ep
  simp only [ok.injEq, Prod.mk.injEq] at ep
  obtain ⟨rfl, rfl⟩ := ep
  rcases hcase with hs | ⟨x, s4, hp⟩ | ⟨w'', s4, -, -, hp⟩ | hlt
  · simp at hs
  · simp [flipFlop] at hp
  · simp [flipFlop] at hp
  · obtain ⟨o1, s1, es1, ep1, rel1, -⟩ := hm.prepare d rel
    rw [hep_val] at ep1
    simp only [ok.injEq, Prod.mk.injEq] at ep1
    obtain ⟨-, rfl⟩ := ep1
    have hlt2 := htaken d true rel1 rfl
    omega

/-- A layer that answers `prepare = some` and leaves state unchanged on `emit`
forever at a fixed instant meets no RFC spec: `progress`'s burst rank rules
out non-terminating per-instant emit loops. -/
def emitLoop (S Bl Ab Rf Ur Rq Rd N : Type) (req : Rd) : layer.Takes S Bl Ab Rf Ur Rq Rd N Unit where
  LayerInst :=
    { (nothing S Bl Ab Rf Ur Rq Rd N core.num.U64.MAX).LayerInst with
      prepare := fun s _ => ok (some { len := 0#usize, requested := req, least := 0#usize }, s) }
  HoldsInst := { release := fun s _ _ => ok s }
  arrive := fun s _ _ => ok (.Done, s)
  refused := fun s _ _ => ok s
  held := fun _ => ok none
  held_refused := fun _ _ => ok ()
  pull := fun s _ => ok (.Nothing, s)

theorem emit_loop_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (req : Rd) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) :
    ¬ MeetsRfc (emitLoop S Bl Ab Rf Ur Rq Rd N req) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨-, burst, -, -, -, -, hemit, -⟩ := hm.progress
  let empty : Slice U8 := Slice.from [] (by simp)
  have hlt := hemit 0#u64 { len := 0#usize, requested := req, least := 0#usize } s empty s empty
    rel rfl (by simp [empty, Slice.length]) rfl
  exact Nat.lt_irrefl _ hlt

/-- A quiet layer (`prepare = none`, `pull = .Nothing`, `wake > clock`) meets
no RFC spec from a state where `r.Due` holds (and no silent event clears it):
`MeetsRfc.prepare` requires `¬ r.Due` at rest. -/
theorem due_silent_fails (api : Api S Q A) (r : Rfc E B U W D)
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)) (bound : Nat)
    (back : Rf → Bl → Prop) (backUp : Ur → Ab → Prop)
    (Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
    (sized : Rq → Nat → Prop) (sizedDown : Rd → Nat → Prop) (s : S) (l : List E)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (rel : Rel s l h) (now wake : U64)
    (hgt : r.clock l now < wake.val)
    (hdue : ∀ es, es.flatMap r.below = [] → es.flatMap r.above = [] →
      es.flatMap r.up = [] → es.flatMap r.down = [] → r.Due (l ++ es) (r.clock l now)) :
    ¬ MeetsRfc (nothing S Bl Ab Rf Ur Rq Rd N wake) api r rd bound back backUp Rel sized sizedDown := by
  intro hm
  obtain ⟨o, s', es, ep, rel', -, -, hnone⟩ := hm.prepare now rel
  simp only [nothing, ok.injEq, Prod.mk.injEq] at ep
  obtain ⟨rfl, rfl⟩ := ep
  obtain ⟨-, hq⟩ := hnone rfl
  obtain ⟨hndue, -⟩ := hq ⟨s, rfl⟩
  have hnot := hndue wake rfl hgt
  have k := hm.kept rel
  have k' := hm.kept rel'
  obtain ⟨tb, ta, tu, td⟩ := Kept.step (es := es) (xs := []) k (by rw [List.append_nil]; exact k')
  exact hnot (hdue es (by simpa [tookBelow] using tb) (by simpa [tookAbove] using ta)
    (by simpa [ups] using List.forall₂_nil_left_iff.mp tu)
    (by simpa [downs] using List.forall₂_nil_left_iff.mp td))

end Nothing

#print axioms Kept.gave
#print axioms Kept.step
#print axioms clock_append_at
#print axioms MeetsRfc.reach
#print axioms RefinesRfc.reach
#print axioms nothing_fails
#print axioms nothing_only_drops
#print axioms taken_loop_fails
#print axioms wake_zero_fails
#print axioms wake_const_fails
#print axioms flipFlop_fails
#print axioms emit_loop_fails
#print axioms due_silent_fails

end Calls
end Machines
