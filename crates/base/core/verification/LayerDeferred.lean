module
public import FictionetCore
public import LayerRfc
@[expose] public section

/-! # A deferral crossed nothing

`Ev.deferred t` records that the layer below answered "later" to an
output offered at a call at the time `t` (`MeetsRfc.prepare`), or that a join
deferred inside one of its calls. A layer whose spec logs deferral events
reads it as an input from below (`Reading.deferred`), which one deferral
event of its log takes (`Kept.below`). For any other layer nothing crossed
either side: every reading of what crossed passes it by, so `Kept` holds
with it as it held without it (`Kept.deferred`). `deferreds h` lists the
times of the deferrals in `h`; a join keeps every deferral of its parts in
its own history (`ChainInv`), so `deferreds` of a part is within the
join's. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Deferred

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

@[simp] theorem asDeferred_below (b : Bl) :
    (Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem asDeferred_offered (b : Bl) :
    (Ev.offered b : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem asDeferred_unsent (f : N) :
    (Ev.unsent f : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem asDeferred_up (t : Told Ab A N) :
    (Ev.up t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem asDeferred_above (w : Asked Rq Ur Q) :
    (Ev.above w : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem asDeferred_down (d : Item Rd Rf) :
    (Ev.down d : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem asDeferred_deferred (now : Nat) :
    (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = some now := rfl
@[simp] theorem asDeferred_lost (t : Told Ab A N) :
    (Ev.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem asDeferred_released :
    (Ev.released : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl

@[simp] theorem deferreds_map_lost (ls : List (Told Ab A N)) :
    deferreds (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) =
      [] := by
  induction ls <;> simp_all

/-- What crossed with `k` deferrals at `now` appended has no other item. -/
@[simp] theorem belows_deferrals (now : Nat) (k : Nat) :
    belows (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem arrivals_deferrals (now : Nat) (k : Nat) :
    arrivals (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem offereds_deferrals (now : Nat) (k : Nat) :
    offereds (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem ups_deferrals (now : Nat) (k : Nat) :
    ups (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem aboves_deferrals (now : Nat) (k : Nat) :
    aboves (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem downs_deferrals (now : Nat) (k : Nat) :
    downs (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem came_deferrals (now : Nat) (k : Nat) :
    came (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem outs_deferrals (now : Nat) (k : Nat) :
    outs (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem losts_deferrals (now : Nat) (k : Nat) :
    losts (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem deferreds_deferrals (now : Nat) (k : Nat) :
    deferreds (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) =
      List.replicate k now := by
  induction k <;> simp_all [List.replicate_succ]

/-- What was handed up is the same with a deferral recorded. -/
theorem ups_deferred (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : Nat) :
    ups (h ++ [.deferred now]) = ups h := by simp

/-- A deferral is no input from below to a layer that reads none. -/
theorem tookBelow_deferrals {B U W D : Type}
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (nr : ∀ t, rd.deferred t = none)
    (done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : Nat) (k : Nat) :
    tookBelow rd done (h ++ List.replicate k (.deferred now)) = tookBelow rd done h := by
  rw [tookBelow_append]
  suffices ∀ done', tookBelow rd done' (List.replicate k (Ev.deferred now)) = [] by simp [this]
  intro done'
  induction k generalizing done' <;> simp_all [List.replicate_succ, tookBelow]

/-- A deferral is no input from above. -/
@[simp] theorem tookAbove_deferrals {B U W D : Type}
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : Nat) (k : Nat) :
    tookAbove rd done (h ++ List.replicate k (.deferred now)) = tookAbove rd done h := by
  rw [tookAbove_append]
  suffices ∀ done', tookAbove rd done' (List.replicate k (Ev.deferred now)) = [] by simp [this]
  intro done'
  induction k generalizing done' <;> simp_all [List.replicate_succ, tookAbove]

/-- `Kept` holds with deferrals recorded, for a layer that reads none: it
reads nothing of them. -/
theorem Kept.withDeferrals {E B U W D : Type} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    (nr : ∀ t, rd.deferred t = none)
    {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : Nat} {k : Nat}
    (kp : Kept r rd l h) : Kept r rd l (h ++ List.replicate k (.deferred now)) where
  allowed := kp.allowed
  below := by rw [tookBelow_deferrals rd nr]; exact kp.below
  above := by rw [tookAbove_deferrals]; exact kp.above
  up := by simpa using kp.up
  down := by simpa using kp.down

/-- `Kept` holds with a deferral recorded, for a layer that reads none: it
reads nothing of it. -/
theorem Kept.deferred {E B U W D : Type} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    (nr : ∀ t, rd.deferred t = none)
    {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : Nat}
    (kp : Kept r rd l h) : Kept r rd l (h ++ [.deferred now]) := by
  simpa using kp.withDeferrals nr (k := 1)

/-! ## What crossed, grown by deferrals

A join's `prepare` may defer inside: the layer below its upper part
answers `Later`. It logs the deferrals at `now` in what crossed it and in
what crossed the part (`GrownByDeferrals`); every other reading of what
crossed stays as it was. -/

/-- `h'` is `h` with deferrals at `now` logged after it, and nothing else. -/
def GrownByDeferrals (now : Nat) (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∃ k, h' = h ++ List.replicate k (.deferred now)

namespace GrownByDeferrals

variable {now : Nat} {h h' h'' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

theorem refl (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : GrownByDeferrals now h h :=
  ⟨0, by simp⟩

theorem one (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    GrownByDeferrals now h (h ++ [.deferred now]) :=
  ⟨1, rfl⟩

theorem trans (g : GrownByDeferrals now h h') (g' : GrownByDeferrals now h' h'') :
    GrownByDeferrals now h h'' := by
  obtain ⟨a, rfl⟩ := g
  obtain ⟨b, rfl⟩ := g'
  exact ⟨a + b, by rw [List.append_assoc, List.replicate_add]⟩

theorem isPrefix (g : GrownByDeferrals now h h') : h <+: h' := by
  obtain ⟨k, rfl⟩ := g
  exact List.prefix_append _ _

theorem belows_eq (g : GrownByDeferrals now h h') : belows h' = belows h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem arrivals_eq (g : GrownByDeferrals now h h') : arrivals h' = arrivals h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem offereds_eq (g : GrownByDeferrals now h h') : offereds h' = offereds h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem ups_eq (g : GrownByDeferrals now h h') : ups h' = ups h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem aboves_eq (g : GrownByDeferrals now h h') : aboves h' = aboves h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem downs_eq (g : GrownByDeferrals now h h') : downs h' = downs h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem came_eq (g : GrownByDeferrals now h h') : came h' = came h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem outs_eq (g : GrownByDeferrals now h h') : outs h' = outs h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem losts_eq (g : GrownByDeferrals now h h') : losts h' = losts h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem failedUps_eq (g : GrownByDeferrals now h h') : failedUps h' = failedUps h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem faileds_eq (g : GrownByDeferrals now h h') : faileds h' = faileds h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem resolvings_eq (g : GrownByDeferrals now h h') : resolvings h' = resolvings h := by
  obtain ⟨k, rfl⟩ := g; simp
theorem waitings_eq (g : GrownByDeferrals now h h') : waitings h' = waitings h := by
  obtain ⟨k, rfl⟩ := g; simp

end GrownByDeferrals

/-! ## Grown by deferrals made inside, and only then

A join's `prepare` may defer one of its parts' outputs inside the call: the
layer below the upper part answers `Later`, and the join calls the upper
part's `deferred`. That deferral is real (the part's own `deferred` call),
and the join passes it up into what crossed it. `GrownOnly P` says the
history grew by deferrals at `now` only when `P` holds, `P` being the fact
that the call made such a deferral inside (`Lawful.inside`). -/

/-- `h'` is `h` with deferrals at `now` logged after it, and nothing else;
and if any, `P` holds (the call deferred inside). -/
def GrownOnly (P : Prop) (now : Nat) (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∃ k, h' = h ++ List.replicate k (.deferred now) ∧ (k = 0 ∨ P)

namespace GrownOnly

variable {P P' : Prop} {now : Nat} {h h' h'' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

theorem refl (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : GrownOnly P now h h :=
  ⟨0, by simp, Or.inl rfl⟩

theorem one (p : P) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    GrownOnly P now h (h ++ [.deferred now]) :=
  ⟨1, rfl, Or.inr p⟩

theorem grown (g : GrownOnly P now h h') : GrownByDeferrals now h h' :=
  let ⟨k, e, _⟩ := g; ⟨k, e⟩

theorem mono (f : P → P') (g : GrownOnly P now h h') : GrownOnly P' now h h' :=
  let ⟨k, e, o⟩ := g; ⟨k, e, o.imp_right f⟩

theorem trans (g : GrownOnly P now h h') (g' : GrownOnly P now h' h'') :
    GrownOnly P now h h'' := by
  obtain ⟨a, rfl, oa⟩ := g
  obtain ⟨b, rfl, ob⟩ := g'
  refine ⟨a + b, by rw [List.append_assoc, List.replicate_add], ?_⟩
  rcases oa with rfl | pa
  · rcases ob with rfl | pb
    · exact Or.inl rfl
    · exact Or.inr pb
  · exact Or.inr pa

/-- With no deferral made inside, nothing was added. -/
theorem eq_of_not (g : GrownOnly P now h h') (np : ¬ P) : h' = h := by
  obtain ⟨k, rfl, o⟩ := g
  rcases o with rfl | p
  · simp
  · exact absurd p np

/-- The deferrals added are at `now`, and only when `P` holds. -/
theorem deferreds_sub (g : GrownOnly P now h h') :
    ∀ n, n ∈ deferreds h' → n ∈ deferreds h ∨ (n = now ∧ P) := by
  obtain ⟨k, rfl, o⟩ := g
  intro n hn
  simp only [deferreds_append, deferreds_deferrals, List.mem_append, List.mem_replicate] at hn
  rcases hn with hn | ⟨hk, rfl⟩
  · exact Or.inl hn
  · rcases o with rfl | p
    · omega
    · exact Or.inr ⟨rfl, p⟩

end GrownOnly

section Join

variable {Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁ Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂ : Type}

/-- **The frame of a join's deferrals, made inside only.** When its parts
log deferrals at `now` only when `P₁` and `P₂` hold, a join logs them, and
only when one of the two holds. -/
theorem GrownOnly.join {P₁ P₂ : Prop} {now : Nat}
    {h₁ h₁' : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁)}
    {h₂ h₂' : List (Ev Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂)} {H : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (g₁ : GrownOnly P₁ now h₁ h₁') (g₂ : GrownOnly P₂ now h₂ h₂')
    (d₁ : deferreds h₁ ⊆ deferreds H) (d₂ : deferreds h₂ ⊆ deferreds H) :
    ∃ H', GrownOnly (P₁ ∨ P₂) now H H' ∧ deferreds h₁' ⊆ deferreds H' ∧
      deferreds h₂' ⊆ deferreds H' := by
  obtain ⟨a, rfl, oa⟩ := g₁
  obtain ⟨b, rfl, ob⟩ := g₂
  refine ⟨H ++ List.replicate (a + b) (.deferred now), ⟨a + b, rfl, ?_⟩, ?_, ?_⟩
  · rcases oa with rfl | pa
    · rcases ob with rfl | pb
      · exact Or.inl rfl
      · exact Or.inr (Or.inr pb)
    · exact Or.inr (Or.inl pa)
  all_goals
    intro x hx
    simp only [deferreds_append, deferreds_deferrals, List.mem_append, List.mem_replicate] at hx ⊢
  · rcases hx with hx | ⟨ha, rfl⟩
    · exact Or.inl (d₁ hx)
    · exact Or.inr ⟨by omega, rfl⟩
  · rcases hx with hx | ⟨hb, rfl⟩
    · exact Or.inl (d₂ hx)
    · exact Or.inr ⟨by omega, rfl⟩

/-- A part's deferrals stay within what crossed the join as both grow by
items with no deferral, or by the same deferral. -/
theorem deferreds_grow {h xs : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁)}
    {H ys : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (d : deferreds h ⊆ deferreds H) (e : deferreds xs ⊆ deferreds ys) :
    deferreds (h ++ xs) ⊆ deferreds (H ++ ys) := by
  simp only [deferreds_append]
  exact List.append_subset.mpr ⟨List.Subset.trans d (List.subset_append_left _ _),
    List.Subset.trans e (List.subset_append_right _ _)⟩

/-- A part's deferrals stay within what crossed the join as the join's
grows. -/
theorem deferreds_grow_right {h : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁)}
    {H ys : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (d : deferreds h ⊆ deferreds H) :
    deferreds h ⊆ deferreds (H ++ ys) := by
  simp only [deferreds_append]
  exact List.Subset.trans d (List.subset_append_left _ _)

end Join

end Deferred

/-! ## A layer that never defers

A layer whose RFC spec has no deferral event logs none at its `deferred`
call; what crossed records the "later" all the same. Its relation keeps a
recorded deferral (`keep`: one that reads what crossed only through `Kept`,
with a reading that reads no deferral, does, by `Kept.deferred`), so it meets `MeetsRfc.prepare` from a proof in
which the `deferred` call leaves what crossed as it was. -/

section Plain

variable {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}
  {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {r : Rfc E B U W D}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {bound : Nat}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {sizedDown : Rd → Nat → Prop}

/-- `MeetsRfc.prepare` of a layer that never defers, at one call, from a
proof in which `deferred` leaves what crossed as it was. -/
theorem prepare_of_plain {allowLowerWait : Bool} (nd : ∀ e, ¬ r.Defers e)
    (keep : ∀ (s : S) (l : List E) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (t : Nat),
      Rel s l h → Rel s l (h ++ [.deferred t]))
    {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (p : ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ bound ∧ sizedDown hd.requested hd.len.val ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : N, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → QuietEnd allowLowerWait m s' (r.Finished (l ++ es))))) :
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ bound ∧ sizedDown hd.requested hd.len.val ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : N, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          DeferredThen r rd Rel s'' (l ++ es) es' h hd.requested now ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → QuietEnd allowLowerWait m s' (r.Finished (l ++ es)))) := by
  obtain ⟨o, s', es, e, rel', at', some', none'⟩ := p
  refine ⟨o, s', es, e, rel', at', fun hd ho => ?_, none'⟩
  obtain ⟨bd, sd, on, ke, ku, s'', es', ed, r'', at'', on''⟩ := some' hd ho
  exact ⟨bd, sd, on, ke, ku, s'', es', ed, DeferredThen.plain nd (keep _ _ _ _ r''), at'', on''⟩

end Plain



end Calls
end Machines
