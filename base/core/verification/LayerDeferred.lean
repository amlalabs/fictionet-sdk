module
public import FictionetCore
public import LayerRfc
@[expose] public section

/-! # A deferral crossed nothing

`Ev.deferred now` records that the layer below answered "later" to an
output offered at a call at `now` (`MeetsRfc.prepare`), or that a join
deferred inside one of its calls. Nothing crossed either side of the layer:
every reading of what crossed passes it by, so `Kept` holds with it as it
held without it (`Kept.deferred`). `deferreds h` lists the times of the
deferrals in `h`; a join keeps every deferral of its parts in its own
history (`ChainInv`), so `deferreds` of a part is within the join's. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Deferred

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- The time of a deferral, if the item is one. -/
def Ev.asDeferred : Ev Bl Ab Rq Ur Rd Rf Q A N → Option U64
  | .deferred now => some now
  | _ => none

/-- The times of the deferrals in what crossed, in order. -/
def deferreds (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : List U64 := h.filterMap Ev.asDeferred

@[simp] theorem deferreds_nil : deferreds ([] : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := rfl
@[simp] theorem deferreds_append (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    deferreds (h ++ h') = deferreds h ++ deferreds h' := List.filterMap_append
@[simp] theorem deferreds_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N)
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    deferreds (e :: h) = e.asDeferred.toList ++ deferreds h := by
  cases e <;> rfl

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
@[simp] theorem asDeferred_deferred (now : U64) :
    (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = some now := rfl
@[simp] theorem asDeferred_lost (t : Told Ab A N) :
    (Ev.lost t : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl
@[simp] theorem asDeferred_released :
    (Ev.released : Ev Bl Ab Rq Ur Rd Rf Q A N).asDeferred = none := rfl

@[simp] theorem deferreds_map_lost (ls : List (Told Ab A N)) :
    deferreds (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Q))) =
      [] := by
  induction ls <;> simp_all

/-- A deferral at `n` is in what crossed exactly when `n` is among its
deferrals' times. -/
theorem deferredAt_iff {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {n : U64} :
    DeferredAt h n ↔ n ∈ deferreds h := by
  induction h with
  | nil => simp [DeferredAt]
  | cons e h ih =>
    cases e <;> simp_all [DeferredAt]

/-- What crossed with `k` deferrals at `now` appended has no other item. -/
@[simp] theorem belows_deferrals (now : U64) (k : Nat) :
    belows (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem arrivals_deferrals (now : U64) (k : Nat) :
    arrivals (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem offereds_deferrals (now : U64) (k : Nat) :
    offereds (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem ups_deferrals (now : U64) (k : Nat) :
    ups (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem aboves_deferrals (now : U64) (k : Nat) :
    aboves (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem downs_deferrals (now : U64) (k : Nat) :
    downs (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem came_deferrals (now : U64) (k : Nat) :
    came (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem outs_deferrals (now : U64) (k : Nat) :
    outs (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem losts_deferrals (now : U64) (k : Nat) :
    losts (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  induction k <;> simp_all [List.replicate_succ]
@[simp] theorem deferreds_deferrals (now : U64) (k : Nat) :
    deferreds (List.replicate k (Ev.deferred now : Ev Bl Ab Rq Ur Rd Rf Q A N)) =
      List.replicate k now := by
  induction k <;> simp_all [List.replicate_succ]

/-- What was handed up is the same with a deferral recorded. -/
theorem ups_deferred (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : U64) :
    ups (h ++ [.deferred now]) = ups h := by simp

/-- A deferral is no input from below. -/
@[simp] theorem tookBelow_deferrals {B U W D : Type}
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : U64) (k : Nat) :
    tookBelow rd done (h ++ List.replicate k (.deferred now)) = tookBelow rd done h := by
  rw [tookBelow_append]
  suffices ∀ done', tookBelow rd done' (List.replicate k (Ev.deferred now)) = [] by simp [this]
  intro done'
  induction k generalizing done' <;> simp_all [List.replicate_succ, tookBelow]

/-- A deferral is no input from above. -/
@[simp] theorem tookAbove_deferrals {B U W D : Type}
    (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : U64) (k : Nat) :
    tookAbove rd done (h ++ List.replicate k (.deferred now)) = tookAbove rd done h := by
  rw [tookAbove_append]
  suffices ∀ done', tookAbove rd done' (List.replicate k (Ev.deferred now)) = [] by simp [this]
  intro done'
  induction k generalizing done' <;> simp_all [List.replicate_succ, tookAbove]

/-- The deferral just recorded is one at `now`. -/
theorem deferredAt_deferred (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : U64) :
    DeferredAt (h ++ [.deferred now]) now := by
  simp [DeferredAt]

/-- A deferral stays in what crossed as more crosses. -/
theorem DeferredAt.append {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (k : DeferredAt h now) (xs : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : DeferredAt (h ++ xs) now :=
  List.mem_append_left _ k

/-- A deferral stays in what crossed as it grows. -/
theorem DeferredAt.of_prefix {h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (k : DeferredAt h now) (p : h <+: h') : DeferredAt h' now :=
  p.subset k

/-- `Kept` holds with deferrals recorded: it reads nothing of them. -/
theorem Kept.deferrals {E B U W D : Type} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64} {k : Nat}
    (kp : Kept r rd l h) : Kept r rd l (h ++ List.replicate k (.deferred now)) where
  allowed := kp.allowed
  below := by rw [tookBelow_deferrals]; exact kp.below
  above := by rw [tookAbove_deferrals]; exact kp.above
  up := by simpa using kp.up
  down := by simpa using kp.down

/-- `Kept` holds with a deferral recorded: it reads nothing of it. -/
theorem Kept.deferred {E B U W D : Type} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64}
    (kp : Kept r rd l h) : Kept r rd l (h ++ [.deferred now]) := by
  simpa using kp.deferrals (k := 1)

/-! ## What crossed, grown by deferrals

A join's `prepare` may defer inside: the layer below its upper part
answers `Later`. It logs the deferrals at `now` in what crossed it and in
what crossed the part (`GrownByDeferrals`); every other reading of what
crossed stays as it was. -/

/-- `h'` is `h` with deferrals at `now` logged after it, and nothing else. -/
def GrownByDeferrals (now : U64) (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∃ k, h' = h ++ List.replicate k (.deferred now)

namespace GrownByDeferrals

variable {now : U64} {h h' h'' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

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

/-- `Kept` reads nothing of deferrals. -/
theorem kept {E B U W D : Type} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {l : List E}
    (g : GrownByDeferrals now h h') (kp : Kept r rd l h) : Kept r rd l h' := by
  obtain ⟨k, rfl⟩ := g
  exact kp.deferrals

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
def GrownOnly (P : Prop) (now : U64) (h h' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Prop :=
  ∃ k, h' = h ++ List.replicate k (.deferred now) ∧ (k = 0 ∨ P)

namespace GrownOnly

variable {P P' : Prop} {now : U64} {h h' h'' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}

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

/-- **The frame of a join's deferrals.** When its two parts log deferrals
at `now`, a join logs deferrals at `now` too, so that every deferral of
either part stays in what crossed the join. -/
theorem GrownByDeferrals.join {now : U64} {h₁ h₁' : List (Ev Bl₁ Ab₁ Rq₁ Ur₁ Rd₁ Rf₁ Q₁ A₁ N₁)}
    {h₂ h₂' : List (Ev Bl₂ Ab₂ Rq₂ Ur₂ Rd₂ Rf₂ Q₂ A₂ N₂)} {H : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (g₁ : GrownByDeferrals now h₁ h₁') (g₂ : GrownByDeferrals now h₂ h₂')
    (d₁ : deferreds h₁ ⊆ deferreds H) (d₂ : deferreds h₂ ⊆ deferreds H) :
    ∃ H', GrownByDeferrals now H H' ∧ deferreds h₁' ⊆ deferreds H' ∧
      deferreds h₂' ⊆ deferreds H' := by
  obtain ⟨a, rfl⟩ := g₁
  obtain ⟨b, rfl⟩ := g₂
  refine ⟨H ++ List.replicate (a + b) (.deferred now), ⟨a + b, rfl⟩, ?_, ?_⟩
  · intro x hx
    simp only [deferreds_append, deferreds_deferrals, List.mem_append, List.mem_replicate] at hx ⊢
    rcases hx with hx | ⟨ha, rfl⟩
    · exact Or.inl (d₁ hx)
    · exact Or.inr ⟨by omega, rfl⟩
  · intro x hx
    simp only [deferreds_append, deferreds_deferrals, List.mem_append, List.mem_replicate] at hx ⊢
    rcases hx with hx | ⟨hb, rfl⟩
    · exact Or.inl (d₂ hx)
    · exact Or.inr ⟨by omega, rfl⟩

/-- **The frame of a join's deferrals, made inside only.** When its parts
log deferrals at `now` only when `P₁` and `P₂` hold, a join logs them, and
only when one of the two holds. -/
theorem GrownOnly.join {P₁ P₂ : Prop} {now : U64}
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

/-! ## A layer that makes no use of the excuse

`MeetsRfc.prepare` and `MeetsRfc.wake` excuse the time right after a
deferral. A layer whose proof makes no use of it, and whose relation keeps a
recorded deferral (`keep`: one that reads what crossed only through `Kept`
does, by `Kept.deferred`), meets both clauses from its strict proof. -/

section Strict

variable {S E B U W D Bl Ab Rq Rd Rf Ur Q A N K : Type}
  {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {r : Rfc E B U W D} {bound : Nat}
  {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop} {sizedDown : Rd → Nat → Prop}

/-- `MeetsRfc.prepare` from a strict proof, at one call: after `deferred`
the state is related to what crossed with no deferral recorded, and with
`none`, what was due by now was done. -/
theorem prepare_of_strict
    (keep : ∀ (s : S) (l : List E) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (now : U64),
      Rel s l h → Rel s l (h ++ [.deferred now]))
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
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))) :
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
          Rel s'' (l ++ es ++ es') (h ++ [.deferred now]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none →
        (OnTime r l es (r.clock l now + 1) (r.clock l now) ∨
          (∃ n, DeferredAt h n ∧ r.clock l n = r.clock l now) ∧
            OnTime r l es (r.clock l now) (r.clock l now) ∧
            ∀ w : U64, m.LayerInst.wake s' = ok w → w.val ≠ U64.max ∧ w.val ≤ r.clock l now + 1) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now) ∨
              (∃ n, DeferredAt h n ∧ r.clock l n = r.clock l now) ∧ w.val ≤ r.clock l now + 1) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))) := by
  obtain ⟨o, s', es, e, rel', at', some', none'⟩ := p
  refine ⟨o, s', es, e, rel', at', fun hd ho => ?_, fun ho => ?_⟩
  · obtain ⟨bd, sd, on, ke, ku, s'', es', ed, r'', at'', on''⟩ := some' hd ho
    exact ⟨bd, sd, on, ke, ku, s'', es', ed, keep _ _ _ now r'', at'', on''⟩
  · obtain ⟨on, quiet⟩ := none' ho
    refine ⟨Or.inl on, fun hp => ?_⟩
    obtain ⟨notDue, fin⟩ := quiet hp
    exact ⟨fun w ew lt => Or.inl (notDue w ew lt), fin⟩

/-- `MeetsRfc.arrive` from a strict proof, at one call: a record left
untaken (`Done`) only while `prepare` owes an output, never under the
excuse of a deferral. -/
theorem arrive_of_strict
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {s : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {now : U64} {b : Bl}
    (p : ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧ OwesPrepare m s now ∧ r.controlOnly l (rd.below (downs h) (.record b)) ∧
        ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))) :
    ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands back b a ∧
      ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        (a = .Held → HeldThen m r backUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
        ∀ x, a = .Up x → ∀ why, backUp why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
       (a = .Done ∧
        (OwesPrepare m s now ∨ ∃ n, DeferredAt h n ∧ r.clock l n = r.clock l now) ∧
        r.controlOnly l (rd.below (downs h) (.record b)) ∧
        ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))) := by
  obtain ⟨a, s', e, hb, k⟩ := p
  refine ⟨a, s', e, hb, k.imp id fun ⟨da, ow, c, rest⟩ => ⟨da, Or.inl ow, c, rest⟩⟩

/-- `MeetsRfc.wake` from a strict proof, in one state: the wake comes
before every time the log can be finished only before. -/
theorem wake_of_strict {s : S} {l : List E} (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N))
    (p : ∃ w : U64, m.LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)) :
    ∃ w : U64, m.LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧
        (w.val < t ∨ ∃ n : U64, DeferredAt h n ∧ t = r.clock l n + 1 ∧ w.val ≤ t)) := by
  obtain ⟨w, e, k⟩ := p
  refine ⟨w, e, fun hr t no => ?_⟩
  obtain ⟨ne, lt⟩ := k hr t no
  exact ⟨ne, Or.inl lt⟩

end Strict

#print axioms Kept.deferred
#print axioms deferredAt_iff
#print axioms GrownByDeferrals.join
#print axioms prepare_of_strict
#print axioms wake_of_strict
#print axioms arrive_of_strict

end Calls
end Machines
