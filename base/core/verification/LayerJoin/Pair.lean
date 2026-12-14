module
public import LayerJoin.ChainOutput
public import Library
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

/-! ## A pair -/

section Lift

variable {Bl Ab Ab' Rq Rq' Ur Ur' Rd Rf Rf' Q Q' A A' N : Type}

/-- What a layer tells up, as the pair's: tagged with the layer. -/
def Told.lift (fa : Ab → Ab') (fx : A → A') : Told Ab A N → Told Ab' A' N
  | .record a => .record (fa a)
  | .answer x => .answer (fx x)
  | .never f => .never f

/-- What a layer is asked from above, as the pair is: tagged with the
layer. -/
def Asked.lift {R R' F F' : Type} (fr : R → R') (fu : F → F') (fq : Q → Q') :
    Asked R F Q → Asked R' F' Q'
  | .unit r o => .unit (fr r) o
  | .refusal w => .refusal (fu w)
  | .call q => .call (fq q)
  | .request r => .request (fr r)

/-- A refusal down of one layer of a pair, as the pair's. -/
def Item.lift {R F F' : Type} (ff : F → F') : Item R F → Item R F'
  | .unit r o => .unit r o
  | .refusal f => .refusal (ff f)
  | .request r => .request r

/-- What crossed one layer of a pair, as what crossed the pair: what it
hands up, what it is asked and its API calls are tagged with the layer, a
refusal down is the layer's. -/
def Ev.lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf') (fq : Q → Q')
    (fx : A → A') : Ev Bl Ab Rq Ur Rd Rf Q A N → Ev Bl Ab' Rq' Ur' Rd Rf' Q' A' N
  | .below b => .below b
  | .offered b => .offered b
  | .unsent f => .unsent f
  | .up t => .up (t.lift fa fx)
  | .above w => .above (w.lift fr fu fq)
  | .down d => .down (d.lift ff)
  | .deferred now => .deferred now
  | .lost t => .lost (t.lift fa fx)
  | .released => .released
  | .failedUp t => .failedUp t
  | .failed t => .failed t
  | .resolving t => .resolving t
  | .waiting t => .waiting t

@[simp] theorem arrivals_lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf')
    (fq : Q → Q') (fx : A → A') (es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    arrivals (es.map (Ev.lift fa fr fu ff fq fx)) = arrivals es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Ev.lift, ih]

@[simp] theorem faileds_lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf')
    (fq : Q → Q') (fx : A → A') (es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    faileds (es.map (Ev.lift fa fr fu ff fq fx)) = faileds es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Ev.lift, ih]

@[simp] theorem faileds_answer (a : layer.Arrival Ab Rf) :
    faileds (answer a : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) = [] := by
  cases a <;> simp [answer]

@[simp] theorem waitings_lift (fa : Ab → Ab') (fr : Rq → Rq') (fu : Ur → Ur') (ff : Rf → Rf')
    (fq : Q → Q') (fx : A → A') (es : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    waitings (es.map (Ev.lift fa fr fu ff fq fx)) = waitings es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [Ev.lift, ih]

end Lift

section Pair

variable {A B Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N KA KB : Type}

/-- The translated `Pair` of two layers side by side over `num`, as a
layer: the second layer's `Layer` is its own. -/
abbrev pairT (num : layer.Routed Bl) (lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB)
    (la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA) :
    layer.Takes (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) Bl
      (layer.Either Ab₁ Ab₂) (layer.PairRefusal Bl Rf) (layer.Either Ur₁ Ur₂)
      (layer.Either Rq₁ Rq₂) Rd N (layer.Either KA KB) :=
  layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither
    lb lb.LayerInst la num

/-- A pair's API: a call of either layer, answered by it. -/
def pairApi (a₁ : Api A Q₁ X₁) (a₂ : Api B Q₂ X₂) :
    Api (layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) (layer.Either Q₁ Q₂)
      (layer.Either X₁ X₂) where
  call s now
    | .First q => do
      let (x, t) ← a₁.call s.first now q
      ok (.First x, { s with first := t })
    | .Second q => do
      let (x, t) ← a₂.call s.second now q
      ok (.Second x, { s with second := t })
  admits s
    | .First q => a₁.admits s.first q
    | .Second q => a₂.admits s.second q

/-- The record a pair's refusal holds: `Neither` holds the record itself;
a refusal of either layer holds what that layer's refusal holds. -/
def pairBack (back : Rf → Bl → Prop) : layer.PairRefusal Bl Rf → Bl → Prop
  | .Neither b', b => b' = b
  | .Refused f, b => back f b

/-- The record a refusal from above the pair holds: one the layer it names
handed up. -/
def pairBackUp (u₁ : Ur₁ → Ab₁ → Prop) (u₂ : Ur₂ → Ab₂ → Prop) :
    layer.Either Ur₁ Ur₂ → layer.Either Ab₁ Ab₂ → Prop
  | .First w, .First x => u₁ w x
  | .Second w, .Second x => u₂ w x
  | _, _ => False

/-- What crossed a pair's sides `H` is what crossed its first layer's `h₁`
and its second layer's `h₂`, each in its own order: each call of the pair
passed one layer's items, tagged; a record from below went to the first
layer when its number (`num`) is `n₁`, else to the second when it is `n₂`,
else it was refused with `Neither`, which holds it. A resolution failure the
pair took went to both layers; nothing else a layer logged is a resolution
failure taken (`faileds es = []`). -/
inductive Merge (num : layer.Routed Bl) (n₁ n₂ : U8) :
    List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N) →
    List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop
  | nil : Merge num n₁ n₂ [] [] []
  | first {H h₁ h₂} (es : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)) : Merge num n₁ n₂ H h₁ h₂ →
      (∀ b ∈ arrivals es, num.protocol b = ok n₁) → (hf : faileds es = [] := by simp) →
      Merge num n₁ n₂ (H ++ es.map (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂) (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf) (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂) .First .First .First .Refused .First .First))
        (h₁ ++ es) h₂
  | second {H h₁ h₂} (es : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)) : Merge num n₁ n₂ H h₁ h₂ →
      (∀ b ∈ arrivals es, num.protocol b = ok n₂ ∧ n₂ ≠ n₁) → (hf : faileds es = [] := by simp) →
      Merge num n₁ n₂ (H ++ es.map (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂) (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf) (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂) .Second .Second .Second .Refused .Second .Second))
        h₁ (h₂ ++ es)
  | neither {H h₁ h₂} (b : Bl) (n : U8) : Merge num n₁ n₂ H h₁ h₂ →
      num.protocol b = ok n → n ≠ n₁ → n ≠ n₂ →
      Merge num n₁ n₂ (H ++ [.below b, .down (.refusal (.Neither b))]) h₁ h₂
  /-- A resolution failure the pair took went to both layers (`Pair::failed_v6`
  calls the first layer, then the second). -/
  | failed {H h₁ h₂} (t : Nat) : Merge num n₁ n₂ H h₁ h₂ →
      Merge num n₁ n₂ (H ++ [.failed t]) (h₁ ++ [.failed t]) (h₂ ++ [.failed t])

/-- A pair's state: each layer keeps its own invariant, and what crossed the
pair is a merge of what crossed each, by the pair's numbers. -/
abbrev PairInv (num : layer.Routed Bl) (I₁ : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop)
    (I₂ : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
    (H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)) : Prop :=
  ∃ h₁ h₂, I₁ s.first h₁ ∧ I₂ s.second h₂ ∧ Merge num s.first_number s.second_number H h₁ h₂

/-- A pair's `prepare` at `now` defers inside: the layer whose turn it is
does so in its own `prepare`, or, that layer having no output, the other
layer does so in its own. -/
def PairInside {KA KB : Type} (la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA)
    (lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB) (dA : A → U64 → Prop) (dB : B → U64 → Prop)
    (s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂) (now : U64) : Prop :=
  (s.turn = .First ∧ (dA s.first now ∨
    ∃ a₁, la.LayerInst.prepare s.first now = ok (none, a₁) ∧ dB s.second now)) ∨
  (s.turn = .Second ∧ (dB s.second now ∨
    ∃ b₁, lb.LayerInst.prepare s.second now = ok (none, b₁) ∧ dA s.first now))

open Classical in
/-- The first layer of a pair was offered from below exactly the records of
the pair whose number is the first's, in order. -/
theorem Merge.arrivals_first {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
    arrivals h₁ = (arrivals H).filter (fun x => decide (num.protocol x = ok n₁)) := by
  induction m with
  | nil => rfl
  | first es _ hn _ ih =>
    rw [arrivals_append, arrivals_append, arrivals_lift, List.filter_append, ← ih]
    congr 1
    exact (List.filter_eq_self.mpr fun x hx => by simpa using hn x hx).symm
  | second es _ hn _ ih =>
    rw [arrivals_append, arrivals_lift, List.filter_append, ← ih]
    refine (List.append_right_eq_self.mpr (List.filter_eq_nil_iff.mpr fun x hx => ?_)).symm
    obtain ⟨e₂, ne⟩ := hn x hx
    simp only [e₂, ok.injEq, decide_eq_true_eq]
    exact fun h => ne h
  | neither b n _ hn n1 n2 ih =>
    rw [arrivals_append, List.filter_append, ← ih]
    simp [hn, n1]
  | failed t _ ih =>
    rw [arrivals_append, arrivals_append, List.filter_append, ← ih]
    simp

open Classical in
/-- The second layer of a pair was offered from below exactly the records
of the pair whose number is the second's and not the first's, in order. -/
theorem Merge.arrivals_second {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
    arrivals h₂ = (arrivals H).filter (fun x => decide (num.protocol x = ok n₂ ∧ n₂ ≠ n₁)) := by
  induction m with
  | nil => rfl
  | first es _ hn _ ih =>
    rw [arrivals_append, arrivals_lift, List.filter_append, ← ih]
    refine (List.append_right_eq_self.mpr (List.filter_eq_nil_iff.mpr fun x hx => ?_)).symm
    have e₁ := hn x hx
    simp only [e₁, ok.injEq, decide_eq_true_eq, not_and, not_not]
    exact fun h => h.symm
  | second es _ hn _ ih =>
    rw [arrivals_append, arrivals_append, arrivals_lift, List.filter_append, ← ih]
    congr 1
    exact (List.filter_eq_self.mpr fun x hx => by simpa using hn x hx).symm
  | neither b n _ hn n1 n2 ih =>
    rw [arrivals_append, List.filter_append, ← ih]
    simp [hn, n2]
  | failed t _ ih =>
    rw [arrivals_append, arrivals_append, List.filter_append, ← ih]
    simp

/-- A pair logs the deferrals its first layer logged at `now`. -/
theorem Merge.grown_first {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₁' h₂} {now : Nat}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    {P : Prop} (g : GrownOnly P now h₁ h₁') :
    ∃ H', GrownOnly P now H H' ∧ Merge num n₁ n₂ H' h₁' h₂ := by
  obtain ⟨k, rfl, o⟩ := g
  refine ⟨_, ⟨k, ?_, o⟩, Merge.first (List.replicate k (.deferred now)) m (by simp)⟩
  simp [List.map_replicate, Ev.lift]

/-- A pair logs the deferrals its second layer logged at `now`. -/
theorem Merge.grown_second {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂ h₂'} {now : Nat}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂)
    {P : Prop} (g : GrownOnly P now h₂ h₂') :
    ∃ H', GrownOnly P now H H' ∧ Merge num n₁ n₂ H' h₁ h₂' := by
  obtain ⟨k, rfl, o⟩ := g
  refine ⟨_, ⟨k, ?_, o⟩, Merge.second (List.replicate k (.deferred now)) m (by simp)⟩
  simp [List.map_replicate, Ev.lift]

/-- `xs` interleaves `ys` and `zs`: each element of `xs` is the next of `ys`
or the next of `zs`, in order. -/
inductive Interleave {α : Type} : List α → List α → List α → Prop
  | nil : Interleave [] [] []
  | left {xs ys zs} (x : α) : Interleave xs ys zs → Interleave (x :: xs) (x :: ys) zs
  | right {xs ys zs} (x : α) : Interleave xs ys zs → Interleave (x :: xs) ys (x :: zs)

theorem Interleave.append {α : Type} {xs ys zs xs' ys' zs' : List α}
    (a : Interleave xs ys zs) (b : Interleave xs' ys' zs') :
    Interleave (xs ++ xs') (ys ++ ys') (zs ++ zs') := by
  induction a with
  | nil => simpa using b
  | left x _ ih => exact .left x ih
  | right x _ ih => exact .right x ih

theorem Interleave.all_left {α : Type} : ∀ (ys : List α), Interleave ys ys []
  | [] => .nil
  | y :: ys => .left y (Interleave.all_left ys)

theorem Interleave.all_right {α : Type} : ∀ (zs : List α), Interleave zs [] zs
  | [] => .nil
  | z :: zs => .right z (Interleave.all_right zs)

/-- **A resolution failure the pair took, each layer took, in order**: the
resolution failures taken in what crossed the pair are those taken in what
crossed its first layer. -/
theorem Merge.faileds_first {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
    faileds H = faileds h₁ := by
  induction m with
  | nil => rfl
  | first es _ _ hf ih => simp [ih, hf]
  | second es _ _ hf ih => simp [ih, hf]
  | neither b n _ _ _ _ ih => simp [ih]
  | failed t _ ih => simp [ih]

/-- The resolution failures taken in what crossed the pair are those taken in
what crossed its second layer. -/
theorem Merge.faileds_second {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
    faileds H = faileds h₂ := by
  induction m with
  | nil => rfl
  | first es _ _ hf ih => simp [ih, hf]
  | second es _ _ hf ih => simp [ih, hf]
  | neither b n _ _ _ _ ih => simp [ih]
  | failed t _ ih => simp [ih]

/-- **Each resolution the pair recorded a deferred output waiting on, one of
its layers recorded**: the pair's waitings interleave its first layer's and
its second layer's, each in order. -/
theorem Merge.waitings_interleave {num : layer.Routed Bl} {n₁ n₂ : U8} {H h₁ h₂}
    (m : Merge (Ab₁ := Ab₁) (Ab₂ := Ab₂) (Rq₁ := Rq₁) (Rq₂ := Rq₂) (Ur₁ := Ur₁) (Ur₂ := Ur₂)
      (Rd := Rd) (Rf := Rf) (Q₁ := Q₁) (Q₂ := Q₂) (X₁ := X₁) (X₂ := X₂) (N := N) num n₁ n₂ H h₁ h₂) :
    Interleave (waitings H) (waitings h₁) (waitings h₂) := by
  induction m with
  | nil => exact .nil
  | first es _ _ _ ih =>
    simpa using ih.append (Interleave.all_left (waitings es))
  | second es _ _ _ ih =>
    simpa using ih.append (Interleave.all_right (waitings es))
  | neither b n _ _ _ _ ih => simpa using ih
  | failed t _ ih => simpa using ih

/-- The size contract of a pair: each branch keeps its own layer's. -/
def pairSized (s₁ : Rq₁ → Nat → Prop) (s₂ : Rq₂ → Nat → Prop) :
    layer.Either Rq₁ Rq₂ → Nat → Prop
  | .First r, n => s₁ r n
  | .Second r, n => s₂ r n

variable {la : layer.Takes A Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA} {lb : layer.Takes B Bl Ab₂ Rf Ur₂ Rq₂ Rd N KB}
  {a₁ : Api A Q₁ X₁} {a₂ : Api B Q₂ X₂} {num : layer.Routed Bl} {bA bB : Nat}
  {back : Rf → Bl → Prop} {u₁ : Ur₁ → Ab₁ → Prop} {u₂ : Ur₂ → Ab₂ → Prop}
  {IA : A → List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N) → Prop}
  {IB : B → List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N) → Prop}
  {szA : Rq₁ → Nat → Prop} {szB : Rq₂ → Nat → Prop} {szD : Rd → Nat → Prop} {okT : U64 → Prop}
  {dA : A → U64 → Prop} {dB : B → U64 → Prop} {okA okB : Bl → Prop}

theorem arrival_of {Ab Rq Ur Q X : Type} {b b' : Bl} {a : layer.Arrival Ab Rf}
    {ls : List (Told Ab X N)}
    (h : b' ∈ arrivals ((Ev.below b : Ev Bl Ab Rq Ur Rd Rf Q X N) :: answer a ++ ls.map Ev.lost)) :
    b' = b := by
  have : arrivals (ls.map (Ev.lost (Bl := Bl) (Rq := Rq) (Ur := Ur) (Rd := Rd) (Rf := Rf)
      (Q := Q))) = [] := by
    induction ls <;> simp_all
  cases a <;> simp [answer, this] at h <;> exact h

/-- A unit the first layer of a pair holds is the pair's: `Pair`'s `held`,
`held_refused` and `release` go to the layer that holds it. -/
theorem pair_heldOn_first
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    {h₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)} {h₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}
    {now : U64}
    (ht : s.holder = .First) (i₂ : IB s.second h₂)
    (mg : Merge num s.first_number s.second_number H h₁ h₂) (k₁ : HeldOn la u₁ IA s.first h₁ now) :
    HeldOn (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) s H now where
  drop := by
    obtain ⟨t, er, j⟩ := k₁.drop
    refine ⟨{ s with first := t }, by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er], _, h₂, j, i₂, ?_⟩
    simpa [Ev.lift] using Merge.first [.released] mg (by simp)
  held := by
    obtain ⟨o, eo, ko⟩ := k₁.held
    refine ⟨o.map .First, by cases o <;> simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held, ht, eo], fun x hx => ?_⟩
    cases o with
    | none => cases hx
    | some x₁ =>
      simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      obtain ⟨⟨t, er, j⟩, kr⟩ := ko x₁ rfl
      refine ⟨⟨{ s with first := t }, by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er], _, h₂, j, i₂, ?_⟩,
        fun why hw => ?_⟩
      · simpa [Ev.lift, Told.lift] using Merge.first [.up (.record x₁)] mg (by simp)
      · cases why with
        | Second w => exact absurd hw (by simp [pairBackUp])
        | First w =>
          obtain ⟨k, ek, t', er', j'⟩ := kr w hw
          refine ⟨.First k, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused, ek], { s with first := t' },
            by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er'], _, h₂, j', i₂, ?_⟩
          simpa [Ev.lift, Told.lift, Asked.lift] using
            Merge.first [.up (.record x₁), .above (.refusal w)] mg (by simp)

/-- The same for the second layer. -/
theorem pair_heldOn_second
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    {h₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)} {h₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}
    {now : U64}
    (ht : s.holder = .Second) (i₁ : IA s.first h₁)
    (mg : Merge num s.first_number s.second_number H h₁ h₂) (k₂ : HeldOn lb u₂ IB s.second h₂ now) :
    HeldOn (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) s H now where
  drop := by
    obtain ⟨t, er, j⟩ := k₂.drop
    refine ⟨{ s with second := t }, by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er], h₁, _, i₁, j, ?_⟩
    simpa [Ev.lift] using Merge.second [.released] mg (by simp)
  held := by
    obtain ⟨o, eo, ko⟩ := k₂.held
    refine ⟨o.map .Second, by cases o <;> simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held, ht, eo], fun x hx => ?_⟩
    cases o with
    | none => cases hx
    | some x₂ =>
      simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      obtain ⟨⟨t, er, j⟩, kr⟩ := ko x₂ rfl
      refine ⟨⟨{ s with second := t }, by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er], h₁, _, i₁, j, ?_⟩,
        fun why hw => ?_⟩
      · simpa [Ev.lift, Told.lift] using Merge.second [.up (.record x₂)] mg (by simp)
      · cases why with
        | First w => exact absurd hw (by simp [pairBackUp])
        | Second w =>
          obtain ⟨k, ek, t', er', j'⟩ := kr w hw
          refine ⟨.Second k, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.held_refused, ek], { s with second := t' },
            by simp [layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release, ht, er'], h₁, _, i₁, j', ?_⟩
          simpa [Ev.lift, Told.lift, Asked.lift] using
            Merge.second [.up (.record x₂), .above (.refusal w)] mg (by simp)

theorem pair_arrive (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    (total : ∀ x, ∃ n, num.protocol x = ok n)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (b : Bl) (okb : okA b ∧ okB b) (inv : PairInv num IA IB s H) :
    ∃ a s', (pairT num lb la).arrive s now b = ok (a, s') ∧ Hands (pairBack back) b a ∧
      ((∃ ls : List (Told (layer.Either Ab₁ Ab₂) (layer.Either X₁ X₂) N),
          (a ≠ .Held → PairInv num IA IB s' (H ++ .below b :: answer a ++ ls.map Ev.lost)) ∧
          (a = .Held → HeldOn (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) s'
            (H ++ .below b :: answer a ++ ls.map Ev.lost) now)) ∨
        (a = .Done ∧ PairInv num IA IB s' (H ++ [.offered b]))) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨n, en⟩ := total b
  by_cases c1 : n = s.first_number
  · obtain ⟨x₁, s₁, e₁, hb₁, j₁⟩ := hA.arrive now ht b okb.1 i₁
    rcases j₁ with ⟨ls, j₁, hk₁⟩ | ⟨rfl, j₁⟩
    · have mg' := Merge.first (.below b :: answer x₁ ++ ls.map Ev.lost) mg (fun b' hm => by
        rw [arrival_of hm, en, c1])
      have lsl : ∀ (a' : layer.Arrival (layer.Either Ab₁ Ab₂) (layer.PairRefusal Bl Rf)),
          (Ev.below b :: answer x₁ ++ ls.map Ev.lost).map
            (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂) (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf) (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂) .First .First .First .Refused .First .First) =
          Ev.below b :: answer a' ++ (ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First)).map Ev.lost →
          Merge num s.first_number s.second_number
            (H ++ .below b :: answer a' ++ (ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First)).map Ev.lost)
            (h₁ ++ Ev.below b :: answer x₁ ++ ls.map Ev.lost) h₂ := by
        intro a' e
        have := mg'
        rw [e] at this
        simpa only [List.append_assoc] using this
      cases x₁ with
      | Done =>
        refine ⟨.Done, { s with first := s₁ }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First), fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂, lsl .Done (by simp [answer, Ev.lift, Function.comp_def])⟩,
            (fun h => by cases h)⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
      | Up x =>
        refine ⟨.Up (.First x), { s with first := s₁ }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First), fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂, lsl (.Up (.First x)) (by simp [answer, Ev.lift, Told.lift, Function.comp_def])⟩,
            (fun h => by cases h)⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
      | Refused f =>
        refine ⟨.Refused (.Refused f), { s with first := s₁ }, ?_, hb₁,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First), fun _ => ⟨_, h₂, j₁ (by intro c; cases c), i₂, lsl (.Refused (.Refused f)) (by simp [answer, Ev.lift, Item.lift, Function.comp_def])⟩,
            (fun h => by cases h)⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
      | Held =>
        have mgH := lsl .Held (by simp [answer, Ev.lift, Function.comp_def])
        refine ⟨.Held, { s with first := s₁, holder := .First }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .First .First), fun h => absurd rfl h, fun _ => ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
        · exact pair_heldOn_first (s := { s with first := s₁, holder := .First }) rfl i₂
            (mgH) (hk₁ rfl)
    · have mg' := Merge.first [.offered b] mg (fun b' hm => by
        simp at hm; rw [hm, en, c1])
      refine ⟨.Done, { s with first := s₁ }, ?_, trivial, Or.inr ⟨rfl, _, h₂, j₁, i₂, ?_⟩⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, e₁]
      · simpa [Ev.lift] using mg'
  by_cases c2 : n = s.second_number
  · have c1' : ¬ s.second_number = s.first_number := c2 ▸ c1
    obtain ⟨x₂, s₂, e₂, hb₂, j₂⟩ := hB.arrive now ht b okb.2 i₂
    rcases j₂ with ⟨ls, j₂, hk₂⟩ | ⟨rfl, j₂⟩
    · have mg' := Merge.second (.below b :: answer x₂ ++ ls.map Ev.lost) mg (fun b' hm => by
        rw [arrival_of hm, en, c2]
        exact ⟨rfl, fun h => c1 (c2.trans h)⟩)
      have lsl : ∀ (a' : layer.Arrival (layer.Either Ab₁ Ab₂) (layer.PairRefusal Bl Rf)),
          (Ev.below b :: answer x₂ ++ ls.map Ev.lost).map
            (Ev.lift (Bl := Bl) (Rd := Rd) (Ab' := layer.Either Ab₁ Ab₂) (Rq' := layer.Either Rq₁ Rq₂) (Ur' := layer.Either Ur₁ Ur₂) (Rf' := layer.PairRefusal Bl Rf) (Q' := layer.Either Q₁ Q₂) (A' := layer.Either X₁ X₂) .Second .Second .Second .Refused .Second .Second) =
          Ev.below b :: answer a' ++ (ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second)).map Ev.lost →
          Merge num s.first_number s.second_number
            (H ++ .below b :: answer a' ++ (ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second)).map Ev.lost)
            h₁ (h₂ ++ Ev.below b :: answer x₂ ++ ls.map Ev.lost) := by
        intro a' e
        have := mg'
        rw [e] at this
        simpa only [List.append_assoc] using this
      cases x₂ with
      | Done =>
        refine ⟨.Done, { s with second := s₂ }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second), fun _ => ⟨h₁, _, i₁, j₂ (by intro c; cases c), lsl .Done (by simp [answer, Ev.lift, Function.comp_def])⟩,
            (fun h => by cases h)⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
      | Up x =>
        refine ⟨.Up (.Second x), { s with second := s₂ }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second), fun _ => ⟨h₁, _, i₁, j₂ (by intro c; cases c), lsl (.Up (.Second x)) (by simp [answer, Ev.lift, Told.lift, Function.comp_def])⟩,
            (fun h => by cases h)⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
      | Refused f =>
        refine ⟨.Refused (.Refused f), { s with second := s₂ }, ?_, hb₂,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second), fun _ => ⟨h₁, _, i₁, j₂ (by intro c; cases c), lsl (.Refused (.Refused f)) (by simp [answer, Ev.lift, Item.lift, Function.comp_def])⟩,
            (fun h => by cases h)⟩⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
      | Held =>
        have mgH := lsl .Held (by simp [answer, Ev.lift, Function.comp_def])
        refine ⟨.Held, { s with second := s₂, holder := .Second }, ?_, trivial,
          Or.inl ⟨ls.map (Told.lift (Ab' := layer.Either Ab₁ Ab₂) (A' := layer.Either X₁ X₂) .Second .Second), fun h => absurd rfl h, fun _ => ?_⟩⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
        · exact pair_heldOn_second (s := { s with second := s₂, holder := .Second }) rfl i₁
            (mgH) (hk₂ rfl)
    · have mg' := Merge.second [.offered b] mg (fun b' hm => by
        simp at hm; rw [hm, en, c2]; exact ⟨rfl, fun h => c1 (c2.trans h)⟩)
      refine ⟨.Done, { s with second := s₂ }, ?_, trivial, Or.inr ⟨rfl, h₁, _, i₁, j₂, ?_⟩⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c2, c1', e₂]
      · simpa [Ev.lift] using mg'
  · refine ⟨.Refused (.Neither b), s, ?_, rfl,
      Or.inl ⟨[], fun _ => ⟨h₁, h₂, i₁, i₂, ?_⟩, (fun h => by cases h)⟩⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive, en, c1, c2]
    · simpa [answer] using Merge.neither b n mg en c1 c2

/-- One step of what a pair owes up: its first layer's, else its
second's, tagged. -/
theorem pair_pull (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (inv : PairInv num IA IB s H) :
    ∃ p s', (pairT num lb la).pull s now = ok (p, s') ∧ PairInv num IA IB s' (H ++ pulled p) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨p₁, t₁, e₁, j₁⟩ := hA.pull now ht i₁
  cases p₁ with
  | Up a =>
    refine ⟨.Up (.First a), { s with first := t₁ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁], _, h₂, j₁, i₂, ?_⟩
    simpa [pulled, Ev.lift, Told.lift] using Merge.first [.up (.record a)] mg (by simp)
  | Taken =>
    refine ⟨.Taken, { s with first := t₁ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁], h₁, h₂,
      by simpa [pulled] using j₁, i₂, by simpa [pulled] using mg⟩
  | Nothing =>
    simp only [pulled, List.append_nil] at j₁
    obtain ⟨p₂, t₂, e₂, j₂⟩ := hB.pull now ht i₂
    cases p₂ with
    | Up b =>
      refine ⟨.Up (.Second b), { s with first := t₁, second := t₂ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂],
        h₁, _, j₁, j₂, ?_⟩
      simpa [pulled, Ev.lift, Told.lift] using Merge.second [.up (.record b)] mg (by simp)
    | Taken =>
      refine ⟨.Taken, { s with first := t₁, second := t₂ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂], h₁, h₂,
        j₁, by simpa [pulled] using j₂, by simpa [pulled] using mg⟩
    | Nothing =>
      refine ⟨.Nothing, { s with first := t₁, second := t₂ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂], h₁, h₂,
        j₁, by simpa [pulled] using j₂, by simpa [pulled] using mg⟩

theorem pair_call (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (q : layer.Either Q₁ Q₂)
    (ha : (pairApi (Bl := Bl) (Ab₁ := Ab₁) (Rf := Rf) (Ur₁ := Ur₁) (Rq₁ := Rq₁) (Rd := Rd)
        (Ab₂ := Ab₂) (Ur₂ := Ur₂) (Rq₂ := Rq₂) a₁ a₂).admits s q)
    (inv : PairInv num IA IB s H) :
    ∃ x s', (pairApi (Bl := Bl) (Ab₁ := Ab₁) (Rf := Rf) (Ur₁ := Ur₁) (Rq₁ := Rq₁) (Rd := Rd)
        (Ab₂ := Ab₂) (Ur₂ := Ur₂) (Rq₂ := Rq₂) a₁ a₂).call s now q = ok (x, s') ∧
      PairInv num IA IB s' (H ++ [.above (.call q), .up (.answer x)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases q with
  | First q =>
    obtain ⟨x, t, e, j⟩ := hA.call now ht q ha i₁
    refine ⟨.First x, { s with first := t }, by simp [pairApi, e], _, h₂, j, i₂, ?_⟩
    simpa [Ev.lift, Asked.lift, Told.lift] using
      Merge.first [.above (.call q), .up (.answer x)] mg (by simp)
  | Second q =>
    obtain ⟨x, t, e, j⟩ := hB.call now ht q ha i₂
    refine ⟨.Second x, { s with second := t }, by simp [pairApi, e], h₁, _, i₁, j, ?_⟩
    simpa [Ev.lift, Asked.lift, Told.lift] using
      Merge.second [.above (.call q), .up (.answer x)] mg (by simp)

/-- **A pair hands a resolution failure to both layers** (`Pair::failed_v6`):
each layer recording the failure it took keeps the pair's invariant, the
failure recorded once in what crossed the pair and once in what crossed each
layer. -/
theorem pair_failed_v6
    (fA : ∀ {a h} (now t : U64), okT now → IA a h → ∃ a',
      la.LayerInst.failed_v6 a now t = ok a' ∧ IA a' (h ++ [.failed t.val]))
    (fB : ∀ {b h} (now t : U64), okT now → IB b h → ∃ b',
      lb.LayerInst.failed_v6 b now t = ok b' ∧ IB b' (h ++ [.failed t.val]))
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now t : U64) (ht : okT now) (inv : PairInv num IA IB s H) :
    ∃ s', (pairT num lb la).LayerInst.failed_v6 s now t = ok s' ∧
      PairInv num IA IB s' (H ++ [.failed t.val]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  obtain ⟨a', ea, ja⟩ := fA now t ht i₁
  obtain ⟨b', eb, jb⟩ := fB now t ht i₂
  exact ⟨{ s with first := a', second := b' }, by
    simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.failed_v6,
      ea, eb],
    _, _, ja, jb, Merge.failed t.val mg⟩

/-- **A pair records a waiting output in the layer whose turn it is**
(`Pair::waiting_for_v6`): that layer recording what its deferred output
waits on keeps the pair's invariant. -/
theorem pair_waiting_for_v6
    (wA : ∀ {a h} (t : U64), IA a h → ∃ a',
      la.LayerInst.waiting_for_v6 a t = ok a' ∧ IA a' (h ++ [.waiting t.val]))
    (wB : ∀ {b h} (t : U64), IB b h → ∃ b',
      lb.LayerInst.waiting_for_v6 b t = ok b' ∧ IB b' (h ++ [.waiting t.val]))
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (t : U64) (inv : PairInv num IA IB s H) :
    ∃ s', (pairT num lb la).LayerInst.waiting_for_v6 s t = ok s' ∧
      PairInv num IA IB s' (H ++ [.waiting t.val]) ∧
      (s.turn = .First → ∃ h₁ h₂ h₁', IA s'.first h₁' ∧ IB s'.second h₂ ∧
        Merge num s'.first_number s'.second_number (H ++ [.waiting t.val]) h₁' h₂ ∧
        waitings h₁' = waitings h₁ ++ [t.val] ∧ Merge num s.first_number s.second_number H h₁ h₂) ∧
      (s.turn = .Second → ∃ h₁ h₂ h₂', IA s'.first h₁ ∧ IB s'.second h₂' ∧
        Merge num s'.first_number s'.second_number (H ++ [.waiting t.val]) h₁ h₂' ∧
        waitings h₂' = waitings h₂ ++ [t.val] ∧ Merge num s.first_number s.second_number H h₁ h₂) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases e : s.turn with
  | First =>
    obtain ⟨a', ea, ja⟩ := wA t i₁
    have mg' : Merge num s.first_number s.second_number (H ++ [.waiting t.val])
        (h₁ ++ [.waiting t.val]) h₂ := by
      simpa [Ev.lift] using Merge.first [.waiting t.val] mg (by simp)
    exact ⟨{ s with first := a' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6,
        e, ea],
      ⟨_, _, ja, i₂, mg'⟩, fun _ => ⟨h₁, h₂, _, ja, i₂, mg', by simp, mg⟩, (fun h => by cases h)⟩
  | Second =>
    obtain ⟨b', eb, jb⟩ := wB t i₂
    have mg' : Merge num s.first_number s.second_number (H ++ [.waiting t.val])
        h₁ (h₂ ++ [.waiting t.val]) := by
      simpa [Ev.lift] using Merge.second [.waiting t.val] mg (by simp)
    exact ⟨{ s with second := b' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.waiting_for_v6,
        e, eb],
      ⟨_, _, i₁, jb, mg'⟩, (fun h => by cases h), fun _ => ⟨h₁, h₂, _, i₁, jb, mg', by simp, mg⟩⟩

/-- `Pair::forward_refusal` is the default, which hands a refusal on as it
is: it cannot tell which layer's output was refused. So a pair is lawful
when its layers hand refusals from below on as they are (`fwdA`, `fwdB`). -/
theorem pair_header (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    (fwdA : ∀ t f, la.LayerInst.forward_refusal t f = ok f)
    (fwdB : ∀ t f, lb.LayerInst.forward_refusal t f = ok f)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (rq : layer.Either Rq₁ Rq₂) (inv : PairInv num IA IB s H) :
    ∃ o prepared, (pairT num lb la).LayerInst.header s rq = ok (o, prepared) ∧
      PairInv num IA IB prepared H ∧ (pairT num lb la).LayerInst.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max bA bB ∧ hd.least.val ≤ max bA bB ∧
        (∀ (now : U64), okT now → ∀ (out : Slice U8), hd.len.val ≤ out.length →
          pairSized szA szB rq (out.length - hd.len.val) →
          ∃ s' out', (pairT num lb la).LayerInst.wrap prepared now rq out = ok (s', out') ∧
            out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            szD hd.requested (pad hd.least.val out'.val).length ∧
            PairInv num IA IB s' (H ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
        ∀ (f : N) (selected : Bool), ∃ g,
          headerRefusal (pairT num lb la).LayerInst prepared hd.len selected f = ok g ∧
          ∀ (now : U64), okT now → PairInv num IA IB prepared (H ++ [.above (.request rq),
            .down (.request hd.requested), .unsent f, .up (.never g)])) ∧
      ∀ f, o = .Never f → ∀ (now : U64), okT now →
        PairInv num IA IB prepared (H ++ [.above (.request rq), .up (.never f)]) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases rq with
  | First r =>
    obtain ⟨o, prepared, e, related, stable, k, kn⟩ := hA.header r i₁
    refine ⟨o, { s with first := prepared }, ?_, ⟨h₁, h₂, related, i₂, mg⟩, ?_,
      fun hd ho => ?_, fun f ho now ht => ?_⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header, e]
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header, stable]
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨le_max_of_le_left bd, le_max_of_le_left bl, fun now ht out hl hsz => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', ew, l', d', sd', j'⟩ := k now ht out hl hsz
        refine ⟨{ s with first := s' }, out', by
          simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wrap, ew],
          l', d', sd', _, h₂, j', i₂, ?_⟩
        simpa [Ev.lift, Asked.lift, Item.lift] using
          Merge.first [.above (.unit r (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))] mg (by simp)
      · obtain ⟨g, eg, kg⟩ := ku f false
        simp only [headerRefusal, Bool.false_eq_true, ↓reduceIte, fwdA] at eg
        obtain rfl := Result.ok_injective eg
        refine ⟨f, by cases selected <;> rfl, fun now ht => ?_⟩
        refine ⟨_, h₂, kg now ht, i₂, ?_⟩
        simpa [Ev.lift, Asked.lift, Item.lift, Told.lift] using
          Merge.first [.above (.request r), .down (.request hd.requested), .unsent f,
            .up (.never f)] mg (by simp)
    · refine ⟨_, h₂, kn f ho now ht, i₂, ?_⟩
      simpa [Ev.lift, Asked.lift, Told.lift] using
        Merge.first [.above (.request r), .up (.never f)] mg (by simp)
  | Second r =>
    obtain ⟨o, prepared, e, related, stable, k, kn⟩ := hB.header r i₂
    refine ⟨o, { s with second := prepared }, ?_, ⟨h₁, h₂, i₁, related, mg⟩, ?_,
      fun hd ho => ?_, fun f ho now ht => ?_⟩
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header, e]
    · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header, stable]
    · obtain ⟨bd, bl, k, ku⟩ := k hd ho
      refine ⟨le_max_of_le_right bd, le_max_of_le_right bl, fun now ht out hl hsz => ?_, fun f selected => ?_⟩
      · obtain ⟨s', out', ew, l', d', sd', j'⟩ := k now ht out hl hsz
        refine ⟨{ s with second := s' }, out', by
          simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wrap, ew],
          l', d', sd', h₁, _, i₁, j', ?_⟩
        simpa [Ev.lift, Asked.lift, Item.lift] using
          Merge.second [.above (.unit r (out.val.drop hd.len.val)),
            .down (.unit hd.requested (pad hd.least.val out'.val))] mg (by simp)
      · obtain ⟨g, eg, kg⟩ := ku f false
        simp only [headerRefusal, Bool.false_eq_true, ↓reduceIte, fwdB] at eg
        obtain rfl := Result.ok_injective eg
        refine ⟨f, by cases selected <;> rfl, fun now ht => ?_⟩
        refine ⟨h₁, _, i₁, kg now ht, ?_⟩
        simpa [Ev.lift, Asked.lift, Item.lift, Told.lift] using
          Merge.second [.above (.request r), .down (.request hd.requested), .unsent f,
            .up (.never f)] mg (by simp)
    · refine ⟨h₁, _, i₁, kn f ho now ht, ?_⟩
      simpa [Ev.lift, Asked.lift, Told.lift] using
        Merge.second [.above (.request r), .up (.never f)] mg (by simp)

theorem pair_want (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (rq : layer.Either Rq₁ Rq₂) (inv : PairInv num IA IB s H) :
    ∃ s', (pairT num lb la).LayerInst.want s now rq = ok s' ∧ PairInv num IA IB s' H := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  cases rq with
  | First r =>
    obtain ⟨s', e, j⟩ := hA.want now ht r i₁
    exact ⟨{ s with first := s' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.want, e],
      h₁, h₂, j, i₂, mg⟩
  | Second r =>
    obtain ⟨s', e, j⟩ := hB.want now ht r i₂
    exact ⟨{ s with second := s' }, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.want, e],
      h₁, h₂, i₁, j, mg⟩

theorem pair_wake (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (inv : PairInv num IA IB s H) : ∃ w, (pairT num lb la).LayerInst.wake s = ok w := by
  obtain ⟨h₁, h₂, i₁, i₂, -⟩ := inv
  obtain ⟨w₁, e₁⟩ := hA.wake i₁
  obtain ⟨w₂, e₂⟩ := hB.wake i₂
  by_cases c : w₁.val < w₂.val
  · exact ⟨w₁, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c]⟩
  · exact ⟨w₂, by
      simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake,
        e₁, e₂, c]⟩

theorem pair_prepare (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    {s : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂}
    {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    (now : U64) (ht : okT now) (inv : PairInv num IA IB s H) :
    ∃ o s' H', (pairT num lb la).LayerInst.prepare s now = ok (o, s') ∧
      GrownOnly (PairInside la lb dA dB s now) (callTime now) H H' ∧ PairInv num IA IB s' H' ∧
      ∀ hd, o = some hd → hd.len.val ≤ max bA bB ∧ szD hd.requested hd.len.val ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out', (pairT num lb la).LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            PairInv num IA IB s'' (H' ++ [.down (.unit hd.requested out'.val)])) ∧
        (∀ f : N, ∃ s'', (pairT num lb la).LayerInst.unsent s' now f = ok s'' ∧
          PairInv num IA IB s'' (H' ++ [.down (.request hd.requested), .unsent f])) ∧
        (∃ s'', (pairT num lb la).LayerInst.deferred s' now = ok s'' ∧
          PairInv num IA IB s'' (H' ++ [.deferred (callTime now)])) := by
  obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
  -- An output of the first layer, written by its `emit`, dropped by its `unsent`,
  -- or marked waiting by its `deferred`.
  have viaFirst : ∀ (s₀ : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
      (hd : layer.Header Rd) (g₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N))
      (g₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N))
      (H₀ : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
        (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)),
      IB s₀.second g₂ → Merge num s.first_number s.second_number H₀ g₁ g₂ →
      s₀.first_number = s.first_number →
      s₀.second_number = s.second_number → s₀.turn = .First →
      (∀ out : Slice U8, out.length = hd.len.val → ∃ s'' out',
        la.LayerInst.emit s₀.first now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧ IA s'' (g₁ ++ [.down (.unit hd.requested out'.val)])) →
      (∀ f : N, ∃ s'', la.LayerInst.unsent s₀.first now f = ok s'' ∧
        IA s'' (g₁ ++ [.down (.request hd.requested), .unsent f])) →
      (∃ s'', la.LayerInst.deferred s₀.first now = ok s'' ∧
        IA s'' (g₁ ++ [.deferred (callTime now)])) →
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pairT num lb la).LayerInst.emit s₀ now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H₀ ++ [.down (.unit hd.requested out'.val)])) ∧
      (∀ f : N, ∃ s'', (pairT num lb la).LayerInst.unsent s₀ now f = ok s'' ∧
        PairInv num IA IB s'' (H₀ ++ [.down (.request hd.requested), .unsent f])) ∧
      (∃ s'', (pairT num lb la).LayerInst.deferred s₀ now = ok s'' ∧
        PairInv num IA IB s'' (H₀ ++ [.deferred (callTime now)])) := by
    intro s₀ hd g₁ g₂ H₀ i₂' mg n1 n2 tu ke ku kd
    refine ⟨fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨t', out', ee, l', j'⟩ := ke out hl
      refine ⟨{ s₀ with first := t', turn := .Second }, out', ?_, l', _, g₂, j', i₂', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit, tu, ee]
      · simpa [n1, n2, Ev.lift, Item.lift] using
          Merge.first [.down (.unit hd.requested out'.val)] mg (by simp)
    · obtain ⟨t', eu, j'⟩ := ku f
      refine ⟨{ s₀ with first := t', turn := .Second }, ?_, _, g₂, j', i₂', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent, tu, eu]
      · simpa [n1, n2, Ev.lift, Item.lift] using
          Merge.first [.down (.request hd.requested), .unsent f] mg (by simp)
    · obtain ⟨t', ed, j'⟩ := kd
      refine ⟨{ s₀ with first := t', turn := .Second }, ?_, _, g₂, j', i₂', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred, tu, ed]
      · simpa [n1, n2, Ev.lift] using Merge.first [.deferred (callTime now)] mg (by simp)
  have viaSecond : ∀ (s₀ : layer.Pair A B Bl Ab₁ Rf Ur₁ Rq₁ Rd N KA Ab₂ Ur₂ Rq₂ Rd N KB Rq₂)
      (hd : layer.Header Rd) (g₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N))
      (g₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N))
      (H₀ : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
        (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)),
      IA s₀.first g₁ → Merge num s.first_number s.second_number H₀ g₁ g₂ →
      s₀.first_number = s.first_number →
      s₀.second_number = s.second_number → s₀.turn = .Second →
      (∀ out : Slice U8, out.length = hd.len.val → ∃ s'' out',
        lb.LayerInst.emit s₀.second now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧ IB s'' (g₂ ++ [.down (.unit hd.requested out'.val)])) →
      (∀ f : N, ∃ s'', lb.LayerInst.unsent s₀.second now f = ok s'' ∧
        IB s'' (g₂ ++ [.down (.request hd.requested), .unsent f])) →
      (∃ s'', lb.LayerInst.deferred s₀.second now = ok s'' ∧
        IB s'' (g₂ ++ [.deferred (callTime now)])) →
      (∀ out : Slice U8, out.length = hd.len.val →
        ∃ s'' out', (pairT num lb la).LayerInst.emit s₀ now out = ok (s'', out') ∧
          out'.length = hd.len.val ∧
          PairInv num IA IB s'' (H₀ ++ [.down (.unit hd.requested out'.val)])) ∧
      (∀ f : N, ∃ s'', (pairT num lb la).LayerInst.unsent s₀ now f = ok s'' ∧
        PairInv num IA IB s'' (H₀ ++ [.down (.request hd.requested), .unsent f])) ∧
      (∃ s'', (pairT num lb la).LayerInst.deferred s₀ now = ok s'' ∧
        PairInv num IA IB s'' (H₀ ++ [.deferred (callTime now)])) := by
    intro s₀ hd g₁ g₂ H₀ i₁' mg n1 n2 tu ke ku kd
    refine ⟨fun out hl => ?_, fun f => ?_, ?_⟩
    · obtain ⟨t', out', ee, l', j'⟩ := ke out hl
      refine ⟨{ s₀ with second := t', turn := .First }, out', ?_, l', g₁, _, i₁', j', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.emit, tu, ee]
      · simpa [n1, n2, Ev.lift, Item.lift] using
          Merge.second [.down (.unit hd.requested out'.val)] mg (by simp)
    · obtain ⟨t', eu, j'⟩ := ku f
      refine ⟨{ s₀ with second := t', turn := .First }, ?_, g₁, _, i₁', j', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unsent, tu, eu]
      · simpa [n1, n2, Ev.lift, Item.lift] using
          Merge.second [.down (.request hd.requested), .unsent f] mg (by simp)
    · obtain ⟨t', ed, j'⟩ := kd
      refine ⟨{ s₀ with second := t', turn := .First }, ?_, g₁, _, i₁', j', ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.deferred, tu, ed]
      · simpa [n1, n2, Ev.lift] using Merge.second [.deferred (callTime now)] mg (by simp)
  cases ht' : s.turn with
  | First =>
    obtain ⟨o₁, s₁, h₁', ep₁, g₁, j₁, k₁⟩ := hA.prepare now ht i₁
    obtain ⟨H₁, gH₁, mg₁⟩ := mg.grown_first g₁
    have gH₁ := gH₁.mono (P' := PairInside la lb dA dB s now) fun p => Or.inl ⟨ht', Or.inl p⟩
    cases o₁ with
    | some hd₁ =>
      refine ⟨some hd₁, { s with first := s₁, turn := .First }, H₁, ?_, gH₁, ⟨_, h₂, j₁, i₂, mg₁⟩, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁]
      · rintro hd ⟨⟩
        obtain ⟨bd, sd, ke, ku, kd⟩ := k₁ hd₁ rfl
        exact ⟨le_max_of_le_left bd, sd, viaFirst _ hd₁ _ _ _ i₂ mg₁ rfl rfl rfl ke ku kd⟩
    | none =>
      obtain ⟨o₂, s₂, h₂', ep₂, g₂, j₂, k₂⟩ := hB.prepare now ht i₂
      obtain ⟨H₂, gH₂, mg₂⟩ := mg₁.grown_second g₂
      have gH₂ := gH₂.mono (P' := PairInside la lb dA dB s now) fun p =>
        Or.inl ⟨ht', Or.inr ⟨s₁, ep₁, p⟩⟩
      cases o₂ with
      | none =>
        refine ⟨none, { s with first := s₁, second := s₂, turn := .First }, H₂, ?_,
          gH₁.trans gH₂, ⟨_, _, j₁, j₂, mg₂⟩, fun hd h => by cases h⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁, ep₂]
      | some hd₂ =>
        refine ⟨some hd₂, { s with first := s₁, second := s₂, turn := .Second }, H₂, ?_,
          gH₁.trans gH₂, ⟨_, _, j₁, j₂, mg₂⟩, ?_⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁, ep₂]
        · rintro hd ⟨⟩
          obtain ⟨bd, sd, ke, ku, kd⟩ := k₂ hd₂ rfl
          exact ⟨le_max_of_le_right bd, sd, viaSecond _ hd₂ _ _ _ j₁ mg₂ rfl rfl rfl ke ku kd⟩
  | Second =>
    obtain ⟨o₂, s₂, h₂', ep₂, g₂, j₂, k₂⟩ := hB.prepare now ht i₂
    obtain ⟨H₂, gH₂, mg₂⟩ := mg.grown_second g₂
    have gH₂ := gH₂.mono (P' := PairInside la lb dA dB s now) fun p => Or.inr ⟨ht', Or.inl p⟩
    cases o₂ with
    | some hd₂ =>
      refine ⟨some hd₂, { s with second := s₂, turn := .Second }, H₂, ?_, gH₂, ⟨h₁, _, i₁, j₂, mg₂⟩, ?_⟩
      · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₂]
      · rintro hd ⟨⟩
        obtain ⟨bd, sd, ke, ku, kd⟩ := k₂ hd₂ rfl
        exact ⟨le_max_of_le_right bd, sd, viaSecond _ hd₂ _ _ _ i₁ mg₂ rfl rfl rfl ke ku kd⟩
    | none =>
      obtain ⟨o₁, s₁, h₁', ep₁, g₁, j₁, k₁⟩ := hA.prepare now ht i₁
      obtain ⟨H₁, gH₁, mg₁⟩ := mg₂.grown_first g₁
      have gH₁ := gH₁.mono (P' := PairInside la lb dA dB s now) fun p =>
        Or.inr ⟨ht', Or.inr ⟨s₂, ep₂, p⟩⟩
      cases o₁ with
      | none =>
        refine ⟨none, { s with first := s₁, second := s₂, turn := .Second }, H₁, ?_,
          gH₂.trans gH₁, ⟨_, _, j₁, j₂, mg₁⟩, fun hd h => by cases h⟩
        simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁, ep₂]
      | some hd₁ =>
        refine ⟨some hd₁, { s with first := s₁, second := s₂, turn := .First }, H₁, ?_,
          gH₂.trans gH₁, ⟨_, _, j₁, j₂, mg₁⟩, ?_⟩
        · simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.prepare, ht', ep₁, ep₂]
        · rintro hd ⟨⟩
          obtain ⟨bd, sd, ke, ku, kd⟩ := k₁ hd₁ rfl
          exact ⟨le_max_of_le_left bd, sd, viaFirst _ hd₁ _ _ _ j₂ mg₁ rfl rfl rfl ke ku kd⟩

/-- A pair is lawful when both its layers are, refusing with refusals read
by one relation, and the number of every record from below can be read. -/
theorem pair_lawful (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA)
    (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    (fwdA : ∀ t f, la.LayerInst.forward_refusal t f = ok f)
    (fwdB : ∀ t f, lb.LayerInst.forward_refusal t f = ok f)
    (total : ∀ x, ∃ n, num.protocol x = ok n) :
    Lawful (pairT num lb la)
      (pairApi (Bl := Bl) (Ab₁ := Ab₁) (Rf := Rf) (Ur₁ := Ur₁) (Rq₁ := Rq₁) (Rd := Rd)
        (Ab₂ := Ab₂) (Ur₂ := Ur₂) (Rq₂ := Rq₂) a₁ a₂)
      (max bA bB) (pairBack back) (pairBackUp u₁ u₂) (PairInv num IA IB)
      (pairSized szA szB) szD okT (PairInside la lb dA dB) (fun b => okA b ∧ okB b) where
  arrive now ht b okb inv := pair_arrive hA hB total now ht b okb inv
  pull now ht inv := pair_pull hA hB now ht inv
  call now ht q ha inv := pair_call hA hB now ht q ha inv
  header rq inv := pair_header hA hB fwdA fwdB rq inv
  want now ht rq inv := pair_want hA hB now ht rq inv
  prepare now ht inv := pair_prepare hA hB now ht inv
  unblocked := by
    intro s H ⟨h₁, h₂, i₁, i₂, mg⟩
    obtain ⟨s₁, e₁, i₁'⟩ := hA.unblocked i₁
    obtain ⟨s₂, e₂, i₂'⟩ := hB.unblocked i₂
    exact ⟨{ s with first := s₁, second := s₂ },
      by simp [layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked, e₁, e₂],
      h₁, h₂, i₁', i₂', mg⟩
  wake inv := pair_wake hA hB inv

/-- A pair takes a refusal of what it handed up: `Pair::refused` gives it to
the layer it names, which handed up the record it holds. -/
theorem pair_answers
    (hA : Lawful la a₁ bA back u₁ IA szA szD okT dA okA) (hB : Lawful lb a₂ bB back u₂ IB szB szD okT dB okB)
    (aA : Answers la u₁ IA okT okA) (aB : Answers lb u₂ IB okT okB)
    (total : ∀ x, ∃ n, num.protocol x = ok n) :
    Answers (pairT num lb la) (pairBackUp u₁ u₂) (PairInv num IA IB) okT
      (fun b => okA b ∧ okB b) where
  refused := by
    intro s H s' now ht b x why okb inv ea hb
    obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
    obtain ⟨n, en⟩ := total b
    by_cases c1 : n = s.first_number
    · obtain ⟨x₁, s₁, e₁, -, -⟩ := hA.arrive now ht b okb.1 i₁
      cases x₁ with
      | Done =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c1, e₁] at ea
      | Refused w =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c1, e₁] at ea
      | Held =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c1, e₁] at ea
      | Up y =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c1, e₁] at ea
        obtain ⟨rfl, rfl⟩ := ea
        cases why with
        | First w =>
          obtain ⟨s₂, er, j₂⟩ := aA.refused now ht b y w okb.1 i₁ e₁ hb
          refine ⟨{ s with first := s₂ }, ?_, _, h₂, j₂, i₂, ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused,
              er]
          · simpa [Ev.lift, Told.lift, Asked.lift] using Merge.first
              [.below b, .up (.record y), .above (.refusal w)]
              mg (fun b' hm => by simp at hm; rw [hm, en, c1])
        | Second w => exact absurd hb (by simp [pairBackUp])
    by_cases c2 : n = s.second_number
    · have c1' : ¬ s.second_number = s.first_number := c2 ▸ c1
      obtain ⟨x₂, s₂, e₂, -, -⟩ := hB.arrive now ht b okb.2 i₂
      cases x₂ with
      | Done =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c2, c1', e₂] at ea
      | Refused w =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c2, c1', e₂] at ea
      | Held =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c2, c1', e₂] at ea
      | Up y =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
          en, c2, c1', e₂] at ea
        obtain ⟨rfl, rfl⟩ := ea
        cases why with
        | Second w =>
          obtain ⟨s₃, er, j₃⟩ := aB.refused now ht b y w okb.2 i₂ e₂ hb
          refine ⟨{ s with second := s₃ }, ?_, h₁, _, i₁, j₃, ?_⟩
          · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused,
              er]
          · simpa [Ev.lift, Told.lift, Asked.lift] using Merge.second
              [.below b, .up (.record y), .above (.refusal w)]
              mg (fun b' hm => by simp at hm; rw [hm, en, c2]; exact ⟨rfl, c1'⟩)
        | First w => exact absurd hb (by simp [pairBackUp])
    · simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
        en, c1, c2] at ea
  pulled := by
    intro s H s' now ht x why inv ep hb
    obtain ⟨h₁, h₂, i₁, i₂, mg⟩ := inv
    obtain ⟨p₁, t₁, e₁, j₁⟩ := hA.pull now ht i₁
    cases p₁ with
    | Up a =>
      simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁] at ep
      obtain ⟨rfl, rfl⟩ := ep
      cases why with
      | First w =>
        obtain ⟨t₂, er, j₂⟩ := aA.pulled now ht a w i₁ e₁ hb
        refine ⟨{ s with first := t₂ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused, er], _, h₂, j₂, i₂, ?_⟩
        simpa [Ev.lift, Told.lift, Asked.lift] using
          Merge.first [.up (.record a), .above (.refusal w)] mg (by simp)
      | Second w => exact absurd hb (by simp [pairBackUp])
    | Taken => simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁] at ep
    | Nothing =>
      simp only [pulled, List.append_nil] at j₁
      obtain ⟨p₂, t₂, e₂, j₂⟩ := hB.pull now ht i₂
      cases p₂ with
      | Up b =>
        simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂] at ep
        obtain ⟨rfl, rfl⟩ := ep
        cases why with
        | Second w =>
          obtain ⟨t₃, er, j₃⟩ := aB.pulled now ht b w i₂ e₂ hb
          refine ⟨{ s with first := t₁, second := t₃ }, by simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.refused, er], h₁, _, j₁,
            j₃, ?_⟩
          simpa [Ev.lift, Told.lift, Asked.lift] using
            Merge.second [.up (.record b), .above (.refusal w)] mg (by simp)
        | First w => exact absurd hb (by simp [pairBackUp])
      | Taken => simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂] at ep
      | Nothing => simp [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull, e₁, e₂] at ep

/-- A pair pads nothing behind its header when neither of its layers
does. -/
theorem pair_padsNothing (pA : PadsNothing la (fun t => ∃ h, IA t h))
    (pB : PadsNothing lb (fun t => ∃ h, IB t h)) :
    PadsNothing (pairT num lb la) (fun t => ∃ H, PairInv num IA IB t H) := by
  rintro s prepared rq hd ⟨H, h₁, h₂, i₁, i₂, -⟩ e
  cases rq with
  | First r =>
    change layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header
      lb lb.LayerInst la num s (.First r) = _ at e
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header at e
    obtain ⟨⟨_, after⟩, header, h⟩ := Library.bind_ok_inv e
    cases Result.ok_injective h
    exact pA s.first after r hd ⟨h₁, i₁⟩ header
  | Second r =>
    change layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header
      lb lb.LayerInst la num s (.Second r) = _ at e
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.header at e
    obtain ⟨⟨_, after⟩, header, h⟩ := Library.bind_ok_inv e
    cases Result.ok_injective h
    exact pB s.second after r hd ⟨h₂, i₂⟩ header

end Pair

end Calls
end Machines
