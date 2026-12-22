module
public import LayerJoin.ChainOutput
public import Library
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerHoldsEither_release
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_held
import all FictionetCore.Groups.layer_Pair_Insts_Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither_held_refused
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


end Pair

end Calls
end Machines
