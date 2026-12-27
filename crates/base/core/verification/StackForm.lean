module

public import StackForm.Below

@[expose] public section

/-! # The stack's form from the four layers, and what it gives

`StackForm/Defs.lean` defines the form (`StackMeetsRfc`), `StackForm/Below.lean`
its form with the network layer's lessons recorded and what came from below
kept (`StackMeetsRfcBelow`). The theorems here are those of the recorded
form with nothing picked and nothing asked of what came from below. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Stack

variable {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
  Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}

variable {Lesson₁ Lesson₂ : Type} {tell₂ : layer.Told L₂ Lesson₂} {read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂}
  {tell₁ : layer.Told L Lesson₁} {read₁ : layer.Learns (layer.Chain L₂ (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (layer.Either Rq₁ Rq₂) Rq₀ N) Lesson₁}


/-! ### From the four layers -/

section Meets

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
  {num : layer.Routed Ab'} {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
  {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
  {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
  {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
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
  {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
  {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}

/-- **The four layers give the stack's form.** Four layers, each meeting
its own RFC spec, the joins' side conditions holding (the upper layers pad
nothing behind their headers, every record from the middle layer has a
number, the lengths add up inside a `usize`), and each layer related to the
empty log with nothing crossed: the stack built of them, from the layers
just built, meets `StackMeetsRfc`. -/
theorem stack_meets_rfc_ev
    {valid₁ : Lesson₁ → Prop} {valid₂ : Lesson₂ → Prop}
    (inner : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂ (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂)
    (outer : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁)
    (ri : ∀ g T, (inner g T).Operations) (ro : ∀ g T, (outer g T).Operations)
    (rsi : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)) (fun now => now = T))
    (rso : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))) (fun now => now = T))
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ false ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ false ev₄)
    (hand₂ : HandsOff (fun s h => ∃ l, Rel₂ s l h) (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + (b₂ + max b₃ b₄) ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {s₀ : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back bk₁
        bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ := by
  have Ei : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      Unlessoned (fun _ => false) (fun _ => false) (Within Rel₂ r₂ (middles g) T) = Within Rel₂ r₂ (middles g) T :=
    fun g T => funext fun s => funext fun h => propext (unlessoned_none _ s h)
  have Eo : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      (fun s h => Unlessoned (fun _ => false) (fun _ => false) (Within Rel₂ r₂ (middles g) T) s h ∧
        FromBelow (fun _ : Ab => True) h) = Within Rel₂ r₂ (middles g) T :=
    fun g T => funext fun s => funext fun h => propext
      ⟨fun ⟨u, _⟩ => (unlessoned_none _ s h).mp u, fun i => ⟨(unlessoned_none _ s h).mpr i, fromBelow_true h⟩⟩
  have inner' : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂
        (Unlessoned (fun _ => false) (fun _ => false) (Within Rel₂ r₂ (middles g) T))
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂ :=
    fun g T => by rw [Ei]; exact inner g T
  have outer' : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁)
          (fun s h => Unlessoned (fun _ => false) (fun _ => false) (Within Rel₂ r₂ (middles g) T) s h ∧
            FromBelow (fun _ : Ab => True) h)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁ :=
    fun g T => by rw [Eo]; exact outer g T
  have ro' : ∀ g T, (outer' g T).Operations := fun g T => by
    show JoinCalls _ _ (ChainInv l₂ (pairT num u₂ u₁)
      (fun s h => Unlessoned (fun _ => false) (fun _ => false) (Within Rel₂ r₂ (middles g) T) s h ∧
        FromBelow (fun _ : Ab => True) h)
      (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
    rw [Eo]; exact ro g T
  have rso' : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁)
          (fun s h => Unlessoned (fun _ => false) (fun _ => false) (Within Rel₂ r₂ (middles g) T) s h ∧
            FromBelow (fun _ : Ab => True) h)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))) (fun now => now = T) :=
    fun g T => by rw [Eo]; exact rso g T
  obtain ⟨Rel, st, hm⟩ := stack_meets_rfc_below (ci := fun _ => false) (ai := fun _ => false)
    (P := fun _ => True) inner' outer' ri ro' rsi rso' m₁ m₂ m₃ m₄ (fun _ _ _ _ _ => trivial)
    (fun s h x i mem => hand₂ s h x i.1 mem) p₂ p₃ p₄ total hb fwd₃ fwd₄ start₁ start₂ start₃ start₄
  exact ⟨Rel, st, hm.toStackMeetsRfc⟩


/-- The four layers give the stack's form (`stack_meets_rfc_ev` with transports that
declare no arrival evidence). -/
theorem stack_meets_rfc
    {valid₁ : Lesson₁ → Prop} {valid₂ : Lesson₂ → Prop}
    (inner : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂ (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂)
    (outer : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁)
    (ri : ∀ g T, (inner g T).Operations) (ro : ∀ g T, (outer g T).Operations)
    (rsi : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)) (fun now => now = T))
    (rso : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))) (fun now => now = T))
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
    {s₀ : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] []) :
    ∃ Rel, Rel s₀ [] [] ∧
      StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back bk₁
        bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ :=
  stack_meets_rfc_ev inner outer ri ro rsi rso m₁ m₂ m₃ m₄ (fun _ _ _ _ _ => ⟨trivial, trivial⟩) p₂ p₃ p₄ total hb
    fwd₃ fwd₄ start₁ start₂ start₃ start₄

end Meets

/-! ### What the form gives -/

section Gives

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
  {num : layer.Routed Ab'} {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
  {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
  {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
  {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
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
  {Rel : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB →
    List (Part E₁ E₂ E₃ E₄) → List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N) → Prop}
  {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
  {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}
  {ev₃ ev₄ : Option (Ab' → Prop)}
/-- One call of the stack at `T`, from a related state, brings it to a
related state, what crossed the stack grown (its new deferrals the ones the
call made), each part's log grown by events timed at the clock it reads at
`T`, finishable from it if it was. -/
theorem StackMeetsRfc.call
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄)
    {s s' : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {g : List (Part E₁ E₂ E₃ E₄)} {H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)}
    {T : U64} (rel : Rel s g H)
    {k : CallKind}
    (c : OneCall (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄) (pairSized sz₃ sz₄) T s s'
      k) :
    ∃ H', H <+: H' ∧ deferreds H' ⊆ deferreds H ++ k.made (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s T ∧
      StackWithin r₁ r₂ r₃ r₄ Rel g T s' H' :=
  hm.toBelow.call rel c

/-- **Every state the stack's calls reach is related.** -/
theorem StackMeetsRfc.reach
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄)
    {s₀ s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start : Rel s₀ [] [])
    (run : Reach (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s) :
    ∃ g H, Rel s g H :=
  hm.toBelow.reach start run

/-- **A related state, read in RFC terms.** Each part's log is allowed by
its own RFC spec, took exactly what crossed its sides, read, and made
exactly what it handed over; the bottom and middle layers are joined, and
the middle layer is joined to the pair, each upper layer having been
offered exactly the records whose number is its own. The stack's frames
below and down are the bottom layer's (`belows`, `came`, `downs`); what was
taken from above the stack (the transports' units, refusals and API calls)
is what the pair took (`aboves`); what the stack made up is what the inner
chain handed up (`outs H = ups hI`), and what the inner chain made up is
what the pair handed up (`outs hI = ups Hp`): a record a join let go is
`lost`, which happens only where the layer below can hold a unit and the
layer above can hand a record up. -/
theorem StackMeetsRfc.joined
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄)
    {s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {g : List (Part E₁ E₂ E₃ E₄)} {H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)}
    (rel : Rel s g H) :
    ∃ h₁ h₂ h₃ h₄, ∃ hI : List (Ev Ab (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂)
        (layer.Either Ur₁ Ur₂) Rq Ur (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N), ∃ Hp,
      Joined r₁ rd₁ r₂ rd₂ (bottoms g) h₁ (middles g) h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        (middles g) h₂ (firsts g) h₃ (seconds g) h₄ Hp ∧
      belows H = belows h₁ ∧ came H = came h₁ ∧ downs H = downs h₁ ∧
      aboves H = aboves Hp ∧ outs H = ups hI ∧ outs hI = ups Hp ∧
      (losts H = [] ∨
        ((∃ t now b t', l₁.arrive t now b = ok (.Held, t')) ∧
         (∃ t now b y t', (chainT (pairT num u₂ u₁) l₂ tell₂ read₂).arrive t now b = ok (.Up y, t')))) ∧
      (losts hI = [] ∨
        ((∃ t now b t', l₂.arrive t now b = ok (.Held, t')) ∧
         (∃ t now b y t', (pairT num u₂ u₁).arrive t now b = ok (.Up y, t')))) ∧
      deferreds h₁ ⊆ deferreds H ∧ deferreds h₂ ⊆ deferreds H ∧ deferreds h₃ ⊆ deferreds H ∧
      deferreds h₄ ⊆ deferreds H :=
  let ⟨h₁, h₂, h₃, h₄, hI, Hp, j, jp, rest⟩ := hm.toBelow.joined rel
  ⟨h₁, h₂, h₃, h₄, hI, Hp, j, joinedPairRecorded_none.mp jp, rest⟩

/-- **No deadline missed when polled.** On a driven run of the stack's
calls from a related start (each call no earlier than the one before and no
later than the wake the stack asked for), with RFC specs that ask nothing
by time 0 of a side that did nothing, the state reached at the time `T` of
the last call is related to a log and to what crossed the stack `H`, whose
deferrals are all ones the run made (`D`), and each part of the log missed
no deadline its RFC spec set before `T`: every event of the part is at `T`
or before, and the part can still be finished from `T`. The deadlines are
the ones the part's own RFC spec sets, deferrals in its log included. -/
theorem StackMeetsRfc.on_time
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄)
    {s₀ s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {T : Nat} (start : Rel s₀ [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0) (fin₃ : r₃.Recoverable [] 0)
    (fin₄ : r₄.Recoverable [] 0)
    {D : List Nat}
    (run : DrivenReach (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄)
      (pairSized sz₃ sz₄) (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s₀ T s D) :
    ∃ g H, Rel s g H ∧ deferreds H ⊆ D ∧ OnTimeAt r₁ (bottoms g) T ∧
      OnTimeAt r₂ (middles g) T ∧ OnTimeAt r₃ (firsts g) T ∧ OnTimeAt r₄ (seconds g) T :=
  hm.toBelow.on_time start fin₁ fin₂ fin₃ fin₄ run
end Gives

/-! ### The four layers, on a driven run -/

section Driven

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
  {num : layer.Routed Ab'} {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
  {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
  {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
  {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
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
  {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
  {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}

/-- **The four-layer stack on a driven run.** Four layers, each meeting its
own RFC spec, under the joins' side conditions, from layers just built:
every state a driven run of the stack's calls reaches at the time `T` of
its last call has every part's log allowed by its own RFC spec, taking
exactly what crossed its sides and making exactly what it handed over,
adjacent parts joined, and each part's log missed no deadline its RFC spec
set before `T`. Each part's deferral events each take a deferral
recorded in what crossed its sides (`Kept.below`, in `Joined` and
`JoinedPair`), and every one of those is one the run made (`D`): no part's
log holds a deferral the layer below did not answer. -/
theorem stack_on_time
    {valid₁ : Lesson₁ → Prop} {valid₂ : Lesson₂ → Prop}
    (inner : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂ (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂)
    (outer : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁)
    (ri : ∀ g T, (inner g T).Operations) (ro : ∀ g T, (outer g T).Operations)
    (rsi : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)) (fun now => now = T))
    (rso : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))) (fun now => now = T))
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
    {s₀ s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start₁ : Rel₁ s₀.lower [] []) (start₂ : Rel₂ s₀.upper.lower [] [])
    (start₃ : Rel₃ s₀.upper.upper.first [] []) (start₄ : Rel₄ s₀.upper.upper.second [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0) (fin₃ : r₃.Recoverable [] 0)
    (fin₄ : r₄.Recoverable [] 0) {T : Nat} {D : List Nat}
    (run : DrivenReach (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄)
      (pairSized sz₃ sz₄) (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s₀ T s D) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ Hp, ∃ H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N),
      Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ Hp ∧
      belows H = belows h₁ ∧ came H = came h₁ ∧ downs H = downs h₁ ∧ aboves H = aboves Hp ∧
      deferreds H ⊆ D ∧ deferreds h₁ ⊆ D ∧ deferreds h₂ ⊆ D ∧ deferreds h₃ ⊆ D ∧
      deferreds h₄ ⊆ D ∧
      OnTimeAt r₁ g₁ T ∧ OnTimeAt r₂ g₂ T ∧ OnTimeAt r₃ g₃ T ∧ OnTimeAt r₄ g₄ T := by
  obtain ⟨Rel, st, hm⟩ := stack_meets_rfc (u₃ := u₃) (u₄ := u₄) (sz₀ := sz₀) (sz₁ := sz₁)
    (sz₂ := sz₂) (sz₃ := sz₃) (sz₄ := sz₄) inner outer ri ro rsi rso m₁ m₂ m₃ m₄ p₂ p₃ p₄ total hb fwd₃ fwd₄ start₁ start₂ start₃ start₄
  obtain ⟨g, H, rel, dH, o₁, o₂, o₃, o₄⟩ := hm.on_time st fin₁ fin₂ fin₃ fin₄ run
  obtain ⟨h₁, h₂, h₃, h₄, -, Hp, j, jp, eb, ec, ed, ea, -, -, -, -, d₁, d₂, d₃, d₄⟩ := hm.joined rel
  exact ⟨_, h₁, _, h₂, _, h₃, _, h₄, Hp, H, j, jp, eb, ec, ed, ea, dH, List.Subset.trans d₁ dH, List.Subset.trans d₂ dH,
    List.Subset.trans d₃ dH, List.Subset.trans d₄ dH, o₁, o₂, o₃, o₄⟩

end Driven

end Stack

#print axioms stack_meets_rfc
#print axioms StackMeetsRfc.reach
#print axioms StackMeetsRfc.joined
#print axioms StackMeetsRfc.on_time
#print axioms stack_on_time

end Calls
end Machines
