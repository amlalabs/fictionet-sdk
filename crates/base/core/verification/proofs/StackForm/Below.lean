module

public import StackForm.Defs
public import LayerJoin.ResolutionLift

@[expose] public section

/-! # The stack's form with the network layer's lessons recorded

`StackMeetsRfc` asks of the network layer `l₂` that being told what the
transports learned keeps its relation on the same history. A network layer
whose RFC spec lowers an estimate only on a recorded event (IP told
`TooBig`: its `pathTooBig` call, `IpLayerTop.ip_told_as_call`) keeps it only
with the call and its answer appended. `StackMeetsRfcBelow` relates the
network layer by its relation on its own history, the lessons recorded as
the calls they are, read by the joins with the lesson events taken out
(`Unlessoned ci ai`, `LayerJoin/Recorded.lean`), and keeps, as a fact of
the join, that every record the network layer took from below has `P`
(`FromBelow`, `LayerJoin/FromBelow.lean`), so that a transport's arrival
evidence the network layer holds only by what came from below (TCP's IPv6
datagram on a device of IP MTU 0 or at least 1280, RFC 8200 §5) is
discharged in the stack's own shape (`stack_meets_rfc_below`). With `ci`
and `ai` picking nothing and `P` true it is `StackMeetsRfc`
(`StackMeetsRfc.toBelow`, `StackMeetsRfcBelow.toStackMeetsRfc`), and every
theorem of `StackForm.lean` is the corresponding theorem here. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

section Stack

variable {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
  Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}

variable {Lesson₁ Lesson₂ : Type} {tell₂ : layer.Told L₂ Lesson₂} {read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂}
  {tell₁ : layer.Told L Lesson₁} {read₁ : layer.Learns (layer.Chain L₂ (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (layer.Either Rq₁ Rq₂) Rq₀ N) Lesson₁}


/-! ## The network layer read with its lessons recorded and what came from below kept -/

section Recorded

variable {S E Bl' Ab'' Rq' Ur' Rd' Rf'' Q' A' N' : Type}

/-- The network layer's relation as a join reads it: its relation on its
own history, with the lesson events (the calls `ci` picks and the answers
`ai` picks) taken out (`Unlessoned`), and every record that came from below
with `P` (`FromBelow`). -/
def recordedRel (ci : Q' → Bool) (ai : A' → Bool) (P : Bl' → Prop)
    (Rel : S → List E → List (Ev Bl' Ab'' Rq' Ur' Rd' Rf'' Q' A' N') → Prop) :
    S → List E → List (Ev Bl' Ab'' Rq' Ur' Rd' Rf'' Q' A' N') → Prop :=
  fun t l h => Unlessoned ci ai (fun t h => Rel t l h) t h ∧ FromBelow P h

/-- Within the calls at `T`, the recorded relation is the relation within
them, read with the lessons taken out and what came from below kept. -/
theorem within_recordedRel {B U W D : Type} (ci : Q' → Bool) (ai : A' → Bool) (P : Bl' → Prop)
    (Rel : S → List E → List (Ev Bl' Ab'' Rq' Ur' Rd' Rf'' Q' A' N') → Prop) (r : Rfc E B U W D)
    (g : List E) (T : U64) :
    Within (recordedRel ci ai P Rel) r g T =
      fun s h => Unlessoned ci ai (Within Rel r g T) s h ∧ FromBelow P h := by
  funext s h
  apply propext
  constructor
  · rintro ⟨l, ⟨⟨h', rel, e⟩, fb⟩, st⟩
    exact ⟨⟨h', ⟨l, rel, st⟩, e⟩, fb⟩
  · rintro ⟨⟨h', ⟨l, rel, st⟩, e⟩, fb⟩
    exact ⟨l, ⟨⟨h', rel, e⟩, fb⟩, st⟩

/-- Nothing picked and nothing asked of what came from below: the recorded
relation is the relation. -/
theorem recordedRel_none (Rel : S → List E → List (Ev Bl' Ab'' Rq' Ur' Rd' Rf'' Q' A' N') → Prop) :
    recordedRel (fun _ => false) (fun _ => false) (fun _ => True) Rel = Rel := by
  funext t l h
  apply propext
  constructor
  · rintro ⟨u, -⟩
    exact (unlessoned_none (fun t h => Rel t l h) t h).mp u
  · intro r
    exact ⟨(unlessoned_none (fun t h => Rel t l h) t h).mpr r, fromBelow_true h⟩

/-- The deferrals of a history are those with its lesson events taken out. -/
@[simp] theorem deferreds_unlesson (ci : Q' → Bool) (ai : A' → Bool)
    (h : List (Ev Bl' Ab'' Rq' Ur' Rd' Rf'' Q' A' N')) :
    deferreds (unlesson ci ai h) = deferreds h :=
  filterMap_unlesson _ (by intro e he; cases e <;> first | rfl | simp [lessonEv] at he) h

end Recorded

/-- **The stack meets its RFC specs, the network layer's lessons recorded
and what came from below kept.** As `StackMeetsRfc`, with every related
state having the network layer related on its own history (its lessons
recorded as the calls they are) to what crossed it with the lesson events
taken out, every record it took from below with `P`
(`recordedRel ci ai P Rel₂`). With `ci` and `ai` picking nothing and `P`
true it is `StackMeetsRfc` (`StackMeetsRfcBelow.toStackMeetsRfc`,
`StackMeetsRfc.toBelow`). -/
structure StackMeetsRfcBelow {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    (num : layer.Routed Ab') (l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL)
    (l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂)
    (u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA)
    (u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB)
    (tell₂ : layer.Told L₂ Lesson₂) (read₂ : layer.Learns (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂)
    (tell₁ : layer.Told L Lesson₁) (read₁ : layer.Learns (layer.Chain L₂ (layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (layer.Either Rq₁ Rq₂) Rq₀ N) Lesson₁)
    (api₁ : Api L Q A) (api₂ : Api L₂ Q₂ A₂) (a₃ : Api A₀ Q₃ X₃) (a₄ : Api B₀ Q₄ X₄)
    (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
    (r₂ : Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N) (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂)
      (Item Rq Ur))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf'))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf'))
    (b₁ b₂ b₃ b₄ : Nat) (back : Rf → Bl → Prop) (bk₁ : Ur → Ab → Prop) (bk₂ : Rf' → Ab' → Prop)
    (u₃ : Ur₁ → Ab₁ → Prop) (u₄ : Ur₂ → Ab₂ → Prop)
    (ci : Q₂ → Bool) (ai : A₂ → Bool) (P : Ab → Prop)
    (Rel : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB →
      List (Part E₁ E₂ E₃ E₄) → List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N) → Prop)
    (sz₀ : Rd → Nat → Prop := fun _ _ => True) (sz₁ : Rq → Nat → Prop := fun _ _ => True)
    (sz₂ : Rq₀ → Nat → Prop := fun _ _ => True) (sz₃ : Rq₁ → Nat → Prop := fun _ _ => True)
    (sz₄ : Rq₂ → Nat → Prop := fun _ _ => True) (ev₃ : Option (Ab' → Prop) := none)
    (ev₄ : Option (Ab' → Prop) := none) (al₂ : Bool := false) : Prop where
  /-- Each layer meets its own RFC spec, and every related state has each
  layer related to its part of the log and to what crossed its own sides,
  the network layer on its own history with the lesson events taken out
  and what came from below kept, the parts linked. -/
  parts : ∃ (Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop)
      (Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop)
      (Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop)
      (Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop),
    MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ ∧
    MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂ ∧
    MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ false ev₃ ∧
    MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ false ev₄ ∧
    ∀ {s g H}, Rel s g H →
      StackRel num l₁ l₂ u₁ u₂ tell₂ read₂ Rel₁ (recordedRel ci ai P Rel₂) Rel₃ Rel₄ g s H
  /-- Every call of the stack at `T` returns and keeps the relation, each
  part's events timed at the clock it reads at `T`, its log kept finishable
  from it. -/
  step : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
    Lawful (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (b₁ + (b₂ + max b₃ b₄)) back
      (pairBackUp u₃ u₄) (StackWithin r₁ r₂ r₃ r₄ Rel g T) (pairSized sz₃ sz₄) sz₀ (fun now => now = T)
      (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂)
  /-- A refusal from above of a record the stack handed up, at `T`, is
  taken, keeping the same. -/
  answers : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
    Answers (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (pairBackUp u₃ u₄) (StackWithin r₁ r₂ r₃ r₄ Rel g T)
      (fun now => now = T)

/-! ### From the four layers, the network layer's lessons recorded -/

section MeetsBelow

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type} {al₂ : Bool}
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

/-- **The four layers give the stack's form, the network layer's lessons
recorded and what came from below kept.** As `stack_meets_rfc_ev`, with the
network layer `l₂` joined by its relation within the calls at `T` read with
its lesson events taken out (`Unlessoned ci ai`: telling it what the
transports learned is its API call, recorded with its answer), and with
every record the lowest layer hands up having `P` (`hand₁`), so that the
handoff fact asked of the network layer (`hand₂`) may use what came from
below (`FromBelow P`). -/
theorem stack_meets_rfc_below
    {ci : Q₂ → Bool} {ai : A₂ → Bool} {P : Ab → Prop}
    {valid₁ : Lesson₁ → Prop} {valid₂ : Lesson₂ → Prop}
    (inner : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂ (Unlessoned ci ai (Within Rel₂ r₂ (middles g) T))
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂)
    (outer : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁)
          (fun s h => Unlessoned ci ai (Within Rel₂ r₂ (middles g) T) s h ∧ FromBelow P h)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁)
    (ri : ∀ g T, (inner g T).Operations) (ro : ∀ g T, (outer g T).Operations)
    (rsi : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)) (fun now => now = T))
    (rso : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁)
          (fun s h => Unlessoned ci ai (Within Rel₂ r₂ (middles g) T) s h ∧ FromBelow P h)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))) (fun now => now = T))
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ false ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ false ev₄)
    (hand₁ : HandsOff (fun s h => ∃ l, Rel₁ s l h) P)
    (hand₂ : HandsOff (fun s h => (∃ l, Rel₂ s l h) ∧ FromBelow P h)
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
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
      StackMeetsRfcBelow num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃
        b₄ back bk₁ bk₂ u₃ u₄ ci ai P Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ al₂ := by
  refine ⟨fun s g H => StackRel num l₁ l₂ u₁ u₂ tell₂ read₂ Rel₁ (recordedRel ci ai P Rel₂) Rel₃ Rel₄ g s H,
    ?_, ?_⟩
  · exact ⟨[], [], start₁, ⟨[], [], ⟨⟨[], start₂, rfl⟩, fromBelow_nil⟩, ⟨[], [], start₃, start₄, .nil⟩,
      Linked.nil, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, Linked.nil,
      rfl, rfl, rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  have lawful : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      Lawful (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (b₁ + (b₂ + max b₃ b₄)) back
        (pairBackUp u₃ u₄)
        (StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (Within Rel₁ r₁ (bottoms g) T)
          (Within (recordedRel ci ai P Rel₂) r₂ (middles g) T)
          (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairSized sz₃ sz₄) sz₀ (fun now => now = T) (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) ∧
      Answers (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (pairBackUp u₃ u₄)
        (StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (Within Rel₁ r₁ (bottoms g) T)
          (Within (recordedRel ci ai P Rel₂) r₂ (middles g) T)
          (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (fun now => now = T) := by
    intro g T
    rw [within_recordedRel]
    have w₁ := m₁.lawfulWithin (bottoms g) T
    have w₂ := ((m₂.lawfulWithin (middles g) T).unlessoned (ci := ci) (ai := ai)).fromBelow (P := P)
    have a₂ := ((m₂.answersWithin (middles g) T).unlessoned (ci := ci) (ai := ai)).fromBelow (P := P)
    have w₃ := m₃.lawfulWithin (firsts g) T
    have w₄ := m₄.lawfulWithin (seconds g) T
    have pw₂ : PadsNothing l₂ (fun t => ∃ h,
        Unlessoned ci ai (Within Rel₂ r₂ (middles g) T) t h ∧ FromBelow P h) :=
      fun s prepared rq hd ⟨_, ⟨h', ⟨l, rel, _⟩, _⟩, _⟩ e => p₂ s prepared rq hd ⟨l, h', rel⟩ e
    have pw₃ : PadsNothing u₁ (fun t => ∃ h, Within Rel₃ r₃ (firsts g) T t h) :=
      fun s prepared rq hd ⟨h, l, rel, _⟩ e => p₃ s prepared rq hd ⟨l, h, rel⟩ e
    have pw₄ : PadsNothing u₂ (fun t => ∃ h, Within Rel₄ r₄ (seconds g) T t h) :=
      fun s prepared rq hd ⟨h, l, rel, _⟩ e => p₄ s prepared rq hd ⟨l, h, rel⟩ e
    have hand₂' : HandsOff (fun s h => Unlessoned ci ai (Within Rel₂ r₂ (middles g) T) s h ∧ FromBelow P h)
        (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x) := by
      rintro s h x ⟨⟨h', ⟨l, rel, _⟩, rfl⟩, fb⟩ mem
      exact hand₂ s h' x ⟨⟨l, rel⟩, (fromBelow_unlesson ci ai h').mp fb⟩ (List.mem_of_mem_filter mem)
    have hand₁' : HandsOff (Within Rel₁ r₁ (bottoms g) T) (fun b => evidenceOk none b ∧ P b) :=
      fun s h x ⟨l, rel, _⟩ mem => ⟨trivial, hand₁ s h x ⟨l, rel⟩ mem⟩
    have hp := pair_lawful (num := num) w₃ w₄ fwd₃ fwd₄ total
    have hap := pair_answers (num := num) w₃ w₄ (m₃.answersWithin _ T) (m₄.answersWithin _ T) total
    have pp := pair_padsNothing (num := num) pw₃ pw₄
    have resi := ((rsi g T).unlessoned ci ai).fromBelow (P := P)
    have hi := chain_lawful (inner g T).fromBelow.toHeldLessons (ri g T) resi w₂ a₂ hp pp .none (by omega) hand₂'
    have hai := chain_answers (inner g T).fromBelow resi w₂ a₂ hp hap hand₂'
    exact ⟨chain_lawful (outer g T).toHeldLessons (ro g T) (rso g T) w₁ (m₁.answersWithin _ T) hi
        (chain_padsNothing w₂ hp (by omega) pw₂ pp) .none hb hand₁',
      chain_answers (outer g T) (rso g T) w₁ (m₁.answersWithin _ T) hi hai hand₁'⟩
  have same : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      StackWithin r₁ r₂ r₃ r₄
          (fun s g H => StackRel num l₁ l₂ u₁ u₂ tell₂ read₂ Rel₁ (recordedRel ci ai P Rel₂) Rel₃ Rel₄ g s H) g T =
        StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (Within Rel₁ r₁ (bottoms g) T)
          (Within (recordedRel ci ai P Rel₂) r₂ (middles g) T)
          (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T) :=
    fun g T => funext fun s => funext fun H => propext (stackWithin_iff (tell₂ := tell₂) (read₂ := read₂) g T s H)
  exact ⟨⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, fun h => h⟩,
    fun g T => by rw [same]; exact (lawful g T).1, fun g T => by rw [same]; exact (lawful g T).2⟩

end MeetsBelow

/-! ### What the recorded form gives -/

section GivesBelow

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type} {al₂ : Bool}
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
  {ci : Q₂ → Bool} {ai : A₂ → Bool} {P : Ab → Prop}

/-- `StackMeetsRfc` is the recorded form with nothing picked and nothing
asked of what came from below. -/
theorem StackMeetsRfc.toBelow
    (hm : StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄) :
    StackMeetsRfcBelow num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄
      back bk₁ bk₂ u₃ u₄ (fun _ => false) (fun _ => false) (fun _ => True) Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ := by
  obtain ⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, parts⟩ := hm.parts
  exact ⟨⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, fun r => by rw [recordedRel_none]; exact parts r⟩,
    hm.step, hm.answers⟩

/-- The recorded form with nothing picked and nothing asked of what came
from below is `StackMeetsRfc`. -/
theorem StackMeetsRfcBelow.toStackMeetsRfc
    (hm : StackMeetsRfcBelow num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃
      b₄ back bk₁ bk₂ u₃ u₄ (fun _ => false) (fun _ => false) (fun _ => True) Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄) :
    StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ := by
  obtain ⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, parts⟩ := hm.parts
  exact ⟨⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, fun r => by have p := parts r; rwa [recordedRel_none] at p⟩,
    hm.step, hm.answers⟩

/-- One call of the stack at `T`, from a related state, brings it to a
related state, what crossed the stack grown (its new deferrals the ones the
call made), each part's log grown by events timed at the clock it reads at
`T`, finishable from it if it was. -/
theorem StackMeetsRfcBelow.call
    (hm : StackMeetsRfcBelow num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ ci ai P Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ al₂)
    {s s' : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {g : List (Part E₁ E₂ E₃ E₄)} {H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)}
    {T : U64} (rel : Rel s g H)
    {k : CallKind}
    (c : OneCall (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄) (pairSized sz₃ sz₄) T s s'
      k) :
    ∃ H', H <+: H' ∧ deferreds H' ⊆ deferreds H ++ k.made (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s T ∧
      StackWithin r₁ r₂ r₃ r₄ Rel g T s' H' :=
  (hm.step g T).oneCall (hm.answers g T) rfl c
    ⟨g, rel, Stamped.refl _ T, Stamped.refl _ T, Stamped.refl _ T, Stamped.refl _ T⟩

/-- **Every state the stack's calls reach is related.** -/
theorem StackMeetsRfcBelow.reach
    (hm : StackMeetsRfcBelow num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ ci ai P Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ al₂)
    {s₀ s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    (start : Rel s₀ [] [])
    (run : Reach (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s) :
    ∃ g H, Rel s g H :=
  run.oneCall (P := fun s => ∃ g H, Rel s g H) ⟨[], [], start⟩ fun _ _ ⟨g, H, rel⟩ c => by
    obtain ⟨H', -, -, g', rel', -⟩ := hm.call rel c
    exact ⟨g', H', rel'⟩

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
theorem StackMeetsRfcBelow.joined
    (hm : StackMeetsRfcBelow num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ ci ai P Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ al₂)
    {s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {g : List (Part E₁ E₂ E₃ E₄)} {H : List (StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N)}
    (rel : Rel s g H) :
    ∃ h₁ h₂ h₃ h₄, ∃ hI : List (Ev Ab (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂)
        (layer.Either Ur₁ Ur₂) Rq Ur (layer.Either Q₃ Q₄) (layer.Either X₃ X₄) N), ∃ Hp,
      Joined r₁ rd₁ r₂ rd₂ (bottoms g) h₁ (middles g) h₂ ∧
      JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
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
      deferreds h₄ ⊆ deferreds H := by
  obtain ⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, parts⟩ := hm.parts
  obtain ⟨h₁, hI, rel₁, ⟨h₂s, Hp, ⟨⟨h₂, rel₂, hs⟩, -⟩, ⟨h₃, h₄, rel₃, rel₄, mg⟩, lk₂, eb₂, ev₂, ed₂, eu₂, ea₂,
    eh₂, kd₂⟩, lk₁, eb₁, ev₁, ed₁, eu₁, ea₁, eh₁, kd₁⟩ := parts rel
  refine ⟨h₁, h₂, h₃, h₄, hI, Hp,
    ⟨m₁.kept rel₁, m₂.kept rel₂, ⟨lk₁.up.trans (by rw [ev₂, ← hs, came_unlesson]),
      lk₁.down.trans (by rw [ed₂, ← hs, downs_unlesson])⟩⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, hs ▸ lk₂.records, mg⟩, eb₁, ev₁, ed₁, ea₁.trans ea₂, eu₁, eu₂,
    eh₁, eh₂, kd₁.lower,
    by rw [← deferreds_unlesson ci ai h₂, hs]; exact List.Subset.trans kd₂.lower kd₁.upper,
    List.Subset.trans mg.deferreds_first (List.Subset.trans kd₂.upper kd₁.upper),
    List.Subset.trans mg.deferreds_second (List.Subset.trans kd₂.upper kd₁.upper)⟩

/-- **No deadline missed when polled.** On a driven run of the stack's
calls from a related start (each call no earlier than the one before and no
later than the wake the stack asked for), with RFC specs that ask nothing
by time 0 of a side that did nothing, the state reached at the time `T` of
the last call is related to a log and to what crossed the stack `H`, whose
deferrals are all ones the run made (`D`), and each part of the log missed
no deadline its RFC spec set before `T`: every event of the part is at `T`
or before, and the part can still be finished from `T`. The deadlines are
the ones the part's own RFC spec sets, deferrals in its log included. -/
theorem StackMeetsRfcBelow.on_time
    (hm : StackMeetsRfcBelow num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄ r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back
      bk₁ bk₂ u₃ u₄ ci ai P Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ al₂)
    {s₀ s : StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {T : Nat} (start : Rel s₀ [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0) (fin₃ : r₃.Recoverable [] 0)
    (fin₄ : r₄.Recoverable [] 0)
    {D : List Nat}
    (run : DrivenReach (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁) (stackApi a₃ a₄) (pairBackUp u₃ u₄)
      (pairSized sz₃ sz₄) (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s₀ T s D) :
    ∃ g H, Rel s g H ∧ deferreds H ⊆ D ∧ OnTimeAt r₁ (bottoms g) T ∧
      OnTimeAt r₂ (middles g) T ∧ OnTimeAt r₃ (firsts g) T ∧ OnTimeAt r₄ (seconds g) T := by
  obtain ⟨Rel₁, Rel₂, Rel₃, Rel₄, m₁, m₂, m₃, m₄, parts⟩ := hm.parts
  induction run with
  | start =>
    exact ⟨[], [], start, by simp, by simpa using OnTimeAt.start fin₁,
      by simpa using OnTimeAt.start fin₂, by simpa using OnTimeAt.start fin₃,
      by simpa using OnTimeAt.start fin₄⟩
  | @step T s s' now D k _ le wk c ih =>
    obtain ⟨g, H, rel, dH, o₁, o₂, o₃, o₄⟩ := ih
    -- Time passes from `T` to the call's time, no later than the wake.
    have k₁ : ∀ {T s h}, AtTime Rel₁ r₁ (bottoms g) T s h → ∃ w, l₁.LayerInst.wake s = ok w :=
      fun ⟨r, _⟩ => let ⟨w, e, _⟩ := m₁.wake r; ⟨w, e⟩
    have k₂ : ∀ {T s h}, AtTime (recordedRel ci ai P Rel₂) r₂ (middles g) T s h →
        ∃ w, l₂.LayerInst.wake s = ok w :=
      fun ⟨⟨⟨_, r, _⟩, _⟩, _⟩ => let ⟨w, e, _⟩ := m₂.wake r; ⟨w, e⟩
    have waits₂ : Waits l₂ (AtTime (recordedRel ci ai P Rel₂) r₂ (middles g)) :=
      fun ⟨⟨⟨h', rel, e⟩, fb⟩, good⟩ ew le before =>
        let ⟨rel', good'⟩ := m₂.waits (middles g) ⟨rel, good⟩ ew le before
        ⟨⟨⟨h', rel', e⟩, fb⟩, good'⟩
    have k₃ : ∀ {T s h}, AtTime Rel₃ r₃ (firsts g) T s h → ∃ w, u₁.LayerInst.wake s = ok w :=
      fun ⟨r, _⟩ => let ⟨w, e, _⟩ := m₃.wake r; ⟨w, e⟩
    have k₄ : ∀ {T s h}, AtTime Rel₄ r₄ (seconds g) T s h → ∃ w, u₂.LayerInst.wake s = ok w :=
      fun ⟨r, _⟩ => let ⟨w, e, _⟩ := m₄.wake r; ⟨w, e⟩
    have wP : Waits (pairT num u₂ u₁)
        (fun T => PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T)) :=
      pair_wait (IA := AtTime Rel₃ r₃ (firsts g))
      (IB := AtTime Rel₄ r₄ (seconds g)) (m₃.waits (firsts g)) (m₄.waits (seconds g)) k₃ k₄
    have kP : ∀ {T s h}, PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T) s h →
        ∃ w, (pairT num u₂ u₁).LayerInst.wake s = ok w :=
      fun i => pair_wake_of (IA := AtTime Rel₃ r₃ (firsts g)) (IB := AtTime Rel₄ r₄ (seconds g)) k₃ k₄ i
    have wI : Waits (chainT (pairT num u₂ u₁) l₂ tell₂ read₂)
        (fun T => ChainInv l₂ (pairT num u₂ u₁) (AtTime (recordedRel ci ai P Rel₂) r₂ (middles g) T)
          (PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T))) :=
      chain_wait (I₁ := AtTime (recordedRel ci ai P Rel₂) r₂ (middles g))
      (I₂ := fun T => PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T))
      waits₂ wP k₂ kP
    have kI : ∀ {T s h}, ChainInv l₂ (pairT num u₂ u₁) (AtTime (recordedRel ci ai P Rel₂) r₂ (middles g) T)
        (PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T)) s h →
        ∃ w, (chainT (pairT num u₂ u₁) l₂ tell₂ read₂).LayerInst.wake s = ok w :=
      fun i => chain_wake_of (I₁ := AtTime (recordedRel ci ai P Rel₂) r₂ (middles g)) (I₂ := fun T => PairInv num (AtTime Rel₃ r₃ (firsts g) T)
        (AtTime Rel₄ r₄ (seconds g) T)) k₂ kP i
    have wS : Waits (stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁)
        (fun T => StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (AtTime Rel₁ r₁ (bottoms g) T)
          (AtTime (recordedRel ci ai P Rel₂) r₂ (middles g) T) (AtTime Rel₃ r₃ (firsts g) T)
          (AtTime Rel₄ r₄ (seconds g) T)) :=
      chain_wait (I₁ := AtTime Rel₁ r₁ (bottoms g))
      (I₂ := fun T => ChainInv l₂ (pairT num u₂ u₁) (AtTime (recordedRel ci ai P Rel₂) r₂ (middles g) T)
        (PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T)))
      (m₁.waits (bottoms g)) wI k₁ kI
    have atT : StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (AtTime Rel₁ r₁ (bottoms g) T) (AtTime (recordedRel ci ai P Rel₂) r₂ (middles g) T)
        (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T) s H :=
      StackInv.mono (fun _ _ r => ⟨r, o₁⟩) (fun _ _ r => ⟨r, o₂⟩) (fun _ _ r => ⟨r, o₃⟩)
        (fun _ _ r => ⟨r, o₄⟩) (parts rel)
    obtain ⟨w, ew⟩ := chain_wake_of (tells := tell₁) (learns := read₁) (I₁ := AtTime Rel₁ r₁ (bottoms g))
      (I₂ := fun T => ChainInv l₂ (pairT num u₂ u₁) (AtTime (recordedRel ci ai P Rel₂) r₂ (middles g) T)
        (PairInv num (AtTime Rel₃ r₃ (firsts g) T) (AtTime Rel₄ r₄ (seconds g) T))) k₁ kI atT
    have atNow : StackInv num l₁ l₂ u₁ u₂ tell₂ read₂ (AtTime Rel₁ r₁ (bottoms g) (callTime now))
        (AtTime (recordedRel ci ai P Rel₂) r₂ (middles g) (callTime now)) (AtTime Rel₃ r₃ (firsts g) (callTime now))
        (AtTime Rel₄ r₄ (seconds g) (callTime now)) s H := by
      have := wk w ew
      by_cases c' : callTime now ≤ w.val
      · exact wS atT ew le c'
      · have e : callTime now = T := by omega
        rw [e]; exact atT
    obtain ⟨⟨-, -, n₁⟩, ⟨-, -, n₂⟩, ⟨-, -, n₃⟩, ⟨-, -, n₄⟩⟩ := atNow.leaves
    -- The call at that time keeps every part on time.
    obtain ⟨H', -, dH', g', rel', st₁, st₂, st₃, st₄⟩ := hm.call rel c
    have grow : ∀ {E B U W D : Type} {r : Rfc E B U W D} {l l' : List E},
        OnTimeAt r l (callTime now) → Stamped r l now l' → OnTimeAt r l' (callTime now) := by
      intro E B U W D r l l' o ⟨es, e, at', on⟩
      rw [o.clock] at at' on
      rw [e]; exact o.step at' on
    -- Every deferral recorded in what crossed is one the run made.
    have dD : deferreds H' ⊆ D ++ k.made (stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s now :=
      List.Subset.trans dH' (List.append_subset.mpr ⟨List.Subset.trans dH
        (List.subset_append_left _ _), List.subset_append_right _ _⟩)
    exact ⟨g', H', rel', dD, grow n₁ st₁, grow n₂ st₂, grow n₃ st₃, grow n₄ st₄⟩

end GivesBelow

/-! ### The four layers on a driven run, recorded -/

section DrivenBelow

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type} {al₂ : Bool}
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

/-- **The four-layer stack on a driven run, the network layer's lessons
recorded and what came from below kept.** As `stack_on_time`, from
`stack_meets_rfc_below`; the network layer joined to the pair on its
history with the lesson events taken out (`JoinedPairRecorded`). As
`stack_on_time`: Four layers, each meeting its
own RFC spec, under the joins' side conditions, from layers just built:
every state a driven run of the stack's calls reaches at the time `T` of
its last call has every part's log allowed by its own RFC spec, taking
exactly what crossed its sides and making exactly what it handed over,
adjacent parts joined, and each part's log missed no deadline its RFC spec
set before `T`. Each part's deferral events each take a deferral
recorded in what crossed its sides (`Kept.below`, in `Joined` and
`JoinedPair`), and every one of those is one the run made (`D`): no part's
log holds a deferral the layer below did not answer. -/
theorem stack_on_time_below
    {ci : Q₂ → Bool} {ai : A₂ → Bool} {P : Ab → Prop}
    {valid₁ : Lesson₁ → Prop} {valid₂ : Lesson₂ → Prop}
    (inner : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₂ (pairT num u₂ u₁) tell₂ read₂ (Unlessoned ci ai (Within Rel₂ r₂ (middles g) T))
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))
        (pairBack bk₂) (pairBackUp u₃ u₄) (fun now => now = T) valid₂)
    (outer : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinLessons l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) tell₁ read₁ (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁)
          (fun s h => Unlessoned ci ai (Within Rel₂ r₂ (middles g) T) s h ∧ FromBelow P h)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)))
        bk₁ (pairBackUp u₃ u₄) (fun now => now = T) valid₁)
    (ri : ∀ g T, (inner g T).Operations) (ro : ∀ g T, (outer g T).Operations)
    (rsi : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₂ (pairT num u₂ u₁) (Within Rel₂ r₂ (middles g) T)
        (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T)) (fun now => now = T))
    (rso : ∀ (g : List (Part E₁ E₂ E₃ E₄)) (T : U64),
      JoinResolution l₁ (chainT (pairT num u₂ u₁) l₂ tell₂ read₂) (Within Rel₁ r₁ (bottoms g) T)
        (ChainInv l₂ (pairT num u₂ u₁)
          (fun s h => Unlessoned ci ai (Within Rel₂ r₂ (middles g) T) s h ∧ FromBelow P h)
          (PairInv num (Within Rel₃ r₃ (firsts g) T) (Within Rel₄ r₄ (seconds g) T))) (fun now => now = T))
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ false ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ false ev₄)
    (hand₁ : HandsOff (fun s h => ∃ l, Rel₁ s l h) P)
    (hand₂ : HandsOff (fun s h => (∃ l, Rel₂ s l h) ∧ FromBelow P h)
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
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
      JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num s.upper.upper.first_number s.upper.upper.second_number
        g₂ h₂ g₃ h₃ g₄ h₄ Hp ∧
      belows H = belows h₁ ∧ came H = came h₁ ∧ downs H = downs h₁ ∧ aboves H = aboves Hp ∧
      deferreds H ⊆ D ∧ deferreds h₁ ⊆ D ∧ deferreds h₂ ⊆ D ∧ deferreds h₃ ⊆ D ∧
      deferreds h₄ ⊆ D ∧
      OnTimeAt r₁ g₁ T ∧ OnTimeAt r₂ g₂ T ∧ OnTimeAt r₃ g₃ T ∧ OnTimeAt r₄ g₄ T := by
  obtain ⟨Rel, st, hm⟩ := stack_meets_rfc_below (u₃ := u₃) (u₄ := u₄) (sz₀ := sz₀) (sz₁ := sz₁)
    (sz₂ := sz₂) (sz₃ := sz₃) (sz₄ := sz₄) inner outer ri ro rsi rso m₁ m₂ m₃ m₄ hand₁ hand₂ p₂ p₃ p₄ total hb fwd₃ fwd₄
    start₁ start₂ start₃ start₄
  obtain ⟨g, H, rel, dH, o₁, o₂, o₃, o₄⟩ := hm.on_time st fin₁ fin₂ fin₃ fin₄ run
  obtain ⟨h₁, h₂, h₃, h₄, -, Hp, j, jp, eb, ec, ed, ea, -, -, -, -, d₁, d₂, d₃, d₄⟩ := hm.joined rel
  exact ⟨_, h₁, _, h₂, _, h₃, _, h₄, Hp, H, j, jp, eb, ec, ed, ea, dH, List.Subset.trans d₁ dH, List.Subset.trans d₂ dH,
    List.Subset.trans d₃ dH, List.Subset.trans d₄ dH, o₁, o₂, o₃, o₄⟩

end DrivenBelow

end Stack

#print axioms stack_meets_rfc_below
#print axioms StackMeetsRfcBelow.reach
#print axioms StackMeetsRfcBelow.joined
#print axioms StackMeetsRfcBelow.on_time
#print axioms stack_on_time_below

end Calls
end Machines
