import StackProofs.Lemmas.Driven.Joins

/-! # Joins grow by what goes down

One crossing at a time, as `chain_header`, `chain_prepare` and
`pair_prepare` (`LayerJoin.lean`) grow the logs of a chain and a pair: what
the stack is asked from above, which a transport takes; what a transport
hands down to IP (a unit, a SEND request it can never carry out, a
refusal of a record IP handed it); what IP hands down to the link; and what
the link hands down out of the stack. With the two from `Up.lean` this
covers each kind of item crossing each side: a unit down wrapped is
`firstAbove`, `firstDown`, `ipDown`, `linkDown`; a request refused is
`ipDown` of the request followed by `linkNever`; a record up refused is
`linkUp` followed by `ipDown` of the refusal. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {Bl Ab Rq Ur Rd Rf Q₁ A₁ Ab' Rq₀ Rf' Q₂ A₂ Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Q₃ Q₄ X₃ X₄ N : Type}
  {num : layer.Routed Ab'} {n₁ n₂ : U8}
  {h₁ : List (Ev Bl Ab Rq Ur Rd Rf Q₁ A₁ N)}
  {h₂ : List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N)}
  {hp : List (PairEv Ab' Rq₀ Rf' Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Q₃ Q₄ X₃ X₄ N)}
  {h₃ : List (Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)} {h₄ : List (Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)}
  {H : List (StackEv Bl Ab₃ Ab₄ Rq₃ Rq₄ Ur₃ Ur₄ Rd Rf Q₃ X₃ Q₄ X₄ N)}

/-! ## Into the top of the stack -/

/-- The stack was asked something from above for the first transport (a
unit, a refusal of a record it handed up, an API call, a SEND request), and
the first transport took it. -/
theorem Joins.firstAbove (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (w : Asked Rq₃ Ur₃ Q₃) :
    Joins num n₁ n₂ h₁ h₂ (hp ++ [.above (w.lift .First .First .First)]) (h₃ ++ [.above w]) h₄
      (H ++ [.above (w.lift .First .First .First)]) := by
  have mg := Merge.first (Ab₂ := Ab₄) (Rq₂ := Rq₄) (Ur₂ := Ur₄) (Q₂ := Q₄) (X₂ := X₄)
    [(.above w : Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := []) (ep := [.above (w.lift .First .First .First)])
    (e₃ := [.above w]) (e₄ := []) (E := [.above (w.lift .First .First .First)])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp,
      by simp, by simp⟩

/-- The same for the second transport. -/
theorem Joins.secondAbove (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (w : Asked Rq₄ Ur₄ Q₄) :
    Joins num n₁ n₂ h₁ h₂ (hp ++ [.above (w.lift .Second .Second .Second)]) h₃ (h₄ ++ [.above w])
      (H ++ [.above (w.lift .Second .Second .Second)]) := by
  have mg := Merge.second (Ab₁ := Ab₃) (Rq₁ := Rq₃) (Ur₁ := Ur₃) (Q₁ := Q₃) (X₁ := X₃)
    [(.above w : Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := []) (ep := [.above (w.lift .Second .Second .Second)])
    (e₃ := []) (e₄ := [.above w]) (E := [.above (w.lift .Second .Second .Second)])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp,
      by simp, by simp⟩

/-! ## From the transports to IP -/

/-- The first transport handed an item down (a unit, a SEND request, a
refusal of a record IP handed it), and IP took it from above; a refusal is
the first transport's own (`PairRefusal.Refused`). -/
theorem Joins.firstDown (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (d : Item Rq₀ Rf') :
    Joins num n₁ n₂ h₁ (h₂ ++ [.above (d.lift .Refused).asked]) (hp ++ [.down (d.lift .Refused)])
      (h₃ ++ [.down d]) h₄ H := by
  have mg := Merge.first (Ab₂ := Ab₄) (Rq₂ := Rq₄) (Ur₂ := Ur₄) (Q₂ := Q₄) (X₂ := X₄)
    [(.down d : Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := [.above (d.lift .Refused).asked])
    (ep := [.down (d.lift .Refused)]) (e₃ := [.down d]) (e₄ := []) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by cases d <;> simp [Item.lift, Item.asked]⟩,
      by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-- The same for the second transport. -/
theorem Joins.secondDown (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (d : Item Rq₀ Rf') :
    Joins num n₁ n₂ h₁ (h₂ ++ [.above (d.lift .Refused).asked]) (hp ++ [.down (d.lift .Refused)])
      h₃ (h₄ ++ [.down d]) H := by
  have mg := Merge.second (Ab₁ := Ab₃) (Rq₁ := Rq₃) (Ur₁ := Ur₃) (Q₁ := Q₃) (X₁ := X₃)
    [(.down d : Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := [.above (d.lift .Refused).asked])
    (ep := [.down (d.lift .Refused)]) (e₃ := []) (e₄ := [.down d]) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by cases d <;> simp [Item.lift, Item.asked]⟩,
      by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-! ## From IP to the link, and out of the bottom -/

/-- IP handed an item down (a unit, a SEND request, a refusal of a record
the link handed it), and the link took it from above. -/
theorem Joins.ipDown (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (d : Item Rq Ur) :
    Joins num n₁ n₂ (h₁ ++ [.above d.asked]) (h₂ ++ [.down d]) hp h₃ h₄ H := by
  simpa using j.append (e₁ := [.above d.asked]) (e₂ := [.down d]) (ep := []) (e₃ := [])
    (e₄ := []) (E := [])
    ⟨⟨by simp, by cases d <;> simp [Item.asked]⟩, ⟨by simp, by simp⟩, .nil, by simp, by simp,
      by simp, by simp, by simp⟩

/-- The link handed an item down (a frame, a SEND request the device can
never carry out): so did the stack. -/
theorem Joins.linkDown (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (d : Item Rd Rf) :
    Joins num n₁ n₂ (h₁ ++ [.down d]) h₂ hp h₃ h₄ (H ++ [.down d]) := by
  simpa using j.append (e₁ := [.down d]) (e₂ := []) (ep := []) (e₃ := []) (e₄ := [])
    (E := [.down d])
    ⟨⟨by simp, by simp⟩, Passed.nil, .nil, by simp, by simp, by simp, by simp, by simp⟩

end StackDriven
