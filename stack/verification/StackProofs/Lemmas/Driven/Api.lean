import StackProofs.Lemmas.Driven.Joins

/-! # Joins grow by API calls and by what crosses no join

A layer's own API calls and answers cross no join (`Passed` leaves them
out): the link's (`LinkCall::Address4` and the rest the stack makes when it
configures the link) and IP's (a learned path MTU) stay in that layer's
log alone; a transport's are the stack's own API, so they are what crossed
the stack's top side, tagged with the transport. Items that cross no side
(a held unit let go, `released`) stay in the layer's log. -/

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

/-! ## The link's and IP's own -/

/-- Items in the link's log that cross no join and no side of the stack:
nothing handed up or taken from above through the trait, nothing below or
down. -/
theorem Joins.linkLocal (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (e : List (Ev Bl Ab Rq Ur Rd Rf Q₁ A₁ N))
    (hu : handedUp e = []) (ha : fromAbove e = []) (hb : belows e = []) (hc : came e = [])
    (hd : downs e = []) :
    Joins num n₁ n₂ (h₁ ++ e) h₂ hp h₃ h₄ H := by
  simpa using j.append (e₁ := e) (e₂ := []) (ep := []) (e₃ := []) (e₄ := []) (E := [])
    ⟨⟨by simp [hu], by simp [ha]⟩, Passed.nil, .nil, by simp [hb], by simp [hc], by simp [hd],
      by simp, by simp⟩

/-- **A link API call is left out.** A call of the link's own API and its
answer are in the link's log alone. -/
theorem Joins.linkCall (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (q : Q₁) (x : A₁) :
    Joins num n₁ n₂ (h₁ ++ [.above (.call q), .up (.answer x)]) h₂ hp h₃ h₄ H :=
  j.linkLocal _ (by simp) (by simp) (by simp) (by simp) (by simp)

/-- A unit the link held, let go. -/
theorem Joins.linkReleased (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) :
    Joins num n₁ n₂ (h₁ ++ [.released]) h₂ hp h₃ h₄ H :=
  j.linkLocal _ (by simp) (by simp) (by simp) (by simp) (by simp)

/-- Items in IP's log that cross no join: nothing handed up or taken from
above through the trait, nothing from below or down. -/
theorem Joins.ipLocal (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H)
    (e : List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N))
    (hu : handedUp e = []) (ha : fromAbove e = []) (hc : came e = []) (hd : downs e = []) :
    Joins num n₁ n₂ h₁ (h₂ ++ e) hp h₃ h₄ H := by
  simpa using j.append (e₁ := []) (e₂ := e) (ep := []) (e₃ := []) (e₄ := []) (E := [])
    ⟨⟨by simp [hc], by simp [hd]⟩, ⟨by simp [hu], by simp [ha]⟩, .nil, by simp, by simp,
      by simp, by simp, by simp⟩

/-- **An IP API call is left out.** A call of IP's own API and its answer
are in IP's log alone. -/
theorem Joins.ipCall (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (q : Q₂) (x : A₂) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.above (.call q), .up (.answer x)]) hp h₃ h₄ H :=
  j.ipLocal _ (by simp) (by simp) (by simp) (by simp)

/-- A reassembled unit IP held, let go. -/
theorem Joins.ipReleased (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.released]) hp h₃ h₄ H :=
  j.ipLocal _ (by simp) (by simp) (by simp) (by simp)

/-! ## The transports' API: the stack's own -/

/-- A call of the first transport's API and its answer: the stack's, tagged
with the first. -/
theorem Joins.firstCall (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (q : Q₃) (x : X₃) :
    Joins num n₁ n₂ h₁ h₂ (hp ++ [.above (.call (.First q)), .up (.answer (.First x))])
      (h₃ ++ [.above (.call q), .up (.answer x)]) h₄
      (H ++ [.above (.call (.First q)), .up (.answer (.First x))]) := by
  have mg := Merge.first (Ab₂ := Ab₄) (Rq₂ := Rq₄) (Ur₂ := Ur₄) (Q₂ := Q₄) (X₂ := X₄)
    [(.above (.call q) : Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N), .up (.answer x)]
    (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂)) (by simp)
  simpa using j.append (e₁ := []) (e₂ := [])
    (ep := [.above (.call (.First q)), .up (.answer (.First x))])
    (e₃ := [.above (.call q), .up (.answer x)]) (e₄ := [])
    (E := [.above (.call (.First q)), .up (.answer (.First x))])
    ⟨Passed.nil, ⟨by simp, by simp⟩, by simpa [Ev.lift, Asked.lift, Told.lift] using mg, by simp,
      by simp, by simp, by simp, by simp⟩

/-- The same for the second transport. -/
theorem Joins.secondCall (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (q : Q₄) (x : X₄) :
    Joins num n₁ n₂ h₁ h₂ (hp ++ [.above (.call (.Second q)), .up (.answer (.Second x))]) h₃
      (h₄ ++ [.above (.call q), .up (.answer x)])
      (H ++ [.above (.call (.Second q)), .up (.answer (.Second x))]) := by
  have mg := Merge.second (Ab₁ := Ab₃) (Rq₁ := Rq₃) (Ur₁ := Ur₃) (Q₁ := Q₃) (X₁ := X₃)
    [(.above (.call q) : Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N), .up (.answer x)]
    (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂)) (by simp)
  simpa using j.append (e₁ := []) (e₂ := [])
    (ep := [.above (.call (.Second q)), .up (.answer (.Second x))]) (e₃ := [])
    (e₄ := [.above (.call q), .up (.answer x)])
    (E := [.above (.call (.Second q)), .up (.answer (.Second x))])
    ⟨Passed.nil, ⟨by simp, by simp⟩, by simpa [Ev.lift, Asked.lift, Told.lift] using mg, by simp,
      by simp, by simp, by simp, by simp⟩

/-- A unit the first transport held, let go. -/
theorem Joins.firstReleased (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) :
    Joins num n₁ n₂ h₁ h₂ (hp ++ [.released]) (h₃ ++ [.released]) h₄ H := by
  have mg := Merge.first (Ab₂ := Ab₄) (Rq₂ := Rq₄) (Ur₂ := Ur₄) (Q₂ := Q₄) (X₂ := X₄)
    [(.released : Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := []) (ep := [.released]) (e₃ := [.released]) (e₄ := [])
    (E := []) ⟨Passed.nil, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp,
      by simp, by simp, by simp⟩

/-- A unit the second transport held, let go. -/
theorem Joins.secondReleased (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) :
    Joins num n₁ n₂ h₁ h₂ (hp ++ [.released]) h₃ (h₄ ++ [.released]) H := by
  have mg := Merge.second (Ab₁ := Ab₃) (Rq₁ := Rq₃) (Ur₁ := Ur₃) (Q₁ := Q₃) (X₁ := X₃)
    [(.released : Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := []) (ep := [.released]) (e₃ := []) (e₄ := [.released])
    (E := []) ⟨Passed.nil, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp,
      by simp, by simp, by simp⟩

end StackDriven
