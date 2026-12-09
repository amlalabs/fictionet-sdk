import StackProofs.Lemmas.Driven.Joins

/-! # Joins grow by what goes up

One crossing at a time, as `chain_arrive`, `chain_pull`, `pair_arrive` and
`pair_pull` (`LayerJoin.lean`) grow the logs of a chain and a pair: a frame
offered to the link from below (taken, left, or a SEND error of the device);
a record or SEND error the link hands up to IP; a record IP hands up to the
transport its number names, or refuses with `Neither`; a SEND error IP
hands up to a transport; and what a transport hands up out of the stack.
A refusal answered down is in `Down.lean`. -/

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

/-! ## Below the link -/

/-- The link took a frame from below: so did the stack. -/
theorem Joins.taken (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (b : Bl) :
    Joins num n₁ n₂ (h₁ ++ [.below b]) h₂ hp h₃ h₄ (H ++ [.below b]) := by
  simpa using j.append (e₁ := [.below b]) (e₂ := []) (ep := []) (e₃ := []) (e₄ := []) (E := [.below b])
    ⟨⟨by simp, by simp⟩, Passed.nil, .nil, by simp, by simp, by simp, by simp, by simp⟩

/-- A frame was offered to the link and not taken: to the stack too. -/
theorem Joins.offered (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (b : Bl) :
    Joins num n₁ n₂ (h₁ ++ [.offered b]) h₂ hp h₃ h₄ (H ++ [.offered b]) := by
  simpa using j.append (e₁ := [.offered b]) (e₂ := []) (ep := []) (e₃ := []) (e₄ := []) (E := [.offered b])
    ⟨⟨by simp, by simp⟩, Passed.nil, .nil, by simp, by simp, by simp, by simp, by simp⟩

/-- The device answered the link's SEND with an error: the stack took it
from below. -/
theorem Joins.unsent (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (f : N) :
    Joins num n₁ n₂ (h₁ ++ [.unsent f]) h₂ hp h₃ h₄ (H ++ [.unsent f]) := by
  simpa using j.append (e₁ := [.unsent f]) (e₂ := []) (ep := []) (e₃ := []) (e₄ := []) (E := [.unsent f])
    ⟨⟨by simp, by simp⟩, Passed.nil, .nil, by simp, by simp, by simp, by simp, by simp⟩

/-! ## From the link to IP -/

/-- The link handed a record up and IP took it. -/
theorem Joins.linkUp (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (x : Ab) :
    Joins num n₁ n₂ (h₁ ++ [.up (.record x)]) (h₂ ++ [.below x]) hp h₃ h₄ H := by
  simpa using j.append (e₁ := [.up (.record x)]) (e₂ := [.below x]) (ep := []) (e₃ := []) (e₄ := []) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, .nil, by simp, by simp, by simp, by simp, by simp⟩

/-- The link handed a record up and IP left it (no room while it owed an
output). -/
theorem Joins.linkUpOffered (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (x : Ab) :
    Joins num n₁ n₂ (h₁ ++ [.up (.record x)]) (h₂ ++ [.offered x]) hp h₃ h₄ H := by
  simpa using j.append (e₁ := [.up (.record x)]) (e₂ := [.offered x]) (ep := []) (e₃ := []) (e₄ := []) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, .nil, by simp, by simp, by simp, by simp, by simp⟩

/-- The link can never send IP's unit: it hands the SEND's error up, and IP
takes it. -/
theorem Joins.linkNever (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (f : N) :
    Joins num n₁ n₂ (h₁ ++ [.up (.never f)]) (h₂ ++ [.unsent f]) hp h₃ h₄ H := by
  simpa using j.append (e₁ := [.up (.never f)]) (e₂ := [.unsent f]) (ep := []) (e₃ := []) (e₄ := []) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, .nil, by simp, by simp, by simp, by simp, by simp⟩

/-! ## From IP to the transports -/

/-- IP handed up a record of the first transport's number, which took it. -/
theorem Joins.ipUpFirst (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (y : Ab')
    (hn : num.protocol y = ok n₁) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.up (.record y)]) (hp ++ [.below y]) (h₃ ++ [.below y]) h₄ H := by
  have mg := Merge.first (Ab₂ := Ab₄) (Rq₂ := Rq₄) (Ur₂ := Ur₄) (Q₂ := Q₄) (X₂ := X₄)
    [(.below y : Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp [hn])
  simpa using j.append (e₁ := []) (e₂ := [.up (.record y)]) (ep := [.below y]) (e₃ := [.below y]) (e₄ := []) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-- IP handed up a record of the first transport's number, which left it. -/
theorem Joins.ipUpFirstOffered (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (y : Ab')
    (hn : num.protocol y = ok n₁) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.up (.record y)]) (hp ++ [.offered y]) (h₃ ++ [.offered y]) h₄ H := by
  have mg := Merge.first (Ab₂ := Ab₄) (Rq₂ := Rq₄) (Ur₂ := Ur₄) (Q₂ := Q₄) (X₂ := X₄)
    [(.offered y : Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp [hn])
  simpa using j.append (e₁ := []) (e₂ := [.up (.record y)]) (ep := [.offered y]) (e₃ := [.offered y]) (e₄ := []) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-- IP handed up a record of the second transport's number (not the
first's), which took it. -/
theorem Joins.ipUpSecond (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (y : Ab')
    (hn : num.protocol y = ok n₂) (hne : n₂ ≠ n₁) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.up (.record y)]) (hp ++ [.below y]) h₃ (h₄ ++ [.below y]) H := by
  have mg := Merge.second (Ab₁ := Ab₃) (Rq₁ := Rq₃) (Ur₁ := Ur₃) (Q₁ := Q₃) (X₁ := X₃)
    [(.below y : Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp [hn, hne])
  simpa using j.append (e₁ := []) (e₂ := [.up (.record y)]) (ep := [.below y]) (e₃ := []) (e₄ := [.below y]) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-- IP handed up a record of the second transport's number, which left it. -/
theorem Joins.ipUpSecondOffered (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (y : Ab')
    (hn : num.protocol y = ok n₂) (hne : n₂ ≠ n₁) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.up (.record y)]) (hp ++ [.offered y]) h₃ (h₄ ++ [.offered y]) H := by
  have mg := Merge.second (Ab₁ := Ab₃) (Rq₁ := Rq₃) (Ur₁ := Ur₃) (Q₁ := Q₃) (X₁ := X₃)
    [(.offered y : Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp [hn, hne])
  simpa using j.append (e₁ := []) (e₂ := [.up (.record y)]) (ep := [.offered y]) (e₃ := []) (e₄ := [.offered y]) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-- IP handed up a record of neither transport's number: it is refused
with `Neither`, which holds it, and IP takes the refusal. -/
theorem Joins.ipUpNeither (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (y : Ab') (n : U8)
    (hn : num.protocol y = ok n) (ne₁ : n ≠ n₁) (ne₂ : n ≠ n₂) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.up (.record y), .above (.refusal (.Neither y))])
      (hp ++ [.below y, .down (.refusal (.Neither y))]) h₃ h₄ H := by
  have mg := Merge.neither (Ab₁ := Ab₃) (Ab₂ := Ab₄) (Rq₁ := Rq₃) (Rq₂ := Rq₄) (Ur₁ := Ur₃)
    (Ur₂ := Ur₄) (Rd := Rq₀) (Rf := Rf') (Q₁ := Q₃) (Q₂ := Q₄) (X₁ := X₃) (X₂ := X₄) (N := N)
    y n (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂)) hn ne₁ ne₂
  simpa using j.append (e₁ := []) (e₂ := [.up (.record y), .above (.refusal (.Neither y))]) (ep := [.below y, .down (.refusal (.Neither y))]) (e₃ := []) (e₄ := []) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa using mg, by simp, by simp, by simp, by simp, by simp⟩

/-- IP can never send the first transport's unit: it hands the SEND's
error up, and the first transport takes it. -/
theorem Joins.ipNeverFirst (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (f : N) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.up (.never f)]) (hp ++ [.unsent f]) (h₃ ++ [.unsent f]) h₄ H := by
  have mg := Merge.first (Ab₂ := Ab₄) (Rq₂ := Rq₄) (Ur₂ := Ur₄) (Q₂ := Q₄) (X₂ := X₄)
    [(.unsent f : Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := [.up (.never f)]) (ep := [.unsent f]) (e₃ := [.unsent f]) (e₄ := []) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-- IP can never send the second transport's unit: the same, to the second
transport. -/
theorem Joins.ipNeverSecond (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (f : N) :
    Joins num n₁ n₂ h₁ (h₂ ++ [.up (.never f)]) (hp ++ [.unsent f]) h₃ (h₄ ++ [.unsent f]) H := by
  have mg := Merge.second (Ab₁ := Ab₃) (Rq₁ := Rq₃) (Ur₁ := Ur₃) (Q₁ := Q₃) (X₁ := X₃)
    [(.unsent f : Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := [.up (.never f)]) (ep := [.unsent f]) (e₃ := []) (e₄ := [.unsent f]) (E := [])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-! ## Out of the top of the stack -/

/-- The first transport handed something up (a record, an API call's
answer, a SEND's error): the stack did, tagged with the first. -/
theorem Joins.firstUp (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (t : Told Ab₃ X₃ N) :
    Joins num n₁ n₂ h₁ h₂ (hp ++ [.up (t.lift .First .First)]) (h₃ ++ [.up t]) h₄
      (H ++ [.up (t.lift .First .First)]) := by
  have mg := Merge.first (Ab₂ := Ab₄) (Rq₂ := Rq₄) (Ur₂ := Ur₄) (Q₂ := Q₄) (X₂ := X₄)
    [(.up t : Ev Ab' Ab₃ Rq₃ Ur₃ Rq₀ Rf' Q₃ X₃ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := []) (ep := [.up (t.lift .First .First)]) (e₃ := [.up t]) (e₄ := []) (E := [.up (t.lift .First .First)])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

/-- The second transport handed something up: the stack did, tagged with
the second. -/
theorem Joins.secondUp (j : Joins num n₁ n₂ h₁ h₂ hp h₃ h₄ H) (t : Told Ab₄ X₄ N) :
    Joins num n₁ n₂ h₁ h₂ (hp ++ [.up (t.lift .Second .Second)]) h₃ (h₄ ++ [.up t])
      (H ++ [.up (t.lift .Second .Second)]) := by
  have mg := Merge.second (Ab₁ := Ab₃) (Rq₁ := Rq₃) (Ur₁ := Ur₃) (Q₁ := Q₃) (X₁ := X₃)
    [(.up t : Ev Ab' Ab₄ Rq₄ Ur₄ Rq₀ Rf' Q₄ X₄ N)] (Merge.nil (num := num) (n₁ := n₁) (n₂ := n₂))
    (by simp)
  simpa using j.append (e₁ := []) (e₂ := []) (ep := [.up (t.lift .Second .Second)]) (e₃ := []) (e₄ := [.up t]) (E := [.up (t.lift .Second .Second)])
    ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simpa [Ev.lift] using mg, by simp, by simp, by simp, by simp, by simp⟩

end StackDriven
