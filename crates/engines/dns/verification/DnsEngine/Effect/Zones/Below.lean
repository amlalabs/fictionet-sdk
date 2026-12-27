import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `zones::below`, the one place proofs read it

`below x a y b` answers whether the name at `a` in `x` ends in the name at
`b` in `y`: false when it has fewer labels (`zones::labels`), else
`zones::same_name` of the name after skipping (`zones::skip`) the labels it
has in excess. `Below` states both outcomes; `below_effect` is the only proof
that reads the function. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Zones

/-- What `below x a y b` answers. -/
inductive Below (x : Slice Std.U8) (a : Std.Usize) (y : Slice Std.U8) (b : Std.Usize) :
    Bool → Prop
  /-- The name at `a` has fewer labels than the one at `b`. -/
  | fewer {mine theirs : Std.Usize} (labelsX : zones.labels x a = ok mine)
      (labelsY : zones.labels y b = ok theirs) (more : mine.val < theirs.val) : Below x a y b false
  /-- Its last `theirs` labels compared with the name at `b`. -/
  | compare {mine theirs excess start : Std.Usize} {r : Bool} (labelsX : zones.labels x a = ok mine)
      (labelsY : zones.labels y b = ok theirs) (enough : theirs.val ≤ mine.val)
      (diff : excess.val = mine.val - theirs.val) (skip : zones.skip x a excess = ok start)
      (same : zones.same_name x start y b = ok r) : Below x a y b r

/-- The effect lemma of `zones::below`. -/
theorem below_effect (x : Slice Std.U8) (a : Std.Usize) (y : Slice Std.U8) (b : Std.Usize)
    (r : Bool) : zones.below x a y b = ok r ↔ Below x a y b r := by
  unfold zones.below
  constructor
  · intro e
    obtain ⟨mine, lx, e⟩ := Library.bind_eq_ok.mp e
    obtain ⟨theirs, ly, e⟩ := Library.bind_eq_ok.mp e
    by_cases hgt : theirs > mine
    · simp only [hgt, ↓reduceIte, ok.injEq] at e
      subst e
      exact .fewer lx ly (by scalar_tac)
    · simp only [hgt, ↓reduceIte] at e
      obtain ⟨excess, hd, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨start, hs, e⟩ := Library.bind_eq_ok.mp e
      obtain ⟨hle, hdv⟩ := (usize_sub_iff _ _ _).mp hd
      exact .compare lx ly hle hdv hs e
  · intro w
    cases w with
    | @fewer mine theirs labelsX labelsY more =>
      have hgt : theirs > mine := by scalar_tac
      rw [labelsX, bind_ok, labelsY, bind_ok]
      simp only [hgt, ↓reduceIte]
    | @compare mine theirs _ _ _ labelsX labelsY enough diff skip same =>
      have hgt : ¬ theirs > mine := by scalar_tac
      rw [labelsX, bind_ok, labelsY, bind_ok]
      simp only [hgt, ↓reduceIte]
      rw [(usize_sub_iff _ _ _).mpr ⟨enough, diff⟩, bind_ok, skip, bind_ok, same]

end DnsEffect.Zones
