import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::remaining`, the one place proofs read it

`remaining now expires`: what is left at second `now` of a lease that ends
at `expires`, in seconds (none left once it has ended); an infinite lease
has an infinite rest.

Form: branching (three outcomes). `RemainingRun` has one constructor per
outcome and `remaining_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- A run of `remaining`, one constructor per outcome. -/
inductive RemainingRun (now : U64) : Option U64 → Duration → Prop
  /-- No end: infinite. -/
  | infinite : RemainingRun now none .Infinity
  /-- An end after `now`: the seconds up to it. -/
  | left {e l : U64} (later : e > now) (sub : e - now = ok l) :
      RemainingRun now (some e) (.Seconds (UScalar.cast .U32 l))
  /-- An end at or before `now`: none. -/
  | gone {e : U64} (notLater : ¬ e > now) :
      RemainingRun now (some e) (.Seconds (UScalar.cast .U32 0#u64))

/-- The effect lemma of `receive::remaining`. -/
theorem remaining_effect (now : U64) (exp : Option U64) (res : Duration) :
    server.receive.remaining now exp = ok res ↔ RemainingRun now exp res := by
  unfold server.receive.remaining
  constructor
  · intro h
    cases exp with
    | none => cases ok_inj h; exact .infinite
    | some e =>
      simp only at h
      by_cases hgt : e > now
      · simp only [hgt, ↓reduceIte] at h
        obtain ⟨l, hl, h⟩ := bind_ok_iff.1 h
        simp only [lift, bind_ok] at h
        cases ok_inj h
        exact .left hgt hl
      · simp only [hgt, ↓reduceIte, bind_ok, lift] at h
        cases ok_inj h
        exact .gone hgt
  · intro hr
    cases hr with
    | infinite => rfl
    | left hgt hl => simp only [hgt, ↓reduceIte, hl, bind_ok, lift]
    | gone hgt => simp only [hgt, ↓reduceIte, bind_ok, lift]

end DhcpServerRecv
