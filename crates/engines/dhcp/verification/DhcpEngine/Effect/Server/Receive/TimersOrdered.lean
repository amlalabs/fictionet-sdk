import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::timers_ordered`, the one place proofs read it

`timers_ordered d first second`: on a lease of `d`, the renewal time
`first` (`relative_timer`, half the lease when unset) comes before the
rebinding time `second` (seven eighths when unset), and that before the
lease ends (`deadline`), all compared with `lt_t`.

Form: branching (two outcomes). `TimersOrderedRun` has one constructor per
outcome and `timers_ordered_effect` is the iff. It is the only proof that
unfolds `receive::timers_ordered`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- A run of `timers_ordered`, one constructor per outcome. -/
inductive TimersOrderedRun (d first second : Duration) : Bool → Prop
  /-- T1 not before T2: no. -/
  | unordered {t1 t2 : Option U64}
      (renewal : relative_timer d (some first) 1#u64 2#u64 = ok t1)
      (rebinding : relative_timer d (some second) 7#u64 8#u64 = ok t2)
      (order : lt_t t1 t2 = ok false) : TimersOrderedRun d first second false
  /-- T1 before T2: whether T2 comes before the lease's end. -/
  | ordered {t1 t2 e : Option U64} {v : Bool}
      (renewal : relative_timer d (some first) 1#u64 2#u64 = ok t1)
      (rebinding : relative_timer d (some second) 7#u64 8#u64 = ok t2)
      (order : lt_t t1 t2 = ok true)
      (ends : deadline 0#u64 d = ok e)
      (beforeEnd : lt_t t2 e = ok v) : TimersOrderedRun d first second v

/-- The effect lemma of `receive::timers_ordered`. -/
theorem timers_ordered_effect (d first second : Duration) (v : Bool) :
    server.receive.timers_ordered d first second = ok v ↔ TimersOrderedRun d first second v := by
  unfold server.receive.timers_ordered
  constructor
  · intro h
    obtain ⟨t1, h1, h⟩ := bind_ok_iff.1 h
    obtain ⟨t2, h2, h⟩ := bind_ok_iff.1 h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h
      exact .unordered h1 h2 ho
    · simp only [↓reduceIte] at h
      obtain ⟨e, he, h⟩ := bind_ok_iff.1 h
      exact .ordered h1 h2 ho he h
  · intro r
    cases r with
    | unordered h1 h2 ho => simp only [h1, h2, ho, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | ordered h1 h2 ho he hb => simp only [h1, h2, ho, he, hb, bind_ok, ↓reduceIte]

end DhcpServerRecv
