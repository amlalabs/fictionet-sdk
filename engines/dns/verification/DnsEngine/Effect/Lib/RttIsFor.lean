import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Rtt::is_for`, the one place proofs read it

`is_for` says whether an RTT cache row is for the pair `(local, remote)`:
the row's local address is `local`'s (`Endpoint::same_addr`), and then its
remote endpoint is `remote` (`Endpoint::same`). `rtt_is_for_effect` states a
run as `RttIsForRun`; it is the only proof that unfolds `Rtt.is_for`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- What a run of `is_for` on row `row` answered: with the same local
address, what `Endpoint::same` says of the remote ends; otherwise `false`. -/
inductive RttIsForRun (row : Rtt) (loc rem : Endpoint) : Bool → Prop
  | sameAddr {b : Bool}
      (addr : Endpoint.same_addr row.local loc = ok true)
      (remote : Endpoint.same row.remote rem = ok b) :
      RttIsForRun row loc rem b
  | otherAddr
      (addr : Endpoint.same_addr row.local loc = ok false) :
      RttIsForRun row loc rem false

private theorem rtt_is_for_of_run {row : Rtt} {loc rem : Endpoint} {b : Bool}
    (run : RttIsForRun row loc rem b) : Rtt.is_for row loc rem = ok b := by
  cases run with
  | sameAddr addr remote =>
    unfold Rtt.is_for
    simp only [addr, bind_ok, bind_tc_ok, ↓reduceIte, remote]
  | otherAddr addr =>
    unfold Rtt.is_for
    simp only [addr, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

private theorem run_of_rtt_is_for {row : Rtt} {loc rem : Endpoint} {b : Bool}
    (h : Rtt.is_for row loc rem = ok b) : RttIsForRun row loc rem b := by
  unfold Rtt.is_for at h
  obtain ⟨a, addr, h⟩ := bind_ok_inv h
  cases a with
  | true =>
    simp only [↓reduceIte] at h
    exact .sameAddr addr h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .otherAddr addr

/-- The effect lemma of `Rtt::is_for`. -/
theorem rtt_is_for_effect (row : Rtt) (loc rem : Endpoint) (b : Bool) :
    Rtt.is_for row loc rem = ok b ↔ RttIsForRun row loc rem b :=
  ⟨run_of_rtt_is_for, rtt_is_for_of_run⟩

end DnsEffect.Lib
