import FictionetEngineDhcp.Groups.Client_remembered_copy
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_fall_back

/-! # `Client::fall_back`, the one place proofs read it

Form: Run + iff (`FallBackRun`, `fall_back_effect`).

A rebooting client that gave up falls back to a copy of the lease it
remembers (`Client.remembered_copy`): BOUND with it, nothing to
retransmit, its configuration noticed. `fall_back_effect` states a run as
`FallBackRun`. It is the only proof that unfolds `Client.fall_back`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::fall_back`. -/
inductive FallBackRun (c : Client B M V D W S OFFERS OUT) : Client B M V D W S OFFERS OUT → Prop
  | none (copy : Client.remembered_copy asRef cl inst c = ok none) : FallBackRun c c
  | some {l : Lease B} {conf : Configuration B} {c₁ : Client B M V D W S OFFERS OUT}
      (copy : Client.remembered_copy asRef cl inst c = ok (some l))
      (clone : Configuration.Insts.CoreCloneClone.clone cl l.configuration = ok conf)
      (notice : Client.notice asRef cl inst { c with next_at := none, phase := Phase.Bound }
        (Notice.Initialized conf) = ok c₁) :
      FallBackRun c { c₁ with lease := some l }

/-- The effect lemma of `Client::fall_back`. -/
theorem fall_back_effect (c c' : Client B M V D W S OFFERS OUT) :
    Client.fall_back asRef cl inst c = ok c' ↔ FallBackRun asRef cl inst c c' := by
  unfold Client.fall_back
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    cases o with
    | none =>
      rw [← ok_inj h]
      exact .none ho
    | some l =>
      obtain ⟨conf, hc, h⟩ := bind_eq_ok.mp h
      obtain ⟨c₁, hn, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .some ho hc hn
  · intro run
    cases run with
    | none ho => exact bind_eq_ok.mpr ⟨_, ho, rfl⟩
    | some ho hc hn =>
      exact bind_eq_ok.mpr ⟨_, ho, bind_eq_ok.mpr ⟨_, hc, bind_eq_ok.mpr ⟨_, hn, rfl⟩⟩⟩

end DhcpEffect
