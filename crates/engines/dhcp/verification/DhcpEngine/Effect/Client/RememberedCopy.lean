import FictionetEngineDhcp.Groups.Client_remembered_copy
import DhcpEngine.Effect.Result

/-! # `Client::remembered_copy`, the one place proofs read it

Form: Run + iff (`RememberedCopyRun`, `remembered_copy_effect`).

A copy (`Lease::clone`) of the lease the client remembers, if any.
`remembered_copy_effect` is the only proof that unfolds
`Client.remembered_copy`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::remembered_copy`. -/
inductive RememberedCopyRun (c : Client B M V D W S OFFERS OUT) : Option (Lease B) → Prop
  | none (remembered : c.remembered = none) : RememberedCopyRun c none
  | some {l l' : Lease B} (remembered : c.remembered = some l)
      (clone : Lease.Insts.CoreCloneClone.clone cl l = ok l') : RememberedCopyRun c (some l')

/-- The effect lemma of `Client::remembered_copy`. -/
theorem remembered_copy_effect (c : Client B M V D W S OFFERS OUT) (o : Option (Lease B)) :
    Client.remembered_copy asRef cl inst c = ok o ↔ RememberedCopyRun cl c o := by
  unfold Client.remembered_copy
  constructor
  · intro h
    cases hr : c.remembered with
    | none =>
      rw [hr] at h
      rw [← ok_inj h]
      exact .none hr
    | some l =>
      rw [hr] at h
      obtain ⟨l', hl, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .some hr hl
  · intro run
    cases run with
    | none hr => rw [hr]
    | some hr hl =>
      rw [hr]
      exact bind_eq_ok.mpr ⟨_, hl, rfl⟩

end DhcpEffect
