import FictionetEngineDhcp.Groups.Configuration
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Lease_Insts_CoreCloneClone_clone

/-! # `Lease::clone`, the one place proofs read it

Form: iff (`lease_clone_effect`).

A lease's copy is itself with its configuration copied
(`Configuration::clone`). `lease_clone_effect` is the only proof that
unfolds `Lease.Insts.CoreCloneClone.clone`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B : Type _} (cl : core.clone.Clone B)

/-- The effect lemma of `Lease::clone`. -/
theorem lease_clone_effect (l l' : Lease B) :
    Lease.Insts.CoreCloneClone.clone cl l = ok l' ↔
      ∃ conf, Configuration.Insts.CoreCloneClone.clone cl l.configuration = ok conf ∧
        l' = { l with configuration := conf } := by
  unfold Lease.Insts.CoreCloneClone.clone
  constructor
  · intro h
    obtain ⟨conf, hc, h⟩ := bind_eq_ok.mp h
    exact ⟨conf, hc, (ok_inj h).symm⟩
  · rintro ⟨conf, hc, rfl⟩
    exact bind_eq_ok.mpr ⟨conf, hc, rfl⟩

end DhcpEffect
