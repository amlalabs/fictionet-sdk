import FictionetEngineDhcp.Groups.Configuration_Insts_CoreCloneClone_clone
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Lease_Insts_CoreCloneClone_clone

/-! # `Configuration::clone`, the one place proofs read it

Form: Run + iff (`ConfigurationCloneRun`, `configuration_clone_effect`).

A configuration's copy is itself with its source message, when it has one,
copied (`Received::clone`). `configuration_clone_effect` is the only proof
that unfolds `Configuration.Insts.CoreCloneClone.clone`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B : Type _} (cl : core.clone.Clone B)

/-- A run of `Configuration::clone`. -/
inductive ConfigurationCloneRun (conf : Configuration B) : Configuration B → Prop
  | none (source : conf.source = none) : ConfigurationCloneRun conf conf
  | some {m r : Received B} (source : conf.source = some m)
      (clone : Received.Insts.CoreCloneClone.clone cl m = ok r) :
      ConfigurationCloneRun conf { conf with source := some r }

/-- The effect lemma of `Configuration::clone`. -/
theorem configuration_clone_effect (conf conf' : Configuration B) :
    Configuration.Insts.CoreCloneClone.clone cl conf = ok conf' ↔
      ConfigurationCloneRun cl conf conf' := by
  unfold Configuration.Insts.CoreCloneClone.clone
  constructor
  · intro h
    cases hs : conf.source with
    | none =>
      rw [hs] at h
      rw [← ok_inj h]
      exact .none hs
    | some m =>
      rw [hs] at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .some hs hr
  · intro run
    cases run with
    | none hs => rw [hs]
    | some hs hr =>
      rw [hs]
      exact bind_eq_ok.mpr ⟨_, hr, rfl⟩

/-- A configuration's copy keeps its address. -/
theorem ConfigurationCloneRun.address {conf conf' : Configuration B}
    (r : ConfigurationCloneRun cl conf conf') : conf'.address = conf.address := by
  cases r <;> rfl

end DhcpEffect
