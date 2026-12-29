import FictionetEngineDhcp.Groups.Received_Insts_CoreCloneClone_clone
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Received_impl_payload
import FictionetEngineDhcp.Groups.Received_impl_reading

/-! # `Received::clone`, the one place proofs read it

Form: Run + iff (`ReceivedCloneRun`, `received_clone_effect`).

A clone of a message clones its payload (`Clone::clone`) and its reading
(`dhcp::Message::clone`). `received_clone_effect` states a run as
`ReceivedCloneRun`. It is the only proof that unfolds
`Received.Insts.CoreCloneClone.clone`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B : Type _} (cl : core.clone.Clone B)

/-- A run of `Received::clone`. -/
inductive ReceivedCloneRun (m : Received B) : Received B → Prop
  | run {t : B} {rd : dhcp.Message} (payload : cl.clone m.payload = ok t)
      (reading : dhcp.Message.Insts.CoreCloneClone.clone m.reading = ok rd) :
      ReceivedCloneRun m { m with payload := t, reading := rd }

/-- The effect lemma of `Received::clone`. -/
theorem received_clone_effect (m m' : Received B) :
    Received.Insts.CoreCloneClone.clone cl m = ok m' ↔ ReceivedCloneRun cl m m' := by
  unfold Received.Insts.CoreCloneClone.clone
  constructor
  · intro h
    obtain ⟨t, ht, h⟩ := bind_eq_ok.mp h
    obtain ⟨rd, hrd, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    exact .run ht hrd
  · intro run
    cases run with
    | run ht hrd => exact bind_eq_ok.mpr ⟨_, ht, bind_eq_ok.mpr ⟨_, hrd, rfl⟩⟩

end DhcpEffect
