import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Offer_Insts_CoreCloneClone_clone
import DhcpEngine.Effect.Result

/-! # `Offer::clone`, the one place proofs read it

Form: Run + iff (`OfferCloneRun`, `offer_clone_effect`).

A clone of an offer clones its message (`Received::clone`) and keeps its
server. `offer_clone_effect` states a run as `OfferCloneRun`. It is the only
proof that unfolds `Offer.Insts.CoreCloneClone.clone`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B : Type _} (cl : core.clone.Clone B)

/-- A run of `Offer::clone`. -/
inductive OfferCloneRun (o : Offer B) : Offer B → Prop
  | run {r : Received B} (message : Received.Insts.CoreCloneClone.clone cl o.message = ok r) :
      OfferCloneRun o { o with message := r }

/-- The effect lemma of `Offer::clone`. -/
theorem offer_clone_effect (o o' : Offer B) :
    Offer.Insts.CoreCloneClone.clone cl o = ok o' ↔ OfferCloneRun cl o o' := by
  unfold Offer.Insts.CoreCloneClone.clone
  constructor
  · intro h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
    rw [DhcpAddress.clone_eq] at hi
    obtain rfl := ok_inj hi
    rw [← ok_inj h]
    exact .run hr
  · intro run
    cases run with
    | run hr =>
      refine bind_eq_ok.mpr ⟨_, hr, ?_⟩
      simp only [DhcpAddress.clone_eq, bind_ok]

end DhcpEffect
