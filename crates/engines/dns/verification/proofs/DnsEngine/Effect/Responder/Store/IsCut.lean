import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::is_cut`, the one place proofs read it

`is_cut` is whether the name at `a` in `x` is a cut of zone `zone`: the cut `cut_of`
answers for it is owned by `x` (`owned_by`). `is_cut_effect` states it as
`IsCut.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What `is_cut` answers. -/
inductive IsCut.Run (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (a : Usize) :
    Bool → Prop
  | noCut (cut : responder.store.Server.cut_of MI s zone x a = ok none) :
      IsCut.Run s zone x a false
  | cut {i : Usize} {b : Bool} (cut : responder.store.Server.cut_of MI s zone x a = ok (some i))
      (owned : responder.store.Server.owned_by MI s i x a = ok b) : IsCut.Run s zone x a b

/-- The effect of `Server::is_cut`. -/
theorem is_cut_effect (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8) (a : Usize) (b : Bool) :
    responder.store.Server.is_cut MI s zone x a = ok b ↔ IsCut.Run MI s zone x a b := by
  unfold responder.store.Server.is_cut
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.mp h
    cases o with
    | none =>
      have e : false = b := DnsEffect.Lib.ok_inj h
      rw [← e]
      exact IsCut.Run.noCut ho
    | some i => exact IsCut.Run.cut ho h
  · intro hr
    cases hr with
    | noCut ho => simp only [ho, bind_ok]
    | cut ho hown => simp only [ho, bind_ok, hown]

end DnsEffect.Responder.Store
