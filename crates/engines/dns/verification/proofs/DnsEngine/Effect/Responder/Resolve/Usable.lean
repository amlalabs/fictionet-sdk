import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::usable`, the one place proofs read it

Whether the addresses held for the name at `t` in the stage may be sent: a zone
has the name (`best_zone`), and the name is under no cut of that zone
(`cut_of`), or a name server of a cut has it (`serves_cut`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

open DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What `usable` answers. -/
inductive Usable (s : responder.Server M Z R B O S X) (t : Usize) (cls : U16) : Bool → Prop
  | noZone {x : Slice U8} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x)
      (zone : responder.store.Server.best_zone MI s x t cls = ok none) : Usable s t cls false
  | noCut {x : Slice U8} {z : Usize} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x)
      (zone : responder.store.Server.best_zone MI s x t cls = ok (some z))
      (cut : responder.store.Server.cut_of MI s z x t = ok none) : Usable s t cls true
  | cut {x : Slice U8} {z i : Usize} {b : Bool} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x)
      (zone : responder.store.Server.best_zone MI s x t cls = ok (some z))
      (cut : responder.store.Server.cut_of MI s z x t = ok (some i))
      (serves : responder.resolve.Server.serves_cut MI s z x t = ok b) : Usable s t cls b

/-- The effect of `Server::usable`. -/
theorem usable_effect (s : responder.Server M Z R B O S X) (t : Usize) (cls : U16) (b : Bool) :
    responder.resolve.Server.usable MI s t cls = ok b ↔ Usable MI s t cls b := by
  unfold responder.resolve.Server.usable
  constructor
  · intro h
    obtain ⟨x, view, h⟩ := bind_ok_iff.mp h
    obtain ⟨best, zone, h⟩ := bind_ok_iff.mp h
    cases best with
    | none => cases DnsEffect.Lib.ok_inj h; exact .noZone view zone
    | some z =>
    obtain ⟨found, cut, h⟩ := bind_ok_iff.mp h
    cases found with
    | none => cases DnsEffect.Lib.ok_inj h; exact .noCut view zone cut
    | some i => exact .cut view zone cut h
  · rintro (⟨view, zone⟩ | ⟨view, zone, cut⟩ | ⟨view, zone, cut, serves⟩)
    · simp [view, zone]
    · simp [view, zone, cut]
    · simpa [view, zone, cut] using serves

end DnsEffect.Responder.Resolve
