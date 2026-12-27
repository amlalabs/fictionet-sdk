import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::at_cut`, the one place proofs read it

Whether the name at `at` in the stage is the owner of the cut's NS record
`cut` (`zones::same_name` of the zone octets and the stage). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace AtCut

/-- What a run of `at_cut` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (cut at_ : Usize) : Bool → Prop
  | mk {rr : responder.RecordRow} {o st : Slice U8} {b : Bool}
      (read : responder.store.Server.record MI s cut = ok rr)
      (octets : responder.store.Server.octets MI s = ok o)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (same : zones.same_name o rr.owner st at_ = ok b) :
      Run MI s cut at_ b

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {cut at_ : Usize} {b : Bool}
    (run : Run MI s cut at_ b) : responder.resolve.Server.at_cut MI s cut at_ = ok b := by
  cases run with
  | mk read octets view same =>
    unfold responder.resolve.Server.at_cut
    simp only [read, octets, view, same, bind_ok]

theorem to_run {s : responder.Server M Z R B O S X} {cut at_ : Usize} {b : Bool}
    (h : responder.resolve.Server.at_cut MI s cut at_ = ok b) : Run MI s cut at_ b := by
  unfold responder.resolve.Server.at_cut at h
  obtain ⟨rr, read, h⟩ := bind_inv h
  obtain ⟨o, octets, h⟩ := bind_inv h
  obtain ⟨st, view, h⟩ := bind_inv h
  exact .mk read octets view h

end AtCut

/-- The effect lemma of `at_cut`. -/
theorem at_cut_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (cut at_ : Usize) (b : Bool) :
    responder.resolve.Server.at_cut MI s cut at_ = ok b ↔ AtCut.Run MI s cut at_ b :=
  ⟨AtCut.to_run, AtCut.of_run⟩

end DnsEffect.Responder.Resolve
