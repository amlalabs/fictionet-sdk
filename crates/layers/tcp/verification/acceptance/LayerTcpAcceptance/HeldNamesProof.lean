import LayerTcpAcceptance.HeldNames
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin

/-! # The form denies no name the application holds

The proof of the two statements of `HeldNames`. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- The clause of the form says no less than `Denials`, and no more where each name was returned. -/
theorem form_denies_the_rest : DeniesTheRest HostReceiveRefusedOk := by
  intro Message log settled
  constructor
  · intro ok i t nm why found
    obtain ⟨is, free⟩ := ok i t nm why found
    refine ⟨is, free.imp id fun gone held => ?_⟩
    obtain ⟨x, inside, -⟩ := held.1
    have named : nm ∈ names (toHostLog (log.take i)) :=
      TcpLayerTopHandshakeHostLog.mem_names_of_subLog_ne_nil fun none_ => by rw [none_] at inside; cases inside
    rcases gone named with given | ⟨later, given, row, above⟩
    · exact held.2.1 given
    · exact Nat.not_lt.mpr (held.2.2 later given row) above
  · intro all ok i t nm why found
    obtain ⟨is, free⟩ := ok i t nm why found
    refine ⟨is, free.imp id fun free named => ?_⟩
    rcases all i nm named with returned | given
    · by_contra none_
      rw [not_or] at none_
      exact free ⟨returned, none_.1, fun later returned' row =>
        Nat.not_lt.mp fun above => none_.2 ⟨later, returned', row, above⟩⟩
    · exact .inl given

/-- Every log the release theorem allows denies no name the application holds. -/
theorem release_denies : ReleaseDenies := fun _ _ _ _ l allowed =>
  (form_denies_the_rest (project l) (SettledBefore l)).1 allowed.1.1.1.2.2.2.2.2.2.2.1

end TcpLayerAcceptance
