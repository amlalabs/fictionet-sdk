import TcpLayer.Top.Calls.MeetsRfc

/-! # TCP's release theorem of any layer and any settlement

`ReleaseWith takes settle refit` is the statement of `TcpTop.tcp_meets_rfc`, in the names the proofs use
(`TcpTop.written_out_iff`), with the layer `takes` in place of TCP's, `settle` in place of `Tcp::settle` and
`refit` in place of `Tcp::refit`. The caller chooses between the two: `Tcp::refit` when it brings memory for the
place, `Tcp::settle` when it brings none. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- A settlement of a place that keeps its memory, on any storage. -/
abbrev Settle := ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
  Tcp M Bf Rn Rw Ow → Usize → Result (Bool × Tcp M Bf Rn Rw Ow)

/-- A settlement of a place that gets the memory that comes with the call, on any storage. -/
abbrev Refit := ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
  Tcp M Bf Rn Rw Ow → Usize → memory.RowMemory Bf Rn → Result (Bool × Tcp M Bf Rn Rw Ow)

/-- TCP's API with `settle` for a settlement that brings no memory and `refit` for one that brings memory;
every other call is the one that runs. A call that names a size is admitted only with memory of that size. -/
def settlesBy {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)) (deviceMtu : U32) (settle : Settle) (refit : Refit) :
    Api (Tcp M Bf Rn Rw Ow) TcpSettleCall TcpSettleAnswer :=
  { call := fun s now q =>
      match q with
      | .inl asked => do
          let (answer, s') ← inPlaceCall mem s now asked
          ok (.inl answer, s')
      | .inr (.inl (at_, sizes)) => do
          let (did, s') ← match sizes with
            | none => settle mem s at_
            | some sizes => match memoryOf sizes with
              | none => settle mem s at_
              | some replacement => refit mem s at_ replacement
          ok (.inr (.inl did), s')
      | .inr (.inr ()) => do
          let (report, s') ← (tcpTakes mem).pull s now
          ok (.inr (.inr report), s')
    admits := fun _ q =>
      match q with
      | .inl asked => tcpAdmits deviceMtu asked
      | .inr (.inl (_, sizes)) => SettleSized mem memoryOf sizes
      | .inr (.inr ()) => True }

/-- The statement of `TcpTop.tcp_meets_rfc_named`, of the layer `takes` and the settlements `settle` and `refit`. -/
def ReleaseWith
    (takes : ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
      fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (settle : Settle) (refit : Refit) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem),
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ memoryOf c, MeetsRfc (takes mem) (settlesBy mem memoryOf c.deviceMtu.val settle refit)
        (tcpForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
        TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
        (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val))

end TcpLayerAcceptance
