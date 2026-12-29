import TcpLayer.Effect.Memory.ResetRows
import TcpLayer.Lemmas.Sack.TablePlaces
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec

/-! # A new host keeps the places of each row's scoreboard -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerSackInv (tablePlaces tablePlaces_some)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopStart

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem reset_rows_places (laws : TcpStorageLaws mem) {rows rows' : Rw}
    (run : memory.reset_rows mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows = ok rows') :
    tablePlaces mem rows' = tablePlaces mem rows := by
  replace run := TcpEffect.reset_rows_effect.mp run
  obtain ⟨-, fold⟩ := run
  generalize 0#usize = start at fold
  induction fold with
  | done => rfl
  | step _ step _ _ after =>
    refine after.trans ?_
    cases step with
    | empty read => rw [laws.rows.2.2.2 _ _ _ read]
    | present read reset =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sacked, -⟩ :=
        reset_closed_in_place_spec _ _ _ _ _ _ reset
      exact tablePlaces_some laws read (congrArg _ sacked)

end TcpLayerTopStart
