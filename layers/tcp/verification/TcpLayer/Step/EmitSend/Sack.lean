import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit

/-! # Row emit: the held clause of `SendRules` for the segment a row emits

The clause `∀ y, loc.held y = true → ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧
q.fin ≠ some y` of `TcpProtoSpec.SendRules`, for `loc := emitSendLocal inc.agreed inc.proto row
s'.built.plan.seq seg` (the assembly's `tx.loc`). `emitSendLocal` reads `held` off the receive
queue, so the clause holds for every emitted segment, with no premise. -/

namespace TcpLayerTopEmitSendSack

open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok)
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

/-- The held clause of `SendRules` for the emitted segment's local witness (the assembly's
`tx.loc`, `hsendP`). No premise: `emitSendLocal_held_ok` holds unconditionally. -/
theorem held_clause {B E : Type} (a : Agreed) (p : List Event)
    (row : conn.Conn B E) (planSeq : U64) (seg : Segment) :
    ∀ y, (emitSendLocal a p row planSeq seg).held y = true →
      ∃ q, receiveState a p = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y :=
  emitSendLocal_held_ok a p row planSeq seg

end TcpLayerTopEmitSendSack
