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

/-! # Row emit: the window-field clause of `SendRules`

The window clause of `TcpProtoSpec.SendRules` for the segment a row emits, with the local
configuration `loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg`:

* a `<SYN>` carries its window unscaled: `window = min loc.rcvWnd 65535`;
* any other segment carries the window scaled down by `2 ^ rcvShiftNow`, and that scaled
  window is below 65536.

The clause needs no premise beyond the emitted segment: `emitSendLocal` records the window
field exactly as the wire carries it, so the two unconditional lemmas
`emitSendLocal_window_syn` and `emitSendLocal_window_nonSyn` give both branches. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_window_syn emitSendLocal_window_nonSyn)

namespace TcpLayerTopEmitSendWindowField

/-- The window clause of `SendRules` for the emitted segment `seg` of a row `row`, with
`loc` the `emitSendLocal` record of that segment (no premises). -/
theorem window_field_clause {B E : Type} (a : Agreed) (p : List Event) (row : conn.Conn B E)
    (planSeq : U64) (seg : Segment) :
    (if seg.header.flags.syn then
      seg.header.window.toNat = min (emitSendLocal a p row planSeq seg).rcvWnd 65535
     else
      seg.header.window.toNat = (emitSendLocal a p row planSeq seg).rcvWnd / 2 ^ rcvShiftNow a p ∧
      (emitSendLocal a p row planSeq seg).rcvWnd / 2 ^ rcvShiftNow a p < 65536) := by
  by_cases hs : seg.header.flags.syn = true
  · simp only [hs, ↓reduceIte]
    exact (emitSendLocal_window_syn a p row planSeq seg hs).symm
  · have hf : seg.header.flags.syn = false := by simpa using hs
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2⟩ := emitSendLocal_window_nonSyn a p row planSeq seg hf
    exact ⟨h1.symm, h2⟩

/-- The same clause for a transmitted segment `x` whose `loc` is `emitSendLocal` of its
segment, which is the form `SendRules` reads in the assembly (`loc := emitSendLocal ...`). -/
theorem window_field_of_tx {B E : Type} (a : Agreed) (p : List Event) (row : conn.Conn B E)
    (planSeq : U64) (x : Tx) (hloc : x.loc = emitSendLocal a p row planSeq x.seg) :
    (if x.seg.header.flags.syn then
      x.seg.header.window.toNat = min x.loc.rcvWnd 65535
     else
      x.seg.header.window.toNat = x.loc.rcvWnd / 2 ^ rcvShiftNow a p ∧
      x.loc.rcvWnd / 2 ^ rcvShiftNow a p < 65536) := by
  rw [hloc]
  exact window_field_clause a p row planSeq x.seg

end TcpLayerTopEmitSendWindowField
