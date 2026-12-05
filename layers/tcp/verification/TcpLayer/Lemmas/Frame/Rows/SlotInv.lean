import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # The row clauses of a slot's `SlotInv` (`TcpLayerTopFrameRows`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersTickSlot

set_option autoImplicit false

namespace TcpLayerTopFrameRows

variable {M Bf Rn Rw Ow : Type}

/-- The row clauses a slot's `SlotInv` carries. -/
theorem _root_.TcpLayerTopTimersTickSlot.SlotInv.rowClauses {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {clk : U64} {ro ao : Bool}
    {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotInv laws config key cs l clk ro ao i row) : RowClauses laws config key row where
  cold_mask_sound := h.cold_mask_sound
  live_no_reset := h.live_no_reset
  live_no_close_report := h.live_no_close_report
  est_fin_none := h.est_fin_none
  est_recv_fin := h.est_recv_fin
  rx_shift_eq := h.rx_shift_eq
  retrans_limits_wf := h.retrans_limits_wf
  syn_una_iss_sync := h.syn_una_iss_sync
  ts_offset_sync := h.ts_offset_sync
  receive_shift_sync := h.receive_shift_sync
  pre_sync_clean := h.pre_sync_clean
  send_max_le_buf := h.send_max_le_buf

end TcpLayerTopFrameRows
