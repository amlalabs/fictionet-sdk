import TcpLayer.Effect.Tcp.TakePredictedStateAckRun
import TcpLayer.Lemmas.PureAck.Statement

/-! # The code's steps on the row for a predicted pure ACK -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerPureAck

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- The row before SND.UNA moves: the window the segment carries is noted. -/
def noted (row : conn.Conn Bf Rn) (window : U16) (offered : U64) : conn.Conn Bf Rn :=
  { row with
    incarnation.has_rx_ack_window := true
    incarnation.last_rx_ack_window := window
    incarnation.send.max_window := if offered > row.incarnation.send.max_window then offered
      else row.incarnation.send.max_window }

/-- The code's calls on the row, in order, up to what it owes. -/
inductive Steps (b : conn.Conn Bf Rn) (seqWire : U32) (window : U16) (ack clock : U64) :
    conn.Conn Bf Rn → Prop
  | go {row1 row2 row3 row4 : conn.Conn Bf Rn} {offered unsent : U64}
      (opened : TcpEffect.PredictedOpened mem { b with now := rowTime b clock } seqWire window ack row1)
      (shifted : core.convert.num.FromU64U16.from window <<< row1.incarnation.agreed.send_shift = ok offered)
      (advanced : arrive.Conn.advance_una bR bM eR eM (noted row1 window offered) ack none = ok row2)
      (windowed : arrive.Conn.take_window bR bM eR eM row2 row2.incarnation.recv.next
        row1.incarnation.send.una ack offered = ok row3)
      (after : arrive.Conn.after_ack bR bM eR eM row3 = ok (.Go, row4))
      (counted : conn.Conn.unsent bR bM eR eM row4 = ok unsent) :
      Steps b seqWire window ack clock (TcpLayerTopDataGeneralPredictedAckState.owedAfter row4 unsent)
  | other {row1 row2 row3 row4 : conn.Conn Bf Rn} {offered : U64} {step : arrive.Step}
      (opened : TcpEffect.PredictedOpened mem { b with now := rowTime b clock } seqWire window ack row1)
      (shifted : core.convert.num.FromU64U16.from window <<< row1.incarnation.agreed.send_shift = ok offered)
      (advanced : arrive.Conn.advance_una bR bM eR eM (noted row1 window offered) ack none = ok row2)
      (windowed : arrive.Conn.take_window bR bM eR eM row2 row2.incarnation.recv.next
        row1.incarnation.send.una ack offered = ok row3)
      (after : arrive.Conn.after_ack bR bM eR eM row3 = ok (step, row4)) (stops : step ≠ .Go) :
      Steps b seqWire window ack clock { row4 with owes := row4.incarnation.ack_owed || row4.owes }

end TcpLayerPureAck
