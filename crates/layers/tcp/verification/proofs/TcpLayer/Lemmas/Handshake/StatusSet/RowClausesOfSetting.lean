import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle

/-! # The row clauses after a STATUS or SET call (`RowClauses.of_setting`)

A STATUS or SET call keeps every row field the row clauses read
(`SettingPreserves`) but the cold mask, the Timestamps offer, the SYN's pinned
offer and the timestamp offset. `RowClauses.of_setting` keeps the clauses
given the new row's cold mask and `TsOffsetSync`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopHandshakeRowSpecs
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopHandshakeStatusSet

variable {M Bf Rn Rw Ow : Type}

theorem _root_.TcpLayerTopInv.RowClauses.of_setting {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}
    {row row' : conn.Conn Bf Rn} (h : RowClauses laws config key row)
    (pres : SettingPreserves { row with now := row'.now } row')
    (r2 : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (cold : ColdMaskSound row') (ts : TsOffsetSync key row') : RowClauses laws config key row' :=
  h.frame [.coldMask, .coldTx, .coldRx, .tsOffset, .offerTimestamps, .activeTsOffer]
    (by
      row_same
      all_goals first
        | exact pres.state | exact pres.reset | exact pres.reports_close | exact pres.ends
        | exact congrArg (·.fin) pres.send | exact congrArg (·.una) pres.send
        | exact congrArg (·.iss) pres.send | exact congrArg (·.max) pres.send
        | exact congrArg (·.len) pres.send_buffer
        | exact congrArg (·.fin) pres.recv | exact congrArg (·.next) pres.recv
        | exact congrArg (·.edge) pres.recv
        | exact congrArg (·.storage) pres.recv_buffer | exact congrArg (·.len) pres.recv_buffer
        | exact congrArg (·.receive_shift) pres.agreed | exact congrArg (·.scaling) pres.agreed
        | exact congrArg (·.stamps) pres.agreed | exact congrArg (·.len) pres.early
        | exact pres.next_rtt_config)
    (by
      row_rest
      case coldMaskSound => exact cold
      case tsOffsetSync => exact ts)

end TcpLayerTopHandshakeStatusSet
