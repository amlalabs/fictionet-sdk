import TcpLayer.Inv.TopInv.OfFrame

/-! # Cold masks: the `cold_mask` summary bits a row keeps sound -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- Hot-line `COLD_TX` condition matching `Conn::refresh_cold_mask`
(`crates/layers/tcp/src/conn.rs:1112-1121`). -/
def coldTx {Bf Rn : Type} (row : conn.Conn Bf Rn) : Bool :=
  (0 < row.sacked.len.val) ||
  (row.tos != 0#u8) ||
  row.hop_limit.isSome ||
  (match row.ecn.enabled with | .On => true | .Off => false) ||
  (match row.agreed.ecn with | .On => true | .Off => false) ||
  (match row.agreed.stamps with | .On => true | .Off => false) ||
  row.ecn.timer_hold ||
  row.ecn.ece_owed ||
  row.ecn.cwr_owed ||
  row.send_cold.urgent_active ||
  (row.send_cold.prev_loss_end != 0#u64) ||
  (match row.congestion.recovery with | .Fast | .Timeout => true | .None => false) ||
  ((match row.state with | .Closed | .Listen | .SynSent => false | _ => true) &&
    (row.send.window == 0#u64)) ||
  (0 < row.early.len.val) ||
  (match row.settings.algorithm with | .Reno => false | .Cubic => true)

/-- Hot-line `COLD_RX` condition matching `Conn::refresh_cold_mask`
(`crates/layers/tcp/src/conn.rs`). -/
def coldRx {Bf Rn : Type} (row : conn.Conn Bf Rn) : Bool :=
  row.send_cold.urgent_active ||
  (row.send_cold.prev_loss_end != 0#u64) ||
  (match row.congestion.recovery with | .Fast => true | _ => false) ||
  (0 < row.sacked.len.val) ||
  (0 < row.send_cold.sack_dups.val) ||
  row.reopen.from_tw ||
  row.retrans.r1_advised ||
  row.ecn.timer_hold ||
  (match row.agreed.ecn with | .On => true | .Off => false) ||
  (match row.settings.algorithm with | .Reno => false | .Cubic => true) ||
  row.recv_cold.urgent_signaled

/-- Sound over-approximation of `cold_mask` summary bits (`COLD_TX`, `COLD_RX`):
whenever any cold TX/RX flag is active, the corresponding hot-line bit is set
(one-way implication, since `arrive.rs:765` and `output.rs:936` may clear
`ece_owed`/`r1_advised` lazily without recomputing `cold_mask`). -/
def ColdMaskSound {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  (coldTx row = true → (row.cold_mask.val &&& conn.COLD_TX.val) ≠ 0) ∧
  (coldRx row = true → (row.cold_mask.val &&& conn.COLD_RX.val) ≠ 0)

end TcpLayerTopInv
