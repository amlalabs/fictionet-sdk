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
  (0 < row.early.len.val)

/-- What a row without a `COLD_TX` condition satisfies, one field for each condition. Proofs read `coldTx` through this
structure, never by the position of a condition. -/
structure ColdTxClear {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop where
  sacked : row.sacked.len.val = 0
  tos : row.tos = 0#u8
  hopLimit : row.hop_limit = none
  ecn : row.ecn.enabled = .Off
  agreedEcn : row.agreed.ecn = .Off
  stamps : row.agreed.stamps = .Off
  timerHold : row.ecn.timer_hold = false
  eceOwed : row.ecn.ece_owed = false
  cwrOwed : row.ecn.cwr_owed = false
  urgent : row.send_cold.urgent_active = false
  lossEnd : row.send_cold.prev_loss_end = 0#u64
  recovery : row.congestion.recovery = .None
  window : row.send.window = 0#u64 → row.state = .Closed ∨ row.state = .Listen ∨ row.state = .SynSent
  early : row.early.len.val = 0

/-- The conditions of a row with the settings, ECN and agreed options of `before`; the others are stated one by one. -/
theorem ColdTxClear.frame {Bf Rn : Type} {before after : conn.Conn Bf Rn} (clear : ColdTxClear before)
    (tos : after.tos = before.tos) (hopLimit : after.hop_limit = before.hop_limit) (ecn : after.ecn = before.ecn)
    (agreed : after.agreed = before.agreed) (urgent : after.send_cold.urgent_active = before.send_cold.urgent_active)
    (lossEnd : after.send_cold.prev_loss_end = before.send_cold.prev_loss_end)
    (recovery : after.congestion.recovery = .None)
    (window : after.send.window = 0#u64 → after.state = .Closed ∨ after.state = .Listen ∨ after.state = .SynSent)
    (early : after.early.len.val = 0) (sacked : after.sacked.len.val = 0) : ColdTxClear after where
  sacked := sacked
  tos := tos.trans clear.tos
  hopLimit := hopLimit.trans clear.hopLimit
  ecn := by rw [ecn]; exact clear.ecn
  agreedEcn := by rw [agreed]; exact clear.agreedEcn
  stamps := by rw [agreed]; exact clear.stamps
  timerHold := by rw [ecn]; exact clear.timerHold
  eceOwed := by rw [ecn]; exact clear.eceOwed
  cwrOwed := by rw [ecn]; exact clear.cwrOwed
  urgent := urgent.trans clear.urgent
  lossEnd := lossEnd.trans clear.lossEnd
  recovery := recovery
  window := window
  early := early

theorem coldTx_eq_false_iff {Bf Rn : Type} {row : conn.Conn Bf Rn} : coldTx row = false ↔ ColdTxClear row := by
  constructor
  · intro clear
    simp only [coldTx, Bool.or_eq_false_iff] at clear
    constructor <;> grind [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
  · intro clear
    have window := clear.window
    simp only [coldTx, clear.sacked, clear.tos, clear.hopLimit, clear.ecn, clear.agreedEcn, clear.stamps, clear.timerHold,
      clear.eceOwed, clear.cwrOwed, clear.urgent, clear.lossEnd, clear.recovery, clear.early]
    cases state : row.state <;> simp_all

/-- A row whose changes raise no `COLD_TX` condition: `{ clear with … }` names the conditions that a step touches. -/
theorem coldTx_mono {Bf Rn : Type} {before after : conn.Conn Bf Rn} (cold : coldTx after = true)
    (keeps : ColdTxClear before → ColdTxClear after) : coldTx before = true := by
  by_contra warm
  have clear := coldTx_eq_false_iff.mpr (keeps (coldTx_eq_false_iff.mp (Bool.eq_false_iff.mpr warm)))
  exact Bool.false_ne_true (clear.symm.trans cold)

/-- With its `COLD_TX` bit clear, a row with a sound mask has no `COLD_TX` condition. -/
theorem coldTxClear_of_bit {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (sound : coldTx row = true → (row.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (bit : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8) : ColdTxClear row :=
  coldTx_eq_false_iff.mp (Bool.eq_false_iff.mpr fun cold =>
    sound cold ((UScalar.val_and _ _).symm.trans (congrArg UScalar.val bit)))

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
