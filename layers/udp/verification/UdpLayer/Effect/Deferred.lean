import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_deferred
import Library

/-! # Effect of UDP's `Layer::deferred`

The chosen socket is marked deferred at `now` and the turn moves to the next
row; with no row chosen, or at the end of time, only the choice is cleared. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD) {s : Udp X M P R AD}

/-- A row is chosen: its socket, if any, is marked. -/
theorem deferred_active {now : U64} {n next : Usize} {slot : Option (Socket M P)}
    {put : Option (Socket M P) → R}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (chosen : s.chosen < n) (early : now < core.num.U64.MAX)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows s.chosen = ok (slot, put))
    (succ : s.chosen + 1#usize = ok next) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem s now =
      ok { s with rows := put (slot.map fun sock => { sock with deferred := true })
                  turn := if next < n then next else 0#usize
                  chosen := core.num.Usize.MAX
                  deferred_at := now } := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen
  cases slot <;> by_cases inside : next < n <;>
    simp only [count, chosen, early, row, succ, inside, bind_ok, uncurry_apply_pair, decide_true,
      Bool.and_self, ↓reduceIte, Option.map_none, Option.map_some]

/-- No row is chosen, or `now` is the end of time. -/
theorem deferred_idle {now : U64} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (idle : ¬ (s.chosen < n ∧ now < core.num.U64.MAX)) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem s now = ok { s with chosen := core.num.Usize.MAX } := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen
  have off : ((s.chosen < n) && (now < core.num.U64.MAX)) = false := by
    simpa only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and_or] using idle
  simp only [count, bind_ok, off, Bool.false_eq_true, ↓reduceIte]

end UdpEffect
