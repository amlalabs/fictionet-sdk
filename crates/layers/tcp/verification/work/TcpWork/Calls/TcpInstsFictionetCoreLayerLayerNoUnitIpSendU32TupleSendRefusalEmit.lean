import TcpWork.Calls.TcpWriteChosen
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_emit

/-! # Work of the layer's `emit`

The call and `Tcp.write_chosen`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit.work {M Buffer Runs Rows Owed : Type}
    (mem : memory.Memory M Buffer Runs Rows Owed)
    (law : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (self : Tcp M Buffer Runs Rows Owed) {F R E O : Nat}
    (hF : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.flight.len.val ≤ F)
    (hR : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.sacked.len.val ≤ R)
    (hE : ∀ i conn, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self.rows i =
      ok (some conn) → conn.early.len.val ≤ E)
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) (out : Slice Std.U8) :
    Bounded (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem self now out)
      (20001 + Tcp.step_clock.cost + 6 * O + ring.Ring.run_at.cost +
        42 * F + 5 * R + 8 * E + 100 * out.length) := by
  have chosen := Tcp.write_chosen.work mem law self hF hR hE hO now out
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
  bound_done

end fictionet_layer_tcp.Counted
