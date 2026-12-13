import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.TooLargeChosen

/-! # The native run of a size refusal that lowers the send MSS

`Layer::unsent` with `SendRefusal::TooLarge(limit)` on a chosen row runs
`too_large_chosen`: it writes `limit_segment (Limit::Segment limit)` on the row
and, when that lowers the send MSS, clears the chosen segment and steps the
clock; nothing is sent. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {M Bf Rn Rw Ow : Type}

/-- A size refusal on the chosen row whose limit lowers the row's send MSS:
the row is written back as `limit_segment` leaves it, the chosen segment is
cleared, and the clock is stepped. -/
theorem unsent_too_large_lowered (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (limit : U32) (at_ : Usize) (row w : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (selected : s.prepared = .Row at_)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back))
    (hrun : icmp.Conn.limit_segment mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (.Segment limit) 0#u16 0#u16 = ok w)
    (lowered : w.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now
        (.TooLarge limit) =
      (do
        let (_, s1) ← Tcp.step_clock mem
          { s with rows := back (some w), prepared := Prepared.Nothing } now
        ok s1) := by
  rw [TcpEffect.Tcp.layer_unsent_eq]
  show Tcp.too_large_chosen mem s now (.Segment limit) = _
  rw [TcpEffect.Tcp.too_large_chosen_eq]
  simp only [selected, hmut, bind_ok, uncurry_apply_pair, hrun, lowered, decide_true,
    ↓reduceIte]

end TcpLayerSizeRefusal
