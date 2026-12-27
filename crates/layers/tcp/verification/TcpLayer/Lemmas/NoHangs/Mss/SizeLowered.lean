import FictionetLayerTcp
import TcpLayer.Effect.Tcp.StepClock

/-! # A size refusal that lowers the chosen row's send MSS

`SizeLowered mem s₁ now limit at_ s'`: `Tcp::too_large_chosen` (lib.rs) on
the row `at_` that `prepare` chose ran `limit_segment` with the segment
budget `limit`, which lowered the row's send MSS; the host is then `s₁` with
that row written back where `row_mut` read it, nothing prepared, and the
clock stepped to `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type}

def SizeLowered (mem : memory.Memory M Bf Rn Rw Ow) (s₁ : Tcp M Bf Rn Rw Ow) (now : U64)
    (limit : U32) (at_ : Usize) (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ (old row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw),
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s₁.rows at_ =
      ok (some old, back) ∧
    icmp.Conn.limit_segment mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old (.Segment limit) 0#u16 0#u16 = ok row ∧
    row.incarnation.agreed.send_mss < old.incarnation.agreed.send_mss ∧
    s' = TcpLayerStepClock.stepped { s₁ with rows := back (some row), prepared := .Nothing } now

end TcpLayerNoHangs
