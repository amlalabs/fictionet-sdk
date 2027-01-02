import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_51e90b0fb6958ec4
import TcpWork.Calls.TcpArriveReady
import TcpWork.Calls.TcpResetsBeforeAnswer
import FictionetLayerTcpCounted.Tcp_may_open

/-! # The work of `Takes::arrive`

A segment that may open a connection waits for the resets owed for its pair (`resets_before_answer`), and is left if they have no
room; anything else is taken at once (`arrive_ready`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive.work
    {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow) (now : Std.U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice Std.U8))
      (fictionet_interface_datagrams.Errored (Slice Std.U8)))
    (laws : TcpLayerTopInv.TcpStorageLaws memoryMemoryInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows)
    (hL : belowLen below ≤ L) {O : Nat}
    (hO : ∀ p, memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok p → p.length ≤ O) :
    Bounded (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
      memoryMemoryInst self now below)
      (11 * belowLen below + 57 * n.val + 8 * O + 4 * K + 18 * F + 6062) := by
  have dlen := DatagramsWork.datagram_run_len
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
  have rows := laws.rows
  bound_walk
  all_goals (try (exact Tcp.resets_before_answer_held laws.rows rw ‹_› hh))
  all_goals (try assumption)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
