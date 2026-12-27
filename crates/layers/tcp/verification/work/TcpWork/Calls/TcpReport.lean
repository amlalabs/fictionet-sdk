import FictionetLayerTcpCounted.bound_to
import TcpWork.Calls.TcpConnection
import TcpWork.Calls.IcmpConnIcmpErrorWithQuote
import DatagramsWork.Endpoints
import FictionetLayerTcpCounted.Tcp_connection_loop
import FictionetLayerTcpCounted.Tcp_report

/-! # The work of `Tcp.report`

An ICMP error read (its typed quoted endpoints, quoted ports, and
sequence number), its connection found (one scan of the `n` rows), and the
error taken by that row: for a smaller MTU, the row's flight of at most `F`
groups walked again. -/

counted_work fictionet_layer_tcp.Counted.transport_network

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.report.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow)
    (e : fictionet_interface_datagrams.Errored (Slice Std.U8))
    {n : Std.Usize} {F : Nat}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows =
      ok n)
    (hF : ∀ i row back,
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut self.rows i =
        ok (some row, back) → row.flight.len.val ≤ F) :
    Bounded (Tcp.report memoryMemoryInst self e) (200 + n.val * 4 + F * 18) := by
  have network := transport_network.work
  have icmp := icmp.Conn.icmp_error_with_quote.work
    memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
    memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
    memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
    memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
  unfold Tcp.report
  bound_done

end fictionet_layer_tcp.Counted
