import FictionetLayerTcpCounted.seat_syn_iss
import FictionetLayerTcpCounted.arrive_Conn_advance_una
import FictionetLayerTcpCounted.output_shift_for_loop
import FictionetLayerTcpCounted.user_Conn_seat_iss
import FictionetLayerTcpCounted.output_Conn_backoff_waiting_first
import FictionetLayerTcpCounted.conn_Conn_end_time_wait
import FictionetLayerTcpCounted.Match
import FictionetLayerTcpCounted.arrive_Conn_ack_of_syn
import CoreProofs.Lemmas.CountedBound
import FictionetLayerTcpCounted.arrive_row_with
import FictionetLayerTcpCounted.arrive_row_with_mtu
import FictionetLayerTcpCounted.user_Conn_accept_syn_with_mtu
import FictionetLayerTcp.Groups.Owed

/-! # The row-level work an arrival takes as given

An arrival runs, on the row it is for, the row step (`arrive_row_with`,
`arrive_row_with_mtu`), SND.UNA's advance on the header-predicted path, and
for a SYN cookie's completing ACK the listener's accept and ISS seat. Their
work is the arrive-row and calls lanes'; here it is a premise, each bounded by
`K` on a row satisfying `P`, the row step's for a segment of at most `L`
octets. `P` reads only a row's tables (`parts`), and the
row-level steps an arrival runs before the row step or SND.UNA's advance
(the tick, the end of TIME-WAIT, the accept and the seat, the ACK of our SYN,
as the translation runs them) keep it.
The flight of a row satisfying `P` has at most `F` groups. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type}

/-- The row-level work and facts an arrival takes as given (see the module doc). -/
structure ArriveRowWork (mem : memory.Memory M Bf Rn Rw Ow) (P : conn.Conn Bf Rn → Prop)
    (F K L : Nat) : Prop where
  flight_le : ∀ row, P row → row.flight.len.val ≤ F
  parts : ∀ row row' : conn.Conn Bf Rn, row'.recv_buffer = row.recv_buffer →
    row'.send_buffer = row.send_buffer → row'.early = row.early → row'.sacked = row.sacked →
    row'.flight = row.flight → P row → P row'
  row : ∀ row key micros decoded seg bytes network source_port destination_port ce tw_offers now,
    P row → bytes.length ≤ L → Bounded (arrive_row_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row key micros decoded seg bytes network source_port destination_port ce tw_offers now) K
  row_mtu : ∀ row key micros decoded seg bytes network source_port destination_port ce tw_offers now mtu,
    P row → bytes.length ≤ L → Bounded (arrive_row_with_mtu
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row key micros decoded seg bytes network source_port destination_port ce tw_offers now mtu) K
  una : ∀ row ack stamps, P row → Bounded (arrive.Conn.advance_una
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ack stamps) K
  accept : ∀ row mss window_scale sack_permitted seg ends now mtu,
    P row → Bounded (user.Conn.accept_syn_with_mtu
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row mss window_scale sack_permitted seg ends now mtu) K
  seat : ∀ row iss, P row → Bounded (user.Conn.seat_iss
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row iss) K
  tick_keeps : ∀ row now row', P row → fictionet_layer_tcp.output.Conn.tick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now = ok row' → P row'
  end_keeps : ∀ row row', P row → fictionet_layer_tcp.conn.Conn.end_time_wait
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row = ok row' → P row'
  accept_keeps : ∀ row mss window_scale sack_permitted seg ends now mtu row',
    P row → fictionet_layer_tcp.user.Conn.accept_syn_with_mtu
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row mss window_scale sack_permitted seg ends now mtu = ok row' → P row'
  seat_keeps : ∀ row iss row', P row → fictionet_layer_tcp.user.Conn.seat_iss
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row iss = ok row' → P row'
  ack_keeps : ∀ row seg_seq offered ack row', P row → fictionet_layer_tcp.arrive.Conn.ack_of_syn
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row seg_seq offered ack = ok row' → P row'

end fictionet_layer_tcp.Counted
