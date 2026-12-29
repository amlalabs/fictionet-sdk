import NetProofs.Acceptance.NewNetwork
import NetProofs.Acceptance.StartReads
import TcpLayer.Top.Calls.NewHostOn
import StackProofs.Lemmas.SameVec
import StackProofs.Lemmas.StackStorageSliceVec

/-! # What a new network shows of its memory

The rows of TCP that a network holds are the ones of the memory it started on, cleared in place. So
a network is not a start on memory of other sizes than its own rows have. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll SameVec StackEffect.StorageSliceVec

set_option autoImplicit false

namespace NetAccept

/-- The rows of TCP of a network that started on the new memory `memory` with no key for cookies:
as many as asked for, each on buffers of the sizes asked for and with a table of sent packets'
boundaries of the length asked for. -/
theorem rows_shown {A G D : Type} {acquire : Bool} {R MB : Usize} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later} {cfg : sockets.layout.SocketConfig} {g : G}
    {memory : HeapMemory A G}
    {state : (heapOf acquire R MB driver grows).State} (start : PublicNetStart (heapOf acquire R MB driver grows) state)
    (new : NewMemory cfg g memory) (on : start.tcpArenas.rows = memory.tcp_rows) (plain : start.cookieKey = none) :
    (state.sockets.tcp.host.rows : alloc.vec.Vec HeapTcpRow).slice.val.length = cfg.tcp.connections.val ∧
      ∀ (i : Usize) (row : HeapTcpRow),
        (state.sockets.tcp.host.rows : alloc.vec.Vec HeapTcpRow).slice.val[i.val]? = some row →
          row.recv_buffer.storage.slice.val.length = cfg.tcp.receive_bytes.val ∧
          row.send_buffer.storage.slice.val.length = cfg.tcp.send_bytes.val ∧
          ∃ flights, row.flight.arena = some flights ∧
            flights.slice.val.length = 2 * (cfg.tcp.send_bytes.val / 17 + 2) := by
  have fresh : start.tcpHost = start.tcpFresh := by
    have installed := start.installed
    rw [plain] at installed
    exact installed
  rw [(host_shown start).1, fresh]
  obtain ⟨count, rows⟩ := TcpTop.new_rows_on (mem := vecTcpMemory) vecTcpStorageLaws start.tcpNew
  obtain ⟨rx, tx, early, sacked, flights, first, rxLong, txLong, -, -, long, made, all⟩ := new.tcpRows
  have rxLong : rx.slice.val = _ := rxLong
  have txLong : tx.slice.val = _ := txLong
  have all : memory.tcp_rows.slice.val = _ := all
  obtain ⟨_, ran, onRow⟩ := TcpEffect.closed_with_flight_on
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8) (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)
    (alloc.vec.Vec.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run) rx tx early sacked flights
  cases Library.ok_inj (ran.symm.trans made)
  have flown := TcpEffect.closed_with_flight_flights made
  rw [on] at count rows
  constructor
  · have counted := (vec_count start.tcpFresh.rows).symm.trans (count.trans (vec_count _))
    have len : start.tcpFresh.rows.slice.val.length = memory.tcp_rows.slice.val.length := by
      simpa [Slice.len] using congrArg (·.val) (Library.ok_inj counted)
    rw [len, all, List.length_replicate]
  · intro i row present
    obtain ⟨was, read, rxSame, txSame, -, -, flightSame⟩ := rows i row ((vec_row _ i).trans (congrArg ok present))
    have mem := List.mem_of_getElem? (Library.ok_inj ((vec_row _ i).symm.trans read))
    rw [all] at mem
    obtain rfl := (List.mem_replicate.mp mem).2
    refine ⟨?_, ?_, flights, flightSame.trans flown, by rw [long, List.length_replicate]⟩
    · simp only [rxSame, onRow.receive, rxLong, List.length_replicate]
    · simp only [txSame, onRow.send, txLong, List.length_replicate]

end NetAccept
