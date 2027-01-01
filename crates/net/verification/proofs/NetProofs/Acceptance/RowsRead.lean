import NetProofs.Acceptance.NewNetwork
import NetProofs.Acceptance.StartReads
import TcpLayer.Top.Calls.NewHost

/-! # What a new network shows of its memory

The rows of TCP that a network holds are the ones of the memory it started on, cleared in place. So
a network is not a start on memory of other sizes than its own rows have. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- The socket that a row is for. -/
private theorem row_asked {B X : Type} {New : B → X → Prop} {asked : List B} {rows : List X}
    (all : List.Forall₂ New asked rows) {i : Nat} {row : X} (at_ : rows[i]? = some row) :
    ∃ one, asked[i]? = some one ∧ New one row := by
  induction all generalizing i with
  | nil => cases at_
  | cons new _ ih =>
    cases i with
    | zero => cases at_; exact ⟨_, rfl, new⟩
    | succ i => exact ih at_

/-- The rows of TCP of a network that started on the new memory `memory` with no key for cookies: as many as asked for,
each on buffers, a scoreboard and a table of sent packets' boundaries of the sizes that a socket of its group starts with. -/
theorem rows_shown {A G D : Type} {acquire : Bool} {driver : device.Device D}
    {later : fictionet_net.iface.heap.Heap G A} {grows : Grows later} {limits : NetLimits} {g : G × G}
    {memory : HeapMemory A G}
    {state : (heapOf acquire driver grows).State} (start : PublicNetStart (heapOf acquire driver grows) state)
    (new : NewMemory later limits g memory) (on : start.tcpArenas.rows = memory.tcp_rows) (plain : start.cookieKey = none) :
    state.sockets.tcp.host.rows.table.written.slice.val.length = (eachOf limits.tcp).length ∧
      ∀ (i : Usize) (row : HeapTcpRow), state.sockets.tcp.host.rows.table.written.slice.val[i.val]? = some row →
        ∃ asked, (eachOf limits.tcp)[i.val]? = some asked ∧ ∃ places, StartPlaces later asked places ∧
          row.recv_buffer.storage.slice.val.length = places.receive.val ∧
          row.send_buffer.storage.slice.val.length = places.send.val ∧
          row.sacked.rows.slice.val.length = places.scoreboard.val ∧
          ∃ flights, row.flight.arena = some flights ∧ flights.slice.val.length = places.flights.val := by
  have fresh : start.tcpHost = start.tcpFresh := by
    have installed := start.installed
    rw [plain] at installed
    exact installed
  rw [(host_shown start).1, fresh]
  have made := TcpTop.new_is (NetCalls.owned_tcp_lawful grows).rows start.tcpNew
  have count := made.count
  rw [on] at count
  refine ⟨?_, fun i row present => ?_⟩
  · have counted := (on_heap_count start.tcpFresh.rows).symm.trans (count.trans (on_heap_count _))
    have len : start.tcpFresh.rows.table.written.slice.val.length = memory.tcp_rows.table.written.slice.val.length := by
      simpa [Slice.len] using congrArg (·.val) (Library.ok_inj counted)
    exact len.trans new.tcpRows.1.length_eq.symm
  · obtain ⟨was, read, same⟩ := made.rows i row ((on_heap_row _ i).trans (congrArg ok present))
    rw [on] at read
    have held : memory.tcp_rows.table.written.slice.val[i.val]? = some was :=
      Library.ok_inj ((on_heap_row _ i).symm.trans read)
    obtain ⟨asked, among, places, rx, tx, early, sacked, flights, sizes, rxLong, txLong, -, sackedLong, long, made⟩ :=
      row_asked new.tcpRows.1 held
    obtain ⟨_, ran, onRow⟩ := TcpEffect.closed_with_flight_on (bR := alloc.vec.Vec.Insts.CoreConvertAsRefSlice U8)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice U8)
      (alloc.vec.Vec.Insts.CoreConvertAsRefSlice fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec.Insts.CoreConvertAsMutSlice fictionet_layer_tcp.assemble.Run) (rx := rx) (tx := tx) early sacked flights rfl
      rfl
    cases Library.ok_inj (ran.symm.trans made)
    refine ⟨asked, among, places, sizes, ?_, ?_, ?_, flights, same.flights.trans (TcpEffect.closed_with_flight_flights made), ?_⟩
    · obtain ⟨_, -, receive⟩ := same.receive
      rw [receive, onRow.receive, show rx.slice.val = _ from rxLong, List.length_replicate]
    · obtain ⟨_, -, send⟩ := same.send
      rw [send, onRow.send, show tx.slice.val = _ from txLong, List.length_replicate]
    · rw [same.scoreboard, onRow.sacked, show sacked.slice.val = _ from sackedLong, List.length_replicate]
    · rw [show flights.slice.val = _ from long, List.length_replicate]

end NetAccept
