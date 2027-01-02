import StackProofs.Acceptance.Refused
import StackProofs.Effect.Sockets.TcpFreeRow
import StackProofs.Lemmas.UsizeMaxOdd
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollTcpSeated
import TcpLayer.Top.Calls.RowSizes

/-! # The sizes of a row, as the walk for a free row reads them -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp.memory (BufferSizes)
open StackAccept (TcpHolds)
open StackEffect (SizesLe leastFor TcpRowSuits sizesRank_lt_most tcpSockets_free_iff tcpSockets_rows_eq)
open TcpProtoSpec.HostCalls (RowPlaces rowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {entries : Slice sockets.TcpEntry} {at_ : Usize}
  {e : sockets.TcpEntry} {least : BufferSizes}

local notation "places" => rowPlaces p.tcp.fictionet_layer_tcpmemoryMemoryInst state.sockets.tcp.host.rows

/-- They are those of its memory, and its buffers together do not fill the address space. -/
theorem PublicReached.tcp_place_sizes (reached : PublicReached p state m) (seated : TcpSeated p.tcp state.sockets.tcp)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref state.sockets.tcp.entries = ok entries)
    (here : entries[at_]? = some e) :
    sockets.tcp.TcpSockets.buffer_sizes p.tcp state.sockets.tcp at_ =
        ok ⟨(places at_.val).receive_bytes, (places at_.val).send_bytes, (places at_.val).early_runs⟩ ∧
      (places at_.val).receive_bytes.val + (places at_.val).send_bytes.val < Usize.max := by
  obtain ⟨_, _, _, _, there⟩ := seated.row entries read at_ e here
  obtain ⟨receive, send⟩ : (places at_.val).receive_bytes.val ≤ _ ∧ (places at_.val).send_bytes.val ≤ _ :=
    TcpTop.row_sizes_of_rel reached.tcp.1 there
  have odd := usize_max_odd
  exact ⟨tcpSockets_buffer_sizes p.storage.tcpLayer there, by omega⟩

/-- Memory that is enough for a socket is no smaller than the walk for a free row asks. -/
theorem _root_.StackAccept.tcpHolds_iff {buffers : sockets.layout.TcpBuffers} {memory : RowPlaces} : TcpHolds buffers memory ↔
    SizesLe (leastFor buffers) ⟨memory.receive_bytes, memory.send_bytes, memory.early_runs⟩ := by
  refine ⟨fun ⟨receive, send, early⟩ => ⟨receive, send, ?_⟩, fun le => ⟨le.receive, le.send, fun runs is => ?_⟩⟩
  · cases runs : buffers.early_runs with
    | none => simp [leastFor, runs]
    | some => simpa [leastFor, runs] using early _ runs
  · simpa [leastFor, is] using le.early

/-- A free row that can be used once more suits a new socket when its memory is no smaller than asked. -/
theorem PublicReached.tcp_row_suits (reached : PublicReached p state m) (seated : TcpSeated p.tcp state.sockets.tcp)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref state.sockets.tcp.entries = ok entries)
    (here : entries[at_]? = some e) (free : e.state = .Free) (more : e.generation < core.num.U32.MAX)
    (enough : SizesLe least ⟨(places at_.val).receive_bytes, (places at_.val).send_bytes, (places at_.val).early_runs⟩) :
    TcpRowSuits p.tcp state.sockets.tcp least at_
      ⟨(places at_.val).receive_bytes, (places at_.val).send_bytes, (places at_.val).early_runs⟩ := by
  obtain ⟨rows, _, counted, again, length, -⟩ := seated.sized
  cases Library.ok_inj (read.symm.trans again)
  obtain ⟨_, yes, whether⟩ := tcpSockets_free_iff (at_ := at_) read
  obtain ⟨sizes, small⟩ := reached.tcp_place_sizes seated read here
  exact
    { inside := ⟨rows, (tcpSockets_rows_eq ..).trans counted, Nat.lt_of_lt_of_eq
        (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val _ _).symm.trans here)).1 length⟩
      free := yes.trans (congrArg ok (whether.mpr ⟨e, here, free, more⟩))
      has := sizes
      enough
      small := sizesRank_lt_most small }

end StackGlue.Poll
