import NetProofs.Acceptance.ConnectionsGrow
import NetProofs.Acceptance.RowsRead
import NetProofs.Acceptance.Sample
import NetProofs.Lemmas.Calls.Live
import NetProofs.Lemmas.Calls.UdpBeside
import NetProofs.Lemmas.Calls.UdpRowHeld
import StackProofs.Acceptance.NewOptions
import StackProofs.Top.Accept.ProgramOfStart
import StackProofs.Top.Accept.TcpRowsFilled
import StackProofs.Top.Accept.UdpPlaceTaken
import StackProofs.Top.Glue.PollNetTraceUdpRowWidth
import TcpLayer.Top.Calls.NamesLeftNew
import UdpLayer.Top.NewFacts

/-! # A new network on a heap, to try a call on -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (TcpEntryAt UdpEntryAt)
open StackGlue.Poll NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

variable {G : Type} {later : fictionet_net.iface.heap.Heap G Unit} {grows : Grows later}

/-- No call was made on it: it has a name left for a connection, a row for each socket it was made for, and all are free. -/
structure Unused (places : NetCapacity Unit) (n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) grows)) : Prop where
  reached : Reached n
  names : ¬ NoNames n
  tcp : n.sockets.tcp.entries.written.len.val = (eachOf (limitsOf places).tcp).length
  udp : n.sockets.udp.entries.written.len.val = (eachOf (limitsOf places).udp).length
  tcpFree : ∀ row e, TcpEntryAt n.sockets row e → e = .EMPTY
  udpFree : ∀ row e, UdpEntryAt n.sockets row e → e = .EMPTY
  /-- Each has its memory, where none comes later. -/
  tcpFilled : StackAccept.TcpRowsFilled _ n.sockets.tcp

/-- `native` makes one, on any heap for later. -/
theorem unused (right : NewNetworkMeets native.{1}) (grows : Grows later) (g : G) {places : NetCapacity Unit}
    (good : Good (limitsOf places)) :
    ∃ n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) grows), Unused places n := by
  obtain ⟨_, _, _, -, logged, told, starts⟩ := right.build (quiet (bareCaps 1500#usize)) generous _ generous_keeps
    later grows (limited places) nothing (g, g, g) false _ rfl ⟨0#u64⟩
  obtain ⟨net, rfl⟩ := nothing_wrong told serves_bare good (none_refused logged)
  obtain ⟨_, _, memory, -, -, new, -, start, asked⟩ := starts net rfl
  have reached : Reached net := ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩
  refine ⟨net, reached, fun none_ => ?_, ?_, ?_, fun _ _ => StackAccept.start_tcp_entries_empty start,
    fun _ _ => StackAccept.start_udp_entries_empty start, StackAccept.public_net_tcp_rows_filled start (.nil _)⟩
  · have left := TcpTop.new_names_left start.tcpNew start.installed
    rw [← (host_shown start).1] at left
    cases Library.ok_inj (left.symm.trans none_)
  · have rows := (rows_shown start new (by rw [asked.tcpRows]) asked.cookieKey).1
    obtain ⟨_, _, counted, read, length, -⟩ := reached.tcp_sized
    cases Library.ok_inj ((table_as_ref net.sockets.tcp.entries).symm.trans read)
    cases Library.ok_inj ((thenOk (on_heap_as_ref _) rfl : _ = ok net.sockets.tcp.host.rows.table.written.len).symm.trans counted)
    exact length.trans rows
  · obtain ⟨_, model, -⟩ := public_net_udp_rows_fit start (.nil _)
    have table := udp_table_of model
    have count := UdpLayerTop.udp_new_rows _ (owned_udp_lawful false later).rows _ _ _ _ start.udpNew
      (by rw [asked.udpRows]; exact thenOk (on_heap_as_ref _) rfl)
    rw [← (host_shown start).2] at count
    obtain ⟨_, read, length, -⟩ := table.backing
    cases Library.ok_inj ((table_as_ref net.sockets.udp.entries).symm.trans read)
    refine length.trans ?_
    rw [← Library.ok_inj (count.symm.trans table.rowCount)]
    exact new.udpRows.1.length_eq.symm

/-- One made for one TCP socket and one UDP socket. -/
theorem one_row (right : NewNetworkMeets native.{1}) (grows : Grows later) (g : G) :
    ∃ n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) grows), Unused fewPlaces n :=
  unused right grows g few_good

/-- No octet. -/
def noTcpBytes : TcpBuffers := ⟨0#usize, 0#usize, none⟩
def noUdpBytes : UdpBuffers := ⟨0#usize, 0#usize⟩

/-- Where no memory comes later, a TCP socket and a UDP socket can be opened on it. -/
theorem Unused.room {n : NetOf (heapOf false (quiet (bareCaps 1500#usize)) grows)} (new : Unused fewPlaces n)
    (fixed : later.LATER = ok false) : TcpRoom n noTcpBytes 1 ∧ UdpRoom n noUdpBytes := by
  obtain ⟨_, _, live, kept⟩ := new.reached.live
  constructor
  · have inside : 0 < n.sockets.tcp.entries.written.slice.val.length := Nat.lt_of_lt_of_eq Nat.one_pos new.tcp.symm
    have here := List.getElem?_eq_getElem inside
    rw [new.tcpFree 0#u32 _ ⟨_, table_as_ref _, here⟩] at here
    obtain ⟨_, slot⟩ := kept.tcp.seated.row _ (table_as_ref _) 0#usize _ ((slice_getElem?_eq_val _ _).trans here)
    refine ⟨[0], List.nodup_singleton _, rfl, fun _ at_ => List.mem_singleton.mp at_ ▸ ⟨_, _, table_as_ref _, here, ?_, ?_,
      new.tcpFilled ((owned_tcp_at_open later).trans fixed) _ _ slot, Nat.zero_le _, Nat.zero_le _, nofun⟩⟩ <;>
    simp only [sockets.TcpEntry.EMPTY]
    decide
  · have inside : 0 < n.sockets.udp.entries.written.slice.val.length := Nat.lt_of_lt_of_eq Nat.one_pos new.udp.symm
    have here := List.getElem?_eq_getElem inside
    rw [new.udpFree 0#u32 _ ⟨_, table_as_ref _, here⟩] at here
    obtain ⟨_, read, length, -⟩ := (udp_table_of live).backing
    cases Library.ok_inj ((table_as_ref n.sockets.udp.entries).symm.trans read)
    obtain ⟨sizes, has, -⟩ := StackAccept.udp_row_sizes live (slot := 0#usize) (inside.trans_eq length)
    refine ⟨0, sizes, _, _, table_as_ref _, here, ?_, .inl ?_, ⟨0#usize, rfl, has⟩, Nat.zero_le _, Nat.zero_le _⟩ <;>
    simp only [sockets.UdpEntry.EMPTY]
    decide

/-- A listener on port 80 for one client, which lacks its socket. -/
def lacksOne (buffers : TcpBuffers) : TcpListener :=
  { listening := ⟨none, none, 0#usize, 1#usize, { address := none, port := 80#u16 }, buffers, StackAccept.newTcpOptions⟩ }

/-- `listen` could have made it, but for buffers that no socket can have. -/
theorem lacksOne_minted {buffers : TcpBuffers} (fit : ¬ StackAccept.TcpMisfit buffers) :
    ListenerMinted (lacksOne buffers).listening :=
  ⟨nofun, nofun, by simp [lacksOne], by simp [lacksOne, StackAccept.newTcpOptions], fit⟩

end NetAccept
