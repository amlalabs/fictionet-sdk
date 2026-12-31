import StackProofs.Effect.Sockets.TcpGrow
import StackProofs.Top.Glue.PollReturnsTcpHost
import StackProofs.Top.Glue.PollTcpNamedNumbered
import StackProofs.Top.Glue.PollTcpTableRanAdd

/-! # The rows of a table that grew

A row that comes at the end of the table is CLOSED, was named by no OPEN and is held by no user, and its entry is empty.
So the table keeps what stands of its rows and its entries. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open StackEffect (TcpTableGrown)
open TcpLayerTopInv (SlotSome TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {one two : sockets.tcp.TcpSockets TM TE B G C O}
  {more : Bool}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The host of the grown table is the host there was, with more rows. -/
theorem _root_.StackEffect.TcpTableGrown.host (grown : TcpTableGrown tcp one two more) :
    two.host = { one.host with rows := two.host.rows } := congrArg (·.host) grown.fields

/-- A row of the grown table was there, or it is as a CLOSED row without memory is made. -/
theorem _root_.StackEffect.TcpTableGrown.row (grown : TcpTableGrown tcp one two more) (laws : TcpStorageLaws Mem)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count one.host.rows = ok n) {i : Usize}
    {row : fictionet_layer_tcp.conn.Conn B G} (slot : SlotSome Mem two.host i row) :
    SlotSome Mem one.host i row ∨ TcpLayerTopJoin.RowWithoutMemory Mem row := by
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  rw [grown.host] at slot
  exact ((TcpLayerTopJoin.grown_slots laws counted longer).2 i row slot).imp_right (without row)

theorem TcpRowsNumbered.grown (numbered : TcpRowsNumbered tcp one) (laws : TcpStorageLaws Mem)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (grown : TcpTableGrown tcp one two more) : TcpRowsNumbered tcp two := by
  obtain ⟨n, was, counted, readWas, -⟩ := id numbered.seated.sized
  obtain ⟨now, readNow, is⟩ := grown.storage.entries _ readWas
  refine ⟨fun es read i row unused slot => ?_, fun es read i e row here inUse slot => ?_,
    numbered.seated.grown grown, fun i row slot => ?_⟩
  · cases Library.ok_inj (read.symm.trans readNow)
    refine (grown.row laws ⟨n, counted⟩ slot).elim (numbered.free was readWas i row fun e here => unused e ?_)
      fun new => (new.unnumbered laws).1
    rw [slice_getElem?_eq_val] at here ⊢
    rw [is, List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here]
  · rw [slice_getElem?_eq_val] at here
    rcases grown.entry entriesLaw read here with ⟨_, again, old⟩ | rfl
    · cases Library.ok_inj (again.symm.trans readWas)
      refine (grown.row laws ⟨n, counted⟩ slot).elim
        (numbered.named was readWas i e row ((slice_getElem?_eq_val _ _).trans old) inUse) fun _ => ?_
      obtain ⟨before, held⟩ := numbered.seated.row was readWas i e ((slice_getElem?_eq_val _ _).trans old)
      obtain ⟨_, _, longer, _⟩ := grown.storage.rows
      rw [grown.host] at slot
      cases TcpLayerTopJoin.SlotSome.unique slot ((TcpLayerTopJoin.grown_slots laws ⟨n, counted⟩ longer).1 i before held)
      exact numbered.named was readWas i e _ ((slice_getElem?_eq_val _ _).trans old) inUse held
    · rw [sockets.TcpEntry.EMPTY] at inUse
      cases inUse
  · refine (grown.row laws ⟨n, counted⟩ slot).elim (numbered.listens i row) fun new listening => ?_
    exact nomatch (new.closed laws).symm.trans listening

end

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {more : Bool}

theorem TcpTableLive.grown (live : TcpTableLive p m one) (grown : TcpTableGrown p.tcp one two more) :
    TcpTableLive p m two := by
  obtain ⟨log, events, related⟩ := live
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  refine ⟨log, events, ?_⟩
  rw [grown.host]
  exact related.grown (s := tcpAtMtu one.host m.base.mtu) longer without

theorem TcpTableLive.add_tcp {ss after : p.Sockets} (live : TcpTableLive p m ss.tcp) {answer}
    {buffers} (run : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (answer, after)) : TcpTableLive p m after.tcp := by
  obtain ⟨_, _, _, _, grown, -, -, -, ran⟩ := public_tcp_add_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    p.storage.tcpMemory p.storage.tcpEntries run
  exact (live.grown grown).ran ran.ran

end StackGlue.Poll
