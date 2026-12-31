import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.TcpRunsKept
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpAbortTaken
import TcpLayer.Top.Calls.IoAnswersCore

/-! # The row of a handle, read off the ledger

The entry of a handle the program holds keeps the connection of the ledger, and the row is held for it
(`TcpNamedNumbered`): it has its generation and is not released (`ProgramOf.row_owns`). So an ABORT of the row
that is taken is on that connection, and with none a settlement lets the row go.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {m : PublicModel p} {handle : sockets.TcpHandle} {slot : Usize} {next : p.TcpTable}
  {opens : Usize → Prop} {pre post : List (TcpSettleCall × TcpSettleAnswer)}

/-- `row_of` answers with the row of the handle. -/
theorem tcp_row_of_slot {table : p.TcpTable}
    (row : sockets.tcp.TcpSockets.row_of p.tcp table handle = ok (.Ok slot)) :
    slot = UScalar.cast .Usize handle.row := by
  obtain ⟨_, _, _, is, -⟩ := tcpSockets_row_of_ok_iff.1 row
  exact is

/-- The entry `row_of` selects is that of the handle. -/
theorem tcpNamed_of_row {set : p.Sockets} (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp set.tcp handle = ok (.Ok slot)) :
    ∃ es e, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es ∧
      es[slot]? = some e ∧ TcpNamed set handle e := by
  obtain ⟨es, e, read, rfl, here, tag⟩ := tcpSockets_row_of_ok_iff.1 row
  exact ⟨es, e, read, here, minted, ⟨es, read, by rw [← handleRow_val handle.row]; exact here⟩, tag⟩

/-- The entry `row_of` selects, against the ledger. -/
theorem ProgramOf.tcp_row (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) :
    ∃ es e, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es ∧
      es[slot]? = some e ∧ handle ∈ g.tcps ∧ e.state = .Named ∧ g.nm handle = e.opened.map (⟨slot, ·⟩) := by
  obtain ⟨es, e, read, here, named⟩ := tcpNamed_of_row minted row
  have sock := program.tcp handle e named
  exact ⟨es, e, read, here, (program.tcps handle).mpr ⟨e, named⟩, sock.named, tcp_row_of_slot row ▸ sock.nm⟩

theorem ProgramOf.tcp_name_at (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) :
    sockets.tcp.TcpSockets.name_at p.tcp before.sockets.tcp slot = ok (g.nm handle) := by
  obtain ⟨es, e, read, here, -, -, nm⟩ := program.tcp_row minted row
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot = ok (some e) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    simpa using congrArg Result.ok here
  unfold sockets.tcp.TcpSockets.name_at
  rw [read, Std.bind_ok, got, Std.bind_ok, nm]
  dsimp only
  cases e.opened <;> rfl

/-- The connection the ledger has for a handle holds the row. -/
theorem ProgramOf.row_owns (program : ProgramOf o s before g r) (table : PublicTcpTableKept p before.sockets.tcp)
    {nm : fictionet_interface_streams.tcp.TcpName} (has : g.nm handle = some nm) :
    TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm := by
  obtain ⟨e, named⟩ := (program.tcps handle).mp (program.tcpTable.name_row has).1
  have sock := program.tcp handle e named
  obtain ⟨-, ⟨es, read, here⟩, -⟩ := named
  rw [← handleRow_val handle.row] at here
  obtain ⟨number, opened, rfl⟩ := Option.map_eq_some_iff.mp (sock.nm.symm.trans has)
  obtain ⟨row, slot⟩ := table.seated.row es read _ e here
  have held := table.named es read _ e row here sock.named slot
  rw [opened] at held
  obtain ⟨_, _, _, place⟩ := slot
  exact ⟨fun zero => held.numbered (congrArg some zero), row, place, held.generation, held.owned⟩

/-- The row of a socket holds the connection of the ledger, as it does once the socket leaves it. -/
theorem ProgramOf.left_row (program : ProgramOf o s before g r) (table : PublicTcpTableKept p before.sockets.tcp)
    {nm : fictionet_interface_streams.tcp.TcpName} (has : g.nm handle = some nm) :
    LeftRow before.sockets.tcp (handle.row, nm) := by
  obtain ⟨-, _, read, number, -⟩ := program.row_owns table has
  refine ⟨(program.tcpTable.name_row has).2, fun _ ⟨_, _, _, again⟩ => ?_⟩
  cases Library.ok_inj (read.symm.trans again)
  exact number

/-- An ABORT of the row that is taken is on the connection of the ledger. The host may have been called since (`host`). -/
theorem TcpTableOf.abort_taken {set : p.Sockets} {host} (table : TcpTableOf o s set g r)
    (live : TcpTableLive p m { set.tcp with host }) (numbered : TcpNamedNumbered p.tcp { set.tcp with host })
    (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp { set.tcp with host } handle = ok (.Ok slot))
    {who : fictionet_interface_streams.tcp.TcpName} (at_ : who.row = slot) {data : Slice U8} {octets : List U8}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens { set.tcp with host } (pre ++ post) next)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (taken : (.inl (.Abort who, data), .inl (.Taken, octets)) ∈ pre) : g.nm handle = some who := by
  subst at_
  obtain ⟨_, e, read, here, minted, at_, tag⟩ := tcpNamed_of_row (set := { set with tcp := { set.tcp with host } }) minted row
  have named : TcpNamed set handle e := ⟨minted, at_, tag⟩
  have sock := table.tcp handle e named
  rw [sock.nm, live.abort_taken numbered ran quiet taken read here sock.named, ← tcp_row_of_slot row]
  rfl

/-- With no connection the settlement of the row lets it go. -/
theorem ProgramOf.settled_unopened (program : ProgramOf o s before g r) (live : TcpTableLive p m before.sockets.tcp)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) {atOpen settled : Bool}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp
      (pre ++ [(.inr (.inl (slot, StackEffect.settleSizes atOpen)), .inr (.inl settled))]) next)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2) (unopened : g.nm handle = none) : settled = true := by
  obtain ⟨_, _, read, here, -, inUse, nm⟩ := program.tcp_row minted row
  exact live.settled_unopened table.named table.seated ran quiet read here inUse
    (Option.map_eq_none_iff.1 (nm.symm.trans unopened))

end StackAccept
