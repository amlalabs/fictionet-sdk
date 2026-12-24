import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Glue.PollTcpAbortTaken

/-! # The host calls on the row of a handle, read off the ledger

The entry of a handle the program holds keeps the connection of the ledger, and the row has its generation
(`TcpNamedNumbered`). So an ABORT of the row that is taken is on that connection, and with none a settlement
lets the row go.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {m : PublicModel p} {handle : sockets.TcpHandle} {slot : Usize} {next : p.TcpTable}
  {opens : Usize → Prop} {timed : Bool} {pre post : List (TcpSettleCall × TcpSettleAnswer)}

/-- The entry `row_of` selects, against the ledger. -/
theorem ProgramOf.tcp_row (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) :
    ∃ es e, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es ∧
      es[slot]? = some e ∧ handle ∈ g.tcps ∧ e.state = .Named ∧ g.nm handle = e.opened.map (⟨slot, ·⟩) := by
  obtain ⟨es, e, read, rfl, here, tag⟩ := tcpSockets_row_of_ok_iff.1 row
  have named : TcpNamed before.sockets handle e :=
    ⟨minted, ⟨es, read, by rw [← handleRow_val handle.row]; exact here⟩, tag⟩
  have sock := program.tcp handle e named
  exact ⟨es, e, read, here, (program.tcps handle).mpr ⟨e, named⟩, sock.named, sock.nm⟩

theorem ProgramOf.tcp_name_at (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) :
    sockets.tcp.TcpSockets.name_at p.tcp before.sockets.tcp slot = ok (g.nm handle) := by
  obtain ⟨es, e, read, here, -, -, nm⟩ := program.tcp_row minted row
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) es slot = ok (some e) := by
    unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
    simpa using congrArg Result.ok here
  unfold sockets.tcp.TcpSockets.name_at
  rw [read, Std.bind_ok, got, Std.bind_ok, nm]
  cases e.opened <;> rfl

/-- An ABORT of the row that is taken is on the connection of the ledger. -/
theorem ProgramOf.abort_taken (program : ProgramOf o s before g r) (live : TcpTableLive p m before.sockets.tcp)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    {who : fictionet_interface_streams.tcp.TcpName} (at_ : who.row = slot) {data : Slice U8} {octets : List U8}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp (pre ++ post) next)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (taken : (.inl (.Abort who, data), .inl (.Taken, octets)) ∈ pre) : g.nm handle = some who := by
  subst at_
  obtain ⟨_, _, read, here, -, inUse, nm⟩ := program.tcp_row minted row
  rw [nm, live.abort_taken table.named ran quiet taken read here inUse]
  rfl

/-- With no connection the settlement of the row lets it go. -/
theorem ProgramOf.settled (program : ProgramOf o s before g r) (live : TcpTableLive p m before.sockets.tcp)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : handle.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) {settled : Bool}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp
      (pre ++ [(.inr (.inl slot), .inr (.inl settled))]) next)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2) (unopened : g.nm handle = none) : settled = true := by
  obtain ⟨_, _, read, here, -, inUse, nm⟩ := program.tcp_row minted row
  exact live.settled_unopened table.named table.seated ran quiet read here inUse
    (Option.map_eq_none_iff.1 (nm.symm.trans unopened))

end StackAccept
