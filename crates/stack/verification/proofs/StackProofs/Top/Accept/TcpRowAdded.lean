import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Accept.TcpTableGrown
import StackProofs.Top.Glue.PollTcpTableRanAdd

/-! # The table with the row that `add` gives a new socket

The table may grow first, and TCP may settle the row to give it memory. `StandsWith.table_grown`: a table that grew has the
same ledger. `StandsWith.row_added`: that of the table with the new row, before its memory came, has the new socket.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program}
  {r : Records} {added : p.Sockets} {h : sockets.TcpHandle} {calls : List (TcpSettleCall × TcpSettleAnswer)}
  {buffers : sockets.layout.TcpBuffers}

section
variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

/-- The calls that give a row memory settle that row. -/
theorem _root_.StackGlue.Poll.TcpRowCalls.settles {row : Usize} (are : TcpRowCalls tcp buffers (some row) calls) :
    ∀ c ∈ calls, Settles row c := by
  generalize is : some row = found at are
  cases are with
  | none => exact List.forall_mem_nil _
  | @settled _ _ did =>
    cases did <;> cases is
    exact List.forall_mem_singleton.mpr ⟨_, _, rfl⟩

/-- Where no row got memory, they changed none. -/
theorem _root_.StackGlue.Poll.TcpRowCalls.unsettled (are : TcpRowCalls tcp buffers none calls) :
    ∀ c ∈ calls, ∃ slot sizes, c = (.inr (.inl (slot, sizes)), .inr (.inl false)) := by
  generalize is : none = found at are
  cases are with
  | none => exact List.forall_mem_nil _
  | @settled _ _ did =>
    cases did <;> cases is
    exact List.forall_mem_singleton.mpr ⟨_, _, rfl⟩

end

theorem StandsWith.table_grown (stands : StandsWith o s n before m g r) {larger : p.TcpTable} {more : Bool}
    (grown : StackEffect.TcpTableGrown p.tcp before.sockets.tcp larger more) :
    TcpTableOf o s { before.sockets with tcp := larger } g r :=
  stands.program.tcpTable.grown stands.tableFrom stands.table.toTcpRowsNumbered (fun es read row has =>
    (stands.places.given row (by simp [Program.tcpGiven, has])).trans_le (stands.places.reaches es read).1) grown

/-- The table `made` has the new row of `h`, and `calls` gave that row its memory. -/
structure RowAdded (o : Offsets) (s : Settings) (before : p.State) (m : PublicModel p) (g : Program) (r : Records)
    (h : sockets.TcpHandle) (added : p.Sockets) (calls : List (TcpSettleCall × TcpSettleAnswer)) (made : p.TcpTable) :
    Prop where
  alone : ∃ host, added = { before.sockets with tcp := { made with host } }
  settles : ∀ c ∈ calls, Settles (UScalar.cast .Usize h.row) c
  ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) made calls added.tcp
  from_ : TcpTableFrom p s r made
  fresh : h ∉ g.tcps
  apart : ∀ k ∈ g.tcps, k.row ≠ h.row
  entry : ∃ generation, TcpNamed { before.sockets with tcp := made } h (StackEffect.newTcpEntry generation h.tag)
  table : ∀ memory, TcpTableOf o s { before.sockets with tcp := made } (g.withTcp h memory) r

theorem StandsWith.row_added (stands : StandsWith o s n before m g r)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Ok h, added)) :
    ∃ calls made, tcpAddCalls p.tcp before.sockets.tcp buffers = ok calls ∧ RowAdded o s before m g r h added calls made := by
  have laws := p.storage.tcpLayer
  have sized := stands.table.seated.sized
  obtain ⟨larger, _, looked, is, entries, final, old, generation, taken⟩ :=
    StackEffect.add_tcp_taken laws p.storage.tcpMemory p.storage.tcpEntries sized add
  obtain ⟨_, grown, given, -⟩ := looked.took laws p.storage.tcpMemory sized
  obtain ⟨_, calls, -, named, are, ran⟩ := looked.calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu) p.storage.tcpMemory
  obtain ⟨host, rfl⟩ := given.only
  obtain ⟨last, count, rfl⟩ : ∃ entries count,
      added = { before.sockets with tcp := { larger with host, entries, count } } := ⟨_, _, is⟩
  have all := (stands.table_grown grown).named (last := last) (count := count)
    { tag := taken.tag, read := taken.read, left := taken.left, was := taken.was, free := taken.free, grown := taken.grown,
      tagged := taken.tagged, wrote := taken.wrote, counted := taken.counted }
  obtain ⟨fresh, apart, entry, -⟩ := all ⟨0#usize, 0#usize, 0#usize, 0#usize⟩
  exact ⟨calls, { larger with entries := last, count }, named,
    { alone := ⟨host, rfl⟩
      settles := are.settles
      ran := (TcpTableRanCalls.of_host rfl).trans (ran.then_host rfl)
      from_ := (stands.tableFrom.grown grown : TcpTableFrom p s r larger)
      fresh, apart, entry := ⟨_, entry⟩, table := fun memory => (all memory).2.2.2 }⟩

/-- Where `add_tcp` finds no row, no settlement of its calls was done. -/
theorem StandsWith.unsettled {e : sockets.Full} (stands : StandsWith o s n before m g r)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Err e, added))
    (named : tcpAddCalls p.tcp before.sockets.tcp buffers = ok calls) :
    ∀ c ∈ calls, ∃ slot sizes, c = (.inr (.inl (slot, sizes)), .inr (.inl false)) := by
  obtain ⟨_, _, _, _, -, again, are, ⟨-, none_⟩, -⟩ := public_tcp_add_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    p.storage.tcpMemory p.storage.tcpEntries add
  cases Library.ok_inj (named.symm.trans again)
  cases none_ stands.table.seated.sized e rfl
  exact are.unsettled

end StackAccept
