import StackProofs.Top.Glue.PollTcpNamedNumbered
import StackProofs.Top.Glue.PollTcpTableLiveHolders
import TcpLayer.Top.Calls.RanHolders
import StackProofs.Top.Glue.PollTcpSeated
import TcpLayer.Top.Join.AbortTaken
import TcpLayer.Top.Join.Unopened

/-! # The host calls on the row of an entry in use, read off the entry

The row has the generation the entry keeps (`TcpNamedNumbered`), and a row with generation 0 is CLOSED and
owes nothing. So an ABORT of the place that is taken is one of the connection the entry keeps, and a
settlement of the place of an entry that keeps none lets its row go. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {opens : Usize → Prop}
  {pre post : List (TcpSettleCall × TcpSettleAnswer)} {es : Slice sockets.TcpEntry} {e : sockets.TcpEntry}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem TcpTableLive.abort_taken (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    {who : fictionet_interface_streams.tcp.TcpName} {data : Slice U8} {octets : List U8}
    (ran : TcpTableRanCalls p.tcp m.base.mtu opens one (pre ++ post) two)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (taken : (.inl (.Abort who, data), .inl (.Taken, octets)) ∈ pre)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[who.row]? = some e) (inUse : e.state = .Named) : e.opened = some who.generation := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨first, rest, rfl⟩ := List.append_of_mem taken
  have calls := ran.1
  rw [List.append_assoc, List.cons_append] at calls
  obtain ⟨_, _, _, _, before, there, step, -, -⟩ := calls.split rel
  cases step with
  | call _ _ abort =>
  obtain ⟨⟨_, _⟩, inner, abort⟩ := Library.bind_ok_inv abort
  obtain ⟨said, rfl⟩ := Library.ok_pair_inj abort
  cases Sum.inl.inj said
  obtain ⟨row, slot, open_, owned⟩ := TcpLayerTopJoin.abort_taken p.storage.tcpLayer (TcpTop.rows_counted there) inner
  obtain ⟨old, held, same⟩ := before.heldBut rel (fun c mem => quiet c (List.mem_append_left _ mem)) _ row slot id
  have number := (named es read _ e old here inUse held).generation
  cases opened : e.opened with
  | none =>
    rw [opened] at number
    exact (open_ (there.unopened _ row slot (same.generation.trans number)).closed).elim
  | some _ =>
    rw [opened] at number
    exact congrArg some (number.symm.trans (same.generation.symm.trans owned.1))

/-- After calls that give no name, the row of an entry that keeps no connection is unopened. -/
theorem TcpTableLive.still_unopened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    (seated : TcpSeated p.tcp one) {slot : Usize} {mid : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (before : TcpTop.CallsRan Mem m.base.mtu opens one.now (tcpAtMtu one.host m.base.mtu) pre mid)
    (unnamed : ∀ c ∈ pre, ∀ who octets, c.2 ≠ .inl (.Named who, octets))
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) :
    ∃ row, TcpLayerTopInv.SlotSome Mem mid slot row ∧ TcpEffect.Unopened row := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, there⟩ := before.related rel
  obtain ⟨first, start⟩ := seated.row es read slot e here
  obtain ⟨row, held⟩ := (before.seats rel).row slot first start
  exact ⟨row, held, there.unopened slot row held <| (before.numbers (but := fun _ => False) rel unnamed).zero id
    (fun _ => named.unopened read here inUse unopened) held⟩

/-- So the settlement at the end of such calls lets it go. -/
theorem TcpTableLive.settled_unopened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    (seated : TcpSeated p.tcp one) {slot : Usize} {settled : Bool}
    (ran : TcpTableRanCalls p.tcp m.base.mtu opens one
      (pre ++ [(.inr (.inl (slot, none)), .inr (.inl settled))]) two)
    (unnamed : ∀ c ∈ pre, ∀ who octets, c.2 ≠ .inl (.Named who, octets))
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) : settled = true := by
  obtain ⟨_, _, rel⟩ := id live
  obtain ⟨_, _, _, _, before, -, step, -, -⟩ := ran.1.split rel
  cases step with
  | call _ _ settle =>
  obtain ⟨⟨_, _⟩, inner, settle⟩ := Library.bind_ok_inv settle
  obtain ⟨said, -⟩ := Library.ok_pair_inj settle
  cases Sum.inl.inj (Sum.inr.inj said)
  obtain ⟨_, held, over⟩ := live.still_unopened named seated before unnamed read here inUse unopened
  exact TcpLayerTopJoin.settle_unopened p.storage.tcpLayer inner trivial trivial held over

end StackGlue.Poll
