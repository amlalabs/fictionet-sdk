import StackProofs.Top.Glue.PollTcpNamedNumbered
import StackProofs.Top.Glue.PollTcpHostRanNumbers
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
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one (pre ++ post) two)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (taken : (.inl (.Abort who, data), .inl (.Taken, octets)) ∈ pre)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[who.row]? = some e) (inUse : e.state = .Named) : e.opened = some who.generation := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨first, rest, rfl⟩ := List.append_of_mem taken
  have calls := ran.1
  rw [List.append_assoc, List.cons_append] at calls
  obtain ⟨_, _, _, before, _, abort, _⟩ := calls.at_call (by constructor <;> nofun)
  obtain ⟨_, there⟩ := before.related rel
  obtain ⟨⟨_, _⟩, inner, abort⟩ := Library.bind_ok_inv abort
  obtain ⟨said, rfl⟩ := Library.ok_pair_inj abort
  cases Sum.inl.inj said
  obtain ⟨row, slot, open_, owned⟩ := TcpLayerTopJoin.abort_taken p.storage.tcpLayer (related_counted there) inner
  obtain ⟨old, held, same⟩ := before.heldBut rel (fun c mem => quiet c (List.mem_append_left _ mem)) _ row slot id
  have number := (named es read _ e old here inUse held).generation
  cases opened : e.opened with
  | none =>
    rw [opened] at number
    exact (open_ (there.unopened _ row slot (same.generation.trans number)).closed).elim
  | some _ =>
    rw [opened] at number
    exact congrArg some (number.symm.trans (same.generation.symm.trans owned.1))

/-- Without a call, only the rows are written, and they read as before. -/
private theorem no_calls {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {mtu : U32} {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O}
    (ran : TcpHostRan mem laws mtu opens now host [] last) : ∃ rows, last = { host with rows } := by
  generalize none_ : [] = calls at ran
  induction ran with
  | nil => exact ⟨_, rfl⟩
  | rows _ _ ih | room _ _ ih =>
    obtain ⟨_, is⟩ := ih none_
    exact ⟨_, is⟩
  | call | sent | received => cases none_

/-- After calls that give no name, the row of an entry that keeps no connection is unopened. -/
theorem TcpTableLive.still_unopened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    (seated : TcpSeated p.tcp one) {slot : Usize} {mid : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (before : TcpHostRan Mem p.storage.tcpLayer m.base.mtu opens one.now (tcpAtMtu one.host m.base.mtu) pre mid)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) :
    ∃ row, TcpLayerTopInv.SlotSome Mem mid slot row ∧ TcpEffect.Unopened row := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨_, there⟩ := before.related rel
  obtain ⟨first, start⟩ := seated.row es read slot e here
  obtain ⟨row, held⟩ := (before.seats rel).row slot first start
  obtain ⟨old, prior, same⟩ := before.heldBut rel quiet slot row held id
  have number := (named es read slot e old here inUse prior).generation
  rw [unopened] at number
  exact ⟨row, held, there.unopened slot row held (same.generation.trans number)⟩

/-- The settlement at the end of calls that give no name finds the row of an entry that keeps no connection unopened. -/
theorem TcpTableLive.settles_unopened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    (seated : TcpSeated p.tcp one) {slot : Usize} {atOpen settled : Bool}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one
      (pre ++ [(.inr (.inl (slot, StackEffect.settleSizes atOpen)), .inr (.inl settled))]) two)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) :
    ∃ mid next memoryOf row, TcpHostRan Mem p.storage.tcpLayer m.base.mtu opens one.now (tcpAtMtu one.host m.base.mtu) pre mid ∧
      TcpLayerTopJoin.SettleSized Mem memoryOf (StackEffect.settleSizes atOpen) ∧
      TcpLayerTopJoin.settleWith Mem memoryOf mid slot (StackEffect.settleSizes atOpen) = ok (settled, next) ∧
      (∃ rows, tcpAtMtu two.host m.base.mtu = { next with rows }) ∧
      TcpLayerTopInv.SlotSome Mem mid slot row ∧ TcpEffect.Unopened row := by
  obtain ⟨mid, _, _, before, sized, settle, after⟩ := ran.1.at_call (by constructor <;> nofun)
  obtain ⟨⟨_, _⟩, inner, settle⟩ := Library.bind_ok_inv settle
  obtain ⟨said, rfl⟩ := Library.ok_pair_inj settle
  cases Sum.inl.inj (Sum.inr.inj said)
  obtain ⟨row, held, over⟩ := live.still_unopened named seated before quiet read here inUse unopened
  exact ⟨mid, _, _, row, before, sized, inner, no_calls after, held, over⟩

theorem TcpTableLive.settled_unopened (live : TcpTableLive p m one) (named : TcpNamedNumbered p.tcp one)
    (seated : TcpSeated p.tcp one) {slot : Usize} {atOpen settled : Bool}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens one
      (pre ++ [(.inr (.inl (slot, StackEffect.settleSizes atOpen)), .inr (.inl settled))]) two)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2)
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es)
    (here : es[slot]? = some e) (inUse : e.state = .Named) (unopened : e.opened = none) : settled = true := by
  obtain ⟨_, _, _, _, -, sized, settle, -, held, unopened⟩ :=
    live.settles_unopened named seated ran quiet read here inUse unopened
  exact TcpLayerTopJoin.settle_unopened p.storage.tcpLayer settle sized (StackEffect.settleSizes_fit atOpen) held unopened

end StackGlue.Poll
