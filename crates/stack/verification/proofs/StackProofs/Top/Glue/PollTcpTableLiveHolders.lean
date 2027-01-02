import StackProofs.Top.Glue.PollReturnsTcpHost
import StackProofs.Top.Glue.PollTcpHeldFor
import TcpLayer.Top.Calls.RanHolders
import TcpLayer.Top.Join.Unopened

/-! # Who holds the rows of a table that TCP's theorem speaks of, after the calls of one call on it

What `TcpTop.CallsRan` keeps of the holders of the rows, said of `TcpTableLive`. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopInv (SlotSome)
open TcpLayerTopJoin (ListensEmpty NumbersKept NumbersWithin RowsHeldBut SeatsKept TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {opens but : Usize → Prop}
  {calls : List (TcpSettleCall × TcpSettleAnswer)}

/-- The same of a call on a table TCP's theorem speaks of: the device MTU is no part of a row. -/
theorem TcpTableLive.heldBut_of (live : TcpTableLive p m one)
    (ran : TcpTableRanCalls p.tcp m.base.mtu opens one calls two)
    (within : ∀ c ∈ calls, NumbersWithin but c.1 c.2) :
    RowsHeldBut p.tcp.fictionet_layer_tcpmemoryMemoryInst but one.host two.host := by
  obtain ⟨_, _, rel⟩ := live
  exact ran.1.heldBut rel within

theorem TcpTableLive.numbers (live : TcpTableLive p m one)
    (ran : TcpTableRanCalls p.tcp m.base.mtu opens one calls two)
    (unnamed : ∀ c ∈ calls, ∀ who octets, c.2 ≠ .inl (.Named who, octets)) :
    NumbersKept p.tcp.fictionet_layer_tcpmemoryMemoryInst but one.host two.host := by
  obtain ⟨_, _, rel⟩ := live
  exact ran.1.numbers rel unnamed

theorem TcpTableLive.heldBut (live : TcpTableLive p m one)
    (ran : TcpTableRan p.tcp m.base.mtu opens one two) :
    RowsHeldBut p.tcp.fictionet_layer_tcpmemoryMemoryInst opens one.host two.host := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, calls⟩, _⟩ := ran
  exact calls.heldBut rel calls.within

theorem TcpTableLive.seats (live : TcpTableLive p m one)
    (ran : TcpTableRan p.tcp m.base.mtu opens one two) :
    SeatsKept p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host two.host := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, calls⟩, _⟩ := ran
  exact ⟨(calls.seats rel).row, (calls.seats rel).count⟩

theorem TcpTableLive.listens (live : TcpTableLive p m one)
    (ran : TcpTableRan p.tcp m.base.mtu opens one two)
    (empty : ListensEmpty p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host) :
    ListensEmpty p.tcp.fictionet_layer_tcpmemoryMemoryInst two.host := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, calls⟩, _⟩ := ran
  exact calls.listens rel empty

theorem TcpTableLive.unopened (live : TcpTableLive p m one) :
    TcpLayerTopJoin.RowsUnopened p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host := by
  obtain ⟨_, _, rel⟩ := live
  exact rel.unopened

/-- The row an OPEN was answered for is held for the name. -/
theorem TcpTableLive.opened (live : TcpTableLive p m one) {who : fictionet_interface_streams.tcp.TcpName} {call}
    {data : Slice U8} {octets : List U8} {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (opening : TcpLayerTopJoin.opensCall call = true)
    (ran : TcpTableRanCalls p.tcp m.base.mtu opens one
      (pre ++ (.inl (call, data), .inl (.Named who, octets)) :: post) two)
    (later : ∀ c ∈ post, NumbersWithin (· ≠ who.row) c.1 c.2) :
    ∀ row, SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst two.host who.row row →
      HeldFor (some who.generation) row := by
  obtain ⟨_, _, rel⟩ := live
  intro row slot
  obtain ⟨numbered, _, read, number, owned⟩ := TcpTop.CallsRan.opened opening rel ran.1 later
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans slot.choose_spec.2.2))
  exact ⟨number, fun zero => numbered (Option.some.inj zero), owned⟩

end StackGlue.Poll
