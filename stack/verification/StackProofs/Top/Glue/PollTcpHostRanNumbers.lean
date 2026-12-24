import StackProofs.Top.Glue.PollReturnsTcpHost
import TcpLayer.Top.Join.NumbersKept
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Join.RowsNumberedInPlace

/-! # The host calls of one call on the table number no row but those they open -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (NumbersKept RowsKept RowsNumbered TcpSettleCall TcpSettleAnswer LayerEvSettle)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

theorem TcpHostRan.numbers {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop}
      {timed : Bool} {now : U64}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last) {log : List TcpLayerTopJoin.TcpSettleEv}
    {events : List LayerEvSettle}
    (live : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu host log events) :
    NumbersKept mem opens host last := by
  induction ran generalizing log events with
  | nil host => exact (RowsNumbered.refl host).kept
  | @call before _ _ _ _ _ _ admitted within ran _ ih =>
    have counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n := by
      obtain ⟨_, _, top, _⟩ := id live
      obtain ⟨_, _, rows, _, _⟩ := top.witness
      obtain ⟨n, count, _⟩ := rows.1.count_ok
      exact ⟨n, count⟩
    obtain ⟨_, _, _, native, after, _, _⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call _ _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    exact (NumbersKept.of_call laws counted ran within).trans (ih after)
  | rows same _ ih =>
    exact (RowsKept.of_reads same.count fun i => .inl (same.row i)).numbered.kept.trans
      (ih (openResolutionRelWithSettle_of_rowsAgree same live))
  | room held _ ih =>
    exact (RowsKept.of_rowsHeld held).numbered.kept.trans (ih (live.of_rowsHeld held))
  | sent _ place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
    exact (RowsNumbered.of_send_written laws place ran rfl).kept.trans (ih after)
  | @received _ _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live data place owned some_ held consumed
    exact (RowsNumbered.of_consume laws place consumed rfl).kept.trans (ih after)

variable {p : PublicProfile} {m : PublicModel p} {one two : p.TcpTable} {opens : Usize → Prop}

/-- The same of a call on a table TCP's theorem speaks of: the device MTU is no part of a row. -/
theorem TcpTableLive.numbers (live : TcpTableLive p m one)
    (ran : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu opens false one two) :
    NumbersKept p.tcp.fictionet_layer_tcpmemoryMemoryInst opens one.host two.host := by
  obtain ⟨_, _, rel⟩ := live
  obtain ⟨⟨_, calls⟩, _⟩ := ran
  exact calls.numbers rel

end StackGlue.Poll
