import StackProofs.Top.Glue.PollTcpTableRan
import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Join.RowsNumberedInPlace

/-! # Host calls keep a connection that is over, or that its user ended, so -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (RowsKept TcpSettleCall TcpSettleAnswer LayerEvSettle SameHolder project)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

private theorem named_append {nm : Nat} {l es : List TcpLayerTopJoin.TcpSettleEv}
    (named : nm ∈ names (toHostLog (project l))) : nm ∈ names (toHostLog (project (l ++ es))) := by
  unfold TcpLayerTopJoin.project at named ⊢
  rw [List.flatMap_append, toHostLog_append, Uniq.names_append]
  exact List.mem_append_left _ named

theorem TcpHostRan.shut {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop}
    {host last : fictionet_layer_tcp.Tcp TM B G C O} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : TcpHostRan mem laws deviceMtu opens host calls last) {log : List TcpLayerTopJoin.TcpSettleEv}
    {events : List LayerEvSettle}
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {nm : TcpName}
    (named : tcpNameId nm ∈ names (toHostLog (project log))) (shut : TcpTop.NameShut mem host nm) :
    TcpTop.NameShut mem last nm := by
  induction ran generalizing log events with
  | nil _ => exact shut
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, _, native, after, _, _⟩ :=
      (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
        (cookieKey := cookieKey)).call _ _ admitted live
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
    exact ih after (named_append named) (shut.of_api live named ran)
  | rows same _ ih =>
    exact ih (TcpLayerTopJoin.openResolutionRelWithSettle_of_rowsAgree same live) named
      (shut.of_holders (RowsKept.of_reads same.count fun i => .inl (same.row i)).holders)
  | room held _ ih => exact ih (live.of_rowsHeld held) named (shut.of_holders (RowsKept.of_rowsHeld held).holders)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
    exact ih after (named_append named) (shut.of_holders
      (RowsKept.of_write laws place rfl (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter ran))).holders)
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live data place owned some_ held consumed
    exact ih after (named_append named) (shut.of_holders
      (RowsKept.of_write laws place rfl (.of_waiter (TcpEffect.consume_keeps_waiter consumed))).holders)

#print axioms TcpHostRan.shut

end StackGlue.Poll
