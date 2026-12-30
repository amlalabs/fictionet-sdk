import StackProofs.Top.Glue.PollTcpHostRan
import StackProofs.Top.Glue.PollTcpRowsAgree
import TcpLayer.Top.Calls.DialsStand
import TcpLayer.Top.Calls.ListenersInPlace
import TcpLayer.Top.Calls.ListenersStood
import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Join.HoldersInPlace
import TcpLayer.Top.Join.InPlace.Receive
import TcpLayer.Top.Join.InPlace.Send
import TcpLayer.Top.Join.ResolutionSettleMeets
import TcpLayer.Top.Join.RowsHeldRel

/-! # What a run of host calls keeps of the names of TCP's log

* `TcpHostRan.nameKept`: a connection that is over stays over, and one that its user ended stays ended.
* `TcpHostRan.dials`: each dial keeps its number, and the host marks one that has none yet.
* `TcpHostRan.listeners`: the numbers of the connections of listeners stand. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (RowsKept HoldersKept TcpSettleCall TcpSettleAnswer LayerEvSettle project)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop}
  {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List LayerEvSettle} {nm : TcpName}

/-- The relation after a call the run made. -/
theorem related_call {log : List TcpLayerTopJoin.TcpSettleEv} {events : List LayerEvSettle}
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {now : U64} {question answer}
    {next : fictionet_layer_tcp.Tcp TM B G C O}
    (admitted : (TcpLayerTopJoin.tcpHostApiWithSettleOn mem deviceMtu).admits host question)
    (ran : (TcpLayerTopJoin.tcpHostApiWithSettleOn mem deviceMtu).call host now question = ok (answer, next)) :
    ∃ es more, TcpTop.TcpRel mem laws config key cookieKey deviceMtu next (log ++ es) (events ++ more) := by
  obtain ⟨_, _, es, native, after, _, _⟩ :=
    (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
      (cookieKey := cookieKey)).call _ _ admitted live
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
  exact ⟨es, _, after⟩

theorem named_append {id : Nat} {l es : List TcpLayerTopJoin.TcpSettleEv}
    (named : id ∈ names (toHostLog (project l))) : id ∈ names (toHostLog (project (l ++ es))) := by
  unfold TcpLayerTopJoin.project at named ⊢
  rw [List.flatMap_append, toHostLog_append, Uniq.names_append]
  exact List.mem_append_left _ named

theorem TcpHostRan.nameKept (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) : TcpTop.NameKept mem host last nm := by
  induction ran generalizing log events with
  | nil _ => exact .refl _
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact (TcpTop.NameKept.of_api live named ran).trans (ih after (named_append named))
  | rows same _ ih =>
    exact (TcpTop.NameKept.of_holders (RowsKept.of_reads same.count fun i => .inl (same.row i)).holders).trans
      (ih (openResolutionRelWithSettle_of_rowsAgree same live) named)
  | room held _ ih =>
    exact (TcpTop.NameKept.of_holders (RowsKept.of_rowsHeld held).holders).trans (ih (live.of_rowsHeld held) named)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open now _ live place owned ran written
    exact (TcpTop.NameKept.of_holders
      (RowsKept.of_write laws place rfl (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter ran))).holders).trans
      (ih after (named_append named))
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open now live data place owned some_ held consumed
    exact (TcpTop.NameKept.of_holders (.of_consume laws place consumed rfl)).trans (ih after (named_append named))

theorem TcpHostRan.marked (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (marked : TcpTop.DialsMarked mem host) : TcpTop.DialsMarked mem last := by
  induction ran generalizing log events with
  | nil _ => exact marked
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact ih after (marked.of_host_call live ran)
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live) (marked.of_rows_agree same)
  | room held _ ih => exact ih (live.of_rowsHeld held) (marked.of_rows_held held)
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open now _ live place owned ran written
    exact ih after (marked.of_write laws place (TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» ran) rfl
      fun on => (Bool.or_eq_true ..).mpr (.inl on))
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open now live data place owned some_ held consumed
    exact ih after (marked.of_write laws place (TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» consumed) rfl id)

/-- The dials stand after the run, on every log that goes on with what the calls put on record. -/
theorem TcpHostRan.dials (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (stand : TcpTop.DialsStand mem laws config key cookieKey deviceMtu host log events)
    (steps : List TcpLayerTopJoin.TcpSettleEv) :
    TcpTop.DialsStand mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ tcpHostEvents calls) :=
  stand.step live (fun item here => by simp [tcpHostEvents] at here) (ran.marked live stand.marked)
    fun _ => ran.nameKept live

theorem TcpHostRan.listenersKept (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) : TcpTop.ListenersKept mem host last := by
  induction ran generalizing log events with
  | nil _ => exact .refl _
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact (TcpTop.ListenersKept.of_call live ran).trans (ih after)
  | rows same _ ih =>
    exact (TcpTop.ListenersKept.of_rows_agree same).trans (ih (openResolutionRelWithSettle_of_rowsAgree same live))
  | room held _ ih => exact (TcpTop.ListenersKept.of_rows_held held).trans (ih (live.of_rowsHeld held))
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open now _ live place owned ran written
    exact (TcpTop.ListenersKept.of_send_in_place laws place ran).trans (ih after)
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open now live data place owned some_ held consumed
    exact (TcpTop.ListenersKept.of_consume_in_place laws place consumed).trans (ih after)

/-- The calls take no SYN and send none, so the numbers of the connections of listeners stand after what they put on record. -/
theorem TcpHostRan.listeners (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {steps : List TcpLayerTopJoin.TcpSettleEv}
    (after : TcpTop.TcpRel mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ tcpHostEvents calls)) :
    TcpTop.ListenersStand mem config key cookieKey deviceMtu host log last (log ++ steps) (events ++ tcpHostEvents calls) :=
  ((TcpTop.ListenersStand.refl live.1).kept (ran.listenersKept live)).grows after
    (fun item here => by simp [tcpHostEvents] at here) (fun item here => by simp [tcpHostEvents] at here)

#print axioms TcpHostRan.nameKept
#print axioms TcpHostRan.dials

end StackGlue.Poll
