import StackProofs.Top.Glue.PollTcpHostRanNames
import TcpLayer.Top.Calls.DialClock
import TcpLayer.Top.Calls.LogSteps
import TcpLayer.Top.Calls.OpenActiveRan

/-! # Host calls give a dial no number

After the calls of the application the connection of an active OPEN has no number, whether it was opened before them
(`TcpHostRan.unnumbered`) or by one of them (`TcpHostRan.opens_unnumbered`). -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (HoldersKept RowsKept TcpSettleCall TcpSettleAnswer LayerEvSettle)
open TcpProtoSpec.HostForm (mem_names_of_conn_mem)
open TcpTop (DialClock DialTo NameKept NewNumber)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpProtoSpec.HostCalls.TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop}
  {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List LayerEvSettle} {nm : TcpName} {pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address}

/-- The calls give no number to a dial that has none. -/
theorem TcpHostRan.unnumbered (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) (marked : TcpTop.DialsMarked mem host)
    (on : DialTo log nm pair) (clock : DialClock mem host nm none) : DialClock mem last nm none := by
  induction ran generalizing log events with
  | nil _ => exact clock
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact ih after (marked.of_host_call live ran) on.append (clock.of_host_call marked live on after ran)
  | rows same _ ih =>
    exact ih (openResolutionRelWithSettle_of_rowsAgree same live) (marked.of_rows_agree same) on
      fun row ⟨n, counted, inside, read⟩ =>
        clock row ⟨n, same.count.symm.trans counted, inside, (same.row _).symm.trans read⟩
  | room held _ ih =>
    refine ih (live.of_rowsHeld held) (marked.of_rows_held held) on ?_
    rintro _ ⟨n, counted, inside, read⟩
    obtain ⟨old, prior, _, rfl, -⟩ := held.back _ _ read
    exact clock old ⟨n, held.count.symm.trans counted, inside, prior⟩
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open now _ live place owned ran written
    have wrote := TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» (seat := default) ran
    exact ih after (marked.of_write laws place wrote rfl fun on => (Bool.or_eq_true ..).mpr (.inl on)) on.append
      (clock.of_write marked (.of_holders
        (RowsKept.of_write laws place rfl (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter ran))).holders)
        place wrote.number rfl after on.append)
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open now live data place owned some_ held consumed
    have wrote := TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» (seat := default) consumed
    exact ih after (marked.of_write laws place wrote rfl id) on.append
      (clock.of_write marked (.of_holders (.of_consume laws place consumed rfl)) place wrote.number rfl after on.append)

/-- **The connection of each active OPEN** among the calls has no number after them. -/
theorem TcpHostRan.opens_unnumbered (ran : TcpHostRan mem laws deviceMtu opens now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) (marked : TcpTop.DialsMarked mem host)
    {place : Usize} {la ra : addresses.Address} {lp rp : U16} {data : Slice U8} {out : List U8}
    (asked : (.inl (.OpenActive place la lp ra rp, data), .inl (.Named nm, out)) ∈ calls) :
    DialClock mem last nm none := by
  induction ran generalizing log events with
  | nil _ => cases asked
  | call admitted _ ran rest ih =>
    obtain ⟨after, -⟩ := TcpTop.TcpRel.host_steps live admitted ran
    have marked := marked.of_host_call live ran
    rcases List.mem_cons.mp asked with is | later
    · cases is
      have opened := TcpTop.open_active_ran ran
      exact rest.unnumbered after marked (TcpTop.OpenQuiet.of_open live after opened).dialTo (.of_open live opened)
    · exact ih after marked later
  | rows same _ ih => exact ih (openResolutionRelWithSettle_of_rowsAgree same live) (marked.of_rows_agree same) asked
  | room held _ ih => exact ih (live.of_rowsHeld held) (marked.of_rows_held held) asked
  | sent place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open now _ live place owned ran written
    exact ih after (marked.of_write laws place (TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» ran) rfl
      fun on => (Bool.or_eq_true ..).mpr (.inl on)) ((List.mem_cons.mp asked).resolve_left nofun)
  | @received _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.consume_in_place_open now live data place owned some_ held consumed
    exact ih after (marked.of_write laws place (TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» consumed) rfl id)
      ((List.mem_cons.mp asked).resolve_left nofun)

#print axioms TcpHostRan.opens_unnumbered

end StackGlue.Poll
