import StackProofs.Top.Glue.PollTcpHostRanNumbers
import StackProofs.Top.Glue.PollTcpHostRanRelated
import TcpLayer.Top.Calls.AbortShuts
import TcpLayer.Top.Calls.NamesBelow
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Join.RowsNumberedInPlace

/-! # What a run of host calls says of one connection

* `TcpHostRan.nameKept`: a connection that is over stays over, and one that its user ended stays ended.
* `TcpHostRan.closed_after_abort`: after an ABORT, taken or refused, it is over.
* `TcpHostRan.shut_after_release`: after a RELEASE, taken or refused, it is over or its user ended it.
* `TcpHostRan.not_reported`: no report before an OPEN is on the name the OPEN gives. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (RowsKept HoldersKept TcpSettleCall TcpSettleAnswer LayerEvSettle SameHolder project
  opensCall)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : fictionet_layer_tcp.memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop}
  {timed : Bool} {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List LayerEvSettle} {nm : TcpName}

private theorem named_append {id : Nat} {l es : List TcpLayerTopJoin.TcpSettleEv}
    (named : id ∈ names (toHostLog (project l))) : id ∈ names (toHostLog (project (l ++ es))) := by
  unfold TcpLayerTopJoin.project at named ⊢
  rw [List.flatMap_append, toHostLog_append, Uniq.names_append]
  exact List.mem_append_left _ named

/-- The relation after a call the run made. -/
private theorem related_call {next : fictionet_layer_tcp.Tcp TM B G C O} {question : TcpSettleCall}
    {answer : TcpSettleAnswer}
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (admitted : (TcpLayerTopJoin.tcpHostApiWithSettleOn mem deviceMtu).admits host question)
    (ran : (TcpLayerTopJoin.tcpHostApiWithSettleOn mem deviceMtu).call host now question = ok (answer, next)) :
    ∃ es more, TcpTop.TcpRel mem laws config key cookieKey deviceMtu next (log ++ es) (events ++ more) := by
  obtain ⟨_, _, es, native, after, _, _⟩ :=
    (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := laws) (config := config) (key := key)
      (cookieKey := cookieKey)).call _ _ admitted live
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans native)
  exact ⟨es, _, after⟩

theorem TcpHostRan.nameKept (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) : TcpTop.NameKept mem host last nm := by
  induction ran generalizing log events with
  | nil _ => exact .refl _
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact (TcpTop.NameKept.of_api live named ran).trans (ih after (named_append named))
  | rows same _ ih =>
    exact (TcpTop.NameKept.of_holders (RowsKept.of_reads same.count fun i => .inl (same.row i)).holders).trans
      (ih (TcpLayerTopJoin.openResolutionRelWithSettle_of_rowsAgree same live) named)
  | room held _ ih =>
    exact (TcpTop.NameKept.of_holders (RowsKept.of_rowsHeld held).holders).trans (ih (live.of_rowsHeld held) named)
  | sent _ place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
    exact (TcpTop.NameKept.of_holders
      (RowsKept.of_write laws place rfl (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter ran))).holders).trans
      (ih after (named_append named))
  | @received _ _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live data place owned some_ held consumed
    exact (TcpTop.NameKept.of_holders
      (RowsKept.of_write laws place rfl (.of_waiter (TcpEffect.consume_keeps_waiter consumed))).holders).trans
      (ih after (named_append named))

variable {data : Slice U8} {answer : TcpSettleAnswer} {rest : List (TcpSettleCall × TcpSettleAnswer)}

/-- A run that begins with an ABORT, taken or refused, of the connection a row not released holds. -/
theorem TcpHostRan.closed_after_abort
    (ran : TcpHostRan mem laws deviceMtu opens timed now host ((.inl (.Abort nm, data), answer) :: rest) last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) {row : fictionet_layer_tcp.conn.Conn B G}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows nm.row = ok (some row))
    (owned : row.orphaned = false) : TcpTop.NameClosed mem last nm := by
  obtain ⟨_, _, start, admitted, abort, more⟩ := ran.at_call (pre := []) ⟨nofun, nofun⟩
  obtain ⟨_, there⟩ := start.related live
  obtain ⟨_, _, after⟩ := related_call there admitted abort
  obtain ⟨_, seen, same⟩ := start.held live (place := nm.row) nofun read
  exact (more.nameKept after (named_append (named_append named))).closed
    (.of_abort laws seen (same.orphaned.trans owned) abort)

/-- A run that begins with a RELEASE, taken or refused, of a name of the log. -/
theorem TcpHostRan.shut_after_release
    (ran : TcpHostRan mem laws deviceMtu opens timed now host ((.inl (.Release nm, data), answer) :: rest) last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) : TcpTop.NameShut mem last nm := by
  obtain ⟨_, _, start, admitted, release, more⟩ := ran.at_call (pre := []) ⟨nofun, nofun⟩
  obtain ⟨_, there⟩ := start.related live
  obtain ⟨_, _, after⟩ := related_call there admitted release
  exact (more.nameKept after (named_append (named_append named))).shut (.of_release there after release)

/-- The name an OPEN of the run gave is above the names of the log before the run. -/
theorem TcpHostRan.opened_above (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    {pre post : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {data : Slice U8} {out : List U8}
    (split : calls = pre ++ (.inl (call, data), .inl (.Named nm, out)) :: post) (opening : opensCall call = true)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) :
    nm.generation ≠ 0#u64 ∧ ∀ was : TcpName, tcpNameId was ∈ names (toHostLog (project log)) →
      was.generation.val < nm.generation.val := by
  induction ran generalizing log events pre with
  | nil _ => cases pre <;> cases split
  | call admitted _ ran _ ih =>
    cases pre with
    | nil => cases split; exact TcpTop.opened_above live opening ran
    | cons =>
      obtain ⟨_, rfl⟩ := List.cons.inj split
      obtain ⟨_, _, after⟩ := related_call live admitted ran
      exact (ih rfl after).imp_right fun above was named => above was (named_append named)
  | rows same _ ih => exact ih split (TcpLayerTopJoin.openResolutionRelWithSettle_of_rowsAgree same live)
  | room held _ ih => exact ih split (live.of_rowsHeld held)
  | sent _ place owned ran written _ ih =>
    cases pre with
    | nil => cases split
    | cons =>
      obtain ⟨_, rfl⟩ := List.cons.inj split
      obtain ⟨_, after, -⟩ :=
        TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
      exact (ih rfl after).imp_right fun above was named => above was (named_append named)
  | @received _ _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    cases pre with
    | nil => cases split
    | cons =>
      obtain ⟨_, rfl⟩ := List.cons.inj split
      obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live data place owned some_ held consumed
      exact (ih rfl after).imp_right fun above was named => above was (named_append named)

/-- No report before an OPEN of the run is on the name the OPEN gave. -/
theorem TcpHostRan.not_reported (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    {pre post : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {data : Slice U8} {out : List U8}
    (split : calls = pre ++ (.inl (call, data), .inl (.Named nm, out)) :: post) (opening : opensCall call = true)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) :
    ∀ question report, (question, .inr (.inr (.Up (.Report report)))) ∈ pre → report.name ≠ nm := by
  induction ran generalizing log events pre with
  | nil _ => cases pre <;> cases split
  | call admitted within ran rest ih =>
    cases pre with
    | nil => exact fun _ _ member => nomatch member
    | cons =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj split
      obtain ⟨_, _, after⟩ := related_call live admitted ran
      intro question report member is
      rcases List.mem_cons.mp member with here | later
      · cases here
        obtain ⟨numbered, above⟩ :=
          (TcpHostRan.call admitted within ran rest).opened_above (pre := _ :: _) rfl opening live
        rcases TcpTop.pulled_named live ran with zero | named
        · exact numbered (is ▸ zero)
        · exact absurd (above _ named) (by rw [is]; exact lt_irrefl _)
      · exact ih rfl after question report later is
  | rows same _ ih => exact ih split (TcpLayerTopJoin.openResolutionRelWithSettle_of_rowsAgree same live)
  | room held _ ih => exact ih split (live.of_rowsHeld held)
  | sent _ place owned ran written _ ih =>
    cases pre with
    | nil => cases split
    | cons =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj split
      obtain ⟨_, after, -⟩ :=
        TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
      exact fun question report member => ih rfl after question report ((List.mem_cons.mp member).resolve_left nofun)
  | @received _ _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    cases pre with
    | nil => cases split
    | cons =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj split
      obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live data place owned some_ held consumed
      exact fun question report member => ih rfl after question report ((List.mem_cons.mp member).resolve_left nofun)

#print axioms TcpHostRan.nameKept
#print axioms TcpHostRan.closed_after_abort
#print axioms TcpHostRan.shut_after_release
#print axioms TcpHostRan.not_reported

end StackGlue.Poll
