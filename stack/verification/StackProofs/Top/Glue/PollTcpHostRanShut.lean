import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Top.Calls.AbortShuts
import TcpLayer.Top.Calls.NamesBelow
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Join.RowsNumberedInPlace

/-! # What a run of host calls says of one connection

* `TcpHostRan.shut`: a connection that is over, or that its user ended, stays so.
* `TcpHostRan.shut_after_abort`: after an ABORT, taken or refused, it is so.
* `TcpHostRan.aborted`: an ABORT that was taken leaves the row CLOSED and with nothing to read.
* `TcpHostRan.not_reported`: no report before an OPEN is on the name the OPEN gives. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpLayerTopJoin (RowsKept HoldersKept TcpSettleCall TcpSettleAnswer LayerEvSettle SameHolder project opensCall)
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

theorem TcpHostRan.shut (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) (shut : TcpTop.NameShut mem host nm) :
    TcpTop.NameShut mem last nm := by
  induction ran generalizing log events with
  | nil _ => exact shut
  | call admitted _ ran _ ih =>
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact ih after (named_append named) (shut.of_api live named ran)
  | rows same _ ih =>
    exact ih (TcpLayerTopJoin.openResolutionRelWithSettle_of_rowsAgree same live) named
      (shut.of_holders (RowsKept.of_reads same.count fun i => .inl (same.row i)).holders)
  | room held _ ih => exact ih (live.of_rowsHeld held) named (shut.of_holders (RowsKept.of_rowsHeld held).holders)
  | sent _ place owned ran written _ ih =>
    obtain ⟨_, after, -⟩ := TcpLayerTopJoin.send_in_place_open (now := 0#u64) (Nat.zero_le _) live place owned ran written
    exact ih after (named_append named) (shut.of_holders
      (RowsKept.of_write laws place rfl (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter ran))).holders)
  | @received _ _ _ _ _ data _ _ _ _ place owned some_ held consumed _ ih =>
    obtain ⟨_, after⟩ := TcpLayerTopJoin.consume_in_place_open live data place owned some_ held consumed
    exact ih after (named_append named) (shut.of_holders
      (RowsKept.of_write laws place rfl (.of_waiter (TcpEffect.consume_keeps_waiter consumed))).holders)

/-- A run without a call changes no row but in the free room of its send buffer. -/
private theorem TcpHostRan.same_row (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    (none_ : calls = []) {i : Usize} {row : fictionet_layer_tcp.conn.Conn B G}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row)) :
    ∃ sends, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row last.rows i =
      ok (some { row with send_buffer := sends }) := by
  induction ran generalizing row with
  | nil _ => exact ⟨row.send_buffer, read⟩
  | call | sent | received => cases none_
  | rows same _ ih => exact ih none_ ((same.row i).symm.trans read)
  | room held _ ih =>
    obtain ⟨_, here, _, rfl, _⟩ := held.fwd i row read
    exact ih none_ here

/-- A run of one ABORT that was taken: the row still holds the name, CLOSED and with nothing to read. -/
theorem TcpHostRan.aborted (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last) {data : Slice U8}
    {out : List U8} (one : calls = [(.inl (.Abort nm, data), .inl (.Taken, out))])
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) :
    nm.generation ≠ 0#u64 ∧
      ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row last.rows nm.row = ok (some row) ∧
        TcpEffect.ownsName row nm.generation ∧ row.incarnation.state = .Closed ∧ row.recv_buffer.len = 0#usize := by
  induction ran generalizing log events with
  | nil _ => cases one
  | call _ _ ran rest _ =>
    cases one
    obtain ⟨numbered, _, slot, left⟩ := TcpTop.aborted_row live ran
    obtain ⟨_, read⟩ := rest.same_row rfl slot.choose_spec.2.2
    exact ⟨numbered, _, read, left⟩
  | rows same _ ih => exact ih one (TcpLayerTopJoin.openResolutionRelWithSettle_of_rowsAgree same live)
  | room held _ ih => exact ih one (live.of_rowsHeld held)
  | sent | received => cases one

/-- A run that begins with an ABORT, taken or refused, on a name of the log. -/
theorem TcpHostRan.shut_after_abort (ran : TcpHostRan mem laws deviceMtu opens timed now host calls last)
    {data : Slice U8} {answer : TcpSettleAnswer} {rest : List (TcpSettleCall × TcpSettleAnswer)}
    (first : calls = (.inl (.Abort nm, data), answer) :: rest)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) : TcpTop.NameShut mem last nm := by
  induction ran generalizing log events with
  | nil _ => cases first
  | call admitted _ ran more _ =>
    cases first
    obtain ⟨_, _, after⟩ := related_call live admitted ran
    exact more.shut after (named_append named) (.of_abort live ran)
  | rows same _ ih => exact ih first (TcpLayerTopJoin.openResolutionRelWithSettle_of_rowsAgree same live) named
  | room held _ ih => exact ih first (live.of_rowsHeld held) named
  | sent | received => cases first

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

#print axioms TcpHostRan.shut
#print axioms TcpHostRan.aborted
#print axioms TcpHostRan.shut_after_abort
#print axioms TcpHostRan.not_reported

end StackGlue.Poll
