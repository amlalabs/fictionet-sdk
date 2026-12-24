import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveStatus
import StackProofs.Top.Glue.PollTcpAbortAtRow
import StackProofs.Top.Glue.PollTcpHostRanNumbers
import StackProofs.Top.Glue.PollTcpHostRanShut
import TcpLayer.Top.Calls.Handshake
import TcpLayer.Top.Calls.WaitsStay

/-! # What TCP's record says of a connection after the host calls of one TCP call

* `StandsWith.over_kept`: the clause `over` of `ProgramOf`, for a connection the program knew the end of before, after
  any step that leaves its name (`NameKept`). `StandsWith.over_after`: after the host calls.
* `StandsWith.shown_kept`: the clause `shown`, less what a RECEIVE of it gave, after any step that leaves the row to
  its connection. `StandsWith.shown_after`: after the host calls (`gave_nothing`: no RECEIVE was asked).
* `StandsWith.over_of_closed`: one whose row is CLOSED before the calls is over after them.
* `StandsWith.over_abort_at`: after an ABORT of a socket's connection, whatever it was answered, it is over.
* `StandsWith.over_release_asked`: after a RELEASE of one it is over, or its user ended it.
* `StandsWith.not_reported`: no report of the calls is on the connection they opened.
* `StandsWith.opened_unset`: nothing was set before them on that connection.
* `handshake_of_status`: the handshake, from the STATUS the program is given.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer opensCall)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r r' : Records} {steps : List TcpLayerTopJoin.TcpSettleEv}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens : Usize → Prop} {timed : Bool} {nm : TcpName}

theorem rel_after (records : RecordsOf n m r) (holds : HoldsSettings s m)
    (reached : PublicReached p after (m.tcpRan steps calls)) (log : r'.tcpLog = r.tcpLog ++ steps)
    (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) :
    TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey
      s.cookieKey s.mtu (tcpAtMtu after.sockets.tcp.host s.mtu) r'.tcpLog r'.tcpEvents := by
  rw [holds.tcp, holds.tcpKey, holds.cookieKey, holds.mtu, log, events, records.tcpLog, records.tcpEvents]
  exact reached.tcp

theorem ran_at (holds : HoldsSettings s m)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls
      after.sockets.tcp) :
    TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.mtu opens timed before.sockets.tcp.now
      (tcpAtMtu before.sockets.tcp.host s.mtu) calls (tcpAtMtu after.sockets.tcp.host s.mtu) := by
  rw [holds.mtu]; exact ran.1

theorem named_after (log : r'.tcpLog = r.tcpLog ++ steps)
    (named : tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog))) :
    tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r'.tcpLog)) := by
  unfold TcpLayerTopJoin.project at named ⊢
  rw [log, List.flatMap_append, toHostLog_append, Uniq.names_append]
  exact List.mem_append_left _ named

/-- The end of a connection that the program knows is on record after a step too. -/
theorem StandsWith.over_kept (stands : StandsWith codeOffsets s n before m g r)
    (rel' : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu
      (tcpAtMtu after.sockets.tcp.host s.mtu) r'.tcpLog r'.tcpEvents) (log : r'.tcpLog = r.tcpLog ++ steps)
    {h : sockets.TcpHandle} {how : Ending} (over : g.over h = some how) (has : g.nm h = some nm)
    (kept : TcpTop.NameKept p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu before.sockets.tcp.host s.mtu)
      (tcpAtMtu after.sockets.tcp.host s.mtu) nm) :
    ConnectionNow codeOffsets s r' nm fun _ log => OverAs how log := by
  obtain ⟨cs, c, clog, named, reads, now, -, is⟩ := stands.program.over h nm over has
  rw [tcpHost_code, codeOffsets_cookie] at reads
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  rcases is with over | ⟨rfl, by_⟩
  · exact connectionNow_of_log ((TcpTop.unheld_connectionLog rel' (named_after log named)
      (kept.closed (.of_reading rel reads now over))).mono fun _ _ => Or.inl)
  · exact connectionNow_of_log (((kept.shut (.of_reading rel reads now (.inr by_))).log rel'
      (named_after log named)).mono fun _ _ => Or.imp_right (⟨rfl, ·⟩))

theorem StandsWith.over_after (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {h : sockets.TcpHandle} {how : Ending} (over : g.over h = some how) (has : g.nm h = some nm) :
    ConnectionNow codeOffsets s r' nm fun _ log => OverAs how log := by
  obtain ⟨_, _, _, named, -⟩ := stands.program.over h nm over has
  exact stands.over_kept (rel_after stands.records stands.holds reached log events) log over has
    ((ran_at stands.holds ran).nameKept (tcpRel_of_reached stands.reached stands.records stands.holds) named)

/-- A connection whose row is CLOSED before the calls is over after them. -/
theorem StandsWith.over_of_closed (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {h : sockets.TcpHandle} (has : g.nm h = some nm) {row}
    (read : p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      before.sockets.tcp.host.rows nm.row = ok (some row)) (closed : row.incarnation.state = .Closed) :
    Over codeOffsets s r' nm := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  obtain ⟨numbered, _, read', same, -⟩ := stands.program.row_owns stands.table has
  have named := TcpTop.row_named rel read' same numbered
  refine connectionNow_of_log (TcpTop.unheld_connectionLog (rel_after stands.records stands.holds reached log events)
    (named_after log named) (((ran_at stands.holds ran).nameKept rel named).closed fun _ slot _ => ?_))
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans slot.choose_spec.2.2))
  exact closed

/-- After an ABORT at the place of a socket's connection, taken or refused, the connection is over. A CLOSED row
refuses the ABORT without a name, and there it was over before (RFC 9293 3.10.5). -/
theorem StandsWith.over_abort_at (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {h : sockets.TcpHandle} (has : g.nm h = some nm)
    {call : TcpSettleCall × TcpSettleAnswer} {rest : List (TcpSettleCall × TcpSettleAnswer)}
    (asked : tcpAbortAtCall p.tcp before.sockets.tcp.host before.sockets.tcp.now nm.row = ok call)
    (first : calls = call :: rest) : Over codeOffsets s r' nm := by
  obtain ⟨numbered, row, read, same, held⟩ := stands.program.row_owns stands.table has
  obtain ⟨who, _, _, rfl, asks⟩ := tcpAbortAtCall_name p.storage.tcpLayer.rows asked read
  rcases asks with is | closed | gone
  · rw [same] at is
    subst is first
    have rel := tcpRel_of_reached stands.reached stands.records stands.holds
    have named := TcpTop.row_named rel read same numbered
    exact connectionNow_of_log (TcpTop.unheld_connectionLog (rel_after stands.records stands.holds reached log events)
      (named_after log named) ((ran_at stands.holds ran).closed_after_abort rel named read held))
  · exact stands.over_of_closed reached ran log events has read closed
  · exact nomatch held.symm.trans gone

/-- After a RELEASE, taken or refused, the connection is over on record, or ended by its user. -/
theorem StandsWith.over_release_asked (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {h : sockets.TcpHandle} (has : g.nm h = some nm)
    {data : Slice U8} {answer : TcpSettleAnswer} {rest : List (TcpSettleCall × TcpSettleAnswer)}
    (first : calls = (.inl (.Release nm, data), answer) :: rest) :
    ConnectionNow codeOffsets s r' nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  obtain ⟨numbered, row, read, same, -⟩ := stands.program.row_owns stands.table has
  have named := TcpTop.row_named rel read same numbered
  subst first
  exact connectionNow_of_log (((ran_at stands.holds ran).shut_after_release rel named).log
    (rel_after stands.records stands.holds reached log events) (named_after log named))

/-- What the program was shown on a connection and did not take may be received still, less what a RECEIVE of the step
gave, or the connection is over and nothing waits, after a step that leaves its row to it. -/
theorem StandsWith.shown_kept (stands : StandsWith codeOffsets s n before m g r)
    (rel' : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu
      (tcpAtMtu after.sockets.tcp.host s.mtu) r'.tcpLog r'.tcpEvents) (log : r'.tcpLog = r.tcpLog ++ steps)
    {more : List TcpLayerTopJoin.LayerEvSettle} (events : r'.tcpEvents = r.tcpEvents ++ more) {k : sockets.TcpHandle}
    {taken : List U8}
    (stays : ∀ nm, g.nm k = some nm → ∀ row,
      p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        before.sockets.tcp.host.rows nm.row = ok (some row) →
      ∃ row', p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
        after.sockets.tcp.host.rows nm.row = ok (some row') ∧ TcpLayerTopJoin.HeldAs row row')
    (gave : ∀ nm, g.nm k = some nm → TcpTop.Gave nm more taken) :
    ShownWaits codeOffsets s r' (g.nm k) ((g.shown k).drop taken.length) := by
  intro some_
  obtain ⟨nm, has, waits⟩ := stands.program.shown k fun none_ => some_ (by rw [none_, List.drop_nil])
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have appended := rel'
  rw [log, events] at appended
  have owns := stands.program.row_owns stands.table has
  obtain ⟨numbered, row, read, owned⟩ := stands.program.row_owns stands.table has
  obtain ⟨row', read', held⟩ := stays nm has row read
  obtain ⟨first, second, runs⟩ := TcpTop.readable_ok rel nm
  obtain ⟨first', second', runs'⟩ := TcpTop.readable_ok rel' nm
  have waited : g.shown k <+: first.val ++ second.val ∨ first.val ++ second.val = [] ∧
      ¬ TcpTop.StillGoing s.tcp s.tcpKey s.cookieKey s.mtu r.tcpLog nm := by
    refine waits.imp (readable_prefix_of_receivable rel owns runs) fun ended_ => ⟨?_, fun going => ?_⟩
    · by_contra waiting
      exact ended_.1 _ waiting (receivable_of_readable rel runs List.prefix_rfl waiting)
    · obtain ⟨-, cs, c, clog, -, reads, now, -, over⟩ := ended_
      rw [tcpHost_code, codeOffsets_cookie] at reads
      exact nomatch (going cs reads c clog now).symm.trans over
  refine ⟨nm, has, ?_⟩
  rcases TcpTop.waits_after (gave nm has) rel appended read read' owned numbered held runs runs' waited
    with front | ⟨nothing, over⟩
  · exact .inl (receivable_of_readable rel' runs' front some_)
  · rw [← log] at over
    exact .inr ⟨noneWaits_of_empty_readable rel' ⟨numbered, row', read', held.generation.trans owned.1,
      held.orphaned.trans owned.2⟩ runs' (List.append_eq_nil_iff.mp nothing), connectionNow_of_log over⟩

/-- Calls without a RECEIVE of the name gave none of its octets. -/
theorem gave_nothing (none_ : ∀ who count data answer, (.inl (.ReceiveRead who count, data), answer) ∈ calls →
    who ≠ nm) : TcpTop.Gave nm (tcpHostEvents calls) [] := by
  refine .nothing fun who count data asked => ?_
  obtain ⟨⟨_, _⟩, member, is⟩ := List.mem_flatMap.mp asked
  rcases List.mem_pair.mp is with is | is
  · cases is
    exact none_ who count data _ member
  · cases is

/-- The same over host calls that hold the row and make no RECEIVE of it. -/
theorem StandsWith.shown_after (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {k : sockets.TcpHandle} {taken : List U8}
    (within : ∀ nm, g.nm k = some nm → ∀ c ∈ calls, NumbersWithin (· ≠ nm.row) c.1 c.2)
    (gave : ∀ nm, g.nm k = some nm → TcpTop.Gave nm (tcpHostEvents calls) taken) :
    ShownWaits codeOffsets s r' (g.nm k) ((g.shown k).drop taken.length) :=
  stands.shown_kept (rel_after stands.records stands.holds reached log events) log events
    (fun nm has _ read => (ran_at stands.holds ran).held
      (tcpRel_of_reached stands.reached stands.records stands.holds) (within nm has) read) gave

/-- Calls with no report of a connection. -/
theorem reportsOn_nil {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (none_ : ∀ question report, (question, .inr (.inr (.Up (.Report report)))) ∈ calls → report.name ≠ nm) :
    reportsOn nm (tcpHostEvents calls) = [] := by
  induction calls with
  | nil => rfl
  | cons first rest ih =>
    rw [show first :: rest = [first] ++ rest from rfl, reportsOn_tcpHostEvents_append,
      ih fun question report member => none_ question report (List.mem_cons_of_mem _ member), List.append_nil]
    obtain ⟨question, answer⟩ := first
    rcases answer with _ | _ | up
    · rfl
    · rfl
    · cases up with
      | Up up => cases up with
        | Report report => simp [reportsOn, tcpHostEvents, none_ question report (List.mem_cons_self ..)]
        | _ => rfl
      | _ => rfl

/-- No report of the calls is on the connection they opened: each report was handed up before the OPEN, for a
connection the log had. -/
theorem StandsWith.not_reported (stands : StandsWith o s n before m g r) {table : p.TcpTable}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls table)
    {pre post : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {data : Slice U8} {out : List U8}
    (split : calls = pre ++ [(.inl (call, data), .inl (.Named nm, out))] ++ post) (opening : opensCall call = true)
    (quiet : ∀ c ∈ post, ∃ setting answer, c = (.inl (.Set nm setting, tcpNoOctets), .inl (answer, []))) :
    reportsOn nm (tcpHostEvents calls) = [] := by
  rw [List.append_assoc] at split
  refine reportsOn_nil fun question report member => ?_
  rw [split] at member
  rcases List.mem_append.mp member with early | late
  · exact ran.1.not_reported split opening stands.reached.tcp question report early
  · rcases List.mem_cons.mp late with is | late
    · cases is
    · obtain ⟨_, _, is⟩ := quiet _ late
      cases is

/-- Nothing was set before the calls on the connection they opened: its name is above every name of the log. -/
theorem StandsWith.opened_unset (stands : StandsWith o s n before m g r) {table : p.TcpTable}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls table)
    {pre post : List (TcpSettleCall × TcpSettleAnswer)} {call : TcpHostCall} {data : Slice U8} {out : List U8}
    (split : calls = pre ++ [(.inl (call, data), .inl (.Named nm, out))] ++ post) (opening : opensCall call = true) :
    NoSetOn nm (userCalls r.tcpEvents) := by
  rw [List.append_assoc] at split
  refine noSetOn_userCalls fun setting data mem => ?_
  have named := stands.sets nm setting data mem
  rw [stands.records.tcpLog] at named
  exact lt_irrefl _ ((ran.1.opened_above split opening stands.reached.tcp).2 nm named)

/-- The handshake is not done in LISTEN and SYN-RECEIVED. In a state after them it is done, or the user ended the
connection. SYN-SENT and CLOSED are not here. -/
theorem handshake_of_status (stands : StandsWith codeOffsets s n before m g r)
    {h : sockets.TcpHandle} (minted : h.tag ≠ 0#u64) (has : g.nm h = some nm)
    {st : sockets.tcp.TcpStatus}
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st)) :
    (st.state = .Listen ∨ st.state = .SynReceived →
      ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = false) ∧
    (st.state ≠ .Listen → st.state ≠ .SynSent → st.state ≠ .SynReceived → st.state ≠ .Closed →
      ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true) := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  obtain ⟨-, row, read, same, held⟩ := stands.program.row_owns stands.table has
  obtain ⟨held_, row_⟩ := stands.program.tcpTable.name_row has
  obtain ⟨slot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp h with
    | .inl refused => (stands.program.tcp_not_refused held_ refused).elim
    | .inr found => found
  have opened := (stands.program.tcp h entry (tcpNamed_of_selected minted selected)).nm
  rw [has] at opened
  obtain ⟨generation, isOpened, named⟩ := Option.map_eq_some_iff.mp opened.symm
  have here : nm.row = slot := row_.trans (UScalar.eq_of_val_eq ((handleRow_val h.row).trans selected.row.symm))
  have at_ : TcpLiveAt p.tcp before.sockets.tcp h slot entry row :=
    { selected := selected.selected, place := selected.row, entryAt := selected.read, tag := selected.tag
      opened := by rw [isOpened, same, ← named], rowAt := here ▸ read, owned := held }
  obtain ⟨_, answered, fields⟩ := tcpSockets_status_live p.storage.tcpLayer at_ (TcpTop.row_wf_of_rel rel read).1
  obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (answered.symm.trans status))
  rw [fields.state]
  constructor
  · intro waits
    refine connectionNow_of_log ((TcpTop.open_row_handshake rel read same ?_).mono fun _ _ said => said.1 ?_)
    · intro closed
      rw [closed] at waits
      rcases waits with is | is <;> cases is
    · unfold TcpTop.BeforeEstablished
      revert waits
      cases row.incarnation.state <;> simp [tcpSocketState]
  · intro notListen notSent notReceived notClosed
    refine connectionNow_of_log ((TcpTop.open_row_handshake rel read same ?_).mono fun _ _ said => said.2 ?_)
    · intro closed
      rw [closed] at notClosed
      exact notClosed rfl
    · rintro (is | is | is)
      · rw [is] at notListen; exact notListen rfl
      · rw [is] at notSent; exact notSent rfl
      · rw [is] at notReceived; exact notReceived rfl

#print axioms StandsWith.over_kept
#print axioms StandsWith.over_after
#print axioms StandsWith.over_of_closed
#print axioms StandsWith.over_abort_at
#print axioms StandsWith.over_release_asked
#print axioms StandsWith.shown_kept
#print axioms gave_nothing
#print axioms StandsWith.shown_after
#print axioms StandsWith.not_reported
#print axioms StandsWith.opened_unset
#print axioms handshake_of_status

end StackAccept
