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

* `StandsWith.over_after`: the clause `over` of `ProgramOf`, for a connection the program had said over before.
* `StandsWith.over_end_asked`, `StandsWith.over_abort_at`: the same after an ABORT or a RELEASE of a socket's
  connection, whatever it was answered.
* `StandsWith.shown_after`, `StandsWith.shown_after_others`: the clause `shown`, over calls that do not receive.
* `StandsWith.not_reported`: no report of the calls is on the connection they opened.
* `handshake_of_status`: the handshake, from the STATUS the program is given.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer givesUpCall opensCall)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p}
  {g : Program} {r r' : Records} {steps : List TcpLayerTopJoin.TcpSettleEv}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens : Usize → Prop} {timed : Bool} {nm : TcpName}

private theorem rel_after (records : RecordsOf n m r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls)) (log : r'.tcpLog = r.tcpLog ++ steps)
    (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls) :
    TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey
      s.cookieKey s.mtu (tcpAtMtu after.sockets.tcp.host s.mtu) r'.tcpLog r'.tcpEvents := by
  rw [base.tcp, base.tcpKey, base.cookieKey, base.mtu, log, events, records.tcpLog, records.tcpEvents]
  exact reached.tcp

private theorem ran_at (base : BaseAsAsked s m)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls
      after.sockets.tcp) :
    TcpHostRan p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.mtu opens timed before.sockets.tcp.now
      (tcpAtMtu before.sockets.tcp.host s.mtu) calls (tcpAtMtu after.sockets.tcp.host s.mtu) := by
  rw [base.mtu]; exact ran.1

private theorem named_after (log : r'.tcpLog = r.tcpLog ++ steps)
    (named : tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog))) :
    tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r'.tcpLog)) := by
  unfold TcpLayerTopJoin.project at named ⊢
  rw [log, List.flatMap_append, toHostLog_append, Uniq.names_append]
  exact List.mem_append_left _ named

/-- A connection the program had said over is over on record, or closed by its user, after the calls too. -/
theorem StandsWith.over_after (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {h : sockets.TcpHandle} (over : g.over h ≠ none) (has : g.nm h = some nm) :
    ConnectionNow codeOffsets s r' nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true := by
  obtain ⟨cs, c, clog, named, reads, now, -, is⟩ := stands.program.over h nm over has
  rw [tcpHost_code, codeOffsets_cookie] at reads
  have rel := tcpRel_of_reached stands.reached stands.records base
  have shut := (ran_at base ran).shut rel named (.of_reading rel reads now is)
  exact connectionNow_of_log (shut.log (rel_after stands.records base reached log events) (named_after log named))

/-- After an ABORT or a RELEASE, taken or refused, the connection is over on record, or ended by its user. -/
theorem StandsWith.over_end_asked (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {h : sockets.TcpHandle} (has : g.nm h = some nm)
    {call : TcpHostCall} {data : Slice U8} {answer : TcpSettleAnswer} {rest : List (TcpSettleCall × TcpSettleAnswer)}
    (first : calls = (.inl (call, data), answer) :: rest) (ends : givesUpCall call = some nm) :
    ConnectionNow codeOffsets s r' nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  obtain ⟨numbered, row, read, same, -⟩ := stands.program.row_owns stands.table has
  have named := TcpTop.row_named rel read same numbered
  exact connectionNow_of_log (((ran_at base ran).shut_after_end first ends rel named).log
    (rel_after stands.records base reached log events) (named_after log named))

/-- After an ABORT at the place of a socket's connection it is so. A CLOSED row refuses the ABORT without a name, and
there the connection is over (RFC 9293 3.10.5). -/
theorem StandsWith.over_abort_at (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {h : sockets.TcpHandle} (has : g.nm h = some nm)
    {call : TcpSettleCall × TcpSettleAnswer} {rest : List (TcpSettleCall × TcpSettleAnswer)}
    (asked : tcpAbortAtCall p.tcp before.sockets.tcp.host before.sockets.tcp.now nm.row = ok call)
    (first : calls = call :: rest) :
    ConnectionNow codeOffsets s r' nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true := by
  obtain ⟨numbered, row, read, same, held⟩ := stands.program.row_owns stands.table has
  obtain ⟨who, _, _, rfl, name⟩ := tcpAbortAtCall_name p.storage.tcpLayer.rows asked read
  rcases name with rfl | closed | gone
  · exact stands.over_end_asked base reached ran log events has first
      (congrArg (fun number => some (⟨nm.row, number⟩ : TcpName)) same)
  · have rel := tcpRel_of_reached stands.reached stands.records base
    have named := TcpTop.row_named rel read same numbered
    refine connectionNow_of_log (((ran_at base ran).shut rel named fun _ slot _ => .inl ?_).log
      (rel_after stands.records base reached log events) (named_after log named))
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans slot.choose_spec.2.2))
    exact closed
  · exact nomatch held.symm.trans gone

/-- What the program was shown on a connection and did not take may be received still, or the connection is over and
nothing waits, after calls that leave its row to it and do not receive on it. -/
theorem StandsWith.shown_after (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {k : sockets.TcpHandle}
    (within : ∀ nm, g.nm k = some nm → ∀ c ∈ calls, NumbersWithin (· ≠ nm.row) c.1 c.2)
    (none_ : ∀ nm, g.nm k = some nm → ∀ who count data answer,
      (.inl (.ReceiveRead who count, data), answer) ∈ calls → who ≠ nm) :
    ShownWaits codeOffsets s r' (g.nm k) (g.shown k) := by
  intro some_
  obtain ⟨nm, has, waits⟩ := stands.program.shown k some_
  have rel := tcpRel_of_reached stands.reached stands.records base
  have rel' := rel_after stands.records base reached log events
  have appended := rel'
  rw [log, events] at appended
  have owns := stands.program.row_owns stands.table has
  obtain ⟨numbered, row, read, owned⟩ := stands.program.row_owns stands.table has
  obtain ⟨row', read', held⟩ := (ran_at base ran).held rel (within nm has) read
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
  rcases TcpTop.waits_stay rel appended read read' owned numbered held (fun who count data asked => ?_) runs runs'
    waited with front | ⟨nothing, over⟩
  · exact .inl (receivable_of_readable rel' runs' front some_)
  · rw [← log] at over
    exact .inr ⟨noneWaits_of_empty_readable rel' ⟨numbered, row', read', held.generation.trans owned.1,
      held.orphaned.trans owned.2⟩ runs' (List.append_eq_nil_iff.mp nothing), connectionNow_of_log over⟩
  · obtain ⟨⟨_, _⟩, member, is⟩ := List.mem_flatMap.mp asked
    rcases List.mem_pair.mp is with is | is
    · cases is
      exact none_ nm has who count data _ member
    · cases is

/-- The clause `shown` of `ProgramOf` after calls on the row of one handle, whose connection is new or gone. -/
theorem StandsWith.shown_after_others (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {h : sockets.TcpHandle} (within : ∀ c ∈ calls, NumbersWithin (· = UScalar.cast .Usize h.row) c.1 c.2)
    (none_ : ∀ who count data answer, (.inl (.ReceiveRead who count, data), answer) ∉ calls)
    (apart : ∀ k nm, k ≠ h → g.nm k = some nm → nm.row ≠ UScalar.cast .Usize h.row) {g' : Program}
    (others : ∀ k, k ≠ h → g'.nm k = g.nm k ∧ g'.shown k = g.shown k) (here : g'.shown h = []) :
    ShownReceivable codeOffsets s g' r' := fun k => by
  by_cases eq : k = h
  · subst eq
    exact fun some_ => absurd here some_
  · rw [(others k eq).1, (others k eq).2]
    exact stands.shown_after base reached ran log events
      (fun nm has c member => (within c member).mono fun _ on same => apart k nm eq has (same.symm.trans on))
      fun _ _ _ _ _ _ member => (none_ _ _ _ _ member).elim

private theorem reportsOn_nil {calls : List (TcpSettleCall × TcpSettleAnswer)}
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

/-- The handshake is not done in LISTEN and SYN-RECEIVED. In a state after them it is done, or the user ended the
connection. SYN-SENT and CLOSED are not here. -/
theorem handshake_of_status (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {h : sockets.TcpHandle} (minted : h.tag ≠ 0#u64) (has : g.nm h = some nm)
    {st : sockets.tcp.TcpStatus}
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st)) :
    (st.state = .Listen ∨ st.state = .SynReceived →
      ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = false) ∧
    (st.state ≠ .Listen → st.state ≠ .SynSent → st.state ≠ .SynReceived → st.state ≠ .Closed →
      ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true) := by
  have rel := tcpRel_of_reached stands.reached stands.records base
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
      cases state : row.incarnation.state <;> simp_all [tcpSocketState]
  · intro notListen notSent notReceived notClosed
    refine connectionNow_of_log ((TcpTop.open_row_handshake rel read same ?_).mono fun _ _ said => said.2 ?_)
    · intro closed
      rw [closed] at notClosed
      exact notClosed rfl
    · rintro (is | is | is)
      · rw [is] at notListen; exact notListen rfl
      · rw [is] at notSent; exact notSent rfl
      · rw [is] at notReceived; exact notReceived rfl

#print axioms StandsWith.over_after
#print axioms StandsWith.over_end_asked
#print axioms StandsWith.over_abort_at
#print axioms StandsWith.shown_after
#print axioms StandsWith.shown_after_others
#print axioms StandsWith.not_reported
#print axioms handshake_of_status

end StackAccept
