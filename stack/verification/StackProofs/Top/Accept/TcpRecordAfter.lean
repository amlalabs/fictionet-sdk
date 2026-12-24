import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveStatus
import StackProofs.Top.Glue.PollTcpHostRanShut
import TcpLayer.Top.Calls.Handshake
import TcpLayer.Top.Calls.ReceiveAnswers

/-! # What TCP's record says of a connection after the host calls of one TCP call

* `StandsWith.over_after`: the clause `over` of `ProgramOf`, for a connection the program had said over before.
* `StandsWith.over_aborted`: the same for the connection an ABORT was taken on.
* `StandsWith.aborted_gives_nothing`: after that ABORT the rules allow no RECEIVE that gives octets.
* `StandsWith.over_abort_asked`: an ABORT on the connection of a row, whatever it was answered.
* `StandsWith.not_reported`: no report of the calls is on the connection they opened.
* `handshake_of_status`: the handshake, from the STATUS the program is given.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)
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

/-- The connection an ABORT was taken on. -/
theorem StandsWith.over_aborted (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {data : Slice U8} {out : List U8} (one : calls = [(.inl (.Abort nm, data), .inl (.Taken, out))]) :
    ConnectionNow codeOffsets s r' nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true := by
  obtain ⟨shut, taken⟩ := (ran_at base ran).aborted one (tcpRel_of_reached stands.reached stands.records base)
  obtain ⟨numbered, row, read, owned, -⟩ := taken out rfl
  have rel := rel_after stands.records base reached log events
  exact connectionNow_of_log (shut.log rel (TcpTop.row_named rel read owned.1 numbered))

/-- After an ABORT that was taken the rules allow no RECEIVE on the connection that gives octets, those the program
was shown before it included (RFC 9293 3.10.5: the ABORT flushes them). -/
theorem StandsWith.aborted_gives_nothing (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    {data : Slice U8} {out : List U8} (one : calls = [(.inl (.Abort nm, data), .inl (.Taken, out))]) :
    NoneWaits codeOffsets s r' nm := by
  rintro octets some_ ⟨count, size, _, _, given, front, kept⟩
  obtain ⟨-, taken⟩ := (ran_at base ran).aborted one (tcpRel_of_reached stands.reached stands.records base)
  obtain ⟨-, row, read, owned, empty⟩ := taken out rfl
  have rel := rel_after stands.records base reached log events
  rw [tcpRules_code] at kept
  have first := TcpTop.received_gives_unread rel read owned kept
  have none_ := TcpLayerTopDataRecv.ringBytes_length (TcpLayerTopInv.bufLaw p.storage.tcpLayer) row.recv_buffer
    (TcpTop.row_wf_of_rel rel read).2.1
  rw [size, front] at first
  rw [empty] at none_
  exact some_ (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (none_ ▸ first.length_le)))

/-- An ABORT on the connection a row holds. A refused one too: a row that holds the connection refuses it only in
CLOSED, where the connection is over (RFC 9293 3.10.5). -/
theorem StandsWith.over_abort_asked (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    {data : Slice U8} {answer : TcpSettleAnswer} {rest : List (TcpSettleCall × TcpSettleAnswer)}
    (first : calls = (.inl (.Abort nm, data), answer) :: rest) :
    ConnectionNow codeOffsets s r' nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  obtain ⟨numbered, row, read, same, -⟩ := owns
  have named := TcpTop.row_named rel read same numbered
  exact connectionNow_of_log (((ran_at base ran).shut_after_abort first rel named).log
    (rel_after stands.records base reached log events) (named_after log named))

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
    (owns : TcpTop.RowOwnsName p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm)
    {st : sockets.tcp.TcpStatus}
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st)) :
    (st.state = .Listen ∨ st.state = .SynReceived →
      ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = false) ∧
    (st.state ≠ .Listen → st.state ≠ .SynSent → st.state ≠ .SynReceived → st.state ≠ .Closed →
      ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true) := by
  have rel := tcpRel_of_reached stands.reached stands.records base
  obtain ⟨-, row, read, same, held⟩ := owns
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
#print axioms StandsWith.over_aborted
#print axioms StandsWith.aborted_gives_nothing
#print axioms StandsWith.over_abort_asked
#print axioms StandsWith.not_reported
#print axioms handshake_of_status

end StackAccept
