import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpTableRanCloseEntries

/-! # `Tells`: `abort`, `remove_tcp` and `release_tcp` answering `Ok ()`

The `Ok ()` arms of `TellsTcp` for `.tcpAbort`, `.tcpRemove` and `.tcpRelease`.

An ABORT that is taken is on the connection of the ledger, and one of a socket without a connection is
refused (`TcpTableOf.abort_taken`). One refused although the socket has a connection finds it over, or ended by the
user on record (`StandsWith.over_abort_at`; for `release_tcp`, `StandsWith.over_release_asked`).

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostAnswer)
open TcpLayerTopJoin (NumbersWithin OpensWithin TcpSettleCall TcpSettleAnswer)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {m : PublicModel p} {handle : sockets.TcpHandle} {n : Nat} {r' : Records}
  {steps : List TcpLayerTopJoin.TcpSettleEv} {calls : List (TcpSettleCall × TcpSettleAnswer)}

private theorem userCalls_clears_nil {slot : Usize} {clears : List (TcpSettleCall × TcpSettleAnswer)}
    (cleared : ∀ c ∈ clears, TcpClearCall p.tcp slot c) : userCalls (tcpHostEvents clears) = [] := by
  induction clears with
  | nil => rfl
  | cons _ _ ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp cleared
    cases first <;> exact ih rest

private theorem userCalls_abort_settle {who : TcpName} {ans : TcpHostAnswer} {slot : Usize} {settled : Bool}
    {clears : List (TcpSettleCall × TcpSettleAnswer)} (cleared : ∀ c ∈ clears, TcpClearCall p.tcp slot c) :
    userCalls (tcpHostEvents ((.inl (.Abort who, tcpNoOctets), .inl (ans, [])) ::
      (clears ++ [(.inr (.inl (slot, none)), .inr (.inl settled))]))) =
    userCalls (tcpHostEvents [(.inl (.Abort who, tcpNoOctets), .inl (ans, []))]) := by
  rw [userCalls_tcpHostEvents_cons_inl, userCalls_tcpHostEvents_append, userCalls_clears_nil cleared]; rfl

/-- What the ABORT of the handle's row tells, where no call before it changes who holds a row. -/
private theorem ends_of_abort (program : ProgramOf o s before g r) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) {opens : Usize → Prop}
    {number : U64} {ans : TcpHostAnswer} {pre post : List (TcpSettleCall × TcpSettleAnswer)} {next : p.TcpTable}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp
      (pre ++ (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])) :: post) next)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2) (said : ans = .Taken ∨ ∃ e, ans = .Refused e)
    (over : ∀ nm, g.nm handle = some nm →
      ConnectionNow o s r' nm fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true) :
    Ends o s r' (userCalls (tcpHostEvents [(.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, []))]))
      (g.nm handle) .aborted := by
  rcases said with rfl | ⟨e, rfl⟩
  · rw [List.append_cons] at ran
    rw [program.tcpTable.abort_taken reached.tcpLive table.named minted row rfl ran (fun c mem => by
      rcases List.mem_append.mp mem with early | last
      · exact quiet c early
      · cases List.mem_singleton.mp last; exact OpensWithin.numbers (by exact nofun) _) (List.mem_append_right _
          (List.mem_singleton.mpr rfl))]
    exact .inl rfl
  · have refused : Refusals (userCalls (tcpHostEvents [(.inl (.Abort ⟨slot, number⟩, tcpNoOctets),
        .inl (.Refused e, []))])) := fun c hc => by
      simp only [userCalls_tcpHostEvents_cons_inl, userCalls_tcpHostEvents_nil, List.mem_singleton, userCallOf] at hc
      exact ⟨_, e, hc⟩
    cases held : g.nm handle with
    | none => exact refused
    | some nm => exact .inr ⟨refused, over nm held⟩

/-- The `Ok ()` arm of `TellsTcp` for `.tcpAbort`. -/
theorem tellsTcp_abort_ok (stands : StandsWith codeOffsets s n before m g r)
    (minted : handle.tag ≠ 0#u64) {next : p.TcpTable}
    (reached : PublicReached p (before.withTcp next) (m.tcpRan steps calls))
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Ok (), next))
    (named : tcpAbortCalls p.tcp before.sockets.tcp handle = ok calls)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (step : Step) :
    TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g (g.ending handle (some .aborted))
      (.tcpAbort handle (.Ok ())) := by
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨_, named', made⟩ := public_tcp_abort_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows ran
  obtain rfl := Library.ok_inj (named'.symm.trans named)
  obtain ⟨_, _, _, _, slot, _, number, ans, hRow, _, _, _, _, rfl, said⟩ :=
    public_tcp_abort_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, _, _, _, hHeld, _, _⟩ := stands.program.tcp_row minted hRow
  obtain ⟨_, first, asked⟩ := tcpAbortCalls_first named hRow
  refine ⟨hHeld, ends_of_abort (pre := []) stands.program stands.reached stands.table minted hRow made
    (List.forall_mem_nil _) said fun nm has => ?_, rfl⟩
  rw [tcp_row_of_slot hRow, ← (stands.program.tcpTable.name_row has).2] at asked
  exact (stands.over_abort_at reached made log events has asked first).mono fun _ _ => Or.inl

/-- The `Ok ()` arm of `TellsTcp` for `.tcpRemove`. -/
theorem tellsTcp_remove_ok (stands : StandsWith codeOffsets s n before m g r)
    (minted : handle.tag ≠ 0#u64) {next : p.Sockets}
    (reached : PublicReached p { before with sockets := next } (m.tcpRan steps calls))
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next))
    (named : tcpRemoveTcpCalls p.tcp before.sockets.tcp handle = ok calls)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (step : Step) :
    TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g (g.withoutTcp handle)
      (.tcpRemove handle (.Ok ())) := by
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨_, named', made⟩ := public_tcp_remove_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    p.storage.tcpLayer.rows p.storage.tcpMemory ran
  obtain rfl := Library.ok_inj (named'.symm.trans named)
  obtain ⟨_, _, _, _, slot, _, number, ans, _, settled, hRow, rfl, said, cleared, _⟩ :=
    public_tcp_remove_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, _, _, _, hHeld, _, _⟩ := stands.program.tcp_row minted hRow
  refine ⟨hHeld, ?_, rfl⟩
  rw [userCalls_abort_settle cleared]
  obtain ⟨_, _, first, asked⟩ := tcpRemoveTcpCalls_first named hRow
  refine ends_of_abort (pre := []) stands.program stands.reached stands.table minted hRow made
    (List.forall_mem_nil _) said fun nm has => ?_
  rw [tcp_row_of_slot hRow, ← (stands.program.tcpTable.name_row has).2] at asked
  exact (stands.over_abort_at reached made log events has asked first).mono fun _ _ => Or.inl

/-- The `Ok ()` arm of `TellsTcp` for `.tcpRelease`. -/
theorem tellsTcp_release_ok (stands : StandsWith codeOffsets s n before m g r)
    (minted : handle.tag ≠ 0#u64) {next : p.Sockets}
    (reached : PublicReached p { before with sockets := next } (m.tcpRan steps calls))
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next))
    (named : tcpReleaseTcpCalls p.tcp before.sockets.tcp handle = ok calls)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (step : Step) :
    TellsTcp codeOffsets s r' step (userCalls (tcpHostEvents calls)) g (g.withoutTcp handle)
      (.tcpRelease handle (.Ok ())) := by
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨_, named', made⟩ := public_tcp_release_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    p.storage.tcpLayer.rows p.storage.tcpMemory ran
  obtain rfl := Library.ok_inj (named'.symm.trans named)
  obtain ⟨_, _, _, _, slot, _, hRow, _, _, _, _, hKind⟩ :=
    public_tcp_release_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, _, _, _, hHeld, _, _⟩ := stands.program.tcp_row minted hRow
  have hNameAt := stands.program.tcp_name_at minted hRow
  refine ⟨hHeld, rfl, ?_⟩
  rcases hKind with ⟨nm, hNa, _, rfl, cleared⟩ | ⟨_, number, ans, _, settled, hPref, rfl, said, cleared, -⟩
  · rw [show g.nm handle = some nm from Library.ok_inj (hNameAt.symm.trans hNa), userCalls_tcpHostEvents_cons_inl,
      userCalls_clears_nil cleared]
    exact .inl rfl
  · have hEnds := ends_of_abort stands.program stands.reached stands.table minted hRow made (fun c mem => by
      rcases hPref with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
      · cases mem
      · cases List.mem_singleton.mp mem; trivial) said fun nm has => by
        rcases hPref with ⟨-, hNa⟩ | ⟨_, hNa, rfl⟩ <;> cases has.symm.trans (Library.ok_inj (hNameAt.symm.trans hNa))
        exact stands.over_release_asked reached made log events has rfl
    rcases hPref with ⟨rfl, hNa⟩ | ⟨nm, hNa, rfl⟩
    · rw [show g.nm handle = none from Library.ok_inj (hNameAt.symm.trans hNa)] at hEnds ⊢
      rw [List.nil_append, userCalls_abort_settle cleared]
      exact hEnds
    · rw [show g.nm handle = some nm from Library.ok_inj (hNameAt.symm.trans hNa)] at hEnds ⊢
      refine .inr ⟨.ConnectionDoesNotExist, _, ?_, hEnds⟩
      rw [List.singleton_append, userCalls_tcpHostEvents_cons_inl, userCalls_abort_settle cleared]
      rfl

#print axioms tellsTcp_abort_ok
#print axioms tellsTcp_remove_ok
#print axioms tellsTcp_release_ok

end StackAccept
