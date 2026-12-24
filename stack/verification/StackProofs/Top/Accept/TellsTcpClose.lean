import StackProofs.Acceptance.Tells
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Glue.PollTcpTableRanClose

/-! # `Tells`: `abort`, `remove_tcp` and `release_tcp` answering `Ok ()`

The `Ok ()` arms of `TellsTcp` for `.tcpAbort`, `.tcpRemove` and `.tcpRelease`.

An ABORT that is taken is on the connection of the ledger, and one of a socket without a connection is
refused (`ProgramOf.abort_taken`).

NOT PROVED here: an ABORT refused although the socket has a connection finds it over, or ended by the user on
record. Each theorem takes it as the premise `RefusedAbortEnded`.

Arms of the clause, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostAnswer)
open TcpLayerTopJoin (NumbersWithin OpensWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- An ABORT among `calls` that was refused, though the socket has the connection `nm`, found it over or ended
by the user on record. -/
def RefusedAbortEnded (o : Offsets) (s : Settings) (r' : Records) (calls : List (TcpSettleCall × TcpSettleAnswer))
    (nm : Option TcpName) : Prop :=
  ∀ who why, (.inl (.Abort who, tcpNoOctets), .inl (.Refused why, [])) ∈ calls → ∀ n, nm = some n →
    ConnectionNow o s r' n fun _ log => ended (proj (entries log)) = true ∨ userEnded log = true

private theorem userCalls_pulls_nil {pulls : List (TcpSettleCall × TcpSettleAnswer)}
    (hPulls : ∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) :
    userCalls (tcpHostEvents pulls) = [] := by
  induction pulls with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨p, rfl⟩ := hPulls head (List.mem_cons_self ..)
    exact ih (fun c hc => hPulls c (List.mem_cons_of_mem _ hc))

private theorem userCalls_abort_settle {who : TcpName} {ans : TcpHostAnswer} {slot : Usize} {settled : Bool}
    {pulls : List (TcpSettleCall × TcpSettleAnswer)}
    (hPulls : ∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) :
    userCalls (tcpHostEvents ((.inl (.Abort who, tcpNoOctets), .inl (ans, [])) ::
      (pulls ++ [(.inr (.inl slot), .inr (.inl settled))]))) =
    userCalls (tcpHostEvents [(.inl (.Abort who, tcpNoOctets), .inl (ans, []))]) := by
  rw [userCalls_tcpHostEvents_cons_inl, userCalls_tcpHostEvents_append, userCalls_pulls_nil hPulls]; rfl

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {m : PublicModel p} {handle : sockets.TcpHandle}

/-- What the ABORT of the handle's row tells, where no call before it changes who holds a row. -/
private theorem ends_of_abort (program : ProgramOf o s before g r) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) {opens : Usize → Prop}
    {number : U64} {ans : TcpHostAnswer} {pre post : List (TcpSettleCall × TcpSettleAnswer)} {next : p.TcpTable}
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens false before.sockets.tcp
      (pre ++ (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])) :: post) next)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2) (said : ans = .Taken ∨ ∃ e, ans = .Refused e)
    {r' : Records} (over : RefusedAbortEnded o s r'
      (pre ++ (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])) :: post) (g.nm handle)) :
    Ends o s r' (userCalls (tcpHostEvents [(.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, []))]))
      (g.nm handle) .aborted := by
  rcases said with rfl | ⟨e, rfl⟩
  · rw [List.append_cons] at ran
    rw [program.abort_taken reached.tcpLive table minted row rfl ran (fun c mem => by
      rcases List.mem_append.mp mem with early | last
      · exact quiet c early
      · cases List.mem_singleton.mp last; exact OpensWithin.numbers nofun _) (List.mem_append_right _ (List.mem_singleton.mpr rfl))]
    exact .inl rfl
  · have refused : Refusals (userCalls (tcpHostEvents [(.inl (.Abort ⟨slot, number⟩, tcpNoOctets),
        .inl (.Refused e, []))])) := fun c hc => by
      simp only [userCalls_tcpHostEvents_cons_inl, userCalls_tcpHostEvents_nil, List.mem_singleton, userCallOf] at hc
      exact ⟨_, e, hc⟩
    cases held : g.nm handle with
    | none => exact refused
    | some n => exact .inr ⟨refused, over _ e (List.mem_append_right _ (List.mem_cons_self ..)) n held⟩

/-- The `Ok ()` arm of `TellsTcp` for `.tcpAbort`. -/
theorem tellsTcp_abort_ok (program : ProgramOf o s before g r) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : handle.tag ≠ 0#u64) {next : p.TcpTable}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Ok (), next))
    (named : tcpAbortCalls p.tcp before.sockets.tcp handle = ok calls)
    (r' : Records) (over : RefusedAbortEnded o s r' calls (g.nm handle)) (step : Step) :
    TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g (g.ending handle (some .aborted))
      (.tcpAbort handle (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, named', made⟩ := public_tcp_abort_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) (timed := false) p.storage.tcpLayer.rows ran
  obtain rfl := Library.ok_inj (named'.symm.trans named)
  obtain ⟨_, _, _, _, slot, _, number, ans, hRow, _, _, _, _, rfl, said⟩ :=
    public_tcp_abort_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, _, _, _, hHeld, _, _⟩ := program.tcp_row minted hRow
  exact ⟨hHeld, ends_of_abort (pre := []) program reached table minted hRow made nofun said over, rfl⟩

/-- The `Ok ()` arm of `TellsTcp` for `.tcpRemove`. -/
theorem tellsTcp_remove_ok (program : ProgramOf o s before g r) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : handle.tag ≠ 0#u64) {next : p.Sockets}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next))
    (named : tcpRemoveTcpCalls p.tcp before.sockets.tcp handle = ok calls)
    (r' : Records) (over : RefusedAbortEnded o s r' calls (g.nm handle)) (step : Step) :
    TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g (g.withoutTcp handle)
      (.tcpRemove handle (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, named', made⟩ := public_tcp_remove_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (timed := false) p.storage.tcpLayer.rows ran
  obtain rfl := Library.ok_inj (named'.symm.trans named)
  obtain ⟨_, _, _, _, slot, _, number, ans, pulls, settled, hRow, rfl, said, hPulls, _⟩ :=
    public_tcp_remove_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, _, _, _, hHeld, _, _⟩ := program.tcp_row minted hRow
  refine ⟨hHeld, ?_, rfl⟩
  rw [userCalls_abort_settle hPulls]
  exact ends_of_abort (pre := []) program reached table minted hRow made nofun said over

/-- The `Ok ()` arm of `TellsTcp` for `.tcpRelease`. -/
theorem tellsTcp_release_ok (program : ProgramOf o s before g r) (reached : PublicReached p before m)
    (table : PublicTcpTableKept p before.sockets.tcp) (minted : handle.tag ≠ 0#u64) {next : p.Sockets}
    {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next))
    (named : tcpReleaseTcpCalls p.tcp before.sockets.tcp handle = ok calls)
    (r' : Records) (over : RefusedAbortEnded o s r' calls (g.nm handle)) (step : Step) :
    TellsTcp o s r' step (userCalls (tcpHostEvents calls)) g (g.withoutTcp handle)
      (.tcpRelease handle (.Ok ())) := by
  obtain ⟨-, ⟨es, read, -⟩, -⟩ := program.tcpPlaces
  obtain ⟨_, named', made⟩ := public_tcp_release_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (timed := false) p.storage.tcpLayer.rows ran
  obtain rfl := Library.ok_inj (named'.symm.trans named)
  obtain ⟨_, _, _, _, slot, _, hRow, _, _, _, _, hKind⟩ :=
    public_tcp_release_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, _, _, _, hHeld, _, _⟩ := program.tcp_row minted hRow
  have hNameAt := program.tcp_name_at minted hRow
  refine ⟨hHeld, rfl, ?_⟩
  rcases hKind with ⟨nm, hNa, rfl⟩ | ⟨_, number, ans, pulls, settled, hPref, rfl, said, hPulls, -⟩
  · rw [show g.nm handle = some nm from Library.ok_inj (hNameAt.symm.trans hNa)]
    exact .inl rfl
  · have hEnds := ends_of_abort program reached table minted hRow made (fun c mem => by
      rcases hPref with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
      · cases mem
      · cases List.mem_singleton.mp mem; trivial) said over
    rcases hPref with ⟨rfl, hNa⟩ | ⟨nm, hNa, rfl⟩
    · rw [show g.nm handle = none from Library.ok_inj (hNameAt.symm.trans hNa)] at hEnds ⊢
      rw [List.nil_append, userCalls_abort_settle hPulls]
      exact hEnds
    · rw [show g.nm handle = some nm from Library.ok_inj (hNameAt.symm.trans hNa)] at hEnds ⊢
      refine .inr ⟨.ConnectionDoesNotExist, _, ?_, hEnds⟩
      rw [List.singleton_append, userCalls_tcpHostEvents_cons_inl, userCalls_abort_settle hPulls]
      rfl

#print axioms tellsTcp_abort_ok
#print axioms tellsTcp_remove_ok
#print axioms tellsTcp_release_ok

end StackAccept
