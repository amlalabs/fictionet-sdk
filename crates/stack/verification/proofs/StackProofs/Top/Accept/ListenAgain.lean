import StackProofs.Top.Accept.ListenerClosed
import StackProofs.Top.Accept.ListenerLaterAgain
import StackProofs.Top.Accept.ListenerLaterOwed
import StackProofs.Top.Accept.ListenerOnward
import StackProofs.Top.Accept.ListenerParts
import StackProofs.Top.Accept.ReadsListener
import StackProofs.Top.Glue.PollPublicTcpListenStatus

/-! # A closed socket of a listener is told to listen

`CantListen`: a socket that listens, or one that is CLOSED and can't be opened. A socket is one of the two after a `listen`
(`ListenerAlong.cant_listen_twice`), and stays so while others are told to listen (`CantListen.over`).
`ListenerAlong.listen_closed`: what the call told, now and later. Where it was refused, it leaves its own socket too.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpTop (CantOpen SameButReports)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss : p.Sockets} {began g : Program} {r more : Records}
  {step : Step} {h k : sockets.TcpHandle} {at_ : sockets.ListenEndpoint} {slot : Usize} {table : p.TcpTable}
  {answer : core.result.Result Unit sockets.tcp.ListenError}

local notation "TcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- A socket whose `listen` on `at_` would be refused, if it is asked while CLOSED. -/
def CantListen (at_ : sockets.ListenEndpoint) (ss : p.Sockets) (h : sockets.TcpHandle) : Prop :=
  at_.port = 0#u16 ∨ ∃ slot, sockets.tcp.TcpSockets.row_of p.tcp ss.tcp h = ok (.Ok slot) ∧
    (sockets.tcp.TcpSockets.state_at p.tcp ss.tcp slot = ok .Listen ∨ CantOpen p.storage.tcpLayer ss.tcp.host slot)

theorem CantListen.refused (cant : CantListen at_ ss h) (closed : StackGlue.Poll.StandsAt p.tcp ss.tcp h slot .Closed)
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp ss.tcp h at_ = ok (answer, table)) : ∃ e, answer = .Err e := by
  rcases cant with zero | ⟨_, row, listens | cant⟩
  · cases answer with
    | Err e => exact ⟨e, rfl⟩
    | Ok _ => exact absurd zero (StackEffect.tcp_listen_taken run).1
  · cases Library.ok_inj (row.symm.trans closed.row)
    cases Library.ok_inj (listens.symm.trans closed.state)
  · exact tcp_listen_refused_again cant row run

/-- It stays one while another socket is told to listen. -/
theorem CantListen.over (cant : CantListen at_ ss k) (along : ListenerAlong s n i began r step ss g more)
    (held : h ∈ g.tcps) (held' : k ∈ g.tcps) (other : k ≠ h)
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp ss.tcp h at_ = ok (answer, table)) :
    CantListen at_ { ss with tcp := table } k := by
  refine cant.imp_right fun ⟨slot, row, why⟩ => ?_
  obtain ⟨_, _, stood⟩ := along.stands
  have laws := p.storage.tcpLayer
  have apart : ∀ at_, sockets.tcp.TcpSockets.row_of p.tcp ss.tcp h = ok (.Ok at_) → slot ≠ at_ := fun _ here same => by
    refine stood.with_.program.tcpTable.rows_apart held held' other (UScalar.eq_of_val_eq ?_)
    rw [← handleRow_val, ← handleRow_val, ← tcp_row_of_slot row, ← tcp_row_of_slot here, same]
  have same := tcpSockets_listen_keeps (.refl laws _)
    (fun at_ here => tcpRowSame_steps laws p.storage.tcpMemory p.storage.tcpEntries (apart at_ here)) laws run
  have reads := tcpSockets_listen_others (udp := p.udp) laws p.storage.tcpMemory p.storage.tcpEntries
    stood.with_.table.seated.sized row apart run
  exact ⟨slot, reads.row_of.trans row, why.imp (reads.state_at row).trans
    (·.later same.row (tcpSockets_listen_keeps (.of_same rfl) (fun _ _ => owedGrows_steps laws p.storage.tcpMemory) laws run))⟩

/-- A CLOSED row, by what `state_at` answers of it. -/
private theorem closed_row (closed : sockets.tcp.TcpSockets.state_at p.tcp ss.tcp slot = ok .Closed) (row)
    (read : (TcpMem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ss.tcp.host.rows slot = ok (some row)) :
    row.incarnation.state = .Closed := by
  have is := Library.ok_inj ((tcp_state_at read).symm.trans closed)
  cases state : row.incarnation.state <;> simp_all [tcpSocketState]

/-- A refused `listen` on a CLOSED socket leaves the place of the socket but for the reports. -/
private theorem ListenerAlong.refused_leaves {e : sockets.tcp.ListenError}
    (along : ListenerAlong s n i began r step ss g more) (minted : h.tag ≠ 0#u64)
    (closed : StackGlue.Poll.StandsAt p.tcp ss.tcp h slot .Closed)
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp ss.tcp h at_ = ok (.Err e, table)) :
    TcpRowSame p.tcp slot ss.tcp table ∧ (at_.port = 0#u16 ∨ CantOpen p.storage.tcpLayer table.host slot) := by
  obtain ⟨_, _, stood⟩ := along.stands
  have entry {es e} (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
      (here : es[slot]? = some e) : ∃ es' icmp abandoned, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref
        table.entries = ok es' ∧ es'[slot]? = some { e with icmp, abandoned } := by
    obtain ⟨_, named, -⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := s.mtu)
      (opens := fun _ => True) p.storage.tcpLayer.rows (fun _ _ => trivial) run
    obtain ⟨_, es', read', left, -⟩ := public_tcp_listen_err_calls p.storage.tcpEntries run named
    cases Library.ok_inj (read.symm.trans read')
    obtain ⟨icmp, abandoned, is⟩ := tcpEntryTold_keeps slot _ e
    exact ⟨es', icmp, abandoned, left.read, (left.entry slot e here).trans (congrArg some is)⟩
  cases listen_err_cases run with
  | stale row => cases Library.ok_inj (row.symm.trans closed.row)
  | port _ zero => exact ⟨.refl p.storage.tcpLayer _, .inl zero⟩
  | refused =>
    obtain ⟨rows, cant⟩ := stood.with_.listen_refused_leaves minted closed.row (closed_row closed.state) run
    exact ⟨⟨entry, rows slot⟩, .inr cant⟩

/-- A `listen` on that end. -/
def ListensPart (at_ : sockets.ListenEndpoint) (call : ProgramCall) : Prop := ∃ h answer, call = .tcpListen h at_ answer

/-- **What a `listen` on a CLOSED socket told**: it told it at any later point of the call that is not on this socket. After it the
socket can't listen a second time. Where it was refused, the call was on no socket at all. -/
theorem ListenerAlong.listen_closed (along : ListenerAlong s n i began r step ss g more) (one : AtInterface i step)
    (minted : h.tag ≠ 0#u64) (closed : StackGlue.Poll.StandsAt p.tcp ss.tcp h slot .Closed)
    (run : sockets.tcp_calls.TcpSockets.listen p.tcp ss.tcp h at_ = ok (answer, table)) :
    ∃ later told, ListenerAlong s n i began r step { ss with tcp := table } told (more.and later) ∧
      ListenerOnward s (r.and more) (fun k => k = h ∧ answer = .Ok ()) (fun _ => False) ss { ss with tcp := table } g told
        later ∧ ListenerParts s r (ListensPart at_) g more told (more.and later) ∧ told.tcps = g.tcps ∧
      told.follows = g.follows ∧ sockets.tcp.TcpSockets.row_of p.tcp table h = ok (.Ok slot) ∧
      CantListen at_ { ss with tcp := table } h ∧
      (answer = .Ok () → StackGlue.Poll.StandsAt p.tcp table h slot .Listen ∧
        ∃ nm, told.nm h = some nm ∧ OpenedSince (r.and (more.and later)) (r.and more) nm) ∧
      ∀ {on linked b last rest}, ListenerOnward s (r.and (more.and later)) on linked { ss with tcp := table } b told last rest →
        ListenerAlong s n i began r step b last ((more.and later).and rest) → ¬ on h →
        TellsTcp codeOffsets s (r.and ((more.and later).and rest)) step (userCalls later.tcpEvents) g told
          (.tcpListen h at_ answer) := by
  obtain ⟨dev, _, stood⟩ := along.stands
  let call : PublicCall (p.on p.driver) ⟨i, dev, ss⟩ ⟨i, dev, { ss with tcp := table }⟩ :=
    .listen h minted at_ answer table (StackEffect.tcp_view_listen p.tcp ▸ run)
  obtain ⟨part, later, told, shown, tells, after⟩ := along.call call rfl one
  have said : part.call = .tcpListen h at_ answer := shown.said
  have onward := along.onward call rfl shown tells
  have refused := along.closed_refused call shown after fun _ _ is => by
    cases said.symm.trans is; exact ⟨slot, closed⟩
  have later_ {on linked b last rest} (onward_ : ListenerOnward s (r.and (more.and later)) on linked { ss with tcp := table } b told
      last rest) (end_ : ListenerAlong s n i began r step b last ((more.and later).and rest)) (no : ¬ on h) :=
    after.told_later tells onward_ end_ (by rw [said]; rintro _ ⟨⟩ _; exact no) (by rw [said]; nofun) refused
  have told_ := tells.tells
  rw [said] at told_ onward later_
  obtain ⟨held, tcps, follows⟩ : h ∈ g.tcps ∧ told.tcps = g.tcps ∧ told.follows = g.follows := by
    refine ⟨(stood.with_.state_now minted closed).1, ?_⟩
    cases answer with
    | Ok _ => obtain ⟨-, _, _, -, -, rfl, -⟩ := told_; exact ⟨rfl, rfl⟩
    | Err _ => obtain ⟨-, -, rfl⟩ := told_; exact ⟨rfl, rfl⟩
  -- The socket has its row after the call.
  obtain ⟨_, _, stood'⟩ := after.stands
  obtain ⟨found, row'⟩ := tcp_row_of_returns table h
  obtain ⟨slot', rfl⟩ : ∃ slot', found = .Ok slot' := by
    cases found with
    | Ok slot' => exact ⟨slot', rfl⟩
    | Err _ => exact (stood'.with_.program.tcp_not_refused (tcps ▸ held) row').elim
  obtain rfl : slot' = slot := (tcp_row_of_slot row').trans (tcp_row_of_slot closed.row).symm
  have parts : ListenerParts s r (ListensPart at_) g more told (more.and later) := .one tells ⟨h, answer, said⟩
  refine ⟨later, told, after, ?_⟩
  cases answer with
  | Ok _ =>
    obtain ⟨-, listens, -⟩ := tcp_listen_status stood'.with_.reached.tcpLive run row'
    exact ⟨onward.mono (by simp [socketOf, eq_comm]) (by simp), parts, tcps, follows, row', .inr ⟨_, row', .inl listens⟩,
      fun _ => ⟨⟨row', listens⟩, told_.openedSince tells.opened⟩, later_⟩
  | Err e =>
    obtain ⟨same, cant⟩ := along.refused_leaves minted closed run
    have reads : TcpSocketSame p.tcp p.udp h ss { ss with tcp := table } :=
      .of_row p.storage.tcpLayer stood.with_.table.seated.sized closed.row same
    obtain ⟨-, -, rfl⟩ := told_
    have other {k} (ne : k ≠ h) : ¬ socketOf (.tcpListen h at_ (.Err e)) = some k := by simpa [socketOf] using ne.symm
    refine ⟨{ onward with
      others := fun k has _ => ?_
      lists := fun k has _ => ?_ }, parts, tcps, follows, row', cant.imp_right fun cant => ⟨_, row', .inr cant⟩, nofun, later_⟩
    · by_cases ne : k = h
      · subst ne
        refine ⟨reads.toTcpSocketStill, .rfl, rfl, fun nm named => ?_, fun nm _ => tells.refused _ _ _ said nm⟩
        rw [(stood.with_.program.tcpTable.name_row (h := k) (by exact named)).2, ← tcp_row_of_slot closed.row]
        exact same.row
      · exact onward.others k has (other ne)
    · by_cases ne : k = h
      · subst ne; exact fun _ => ⟨rfl, reads.next_of⟩
      · exact onward.lists k has (other ne)

end StackAccept
