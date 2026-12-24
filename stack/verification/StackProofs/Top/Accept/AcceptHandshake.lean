import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollBuilderPrePollTcp
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsData
import StackProofs.Top.Glue.PollTcpLookCases
import TcpLayer.Top.Calls.ClosedHandshake
import TcpLayer.Top.Calls.Handshake

/-! # The handshake of the connection `accept` looks at

* `StandsWith.handshake_waits`: in LISTEN and SYN-RECEIVED, where `accept` hands nothing over, it is not done.
* `StandsWith.handshake_of_handover`: where `accept` hands a stream over that is not CLOSED, its handshake is done after
  the calls, or its user ended it. A socket that listens is never in SYN-SENT (`ListensPassive`), and the calls keep the
  state of the row (`accept_row_kept`).
* `StandsWith.handshake_of_closed`: a CLOSED one is handed over only with something to read or to tell
  (`TcpTop.closed_row_handshake`), so the same held before the calls.

NOT PROVED: the CLOSED one after the calls. No fact says yet that they keep what waits on another row.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program} {r r' : Records}
  {h : sockets.TcpHandle} {nm : TcpName} {st : sockets.tcp.TcpStatus}

theorem StandsWith.handshake_waits (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (has : g.nm h = some nm) (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (waits : st.state = .Listen ∨ st.state = .SynReceived) :
    ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = false := by
  obtain ⟨row, read, owned, is⟩ := stands.status_row minted has status
  rw [is] at waits
  refine connectionNow_of_log ((TcpTop.open_row_handshake (tcpRel_of_reached stands.reached stands.records stands.holds)
    read owned.1 ?_).mono fun _ _ said => said.1 ?_)
  · intro closed
    simp [closed, tcpSocketState] at waits
  · unfold TcpTop.BeforeEstablished
    revert waits
    cases row.incarnation.state <;> simp [tcpSocketState]

/-- With no octet to read, an end that is told as none of the three is the peer's FIN or its reset. -/
private theorem ends_of_empty {answer : core.result.Result Unit sockets.tcp.RecvError}
    (asked : sockets.tcp_data.TcpSockets.recv_empty p.tcp before.sockets.tcp nm = ok answer)
    (other : ∀ e, answer = .Err e → e ≠ .InvalidState ∧ e ≠ .Refused ∧ e ≠ .TimedOut) (e : TcpError)
    (refusal : fictionet_layer_tcp.stream.Tcp.read_refusal p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (some e)) : e = .ConnectionClosing ∨ e = .ConnectionReset := by
  unfold sockets.tcp_data.TcpSockets.recv_empty at asked
  obtain ⟨listens, -, asked⟩ := Library.bind_ok_inv asked
  cases listens with
  | true => exact ((other _ (Library.ok_inj asked).symm).1 rfl).elim
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, refusal, Std.bind_ok] at asked
    obtain ⟨_, mapped, asked⟩ := Library.bind_ok_inv asked
    have told := other _ (Library.ok_inj asked).symm
    unfold sockets.tcp_data.recv_error at mapped
    cases e <;> cases Library.ok_inj mapped <;> simp at told ⊢

/-- A look that found something to hand over: octets, or no end but the peer's FIN or its reset. -/
private theorem waits_of_something (program : ProgramOf codeOffsets s before g r) (minted : h.tag ≠ 0#u64)
    (has : g.nm h = some nm)
    (something : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false) :
    ∃ first second, fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst
        before.sockets.tcp.host nm = ok (first, second) ∧
      (first.val ≠ [] ∨ ∀ e, fictionet_layer_tcp.stream.Tcp.read_refusal p.tcp.fictionet_layer_tcpmemoryMemoryInst
        before.sockets.tcp.host nm = ok (some e) → e = .ConnectionClosing ∨ e = .ConnectionReset) := by
  have same {at_ : Usize} {nm' : TcpName}
      (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp h = ok (.Ok at_))
      (named : sockets.tcp_data.TcpSockets.recv_name p.tcp before.sockets.tcp at_ = ok (.Ok nm')) : nm = nm' :=
    Option.some.inj (has.symm.trans (recv_name_says program minted row named))
  unfold sockets.listener.SocketSet.nothing_to_hand_over at something
  obtain ⟨_, peek, something⟩ := Library.bind_ok_inv something
  rcases tcp_peek_cases peek with ⟨e, rfl, looked⟩ | ⟨_, -, ⟨-, looked⟩ | ⟨_, _, -, looked⟩⟩
  · cases looked with
    | unknown row => exact (program.tcp_not_refused (program.tcpTable.name_row has).1 row).elim
    | unnamed => cases Library.ok_inj something
    | over row named runs _ asked =>
      cases same row named
      refine ⟨_, _, runs, .inr (ends_of_empty asked ?_)⟩
      rintro _ ⟨⟩
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> cases Library.ok_inj something
  · cases looked with
    | nothing row named runs _ asked =>
      cases same row named
      exact ⟨_, _, runs, .inr (ends_of_empty asked nofun)⟩
  · cases looked with
    | octets row named runs some_ =>
      cases same row named
      exact ⟨_, _, runs, .inl some_⟩

/-- Where the row is CLOSED and has something to hand over, in the records before the calls. -/
theorem StandsWith.handshake_of_closed (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (has : g.nm h = some nm) (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (closed : st.state = .Closed)
    (something : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false) :
    ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true := by
  obtain ⟨row, read, owned, is⟩ := stands.status_row minted has status
  obtain ⟨_, _, runs, waits⟩ := waits_of_something stands.program minted has something
  refine connectionNow_of_log (TcpTop.closed_row_handshake (tcpRel_of_reached stands.reached stands.records stands.holds)
    read owned (stands.program.row_owns stands.table has).1 ?_ runs waits)
  rw [closed] at is
  cases state : row.incarnation.state <;> rw [state] at is <;> cases is

/-- `accept` leaves every row but the fresh one in its state. -/
theorem accept_row_kept {ss last : p.Sockets} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions} {fresh : Option sockets.TcpHandle} {slot : Usize}
    (arm : ListenFreshRun p.tcp p.udp ss endpoint options (.Ok fresh) last)
    (other : ∀ k, fresh = some k → slot.val ≠ k.row.val) :
    TcpRowSendKept p.tcp.fictionet_layer_tcpmemoryMemoryInst slot ss.tcp.host last.tcp.host := by
  cases arm with
  | full add => exact .of_rows (congrArg _ (socketSet_add_tcp_keeps_hosts_and_generation add).1)
  | listening add set listen =>
    refine (TcpRowSendKept.of_rows (congrArg _ (socketSet_add_tcp_keeps_hosts_and_generation add).1)).trans
      ((tcpSockets_set_options_frame p.storage.tcpLayer p.storage.tcpEntries slot set).row.trans
        (tcpSockets_listen_other p.storage.tcpLayer p.storage.tcpEntries (fun at_ found is => ?_) listen).row)
    obtain ⟨_, _, _, place, -⟩ := tcpSockets_row_of_ok_iff.mp found
    exact other _ rfl (by rw [is, place, u32_cast_usize_val])

/-- Where the row is not CLOSED, in the records `r'` after calls that kept its state. -/
theorem StandsWith.handshake_of_handover (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (listens : (g.listens h).isSome) (has : g.nm h = some nm)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived) (open_ : st.state ≠ .Closed)
    (rel' : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp s.tcpKey s.cookieKey s.mtu
      (tcpAtMtu after.sockets.tcp.host s.mtu) r'.tcpLog r'.tcpEvents)
    (kept : TcpRowSendKept p.tcp.fictionet_layer_tcpmemoryMemoryInst nm.row before.sockets.tcp.host
      after.sockets.tcp.host) :
    ConnectionNow codeOffsets s r' nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  obtain ⟨row, read, owned, is⟩ := stands.status_row minted has status
  obtain ⟨row', read', same⟩ := kept row read
  rw [is, ← same.state] at state open_
  refine connectionNow_of_log ((TcpTop.open_row_handshake rel' read' (same.generation.trans owned.1)
    fun closed => open_ (by rw [closed]; rfl)).mono fun _ _ said => said.2 ?_)
  rintro (is | is | is)
  · exact state.1 (by rw [is]; rfl)
  · exact stands.listens h nm listens has (rel.openedActively_of_synSent read owned.1 (same.state.symm.trans is))
  · exact state.2 (by rw [is]; rfl)

#print axioms StandsWith.handshake_waits
#print axioms StandsWith.handshake_of_closed
#print axioms StandsWith.handshake_of_handover

end StackAccept
