import StackProofs.Effect.Sockets.SynAcknowledged
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpLookCases
import TcpLayer.Top.Calls.ClosedHandshake
import TcpLayer.Top.Calls.Handshake
import TcpLayer.Top.Calls.HandshakeStays

/-! # The handshake of the connection `accept` looks at

* `StandsWith.handshake_waits`: in LISTEN and SYN-RECEIVED, and in a later state with the row's own SYN not
  acknowledged, where `accept` hands nothing over, it is not done.
* `StandsWith.handshake_of_handover`: where `accept` hands a stream over, its handshake is done, or its user ended it,
  and so it stays over host calls that leave its row to it (`TcpTop.handshake_stays`). A socket that listens is never in
  SYN-SENT (`ListensPassive`), and a CLOSED one is handed over only with something to read or to tell
  (`TcpTop.closed_row_handshake`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError)
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program}
  {r r' : Records}
  {h : sockets.TcpHandle} {nm : TcpName} {st : sockets.tcp.TcpStatus}

theorem StandsWith.handshake_waits (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (has : g.nm h = some nm) (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (waits : AcceptWaits p.tcp before.sockets.tcp h st) :
    ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = false := by
  obtain ⟨row, read, owned, is, named⟩ := stands.status_row minted has status
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have early (waits : tcpSocketState row.incarnation.state = .Listen ∨
      tcpSocketState row.incarnation.state = .SynReceived) :=
    connectionNow_of_log ((TcpTop.open_row_handshake rel read owned.1 (fun closed => by
      simp [closed, tcpSocketState] at waits)).mono fun _ _ said => said.1 (by
        unfold TcpTop.BeforeEstablished
        revert waits
        cases row.incarnation.state <;> simp [tcpSocketState]))
  rcases waits with waits | waits | ⟨open_, young⟩
  · exact early (.inl (is.symm.trans waits))
  · exact early (.inr (is.symm.trans waits))
  · rw [StackEffect.tcpSockets_syn_acknowledged_at named] at young
    exact connectionNow_of_log (TcpTop.unacknowledged_row_handshake rel read owned.1
      (fun closed => open_ (by rw [is, closed]; rfl)) young)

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

theorem StandsWith.handshake_of_handover (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (listens : (g.listens h).isSome) (has : g.nm h = some nm)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed →
      sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false)
    {steps : List TcpLayerTopJoin.TcpSettleEv} {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens : Usize → Prop}
    (reached : PublicReached p after (m.tcpRan steps calls))
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls after.sockets.tcp)
    (log : r'.tcpLog = r.tcpLog ++ steps) (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (within : ∀ c ∈ calls, NumbersWithin (· ≠ nm.row) c.1 c.2) :
    ConnectionNow codeOffsets s r' nm fun c log => handshakeDone c.agreed log = true ∨ userEnded log = true := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  obtain ⟨row, read, owned, is, -⟩ := stands.status_row minted has status
  rw [is] at state closed
  have rel' := rel_after stands.records stands.holds reached log events
  rw [log] at rel'
  obtain ⟨row', read', held⟩ := (ran_at stands.holds ran).held rel within read
  have numbered := (stands.program.row_owns stands.table has).1
  refine connectionNow_of_log (log ▸ TcpTop.handshake_stays rel' read'
    ⟨held.generation.trans owned.1, held.orphaned.trans owned.2⟩ numbered ?_)
  by_cases over : row.incarnation.state = .Closed
  · obtain ⟨_, _, runs, waits⟩ := waits_of_something stands.program minted has (closed (by rw [over]; rfl))
    exact TcpTop.closed_row_handshake rel read owned numbered over runs waits
  · refine (TcpTop.open_row_handshake rel read owned.1 over).mono fun _ _ said => said.2 ?_
    rintro (is | is | is)
    · exact state.1 (by rw [is]; rfl)
    · exact stands.listens h nm listens has (rel.openedActively_of_synSent read owned.1 is)
    · exact state.2 (by rw [is]; rfl)

#print axioms StandsWith.handshake_waits
#print axioms StandsWith.handshake_of_handover

end StackAccept
