import StackProofs.Effect.Sockets.SynAcknowledged
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpLookCases
import TcpLayer.Top.Calls.ClosedHandshake
import TcpLayer.Top.Calls.Handshake

/-! # The handshake of the connection `accept` looks at

* `StandsWith.handshake_waits`: in LISTEN and SYN-RECEIVED, and in a later state with the row's own SYN not
  acknowledged, where `accept` hands nothing over, it is not done, and the connection is not over.
* `StandsWith.handshake_done`: where `accept` hands the stream over, it is done. A CLOSED one is handed over only with
  something to read or to tell (`TcpTop.closed_row_handshake`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpError)
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program} {r : Records}
  {h : sockets.TcpHandle} {nm : TcpName} {st : sockets.tcp.TcpStatus}

theorem StandsWith.handshake_waits (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (has : g.nm h = some nm) (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (waits : AcceptWaits p.tcp before.sockets.tcp h st.state) :
    ConnectionNow codeOffsets s r nm fun c log =>
      handshakeDone c.agreed log = false ∧ ended (proj (entries log)) = false := by
  obtain ⟨row, read, owned, is, named⟩ := stands.status_row minted has status
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have open_ : row.incarnation.state ≠ .Closed := fun closed => by
    rw [closed] at is
    rcases waits with waits | waits | waits
    · cases is.symm.trans waits
    · cases is.symm.trans waits
    · exact waits.1 is
  suffices log : TcpTop.ConnectionLog s.tcp s.tcpKey s.cookieKey s.mtu r.tcpLog nm fun c log =>
      handshakeDone c.agreed log = false by
    obtain ⟨cs, c, log, named, reads, now, first, young⟩ := log
    exact connectionNow_of_log
      ⟨cs, c, log, named, reads, now, first, young, TcpTop.open_row_going rel read owned.1 open_ cs reads c log now⟩
  have early (waits : tcpSocketState row.incarnation.state = .Listen ∨
      tcpSocketState row.incarnation.state = .SynReceived) :=
    (TcpTop.open_row_handshake rel read owned.1 open_).mono fun _ _ said => said.1 (by
      unfold TcpTop.BeforeEstablished
      revert waits
      cases row.incarnation.state <;> simp [tcpSocketState])
  rcases waits with waits | waits | ⟨-, young⟩
  · exact early (.inl (is.symm.trans waits))
  · exact early (.inr (is.symm.trans waits))
  · rw [StackEffect.tcpSockets_syn_acknowledged_at named] at young
    exact TcpTop.syn_acknowledged_handshake rel read owned.1 open_ young

/-- With no octet to read, an end that is told as none of the three is the peer's FIN or its reset. -/
private theorem ends_of_empty {told : sockets.tcp.RecvError}
    (asked : sockets.tcp_data.TcpSockets.recv_empty p.tcp before.sockets.tcp nm = ok told)
    (other : told ≠ .InvalidState ∧ told ≠ .Refused ∧ told ≠ .TimedOut) (e : TcpError)
    (refusal : fictionet_layer_tcp.stream.Tcp.read_refusal p.tcp.fictionet_layer_tcpmemoryMemoryInst
      before.sockets.tcp.host nm = ok (some e)) : e = .ConnectionClosing ∨ e = .ConnectionReset := by
  unfold sockets.tcp_data.TcpSockets.recv_empty at asked
  obtain ⟨listens, -, asked⟩ := Library.bind_ok_inv asked
  cases listens with
  | true => exact (other.1 (Library.ok_inj asked).symm).elim
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, refusal, Std.bind_ok] at asked
    unfold sockets.tcp_data.recv_error at asked
    cases e <;> cases Library.ok_inj asked <;> simp at other ⊢

/-- A look that found something to hand over: octets, or no end but the peer's FIN or its reset. -/
theorem waits_of_something (program : ProgramOf codeOffsets s before g r) (minted : h.tag ≠ 0#u64) (held : h ∈ g.tcps)
    (something : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false) :
    ∃ nm, g.nm h = some nm ∧ ∃ first second,
      fictionet_layer_tcp.stream.Tcp.readable p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host nm =
        ok (first, second) ∧
      (first.val ≠ [] ∨ ∀ e, fictionet_layer_tcp.stream.Tcp.read_refusal p.tcp.fictionet_layer_tcpmemoryMemoryInst
        before.sockets.tcp.host nm = ok (some e) → e = .ConnectionClosing ∨ e = .ConnectionReset) := by
  unfold sockets.listener.SocketSet.nothing_to_hand_over at something
  obtain ⟨_, peek, something⟩ := Library.bind_ok_inv something
  rcases tcp_peek_cases peek with ⟨e, rfl, looked⟩ | ⟨_, _, _, -, -, looked⟩
  · cases looked with
    | unknown row => exact (program.tcp_not_refused held row).elim
    | unnamed => cases Library.ok_inj something
    | over row named runs _ asked =>
      refine ⟨_, recv_name_says program minted row named, _, _, runs, .inr (ends_of_empty asked ?_)⟩
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> cases Library.ok_inj something
  · cases looked with
    | octets row named runs some_ => exact ⟨_, recv_name_says program minted row named, _, _, runs, .inl some_⟩

theorem StandsWith.handshake_done (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (has : g.nm h = some nm) (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (ready : AcceptReady p.tcp p.udp before.sockets h st.state) :
    ConnectionNow codeOffsets s r nm fun c log => handshakeDone c.agreed log = true := by
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  obtain ⟨row, read, owned, is, named⟩ := stands.status_row minted has status
  refine connectionNow_of_log ?_
  rcases ready with ⟨over, something⟩ | ⟨⟨open_, -⟩, acknowledged⟩
  · obtain ⟨_, is, _, _, runs, waits⟩ := waits_of_something stands.program minted (stands.program.tcpTable.name_row has).1 something
    cases has.symm.trans is
    exact TcpTop.closed_row_handshake rel read owned (stands.program.row_owns stands.table has).1
      (by cases st_ : row.incarnation.state <;> simp_all [tcpSocketState]) runs waits
  · rw [StackEffect.tcpSockets_syn_acknowledged_at named] at acknowledged
    exact TcpTop.syn_acknowledged_handshake rel read owned.1 (fun closed => open_ (by rw [is, closed]; rfl)) acknowledged

#print axioms StandsWith.handshake_waits

end StackAccept
