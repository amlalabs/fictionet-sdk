import StackProofs.Top.Accept.AcceptHandshake
import StackProofs.Top.Accept.ReadsListener
import StackProofs.Top.Accept.TellsTcpRead

/-! # The sockets that `accept` looks at

It passes over two kinds, and hands the third over:

* one that waits: its connection is not over and its handshake is not done (`StandsWith.waits_shows`);
* a closed one with nothing left to read or to tell (`StandsWith.closed_shows`);
* one whose connection has done its handshake (`StandsWith.ready_shows`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm
open StackGlue.Poll (PublicModel PublicProfile)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before : p.State} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program} {r : Records}
  {h : sockets.TcpHandle} {row : Usize} {state : sockets.tcp.State}

/-- A socket that waits for a connection or has one to hand over has a name. -/
private theorem StandsWith.named_status (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (at_ : StackGlue.Poll.StandsAt p.tcp before.sockets.tcp h row state)
    (looks : StackGlue.Poll.AcceptWaits p.tcp before.sockets.tcp h state ∨
      StackGlue.Poll.AcceptReady p.tcp p.udp before.sockets h state) :
    h ∈ g.tcps ∧ ∃ nm status, g.nm h = some nm ∧ status.state = state ∧
      sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok status) := by
  obtain ⟨held, now⟩ := stands.state_now minted at_
  obtain ⟨answer, ran⟩ := stands.reached.tcpStatus_returns h minted
  cases answer with
  | Err _ => cases Library.ok_inj ((StackGlue.Poll.tcpSockets_status_err_spec ran).symm.trans at_.row)
  | Ok status =>
    obtain rfl := Library.ok_inj (at_.state.symm.trans (StackGlue.Poll.tcp_status_state at_.row ran))
    cases has : g.nm h with
    | some nm => exact ⟨held, nm, status, rfl, rfl, ran⟩
    | none =>
      have over : status.state = .Closed := by rwa [TcpStateNow, has] at now
      rcases looks with (is | is | ⟨open_, -⟩) | ⟨-, something⟩ | ⟨⟨open_, -⟩, -⟩
      · cases over.symm.trans is
      · cases over.symm.trans is
      · exact absurd over open_
      · obtain ⟨_, is, -⟩ := waits_of_something stands.program minted held something
        cases has.symm.trans is
      · exact absurd over open_

theorem StandsWith.waits_shows (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (at_ : StackGlue.Poll.StandsAt p.tcp before.sockets.tcp h row state)
    (waits : StackGlue.Poll.AcceptWaits p.tcp before.sockets.tcp h state) :
    h ∈ g.tcps ∧ ∃ nm, g.nm h = some nm ∧ ConnectionNow codeOffsets s r nm fun c log =>
      handshakeDone c.agreed log = false ∧ ended (proj (entries log)) = false := by
  obtain ⟨held, nm, _, has, rfl, ran⟩ := stands.named_status minted at_ (.inl waits)
  exact ⟨held, nm, has, stands.handshake_waits minted has ran waits⟩

theorem StandsWith.ready_shows (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (at_ : StackGlue.Poll.StandsAt p.tcp before.sockets.tcp h row state)
    (ready : StackGlue.Poll.AcceptReady p.tcp p.udp before.sockets h state) :
    h ∈ g.tcps ∧ ∃ nm, g.nm h = some nm ∧ ConnectionNow codeOffsets s r nm fun c log =>
      handshakeDone c.agreed log = true := by
  obtain ⟨held, nm, _, has, rfl, ran⟩ := stands.named_status minted at_ (.inr ready)
  exact ⟨held, nm, has, stands.handshake_done minted has ran ready⟩

theorem StandsWith.closed_shows (stands : StandsWith codeOffsets s n before m g r) (minted : h.tag ≠ 0#u64)
    (at_ : StackGlue.Poll.StandsAt p.tcp before.sockets.tcp h row .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok true) :
    TcpStateNow codeOffsets s r g h .Closed ∧
      ∃ e, (e = .InvalidState ∨ e = .Refused ∨ e = .TimedOut) ∧ ReceiveRefused codeOffsets s r g h none e := by
  refine ⟨(stands.state_now minted at_).2, ?_⟩
  unfold sockets.listener.SocketSet.nothing_to_hand_over at nothing
  obtain ⟨_, peek, nothing⟩ := Library.bind_ok_inv nothing
  rcases StackGlue.Poll.tcp_peek_cases peek with ⟨e, rfl, looked⟩ | ⟨_, _, _, rfl, -⟩
  · refine ⟨e, ?_, receiveRefused_of_looked stands minted looked⟩
    cases e <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | cases Library.ok_inj nothing
  · cases Library.ok_inj nothing

end StackAccept
