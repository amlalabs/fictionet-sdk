import StackProofs.Effect.Iface.TurnBack
import StackProofs.Effect.Sockets.SocketSetKept
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendUdpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Top.Glue.InsideTurned
import StackProofs.Top.Glue.PollReceiveUpperEffects
import FictionetStack.Groups.iface_egress_InterfaceOf_tcp_step
import FictionetStack.Groups.iface_egress_InterfaceOf_udp_step

/-! # What the sockets hear in a transport's step

A step of TCP or UDP writes its own table. A packet that stays inside the host is then handed to the sockets as a frame
from the link would be, so either transport may hear of it. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Kept (Answers)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

variable {V : Type} {above : Upper V} {now : U64}

private theorem inside_call_heard {first : V} {a b : StackEffect.StackIp im × V}
    (call : StackEffect.Tx.InsideCall above now a b) (heard : ReceiveUpperRun above now first a.2) :
    ReceiveUpperRun above now first b.2 := by
  cases call with
  | passes run => exact heard.trans (.arrive run)
  | unblocks run => exact heard.trans (.unblock run)
  | tells run => exact heard.trans (.learn run)
  | _ => exact heard

/-- What the sockets hear while a packet stays inside. -/
theorem InsideRun.sockets {a b : StackEffect.StackIp im × V} (run : StackEffect.Tx.InsideRun above now a b) :
    ReceiveUpperRun above now a.2 b.2 :=
  run.keeps (fun c => ReceiveUpperRun above now a.2 c.2) inside_call_heard .same

/-- What they hear when what IP owes the host itself is settled. -/
theorem _root_.StackEffect.Tx.SettlesInside.heard {s s' : stackOn! lm im} {upper upper' : V}
    (settles : StackEffect.Tx.SettlesInside above s upper s' upper') : ReceiveUpperRun above s.last_now upper upper' :=
  settles.keeps (Kept := fun c => ReceiveUpperRun above s.last_now upper c.2) inside_call_heard (fun _ heard => heard) .same

/-- What the sockets hear leaves the time TCP's table was polled at, and may make the table due at once. -/
theorem ReceiveUpperRun.tcp_clock (run : ReceiveUpperRun (socketUpper tcp udp) now ss after) :
    after.tcp.now = ss.tcp.now ∧ (after.tcp.due_at = ss.tcp.due_at ∨ after.tcp.due_at = 0#u64) := by
  induction run with
  | same => exact ⟨rfl, .inl rfl⟩
  | unblock run =>
    obtain ⟨_, _, -, -, rfl⟩ := StackEffect.socket_unblocked_ran run
    exact ⟨rfl, .inr rfl⟩
  | @arrive s _ _ _ run =>
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp _ _ _ = _ at run
    refine Answers.of_run (Q := fun r => r.2.tcp.now = s.tcp.now ∧
      (r.2.tcp.due_at = s.tcp.due_at ∨ r.2.tcp.due_at = 0#u64)) ?_ run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive sockets.tcp.TcpSockets.mark_input
      sockets.upper.SocketSet.arrive_udp sockets.upper.SocketSet.arrive_udp_cold
    simp only [bind_ok]
    repeat' first
      | (with_reducible refine Answers.ok_of ?_); first | exact ⟨rfl, .inl rfl⟩ | exact ⟨rfl, .inr rfl⟩
      | (with_reducible refine Answers.pair ?_); intro _ _ same; try subst same
      | (with_reducible refine Answers.bind (Answers.ran _) ?_); intro _ _
      | split
  | @learn s _ _ run =>
    change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp _ = _ at run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
    obtain ⟨⟨first, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases first with
    | some => cases Library.ok_inj run; exact ⟨rfl, .inl rfl⟩
    | none =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨rfl, .inl rfl⟩
  | trans _ _ first next =>
    refine ⟨next.1.trans first.1, next.2.elim (fun same => ?_) .inr⟩
    rw [same]; exact first.2

variable {driver : device.Device D} {isIp : Bool} {s s' : ifaceOn! lm im} {now : fictionet_core.Time} {dev dev' : D}
  {went : iface.Went}

/-- A step of TCP writes TCP's own state; then the sockets hear of the segment if it stays inside. -/
theorem tcp_step_sockets
    (run : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev ss = ok (went, s', dev', after)) :
    ∃ host, ReceiveUpperRun (socketUpper tcp udp) s'.stack.last_now
      { ss with tcp := { ss.tcp with host := host } } after := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  all_goals
    obtain ⟨⟨plan, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases plan with
    | None | Retry => cases Library.ok_inj run; exact ⟨_, .same⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      cases StackEffect.Iface.TurnBackTcp.of_run turned with
      | full => exact ⟨_, .same⟩
      | sent _ _ _ delivered rest =>
        exact ⟨_, InsideRun.sockets ((StackEffect.Tx.deliver_local_packet_run delivered).trans rest.run)⟩
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      have wrote := by first
        | exact StackEffect.Tx.SendTcpIp.of_run send
        | exact StackEffect.Tx.SendTcpEth.of_run send
      cases wrote <;> cases Library.ok_inj run <;> exact ⟨_, .same⟩

/-- A step of UDP writes UDP's own state, or turns a datagram back into the host. -/
theorem udp_step_turns
    (run : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev ss = ok (went, s', dev', after)) :
    (∃ host, after = { ss with udp := { ss.udp with udp := host } }) ∨ went = .Sent ∧ UdpTurned isIp tcp udp s ss .Sent s'
        after := by
  unfold iface.egress.InterfaceOf.udp_step at run
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at run
  all_goals
    obtain ⟨⟨plan, _, _⟩, planned, run⟩ := Library.bind_ok_inv run
    cases plan with
    | None | Retry => cases Library.ok_inj run; exact .inl ⟨_, rfl⟩
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      cases StackEffect.Iface.TurnBackUdp.of_run turned with
      | full => exact .inl ⟨_, rfl⟩
      | sent => exact .inr ⟨rfl, planned, turned⟩
    | Emit _ =>
      obtain ⟨⟨sent, _, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      have wrote := by first
        | exact StackEffect.Tx.SendUdpIp.of_run send
        | exact StackEffect.Tx.SendUdpEth.of_run send
      cases wrote <;> cases Library.ok_inj run <;> exact .inl ⟨_, rfl⟩

/-- The sockets hear of the datagram if it stays inside. -/
theorem udp_step_sockets
    (run : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev ss = ok (went, s', dev', after)) :
    ∃ host, ReceiveUpperRun (socketUpper tcp udp) s'.stack.last_now
      { ss with udp := { ss.udp with udp := host } } after := by
  obtain ⟨_, rfl⟩ | ⟨-, planned, turned⟩ := udp_step_turns run
  · exact ⟨_, .same⟩
  · cases StackEffect.Iface.TurnBackUdp.of_run turned with
    | sent _ _ _ delivered rest =>
        exact ⟨_, InsideRun.sockets ((StackEffect.Tx.deliver_local_packet_run delivered).trans rest.run)⟩

end StackGlue.Poll
