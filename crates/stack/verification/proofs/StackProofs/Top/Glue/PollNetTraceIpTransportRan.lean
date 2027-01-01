import StackProofs.Top.Glue.TcpPlanBare
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpTransportAsk
import StackProofs.Top.Glue.PollNetTraceIpTransportCross
import StackProofs.Top.Glue.PollNetTraceIpTransportWrite
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpEth

/-! # A step of TCP or UDP that returned made the calls listed for it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O P Q Rows Addr : Type} {driver : device.Device D}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr}

/-- **A step of TCP that returned made exactly the calls listed for it**, each the literal
call it names, from the IP before the step to the IP after it. -/
theorem tcpStepCalls_ran {isIp : Bool} {now : fictionet_core.Time} {s after : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, after, dev', set')) :
    ∃ calls, tcpStepCalls driver tcp udp isIp now s dev set = ok calls ∧
      IpCallsRan calls s.stack.ip after.stack.ip := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  unfold tcpStepCalls
  cases isIp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨step, ready, unit⟩, prepare, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨offered, next, offers, ⟨ask, asked, ran⟩, clock⟩ := prepare_tcp_ip_asked prepare
    follow offers
    simp only [↓reduceIte]
    follow asked
    follow prepare
    cases step with
    | None | Retry => cases Library.ok_inj run; exact ⟨ask, rfl, ran⟩
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      obtain ⟨cross, listed, crossed⟩ := tcp_crossCalls_ran turned
      cases Library.ok_inj run
      dsimp only at listed ⊢
      follow listed
      exact ⟨ask ++ cross, rfl, ran.trans crossed.ran⟩
    | Emit plan =>
      obtain ⟨⟨sent, stack, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have last : after.stack = stack := by cases sent <;> (cases Library.ok_inj run; rfl)
      rw [last]
      dsimp only
      cases StackEffect.Tx.SendTcpIp.of_run send with
      | refused lent =>
        follow lent
        have none_ : prefixRoom plan.total none = ok none := rfl
        follow none_
        have none_ : bareEmitCalls ready (tcpWriter tcp unit ready.last_now) plan none = ok [] := rfl
        follow none_
        exact ⟨ask ++ [], rfl, by rw [List.append_nil]; exact ran⟩
      | sent lent emitted _ =>
        follow lent
        obtain ⟨part, more, opened, listed, wraps⟩ := emit_tcp_ip_wrote (tcp_ip_plan_bare prepare (.inl rfl)) emitted
        follow opened
        follow listed
        exact ⟨ask ++ more, rfl, ran.trans wraps⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨step, ready, unit⟩, prepare, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨offered, next, offers, ⟨ask, asked, ran⟩, clock⟩ := prepare_tcp_eth_asked prepare
    follow offers
    simp only [↓reduceIte, Bool.false_eq_true]
    follow asked
    follow prepare
    cases step with
    | None | Retry => cases Library.ok_inj run; exact ⟨ask, rfl, ran⟩
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      obtain ⟨cross, listed, crossed⟩ := tcp_crossCalls_ran turned
      cases Library.ok_inj run
      dsimp only at listed ⊢
      follow listed
      exact ⟨ask ++ cross, rfl, ran.trans crossed.ran⟩
    | Emit plan =>
      obtain ⟨⟨sent, stack, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have last : after.stack = stack := by cases sent <;> (cases Library.ok_inj run; rfl)
      rw [last]
      cases StackEffect.Tx.SendTcpEth.of_run send with
      | refused lent =>
        dsimp only
        follow lent
        have none_ : prefixRoom plan.frame_len none = ok none := rfl
        follow none_
        have none_ : etherEmitCalls ready (tcpWriter tcp unit ready.last_now) plan none = ok [] := rfl
        follow none_
        exact ⟨ask ++ [], rfl, by rw [List.append_nil]; exact ran⟩
      | sent lent emitted _ =>
        dsimp only
        follow lent
        obtain ⟨part, more, opened, listed, wraps⟩ := emit_tcp_eth_wrote ((tcp_eth_plan_bare prepare).1 _ rfl) emitted
        follow opened
        follow listed
        exact ⟨ask ++ more, rfl, ran.trans wraps⟩

/-- **The same for a step of UDP.** -/
theorem udpStepCalls_ran {isIp : Bool} {now : fictionet_core.Time} {s after : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE P Q Rows Addr} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, after, dev', set')) :
    ∃ calls, udpStepCalls driver tcp udp isIp now s dev set = ok calls ∧
      IpCallsRan calls s.stack.ip after.stack.ip := by
  unfold iface.egress.InterfaceOf.udp_step at run
  unfold udpStepCalls
  cases isIp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨step, ready, unit⟩, prepare, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨offered, next, offers, ⟨ask, asked, ran⟩, clock⟩ := prepare_udp_ip_asked prepare
    follow offers
    simp only [↓reduceIte]
    follow asked
    follow prepare
    cases step with
    | None | Retry => cases Library.ok_inj run; exact ⟨ask, rfl, ran⟩
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      obtain ⟨cross, listed, crossed⟩ := udp_crossCalls_ran turned
      cases Library.ok_inj run
      dsimp only at listed ⊢
      follow listed
      exact ⟨ask ++ cross, rfl, ran.trans crossed.ran⟩
    | Emit plan =>
      obtain ⟨⟨sent, stack, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have last : after.stack = stack := by cases sent <;> (cases Library.ok_inj run; rfl)
      rw [last]
      dsimp only
      cases StackEffect.Tx.SendUdpIp.of_run send with
      | refused lent =>
        follow lent
        have none_ : bareEmitCalls ready (udpWriter udp unit ready.last_now) plan none = ok [] := rfl
        follow none_
        exact ⟨ask ++ [], rfl, by rw [List.append_nil]; exact ran⟩
      | sent lent emitted _ =>
        follow lent
        obtain ⟨more, listed, wraps⟩ := emit_udp_ip_wrote emitted
        follow listed
        exact ⟨ask ++ more, rfl, ran.trans wraps⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨step, ready, unit⟩, prepare, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨offered, next, offers, ⟨ask, asked, ran⟩, clock⟩ := prepare_udp_eth_asked prepare
    follow offers
    simp only [↓reduceIte, Bool.false_eq_true]
    follow asked
    follow prepare
    cases step with
    | None | Retry => cases Library.ok_inj run; exact ⟨ask, rfl, ran⟩
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      obtain ⟨cross, listed, crossed⟩ := udp_crossCalls_ran turned
      cases Library.ok_inj run
      dsimp only at listed ⊢
      follow listed
      exact ⟨ask ++ cross, rfl, ran.trans crossed.ran⟩
    | Emit plan =>
      obtain ⟨⟨sent, stack, _, _⟩, send, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      have last : after.stack = stack := by cases sent <;> (cases Library.ok_inj run; rfl)
      rw [last]
      cases StackEffect.Tx.SendUdpEth.of_run send with
      | refused lent =>
        dsimp only
        follow lent
        have none_ : etherEmitCalls ready (udpWriter udp unit ready.last_now) plan none = ok [] := rfl
        follow none_
        exact ⟨ask ++ [], rfl, by rw [List.append_nil]; exact ran⟩
      | sent lent emitted _ =>
        dsimp only
        follow lent
        obtain ⟨more, listed, wraps⟩ := emit_udp_eth_wrote emitted
        follow listed
        exact ⟨ask ++ more, rfl, ran.trans wraps⟩

#print axioms tcpStepCalls_ran
#print axioms udpStepCalls_ran

end StackGlue.Poll
