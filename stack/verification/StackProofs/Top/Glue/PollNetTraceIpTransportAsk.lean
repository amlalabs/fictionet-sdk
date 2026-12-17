import StackProofs.Top.Glue.PollNetTraceIpTransport
import StackProofs.Top.Glue.PollNetTraceIpFollow

/-! # What a transport's preparation asked of IP

A unit offered reads its header. Only an answer to wait makes a call that writes IP, and on
Ethernet UDP's own reading of the header is a call too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM B G C O P Q Rows Addr : Type}

/-- The calls `ask` took IP from `s` to `ready`, at the same clock of the stack. -/
structure AskRan (ask : Result (List (IpCallAt R MB))) (s ready : Stack R MB) : Prop where
  ran : ∃ calls, ask = ok calls ∧ IpCallsRan calls s.ip ready.ip
  clock : ready.last_now = s.last_now

private theorem want_ran {now : U64} {ip after : StackEffect.StackIp R MB}
    {request : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : (ipTakes R MB).LayerInst.want ip now request = ok after) :
    wantCalls now ip request .Later = ok [⟨.want request, now, ip, after⟩] ∧
      IpCallsRan [⟨.want request, now, ip, after⟩] ip after := by
  refine ⟨?_, .one (.want run)⟩
  unfold wantCalls
  follow run

theorem prepare_tcp_ip_asked {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {s ready : Stack R MB}
    {host unit : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (run : tx.Stack.prepare_tcp_ip mem s host = ok (step, ready, unit)) :
    ∃ offered next, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  unfold tx.Stack.prepare_tcp_ip at run
  obtain ⟨⟨offered, next⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine ⟨offered, next, prepared, ?_⟩
  unfold readAskCalls
  cases offered with
  | none => cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | some found =>
    obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
    change tx.Stack.tx_ip_header s found.requested = _ at header
    dsimp only
    follow header
    cases answer with
    | Now =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩
    | Later =>
      obtain ⟨_, want, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨⟨_, want_ran want⟩, rfl⟩
    | Never =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩

theorem prepare_udp_ip_asked {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s ready : Stack R MB}
    {host unit : fictionet_layer_udp.Udp UM P Q Rows Addr} {step : tx.UdpIpStep}
    (run : tx.Stack.prepare_udp_ip mem s host = ok (step, ready, unit)) :
    ∃ offered next, (udpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  unfold tx.Stack.prepare_udp_ip at run
  obtain ⟨⟨offered, next⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine ⟨offered, next, prepared, ?_⟩
  unfold readAskCalls
  cases offered with
  | none => cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | some found =>
    obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
    change tx.Stack.tx_ip_header s found.requested = _ at header
    dsimp only
    follow header
    cases answer with
    | Now =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩
    | Later =>
      obtain ⟨_, want, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨⟨_, want_ran want⟩, rfl⟩
    | Never =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩

theorem prepare_tcp_eth_asked {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {s ready : Stack R MB}
    {host unit : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (run : tx.Stack.prepare_tcp_eth mem s host = ok (step, ready, unit)) :
    ∃ offered next, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  unfold tx.Stack.prepare_tcp_eth at run
  obtain ⟨⟨offered, next⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine ⟨offered, next, prepared, ?_⟩
  unfold readAskCalls
  cases offered with
  | none => cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | some found =>
    obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
    change tx.Stack.tx_ip_header s found.requested = _ at header
    dsimp only
    follow header
    cases answer with
    | Now =>
      obtain ⟨⟨sent, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases sent with
      | Now =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run <;> (cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩)
      | Later =>
        obtain ⟨⟨_, _⟩, put_off, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        unfold tx.Stack.defer_tcp_eth at put_off
        obtain ⟨_, _, put_off⟩ := Library.bind_ok_inv put_off
        obtain ⟨⟨_, _⟩, _, put_off⟩ := Library.bind_ok_inv put_off
        obtain ⟨_, _, put_off⟩ := Library.bind_ok_inv put_off
        obtain ⟨_, sync, put_off⟩ := Library.bind_ok_inv put_off
        obtain ⟨_, _, put_off⟩ := Library.bind_ok_inv put_off
        cases Library.ok_inj put_off
        obtain ⟨ip, clock⟩ := stack_sync_link_due_keeps sync
        exact ⟨⟨[], rfl, by dsimp only; rw [ip]; exact .none _⟩, clock⟩
      | Never =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩
    | Later =>
      obtain ⟨_, want, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact ⟨⟨_, want_ran want⟩, rfl⟩
    | Never =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩

private theorem unresolved_keeps {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s after : Stack R MB}
    {host next : fictionet_layer_udp.Udp UM P Q Rows Addr} {now : U64} {request : fictionet_interface_packets.Frame U32}
    (run : tx.Stack.prepare_udp_unresolved_eth mem s host now request = ok (after, next)) :
    after.ip = s.ip ∧ after.last_now = s.last_now := by
  unfold tx.Stack.prepare_udp_unresolved_eth at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have kept := stack_sync_link_due_keeps sync
  exact kept

theorem prepare_udp_eth_asked {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s ready : Stack R MB}
    {host unit : fictionet_layer_udp.Udp UM P Q Rows Addr} {step : tx.UdpEthStep}
    (run : tx.Stack.prepare_udp_eth mem s host = ok (step, ready, unit)) :
    ∃ offered next, (udpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (headerAskCalls s offered) s ready := by
  unfold tx.Stack.prepare_udp_eth at run
  obtain ⟨⟨offered, next⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine ⟨offered, next, prepared, ?_⟩
  unfold headerAskCalls
  cases offered with
  | none => cases Library.ok_inj run; exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | some found =>
    dsimp only at run
    unfold tx.Stack.prepare_udp_eth_unit at run
    obtain ⟨⟨answer, read⟩, header, run⟩ := Library.bind_ok_inv run
    change (ipTakes R MB).LayerInst.header s.ip found.requested = _ at header
    simp only [uncurry_apply_pair] at run
    dsimp only
    follow header
    have one : IpNativeCall (.header found.requested answer) s.last_now s.ip read := .header header
    cases answer with
    | Now hd =>
      have none_ : wantCalls s.last_now read found.requested (.Now hd) = ok [] := rfl
      follow none_
      obtain ⟨⟨sent, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases sent with
      | Now =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run <;> (cases Library.ok_inj run; exact ⟨⟨_, rfl, .one one⟩, rfl⟩)
      | Later =>
        obtain ⟨⟨_, _⟩, put_off, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        obtain ⟨ip, clock⟩ := unresolved_keeps put_off
        exact ⟨⟨_, rfl, by rw [ip]; exact .one one⟩, clock⟩
      | Never =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact ⟨⟨_, rfl, .one one⟩, rfl⟩
    | Later =>
      obtain ⟨_, want, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨listed, ran⟩ := want_ran want
      follow listed
      exact ⟨⟨_, rfl, .call one ran⟩, rfl⟩
    | Never why =>
      have none_ : wantCalls s.last_now read found.requested (.Never why) = ok [] := rfl
      follow none_
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨⟨_, rfl, .one one⟩, rfl⟩

#print axioms prepare_tcp_ip_asked
#print axioms prepare_udp_ip_asked
#print axioms prepare_tcp_eth_asked
#print axioms prepare_udp_eth_asked

end StackGlue.Poll
