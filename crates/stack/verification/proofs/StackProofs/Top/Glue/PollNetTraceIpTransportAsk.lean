import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpTransport
import StackProofs.Top.Glue.PollNetTraceIpFollow
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.DeferTcpEth

/-! # What a transport's preparation asked of IP

A unit offered reads its header. Only an answer to wait makes a call that writes IP, and on
Ethernet UDP's own reading of the header is a call too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM B G C O P Q Rows Addr : Type}

/-- The calls `ask` took IP from `s` to `ready`, at the same clock of the stack. -/
structure AskRan (ask : Result (List (IpCallAt im))) (s ready : stackOn! lm im) : Prop where
  ran : ∃ calls, ask = ok calls ∧ IpCallsRan calls s.ip ready.ip
  clock : ready.last_now = s.last_now

private theorem want_ran {now : U64} {ip after : StackEffect.StackIp im}
    {request : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : (ipTakes im).LayerInst.want ip now request = ok after) :
    wantCalls now ip request .Later = ok [⟨.want request, now, ip, after⟩] ∧
      IpCallsRan [⟨.want request, now, ip, after⟩] ip after := by
  refine ⟨?_, .one (.want run)⟩
  unfold wantCalls
  follow run

theorem prepare_tcp_ip_asked {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {s ready : stackOn! lm im}
    {host unit : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (run : tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host = ok (step, ready, unit)) :
    ∃ offered next, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  cases StackEffect.Tx.PrepareTcpIp.of_run run with
  | idle offered => exact ⟨_, _, offered, ⟨[], rfl, .none _⟩, rfl⟩
  | emit offered header _ =>
    refine ⟨_, _, offered, ?_⟩
    unfold readAskCalls
    dsimp only
    follow header
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | later offered header asked _ =>
    refine ⟨_, _, offered, ?_⟩
    unfold readAskCalls
    dsimp only
    follow header
    exact ⟨⟨_, want_ran asked⟩, rfl⟩
  | never offered header _ =>
    refine ⟨_, _, offered, ?_⟩
    unfold readAskCalls
    dsimp only
    follow header
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩

theorem prepare_udp_ip_asked {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s ready : stackOn! lm im}
    {host unit : fictionet_layer_udp.Udp UM P Q Rows Addr} {step : tx.UdpIpStep}
    (run : tx.Stack.prepare_udp_ip lm.mem im.mem mem s host = ok (step, ready, unit)) :
    ∃ offered next, (udpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  cases StackEffect.Tx.PrepareUdpIp.of_run run with
  | idle offered => exact ⟨_, _, offered, ⟨[], rfl, .none _⟩, rfl⟩
  | emit offered header _ =>
    refine ⟨_, _, offered, ?_⟩
    unfold readAskCalls
    dsimp only
    follow header
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | later offered header asked _ =>
    refine ⟨_, _, offered, ?_⟩
    unfold readAskCalls
    dsimp only
    follow header
    exact ⟨⟨_, want_ran asked⟩, rfl⟩
  | never offered header _ =>
    refine ⟨_, _, offered, ?_⟩
    unfold readAskCalls
    dsimp only
    follow header
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩

theorem prepare_tcp_eth_asked {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {s ready : stackOn! lm im}
    {host unit : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (run : tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (step, ready, unit)) :
    ∃ offered next, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  cases StackEffect.Tx.PrepareTcpEth.of_run run with
  | idle prepared =>
    refine ⟨none, _, prepared, ?_⟩
    unfold readAskCalls
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | @emit _ found _ _ _ _ _ prepared header _ _ _ =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold readAskCalls
    change tx.Stack.tx_ip_header lm.mem im.mem s found.requested = _ at header
    dsimp only
    follow header
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | @unresolved _ _ found _ _ _ prepared header _ put_off =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold readAskCalls
    change tx.Stack.tx_ip_header lm.mem im.mem s found.requested = _ at header
    dsimp only
    follow header
    cases put_off with
    | waits asks _ _ sync _ =>
      obtain ⟨ip, clock⟩ := stack_sync_link_due_keeps sync
      have frame := StackEffect.Tx.ask_frame asks
      exact ⟨⟨[], rfl, by dsimp only; rw [ip, frame]; exact .none _⟩, by rw [clock, frame]⟩
  | @refused _ _ found _ _ _ _ prepared header _ _ _ =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold readAskCalls
    change tx.Stack.tx_ip_header lm.mem im.mem s found.requested = _ at header
    dsimp only
    follow header
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | @later _ _ found _ prepared header want _ =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold readAskCalls
    change tx.Stack.tx_ip_header lm.mem im.mem s found.requested = _ at header
    dsimp only
    follow header
    exact ⟨⟨_, want_ran want⟩, rfl⟩
  | @never _ _ found _ prepared header _ =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold readAskCalls
    change tx.Stack.tx_ip_header lm.mem im.mem s found.requested = _ at header
    dsimp only
    follow header
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩

private theorem unresolved_keeps {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s after : stackOn! lm im}
    {host next : fictionet_layer_udp.Udp UM P Q Rows Addr} {now : U64} {request : fictionet_interface_packets.Frame U32}
    (run : tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem s host now request = ok (after, next)) :
    after.ip = s.ip ∧ after.last_now = s.last_now := by
  cases StackEffect.Tx.DeferUdpEth.of_run run with
  | waits asks _ _ sync _ =>
    obtain ⟨ip, clock⟩ := stack_sync_link_due_keeps sync
    have frame := StackEffect.Tx.ask_frame asks
    exact ⟨by rw [ip, frame], by rw [clock, frame]⟩

theorem prepare_udp_eth_asked {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s ready : stackOn! lm im}
    {host unit : fictionet_layer_udp.Udp UM P Q Rows Addr} {step : tx.UdpEthStep}
    (run : tx.Stack.prepare_udp_eth lm.mem im.mem mem s host = ok (step, ready, unit)) :
    ∃ offered next, (udpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (headerAskCalls s offered) s ready := by
  cases StackEffect.Tx.PrepareUdpEth.of_run run with
  | idle prepared =>
    refine ⟨none, _, prepared, ?_⟩
    unfold headerAskCalls
    exact ⟨⟨[], rfl, .none _⟩, rfl⟩
  | @emit _ found hd read _ _ _ _ prepared header _ _ _ =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold headerAskCalls
    change (ipTakes im).LayerInst.header s.ip found.requested = _ at header
    dsimp only
    follow header
    have one : IpNativeCall (.header found.requested (.Now hd)) s.last_now s.ip read := .header header
    have none_ : wantCalls s.last_now read found.requested (.Now hd) = ok [] := rfl
    follow none_
    exact ⟨⟨_, rfl, .one one⟩, rfl⟩
  | @unresolved _ _ found hd read _ _ prepared header _ put_off =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold headerAskCalls
    change (ipTakes im).LayerInst.header s.ip found.requested = _ at header
    dsimp only
    follow header
    have one : IpNativeCall (.header found.requested (.Now hd)) s.last_now s.ip read := .header header
    have none_ : wantCalls s.last_now read found.requested (.Now hd) = ok [] := rfl
    follow none_
    obtain ⟨ip, clock⟩ := unresolved_keeps put_off.run
    exact ⟨⟨_, rfl, by rw [ip]; exact .one one⟩, clock⟩
  | @refused _ _ found hd read _ _ _ prepared header _ _ _ =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold headerAskCalls
    change (ipTakes im).LayerInst.header s.ip found.requested = _ at header
    dsimp only
    follow header
    have one : IpNativeCall (.header found.requested (.Now hd)) s.last_now s.ip read := .header header
    have none_ : wantCalls s.last_now read found.requested (.Now hd) = ok [] := rfl
    follow none_
    exact ⟨⟨_, rfl, .one one⟩, rfl⟩
  | @later _ _ found read _ prepared header want _ =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold headerAskCalls
    change (ipTakes im).LayerInst.header s.ip found.requested = _ at header
    dsimp only
    follow header
    have one : IpNativeCall (.header found.requested .Later) s.last_now s.ip read := .header header
    obtain ⟨listed, ran⟩ := want_ran want
    follow listed
    exact ⟨⟨_, rfl, .call one ran⟩, rfl⟩
  | @never _ _ found read why prepared header _ =>
    refine ⟨some found, _, prepared, ?_⟩
    unfold headerAskCalls
    change (ipTakes im).LayerInst.header s.ip found.requested = _ at header
    dsimp only
    follow header
    have one : IpNativeCall (.header found.requested (.Never why)) s.last_now s.ip read := .header header
    have none_ : wantCalls s.last_now read found.requested (.Never why) = ok [] := rfl
    follow none_
    exact ⟨⟨_, rfl, .one one⟩, rfl⟩

#print axioms prepare_tcp_ip_asked
#print axioms prepare_udp_ip_asked
#print axioms prepare_tcp_eth_asked
#print axioms prepare_udp_eth_asked

end StackGlue.Poll
