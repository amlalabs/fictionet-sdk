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

A unit offered reads its header. Only an answer to wait makes a call that writes IP. On Ethernet UDP's own reading
of the header of a unit that leaves is a call too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open StackHeadlineJoin (tcpTakes udpTakes)
open StackEffect.Tx (HeaderFound)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM B G C O P Q Rows Addr : Type}

/-- The calls `ask` took IP from `s` to `ready`, at the same clock of the stack. -/
structure AskRan (ask : Result (List (IpCallAt im))) (s ready : stackOn! lm im) : Prop where
  ran : ∃ calls, ask = ok calls ∧ IpCallsRan calls s.ip ready.ip
  clock : ready.last_now = s.last_now

private theorem want_ran {now : U64} {ip after : StackEffect.StackIp im}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (run : (ipTakes im).LayerInst.want ip now request = ok after) :
    wantCalls now ip request .Later = ok [⟨.want request, now, ip, after⟩] ∧
      IpCallsRan [⟨.want request, now, ip, after⟩] ip after := by
  refine ⟨?_, .one (.want run)⟩
  unfold wantCalls
  follow run

/-- The header is read and is there, or can never be: nothing more is asked. -/
private theorem AskRan.read {s ready : stackOn! lm im} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {home answer} (found : HeaderFound s unit.requested (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested) home answer)
    (settled : answer ≠ .Later) (ip : ready.ip = s.ip) (clock : ready.last_now = s.last_now) :
    AskRan (readAskCalls s (some unit)) s ready := by
  refine ⟨⟨[], ?_, by rw [ip]; exact .none _⟩, clock⟩
  unfold readAskCalls
  simp only [found.within, bind_ok]
  cases answer with
  | Later => exact absurd rfl settled
  | Now | Never => rfl

/-- The header is read, the unit must wait, and IP is asked for a way. -/
private theorem AskRan.waits {s ready : stackOn! lm im} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {home after} (found : HeaderFound s unit.requested (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested) home .Later)
    (want : (ipTakes im).LayerInst.want s.ip s.last_now unit.requested = ok after) (ip : ready.ip = after)
    (clock : ready.last_now = s.last_now) : AskRan (readAskCalls s (some unit)) s ready := by
  obtain ⟨listed, ran⟩ := want_ran want
  refine ⟨⟨_, ?_, by rw [ip]; exact ran⟩, clock⟩
  unfold readAskCalls
  simp only [found.within, bind_ok]
  exact listed

theorem prepare_tcp_ip_asked {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {s ready : stackOn! lm im}
    {host unit : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpIpStep}
    (run : tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host = ok (step, ready, unit)) :
    ∃ offered next, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  cases StackEffect.Tx.PrepareTcpIp.of_run run with
  | idle offered => exact ⟨_, _, offered, ⟨[], rfl, .none _⟩, rfl⟩
  | emit offered now _ away => exact ⟨_, _, offered, .read (.leaves now away) nofun rfl rfl⟩
  | inside offered found => exact ⟨_, _, offered, .read found nofun rfl rfl⟩
  | later offered wait asked => exact ⟨_, _, offered, .waits wait asked rfl rfl⟩
  | never offered refused => exact ⟨_, _, offered, .read refused nofun rfl rfl⟩

theorem prepare_udp_ip_asked {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s ready : stackOn! lm im}
    {host unit : fictionet_layer_udp.Udp UM P Q Rows Addr} {step : tx.UdpIpStep}
    (run : tx.Stack.prepare_udp_ip lm.mem im.mem mem s host = ok (step, ready, unit)) :
    ∃ offered next, (udpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  cases StackEffect.Tx.PrepareUdpIp.of_run run with
  | idle offered => exact ⟨_, _, offered, ⟨[], rfl, .none _⟩, rfl⟩
  | emit offered now _ away => exact ⟨_, _, offered, .read (.leaves now away) nofun rfl rfl⟩
  | inside offered found => exact ⟨_, _, offered, .read found nofun rfl rfl⟩
  | later offered wait asked => exact ⟨_, _, offered, .waits wait asked rfl rfl⟩
  | never offered refused => exact ⟨_, _, offered, .read refused nofun rfl rfl⟩

theorem prepare_tcp_eth_asked {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {s ready : stackOn! lm im}
    {host unit : fictionet_layer_tcp.Tcp TM B G C O} {step : tx.TcpEthStep}
    (run : tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (step, ready, unit)) :
    ∃ offered next, (tcpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (readAskCalls s offered) s ready := by
  cases StackEffect.Tx.PrepareTcpEth.of_run run with
  | idle offered => exact ⟨_, _, offered, ⟨[], rfl, .none _⟩, rfl⟩
  | emit offered now _ _ _ away => exact ⟨_, _, offered, .read (.leaves now away) nofun rfl rfl⟩
  | unresolved offered now _ put_off away =>
    cases put_off with
    | waits asks _ _ sync _ =>
      obtain ⟨ip, clock⟩ := stack_sync_link_due_keeps sync
      have frame := StackEffect.Tx.ask_frame asks
      exact ⟨_, _, offered, .read (.leaves now away) nofun (by rw [ip, frame]) (by rw [clock, frame])⟩
  | refused offered now _ _ _ away => exact ⟨_, _, offered, .read (.leaves now away) nofun rfl rfl⟩
  | inside offered found => exact ⟨_, _, offered, .read found nofun rfl rfl⟩
  | later offered wait asked => exact ⟨_, _, offered, .waits wait asked rfl rfl⟩
  | never offered refused => exact ⟨_, _, offered, .read refused nofun rfl rfl⟩

private theorem unresolved_keeps {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s after : stackOn! lm im}
    {host next : fictionet_layer_udp.Udp UM P Q Rows Addr} {now : U64} {request : fictionet_interface_packets.Frame U32}
    (run : tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem s host now request = ok (after, next)) :
    after.ip = s.ip ∧ after.last_now = s.last_now := by
  cases StackEffect.Tx.DeferUdpEth.of_run run with
  | waits asks _ _ sync _ =>
    obtain ⟨ip, clock⟩ := stack_sync_link_due_keeps sync
    have frame := StackEffect.Tx.ask_frame asks
    exact ⟨by rw [ip, frame], by rw [clock, frame]⟩

/-- UDP on Ethernet asks for the header of a unit that leaves. -/
private theorem AskRan.asks {s ready : stackOn! lm im} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {answer read want} (header : (ipTakes im).LayerInst.header s.ip unit.requested = ok (answer, read))
    (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false)
    (listed : wantCalls s.last_now read unit.requested answer = ok want) (ran : IpCallsRan want read ready.ip)
    (clock : ready.last_now = s.last_now) : AskRan (headerAskCalls s (some unit)) s ready := by
  refine ⟨⟨_, ?_, .call (now := s.last_now) (.header header) ran⟩, clock⟩
  unfold headerAskCalls
  dsimp only
  rw [away, bind_ok, ite_eq_right Bool.false_ne_true]
  follow header
  follow listed

/-- One that stays inside has its header read. -/
private theorem AskRan.stays {s ready : stackOn! lm im} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (home : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok true)
    (ask : AskRan (readAskCalls s (some unit)) s ready) : AskRan (headerAskCalls s (some unit)) s ready := by
  unfold headerAskCalls
  simpa only [home, bind_ok, ↓reduceIte] using ask

/-- IP's `header` answers as `header_for` and leaves IP as it is. -/
private theorem header_of_read {s : stackOn! lm im} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {answer}
    (read : fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem im) s.ip.host request = ok answer) :
    (ipTakes im).LayerInst.header s.ip request = ok (answer, s.ip) := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header _ s.ip request = _
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header
  rw [read, bind_ok]

theorem prepare_udp_eth_asked {mem : fictionet_layer_udp.memory.Memory UM P Q Rows Addr} {s ready : stackOn! lm im}
    {host unit : fictionet_layer_udp.Udp UM P Q Rows Addr} {step : tx.UdpEthStep}
    (run : tx.Stack.prepare_udp_eth lm.mem im.mem mem s host = ok (step, ready, unit)) :
    ∃ offered next, (udpTakes mem).LayerInst.prepare host s.last_now = ok (offered, next) ∧
      AskRan (headerAskCalls s offered) s ready := by
  cases StackEffect.Tx.PrepareUdpEth.of_run run with
  | idle offered => exact ⟨_, _, offered, ⟨[], rfl, .none _⟩, rfl⟩
  | emit offered now _ _ _ away => exact ⟨_, _, offered, .asks now away rfl (.none _) rfl⟩
  | unresolved offered now _ put_off away =>
    obtain ⟨ip, clock⟩ := unresolved_keeps put_off.run
    exact ⟨_, _, offered, .asks now away rfl (by rw [ip]; exact .none _) clock⟩
  | refused offered now _ _ _ away => exact ⟨_, _, offered, .asks now away rfl (.none _) rfl⟩
  | inside offered found =>
    cases found with
    | stays header home => exact ⟨_, _, offered, .stays home (.read (.stays header home) nofun rfl rfl)⟩
  | later offered wait asked =>
    cases wait with
    | leaves read away =>
      obtain ⟨listed, ran⟩ := want_ran asked
      exact ⟨_, _, offered, .asks (header_of_read read) away listed ran rfl⟩
    | stays header home => exact ⟨_, _, offered, .stays home (.waits (.stays header home) asked rfl rfl)⟩
  | never offered refused =>
    cases refused with
    | leaves read away => exact ⟨_, _, offered, .asks (header_of_read read) away rfl (.none _) rfl⟩
    | stays header home => exact ⟨_, _, offered, .stays home (.read (.stays header home) nofun rfl rfl)⟩

#print axioms prepare_tcp_ip_asked
#print axioms prepare_udp_ip_asked
#print axioms prepare_tcp_eth_asked
#print axioms prepare_udp_eth_asked

end StackGlue.Poll
