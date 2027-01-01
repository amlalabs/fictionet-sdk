import LinkLayer.Top.Resolving
import LinkLayer.Top.SendTo
import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.PollTcpTurn
import LinkLayer.Effect.Discovery.Resolving
import StackProofs.Effect.Iface.TurnBack
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Stack.SyncLinkDue

/-! Match a returned TCP retry using the live transport and lower receipts. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_link
open StackDriven.Prepare (ipLayer ipTakes networkTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- Read the actual resolution token and both TCP writes from the
native Ethernet deferral. The resolution query itself is read-only. -/
theorem tcp_defer_eth_operations
    {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {stack next : stackOn! lm im} {offered after : fictionet_layer_tcp.Tcp TM B G C O}
    {tick : U64} {frame : Frame U32}
    (returned : tx.Stack.defer_tcp_eth lm.mem im.mem mem stack offered tick frame = ok (next, after)) :
    ∃ asked token marked,
      StackEffect.Tx.ask stack tick frame = ok asked ∧
      lm.takes.LayerInst.resolving_v6 asked.link frame = ok (token, asked.link) ∧
      (match (generalizing := false) token with
        | none => ok offered
        | some resolution => (tcpLayer mem).waiting_for_v6 offered resolution) = ok marked ∧
      (tcpLayer mem).deferred marked tick = ok after ∧
      next = lookupWaitState asked .Second := by
  cases StackEffect.Tx.DeferTcpEth.of_run returned with
  | @waits _ _ token marked _ _ asks read recorded synced wrote =>
    obtain ⟨_, resolving, _⟩ := LinkLayerTop.resolving_v6_answers _ frame
    cases Library.ok_inj (read.symm.trans resolving)
    cases Library.ok_inj ((StackEffect.sync_link_due_run _).symm.trans synced)
    exact ⟨_, token, marked, asks, read, recorded, wrote, rfl⟩

private theorem tcp_prepare_ip_retry_network_write
    {before after : stackOn! lm im} {host updated : fictionet_layer_tcp.Tcp TM B G C O}
    (run : tx.Stack.prepare_tcp_ip lm.mem im.mem Tcp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  cases StackEffect.Tx.PrepareTcpIp.of_run run with
  | later _ _ asked _ => exact .ipWant _ rfl asked
  | never _ _ _ => exact .unchanged rfl rfl

private theorem tcp_prepare_eth_retry_network_write
    {before after : stackOn! lm im} {host updated : fictionet_layer_tcp.Tcp TM B G C O}
    (run : tx.Stack.prepare_tcp_eth lm.mem im.mem Tcp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  cases StackEffect.Tx.PrepareTcpEth.of_run run with
  | later _ _ asked _ => exact .ipWant _ rfl asked
  | never _ _ _ => exact .unchanged rfl rfl
  | unresolved _ _ hop waits =>
    obtain ⟨rfl, _⟩ := LinkLayerTop.send_to_prepared hop
    obtain ⟨_, _, _, asks, _, _, _, rfl⟩ := tcp_defer_eth_operations waits.run
    rcases StackEffect.Tx.ask_ran asks with ⟨_, want, rfl⟩ | rfl
    · exact .linkWant _ rfl want
    · exact .unchanged rfl rfl
  | refused _ _ hop _ _ =>
    obtain ⟨rfl, _⟩ := LinkLayerTop.send_to_prepared hop
    exact .unchanged rfl rfl

/-- Classify the Link and IP writes in an actual TCP retry, before the
following native lower step executes its prepare. -/
theorem tcp_step_retry_network_write
    {isIp : Bool} {before after : State}
    (run : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp before.ifaceState now
      before.dev before.sockets = ok (.Retry, after.toTuple)) :
    TransportRetryNetworkWrite before.ifaceState.stack after.ifaceState.stack := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  cases isIp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨action, stack, host⟩, prepared, run⟩ := Library.bind_ok_inv run
    cases action with
    | None => cases (Library.ok_pair_inj run).1
    | Retry =>
      have same := congrArg (fun p => p.2.1.stack) (Library.ok_inj run)
      exact same ▸ tcp_prepare_ip_retry_network_write prepared
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> cases (Library.ok_pair_inj run).1
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
      cases StackEffect.Iface.TurnBackTcp.of_run turned
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨action, stack, host⟩, prepared, run⟩ := Library.bind_ok_inv run
    cases action with
    | None => cases (Library.ok_pair_inj run).1
    | Retry =>
      have same := congrArg (fun p => p.2.1.stack) (Library.ok_inj run)
      exact same ▸ tcp_prepare_eth_retry_network_write prepared
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> cases (Library.ok_pair_inj run).1
    | Local _ =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
      cases StackEffect.Iface.TurnBackTcp.of_run turned

#print axioms tcp_step_retry_network_write

/-- A lookup put off is a native transport retry with no Link or IP operation. -/
structure TcpLookupPutOff (memory : sockets.TcpMemory TM TE B G C O)
    (before after : State) (went : iface.Went) : Prop where
  retry : went = .Retry
  device : after.dev = before.dev
  stack : after.ifaceState.stack =
    lookupWaitState { before.ifaceState.stack with lookups := .PutOff } .Second
  transport : ∃ offer offered token marked,
    (tcpLayer memory.fictionet_layer_tcpmemoryMemoryInst).prepare before.sockets.tcp.host before.ifaceState.stack.last_now =
      ok (some offer, offered) ∧
    (match (generalizing := false) token with
      | none => ok offered
      | some resolution => (tcpLayer memory.fictionet_layer_tcpmemoryMemoryInst).waiting_for_v6 offered resolution) = ok marked ∧
    (tcpLayer memory.fictionet_layer_tcpmemoryMemoryInst).deferred marked before.ifaceState.stack.last_now = ok after.sockets.tcp.host

end StackGlue.Poll
