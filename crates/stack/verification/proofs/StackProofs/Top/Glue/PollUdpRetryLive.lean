import LinkLayer.Top.Resolving
import LinkLayer.Top.SendTo
import LinkLayer.Top.HeaderWaits
import StackProofs.Top.Glue.PollTurnOrder
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollUdpFallback
import StackProofs.Top.Glue.PollUdpStepDecision
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Iface.TurnBack
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import StackProofs.Effect.Tx.PrepareUdpIp
import LinkLayer.Effect.Discovery.Resolving

/-! Match a returned UDP retry using the live transport and lower receipts. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ipLayer ipTakes networkTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Read the actual lookup outcome, resolution token and both UDP writes from
the native Ethernet deferral. The resolution query itself is read-only. -/
private theorem udp_unresolved_ethernet_receipt
    {stack next : stackOn! lm im} {offered after : fictionet_layer_udp.Udp UM U P Rows Addr}
    {tick : U64} {frame : Frame U32}
    (waits : StackEffect.Tx.DeferUdpEth Udp stack offered tick frame next after) :
    ∃ asked token marked,
      StackEffect.Tx.ask stack tick frame = ok asked ∧
      lm.takes.LayerInst.resolving_v6 asked.link frame = ok (token, asked.link) ∧
      (match (generalizing := false) token with
        | none => ok offered
        | some resolution => (udpLayer Udp).waiting_for_v6 offered resolution) = ok marked ∧
      (udpLayer Udp).deferred marked tick = ok after ∧
      next = lookupWaitState asked .First := by
  cases waits with
  | @waits asked _ token marked synced _ asks read recorded sync wrote =>
    obtain ⟨answer, resolving, _⟩ := LinkLayerTop.resolving_v6_answers asked.link frame
    obtain ⟨sameToken, sameLink⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans resolving))
    subst answer
    subst sameLink
    have sameAsked : ({ asked with link := asked.link } : stackOn! lm im) = asked := by cases asked; rfl
    rw [sameAsked] at sync
    have cache : synced = { asked with
        link_due := if asked.link.due < asked.link.arp_due then asked.link.due else asked.link.arp_due } := by
      rw [StackEffect.sync_link_due_eq] at sync
      by_cases earlier : asked.link.due < asked.link.arp_due <;>
        simp only [earlier, ↓reduceIte] at sync ⊢ <;> exact (Library.ok_inj sync).symm
    subst cache
    exact ⟨asked, token, marked, asks, read, recorded, wrote, rfl⟩

private theorem udp_prepare_ip_retry_network_write
    {before after : stackOn! lm im} {host updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    (run : tx.Stack.prepare_udp_ip lm.mem im.mem Udp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  cases StackEffect.Tx.PrepareUdpIp.of_run run with
  | later _ _ asked => exact .ipWant _ rfl asked
  | never => exact .unchanged rfl rfl

private theorem udp_prepare_eth_retry_network_write
    {before after : stackOn! lm im} {host updated : fictionet_layer_udp.Udp UM U P Rows Addr}
    (run : tx.Stack.prepare_udp_eth lm.mem im.mem Udp before host = ok (.Retry, after, updated)) :
    TransportRetryNetworkWrite before after := by
  cases StackEffect.Tx.PrepareUdpEth.of_run run with
  | later _ _ asked => exact .ipWant _ rfl asked
  | never => exact .unchanged rfl rfl
  | refused _ header hop =>
    exact .unchanged (LinkLayerTop.send_to_prepared hop).1 (udp_ip_header_keeps_state header)
  | unresolved _ header hop waits =>
    obtain rfl := udp_ip_header_keeps_state header
    obtain ⟨rfl, _⟩ := LinkLayerTop.send_to_prepared hop
    obtain ⟨_, _, _, asks, _, _, _, rfl⟩ := udp_unresolved_ethernet_receipt waits
    rcases StackEffect.Tx.ask_ran asks with ⟨_, want, rfl⟩ | rfl
    · exact .linkWant _ rfl want
    · exact .unchanged rfl rfl

/-- Classify the Link and IP writes in an actual UDP retry, before the
following native lower step executes its prepare. -/
theorem udp_step_retry_network_write
    {isIp : Bool} {before after : State}
    (run : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp before.ifaceState now
      before.dev before.sockets = ok (.Retry, after.toTuple)) :
    TransportRetryNetworkWrite before.ifaceState.stack after.ifaceState.stack := by
  unfold iface.egress.InterfaceOf.udp_step at run
  cases isIp with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨action, stack, host⟩, prepared, run⟩ := Library.bind_ok_inv run
    cases action with
    | None => cases (Library.ok_pair_inj run).1
    | Retry =>
      have same := congrArg (fun p => p.2.1.stack) (Library.ok_inj run)
      exact same ▸ udp_prepare_ip_retry_network_write prepared
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> cases (Library.ok_pair_inj run).1
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
      cases StackEffect.Iface.TurnBackUdp.of_run turned
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨action, stack, host⟩, prepared, run⟩ := Library.bind_ok_inv run
    cases action with
    | None => cases (Library.ok_pair_inj run).1
    | Retry =>
      have same := congrArg (fun p => p.2.1.stack) (Library.ok_inj run)
      exact same ▸ udp_prepare_eth_retry_network_write prepared
    | Emit plan =>
      obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> cases (Library.ok_pair_inj run).1
    | Local plan =>
      obtain ⟨⟨_, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
      cases StackEffect.Iface.TurnBackUdp.of_run turned

end StackGlue.Poll
