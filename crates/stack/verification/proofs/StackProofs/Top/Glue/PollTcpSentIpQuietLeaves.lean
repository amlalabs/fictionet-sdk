import IpLayer.Top.HostWrap
import StackProofs.Top.Glue.PollTcpSentOperationLeaves
import StackProofs.Top.Glue.PollTcpSentIpWrapFields

/-! Unconditional same-tick IP quiet-prepare transfer across native TCP `.Sent`
steps (`InterfaceOf.tcp_step`) on both bare-IP and Ethernet media.

Imports `PollTcpSentIpPrepareNone` (and transitively `PollTcpSentIpWrapFields`),
so downstream assembly only needs `import StackProofs.Top.Glue.PollTcpSentIpQuietLeaves`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-! ## Section 4: Native TCP `.Sent` / `.Full` IP transition and quiet transfer -/

/-- A step of TCP that sent kept its segment inside the host, or left the clock of the stack, and IP as it was or after
one `wrap`. -/
theorem tcp_step_sent_ip_step
    {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set =
      ok (.Sent, s', dev', set')) :
    StackEffect.Iface.TcpStayed tcp udp s set .Sent s' set' ∧ dev' = dev ∨
    s'.stack.last_now = s.stack.last_now ∧
    (s'.stack.ip = s.stack.ip ∨
      ∃ req buf buf', (ipLayer im).wrap s.stack.ip s.stack.last_now req buf = ok (s'.stack.ip, buf')) := by
  cases isIp with
  | true =>
    obtain stayed | ⟨_, _, _, _, _, _, _, _, _, _, _, emitted, _⟩ := tcp_ip_step_sent_operations driver tcp udp step
    · exact .inl stayed
    refine .inr ?_
    generalize s'.stack = out at emitted ⊢
    unfold tx.Stack.emit_tcp_ip at emitted
    dsimp only at emitted
    split at emitted
    · obtain ⟨⟨_, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
      simp only [uncurry_apply_pair] at emitted
      split at emitted
      · iterate 2 obtain ⟨⟨_, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
        obtain ⟨⟨input, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
        obtain ⟨⟨_, written⟩, wraps, emitted⟩ := Library.bind_ok_inv emitted
        cases (Library.ok_pair_inj emitted).1
        exact ⟨rfl, .inr ⟨_, input, written, IpLayerTop.wrap_of_bare wraps⟩⟩
      · cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, .inl rfl⟩
    · cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, .inl rfl⟩
  | false =>
    obtain stayed | ⟨_, header, _, _, _, total, _, _, _, _, _, _, _, _, _, _, emitted, _⟩ :=
      tcp_eth_step_sent_operations driver tcp udp step
    · exact .inl stayed
    refine .inr ?_
    generalize s'.stack = out at emitted ⊢
    generalize (if total < fictionet_layer_link.MIN_FRAME then fictionet_layer_link.MIN_FRAME else total) = long
      at emitted
    unfold tx.Stack.emit_tcp_eth at emitted
    dsimp only at emitted
    split at emitted
    · iterate 3 obtain ⟨⟨_, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
      obtain ⟨⟨input, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
      obtain ⟨⟨ip, written⟩, wraps, emitted⟩ := Library.bind_ok_inv emitted
      obtain ⟨⟨linked, _⟩, link, emitted⟩ := Library.bind_ok_inv emitted
      simp only [uncurry_apply_pair] at emitted link
      have kept : linked.ip = { s.stack.ip with host := ip } ∧ linked.last_now = s.stack.last_now := by
        cases hop : header.requested.next_hop with
        | V4 _ =>
          simp only [hop] at link
          obtain ⟨⟨_, _⟩, _, link⟩ := Library.bind_ok_inv link
          iterate 2 obtain ⟨_, _, link⟩ := Library.bind_ok_inv link
          obtain ⟨⟨_, _⟩, _, link⟩ := Library.bind_ok_inv link
          iterate 2 obtain ⟨_, _, link⟩ := Library.bind_ok_inv link
          obtain ⟨⟨_, _⟩, _, link⟩ := Library.bind_ok_inv link
          iterate 2 obtain ⟨_, _, link⟩ := Library.bind_ok_inv link
          cases (Library.ok_pair_inj link).1
          exact ⟨rfl, rfl⟩
        | V6 _ =>
          simp only [hop] at link
          iterate 2 obtain ⟨⟨_, _⟩, _, link⟩ := Library.bind_ok_inv link
          obtain ⟨_, sync, link⟩ := Library.bind_ok_inv link
          cases (Library.ok_pair_inj link).1
          rw [StackEffect.sync_link_due_run] at sync
          cases Library.ok_inj sync
          exact ⟨rfl, rfl⟩
      have ended : out.ip = linked.ip ∧ out.last_now = linked.last_now := by
        split at emitted
        · obtain ⟨⟨_, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
          obtain ⟨_, _, emitted⟩ := Library.bind_ok_inv emitted
          cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, rfl⟩
        · cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, rfl⟩
      exact ⟨ended.2.trans kept.2, .inr ⟨_, input, written, by rw [ended.1, kept.1]; exact IpLayerTop.wrap_of_bare wraps⟩⟩
    · cases (Library.ok_pair_inj emitted).1; exact ⟨rfl, .inl rfl⟩

end StackGlue.Poll
