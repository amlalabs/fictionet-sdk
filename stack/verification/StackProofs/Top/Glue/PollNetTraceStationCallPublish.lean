import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedOctets
import LinkLayer.Top.Written
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerEthernetFrame
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.SendTcpEth

/-! # The source of a TCP frame the stack writes itself -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The plan has room for the Ethernet header, and the frame for the packet. -/
structure EthPlanFits (plan : tx.EthPlan) : Prop where
  header : 14 ≤ plan.hdr_len.val
  packet : plan.hdr_len.val ≤ plan.total.val
  frame : plan.total.val ≤ plan.frame_len.val

/-- Every plan the stack makes for a TCP frame fits. Making it leaves the station address. -/
theorem prepare_tcp_eth_plan {M B G C O : Type} {memory : fictionet_layer_tcp.memory.Memory M B G C O}
    {stack after : Stack R MB} {tcp tcp' : fictionet_layer_tcp.Tcp M B G C O} {plan : tx.EthPlan}
    (ran : tx.Stack.prepare_tcp_eth memory stack tcp = ok (.Emit plan, after, tcp')) :
    EthPlanFits plan ∧ after.link.address = stack.link.address ∧ after.link.medium = stack.link.medium := by
  cases StackEffect.Tx.PrepareTcpEth.of_run ran with
  | @emit _ asks hdr _ link hdrLen total _ _ asked first second =>
    have one := UScalar.add_equiv HEADER hdr.len
    rw [first] at one
    have two := UScalar.add_equiv hdrLen asks.len
    rw [second] at two
    have head : HEADER.val = 14 := by simp [HEADER]
    have keeps : link.address = stack.link.address ∧ link.medium = stack.link.medium :=
      have later := LinkLayerTop.StationLater.send_to asked
      ⟨later.address, later.medium⟩
    have h1 := one.2.1
    have h2 := two.2.1
    refine ⟨⟨by dsimp only; omega, by dsimp only; omega, ?_⟩, keeps⟩
    dsimp only
    split
    · rename_i short; exact Nat.le_of_lt short
    · exact Nat.le_refl _

/-- The stack's own writer of a TCP frame, with such a plan and the room it asks for, writes it. -/
theorem emit_tcp_eth_source {M B G C O : Type} {memory : fictionet_layer_tcp.memory.Memory M B G C O}
    {stack after : Stack R MB} {tcp tcp' : fictionet_layer_tcp.Tcp M B G C O} {plan : tx.EthPlan}
    {buffer octets : Slice U8} (ethernet : stack.link.medium = .Ethernet) (fits : EthPlanFits plan)
    (room : plan.frame_len.val ≤ buffer.length)
    (ran : tx.Stack.emit_tcp_eth memory stack tcp plan buffer = ok (after, tcp', octets)) :
    frameSource octets = stack.link.address.val := by
  obtain ⟨w, written⟩ := emit_tcp_eth_written ethernet fits.header fits.packet fits.frame room ran
  rw [← (LinkLayerTop.Written.resolved_ethernet ethernet written.link).2]
  have long : 14 ≤ w.linkWire.val.length := by
    have := written.linkLength; have := fits.header; have := fits.packet
    change w.linkWire.val.length = _ at *
    omega
  apply StationOctets.source_of_take
  rw [written.out, List.append_assoc, List.take_append_of_le_length long]

/-- The driver's send of that frame: if it answers true, the device was given these octets. -/
theorem send_tcp_eth_source {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {stack after : Stack R MB} {set next : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {plan : tx.EthPlan} {now : time.Instant} {dev dev' : D}
    (ethernet : stack.link.medium = .Ethernet) (fits : EthPlanFits plan)
    (ran : iface.egress.InterfaceOf.send_tcp_eth driver tcp udp stack set plan now dev =
      ok (true, after, next, dev')) :
    ∃ buffer octets : Slice U8, ∃ back, iface.egress.lent driver dev now plan.frame_len = ok (some buffer, back) ∧
      tx.Stack.emit_tcp_eth tcp.fictionet_layer_tcpmemoryMemoryInst stack set.tcp.host plan buffer =
        ok (after, next.tcp.host, octets) ∧
      driver.send (back (some octets)) = ok dev' ∧ frameSource octets = stack.link.address.val := by
  cases StackEffect.Tx.SendTcpEth.of_run ran with
  | @sent back buffer _ _ octets _ lent wrote gave =>
    have room : plan.frame_len.val ≤ buffer.length := by
      have asked := lent
      unfold iface.egress.lent at asked
      obtain ⟨⟨whole, _⟩, _, asked⟩ := Library.bind_ok_inv asked
      simp only [Std.uncurry_apply_pair] at asked
      cases whole with
      | none => simp at asked
      | some _ =>
        dsimp only at asked
        split at asked
        · rename_i enough
          have same := (Library.ok_pair_inj asked).1
          cases same
          exact enough
        · simp at asked
    exact ⟨buffer, octets, back, lent, wrote, gave, emit_tcp_eth_source ethernet fits room wrote⟩

#print axioms prepare_tcp_eth_plan
#print axioms emit_tcp_eth_source
#print axioms send_tcp_eth_source

end StackGlue.Poll
