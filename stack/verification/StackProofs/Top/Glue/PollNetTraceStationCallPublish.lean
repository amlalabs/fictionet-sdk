import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedWrites
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerEthernetFrame
import Batteries.Tactic.OpenPrivate

/-! # The native branch that writes a frame, and its source

A frame is told by the branch of the native call that wrote it, and not by its octets:
it may be equal to what the buffer held before. Each branch writes the station address
set then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkEffect LinkLayerState StackGlue.Poll.StationKeeps
open private write_nd_ready_head write_arp_head from StackProofs.Top.Glue.PollPublicLinkStationAddressReachedWrites

set_option autoImplicit false

namespace StackGlue.Poll

local notation "native_emit" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem
local notation "native_wrap" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem

/-- One frame a call of the Link wrote, with the branch that wrote it. -/
inductive StationPublish (link : ArrayLink) : ArrayLink → Slice U8 → Prop where
  /-- `emit`, with a reply or an advertisement owed. -/
  | owed {now : U64} {before octets : Slice U8} {after : ArrayLink} (owes : link.owed_len ≠ 0#usize)
      (ran : native_emit link now before = ok (after, octets)) : StationPublish link after octets
  /-- `emit`, with nothing owed and a Neighbor Discovery message ready. -/
  | discovery {now : U64} {before octets : Slice U8} {after : ArrayLink}
      (wrote : discovery.Link.write_nd_ready Mem (advancedLink link now) (advancedLink link now).now before =
        ok (true, after, octets)) : StationPublish link after octets
  /-- `emit`, with an ARP request to send. -/
  | request {now : U64} {before octets : Slice U8} {after : ArrayLink} {place count : Usize}
      (next : Link.wanted Mem (advancedLink link now) (advancedLink link now).now = ok place)
      (rows : Link.neighbours_len Mem (advancedLink link now) = ok count) (asks : place ≠ count)
      (ran : Link.write_request Mem (advancedLink link now) before = ok (after, octets)) :
      StationPublish link after octets
  /-- The header before an IP packet, to a neighbour the Link found. -/
  | wrap {now : U64} {request : fictionet_interface_packets.Frame U32} {neighbour : Std.Array U8 6#usize}
      {before octets : Slice U8} {found after : ArrayLink} (ethernet : found.medium = .Ethernet)
      (same : found.address = link.address)
      (ran : Link.wrap_resolved Mem found now request neighbour before = ok (after, octets)) :
      StationPublish link after octets

theorem StationPublish.source {link after : ArrayLink} {octets : Slice U8} (wrote : StationPublish link after octets) :
    frameSource octets = link.address.val := by
  cases wrote with
  | owed owes ran => exact emit_owed_station owes ran
  | discovery wrote =>
    rcases write_nd_ready_head wrote with ⟨_, source⟩ | ⟨no, _⟩
    · exact source
    · cases no
  | request next rows asks ran =>
    unfold Link.write_request at ran
    rw [next, Std.bind_ok, rows, Std.bind_ok, ite_eq_right asks] at ran
    iterate 7 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, arp, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← (Library.ok_pair_inj ran).2]
    exact write_arp_head arp
  | wrap ethernet same ran => rw [wrap_resolved_station ethernet ran, same]

/-- `emit` writes by one of these branches, or there is nothing to send: nothing owed, no message
ready and no request due. Then the buffer is as it was. -/
theorem emit_publishes {link after : ArrayLink} {now : U64} {before octets : Slice U8}
    (ran : native_emit link now before = ok (after, octets)) :
    StationPublish link after octets ∨
      (octets = before ∧ link.owed_len = 0#usize ∧
        discovery.Link.write_nd_ready Mem (advancedLink link now) (advancedLink link now).now before =
          ok (false, advancedLink link now, before) ∧
        ∃ place, Link.wanted Mem (advancedLink link now) (advancedLink link now).now = ok place ∧
          Link.neighbours_len Mem (advancedLink link now) = ok place) := by
  by_cases owes : link.owed_len = 0#usize
  swap
  · exact .inl (.owed owes ran)
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at ran
  rw [advance_eq, Std.bind_ok, ite_eq_left (show (advancedLink link now).owed_len = 0#usize from owes)] at ran
  obtain ⟨⟨wrote, mid, out1⟩, ready, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  rcases write_nd_ready_head ready with ⟨rfl, _⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl (.discovery ready)
  · simp only [Bool.false_eq_true, ↓reduceIte] at ran
    have again := ran
    unfold Link.write_request at again
    obtain ⟨place, next, again⟩ := Library.bind_ok_inv again
    obtain ⟨count, rows, again⟩ := Library.bind_ok_inv again
    by_cases asks : place = count
    · rw [ite_eq_left asks] at again
      exact .inr ⟨(Library.ok_pair_inj again).2.symm, owes, ready, place, next, asks ▸ rows⟩
    · exact .inl (.request next rows asks ran)

/-- On Ethernet `wrap` writes the header, or the Link has no neighbour for the hop. -/
theorem wrap_publishes {link after : ArrayLink} {now : U64} {request : fictionet_interface_packets.Frame U32}
    {before octets : Slice U8} (ethernet : link.medium = .Ethernet)
    (ran : native_wrap link now request before = ok (after, octets)) :
    StationPublish link after octets ∨
      (octets = before ∧ Link.destination_for_send Mem link request.next_hop = ok (none, after)) := by
  have same : { link with medium := .Ethernet } = link := by rw [← ethernet]
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at ran
  simp only [ethernet, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same] at ran
  obtain ⟨⟨found, mid⟩, asked, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases found with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inr ⟨rfl, asked⟩
  | some neighbour =>
    have medium : mid.medium = .Ethernet := by
      cases (destination_for_send_effect Mem _ _ _).mp asked with
      | kept => exact ethernet
      | remembered _ _ remember => rw [((remember_neighbour_effect Mem _ _ _).mp remember).frame]; exact ethernet
    exact .inl (.wrap medium (destination_for_send_later asked).address ran)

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
  unfold tx.Stack.prepare_tcp_eth at ran
  obtain ⟨⟨unit, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases unit with
  | none => simp at ran
  | some asks =>
    obtain ⟨sending, _, ran⟩ := Library.bind_ok_inv ran
    cases sending with
    | Later =>
      iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      simp at ran
    | Never _ =>
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      simp at ran
    | Now hdr =>
      obtain ⟨⟨went, link⟩, asked, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      cases went with
      | Later =>
        obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp at ran
      | Never _ =>
        iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        simp at ran
      | Now _ =>
        obtain ⟨hdrLen, first, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨total, second, ran⟩ := Library.bind_ok_inv ran
        have one := (UScalar.add_equiv HEADER hdr.len)
        rw [first] at one
        have two := UScalar.add_equiv hdrLen asks.len
        rw [second] at two
        have head : HEADER.val = 14 := by simp [HEADER]
        have keeps : link.address = stack.link.address ∧ link.medium = stack.link.medium := by
          have again := asked
          unfold Link.send_to at again
          obtain ⟨⟨planned, next⟩, prepared, _⟩ := Library.bind_ok_inv again
          cases (Library.ok_pair_inj ((send_to_header Mem _ _ planned next prepared).1.symm.trans asked)).2
          rcases prepare_header_frame Mem _ _ _ planned prepared with rfl | ⟨slot, remember⟩
          · exact ⟨rfl, rfl⟩
          · rw [remember.frame]; exact ⟨rfl, rfl⟩
        have h1 := one.2.1
        have h2 := two.2.1
        split at ran
        · rename_i short
          obtain ⟨same, rfl, _⟩ := (by simpa using ran :
            _ = plan ∧ _ = after ∧ _ = tcp')
          subst same
          refine ⟨⟨by dsimp only; omega, by dsimp only; omega, Nat.le_of_lt short⟩, keeps⟩
        · obtain ⟨same, rfl, _⟩ := (by simpa using ran :
            _ = plan ∧ _ = after ∧ _ = tcp')
          subst same
          exact ⟨⟨by dsimp only; omega, by dsimp only; omega, Nat.le_refl _⟩, keeps⟩

/-- The stack's own writer of a TCP frame, with such a plan and the room it asks for, writes it. -/
theorem emit_tcp_eth_source {M B G C O : Type} {memory : fictionet_layer_tcp.memory.Memory M B G C O}
    {stack after : Stack R MB} {tcp tcp' : fictionet_layer_tcp.Tcp M B G C O} {plan : tx.EthPlan}
    {buffer octets : Slice U8} (ethernet : stack.link.medium = .Ethernet) (fits : EthPlanFits plan)
    (room : plan.frame_len.val ≤ buffer.length)
    (ran : tx.Stack.emit_tcp_eth memory stack tcp plan buffer = ok (after, tcp', octets)) :
    frameSource octets = stack.link.address.val := by
  obtain ⟨w, written⟩ := emit_tcp_eth_written ethernet fits.header fits.packet fits.frame room ran
  rw [← wrap_resolved_station ethernet written.link]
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
  unfold iface.egress.InterfaceOf.send_tcp_eth at ran
  obtain ⟨⟨given_, back⟩, lent, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  cases given_ with
  | none => simp at ran
  | some buffer =>
    obtain ⟨⟨stack1, host, octets⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨sent, gave, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl, rfl⟩ := (by simpa using ran : stack1 = after ∧ _ = next ∧ sent = dev')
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

#print axioms StationPublish.source
#print axioms emit_publishes
#print axioms wrap_publishes
#print axioms prepare_tcp_eth_plan
#print axioms emit_tcp_eth_source
#print axioms send_tcp_eth_source

end StackGlue.Poll
