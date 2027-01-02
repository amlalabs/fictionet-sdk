import IpLayer.Lemmas.AskRoom
import IpLayer.Lemmas.Queue.Octets
import IpLayer.Lemmas.V6.Icmp.EchoWhole6
import IpLayer.Lemmas.V6.Icmp.V6AsksEcho

/-! # An ICMPv6 message on a host between two calls

`RoutedInv.deliver_icmp6` for one in a whole packet, `RoutedInv.echo_whole6` for one in a packet put together from fragments. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The octets of the reply to the message at `offset`, with the IPv6 header. -/
theorem _root_.IpLayerV6.Placed6.reply {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    (message : Placed6 p header offset) :
    ∃ reply : Usize, v6.HEADER + core.num.Usize.saturating_sub header.end offset = ok reply ∧
      reply.val = 40 + (limit6 (wire p.val) - offset.val) := by
  have octets : (core.num.Usize.saturating_sub header.end offset).val = header.end.val - offset.val :=
    Library.usize_saturating_sub_val _ _
  obtain ⟨reply, add, sum⟩ := ok_of_spec (Usize.add_spec (x := v6.HEADER) (y := core.num.Usize.saturating_sub header.end offset)
    (by rw [v6_header_eq, octets]; have := message.after; have := message.fits; scalar_tac))
  exact ⟨reply, add, by rw [sum, octets, v6_header_eq, message.limit]; rfl⟩

/-- `v6::deliver` of the message at `offset` asks for room for the reply, `reply` octets, when it is an Echo Request (`asks`) that is
not too long to answer. Then the clock goes on, and `v6::icmp` reads the message. -/
theorem RoutedInv.deliver_icmp6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (link : fictionet_interface_packets.LinkCast) {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    (message : Placed6 p header offset) (upper : header.tail = .Upper 58#u8 offset) {asks : Bool}
    (asked : v6.asks_echo header offset p = ok asks) :
    ∃ reply : Usize, reply.val = 40 + (limit6 (wire p.val) - offset.val) ∧
      v6.deliver mem s.host now header link false p =
        let reads := fun host => do
          let (now1, host1) ← Host.tick mem host now
          v6.icmp mem host1 now1 false p
        if asks = true ∧ reply.val ≤ min s.reasm.data_max.val 65535 + 40 then do
          let (room, host1) ← Host.room_for_answer mem s.host now reply
          if room then reads host1 else ok (.Done, host1)
        else reads s.host := by
  obtain ⟨_, holds, -⟩ := inv.owed
  obtain ⟨most, longest, is⟩ := inv.longest_spec
  obtain ⟨reply, add, sum⟩ := message.reply
  have short : ¬ header.end > UScalar.cast .Usize core.num.U32.MAX := by
    have last : core.num.U32.MAX.val = U32.max := by simp [U32.max, U32.numBits]; rfl
    rw [gt_iff_lt, UScalar.lt_equiv, U32.cast_Usize_val_eq, last]
    exact Nat.not_lt.mpr message.bound
  refine ⟨reply, sum, ?_⟩
  rw [v6_deliver_icmp mem s.host now link upper short asked add longest (has_room_spec holds _ _)]
  simp only [UScalar.le_equiv, is]

/-- `v6::echo_whole` of the message `read` at `offset`: an Echo Request that is not too long to answer asks for room for the reply,
`reply` octets, a Packet Too Big can lower an estimate, and any other message leaves nothing. -/
theorem RoutedInv.echo_whole6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64) {p : Slice U8}
    {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize} (message : Placed6 p header offset)
    {read : Option fictionet_proto_ip.icmp.Message} (reads : v6.message_of header offset p = ok read) :
    ∃ reply : Usize, reply.val = 40 + (limit6 (wire p.val) - offset.val) ∧
      v6.echo_whole mem s.host now header offset p =
        match read with
        | some (.V6EchoRequest _ request) =>
          if reply.val > min s.reasm.data_max.val 65535 + 40 then v6.echo mem s.host header offset request p
          else do
            let (room, host1) ← Host.room_for_answer mem s.host now reply
            if room then v6.echo mem host1 header offset request p else ok host1
        | some (.V6PacketTooBig mtu) =>
          do let i ← lift (UScalar.cast .Usize mtu)
             if i >= v6.MTU_MIN then v6.echo_path mem s.host now header offset p mtu else ok s.host
        | _ => ok s.host := by
  obtain ⟨most, longest, is⟩ := inv.longest_spec
  obtain ⟨reply, add, sum⟩ := message.reply
  refine ⟨reply, sum, ?_⟩
  rw [v6_echo_whole_reads mem s.host now reads add longest]
  simp only [gt_iff_lt, UScalar.lt_equiv, is]
  cases read with
  | none => rfl
  | some message => cases message <;> rfl

end IpLayerTop
