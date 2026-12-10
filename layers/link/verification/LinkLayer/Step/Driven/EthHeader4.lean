import LinkLayer.Effect.EtherType
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.Driven.EtherTypes
import LinkLayer.Lemmas.StationSend
import LinkLayer.Step.Driven.SendTo

/-! # The IPv4 Ethernet header the fused stack writes by hand (bridge L3)

`Stack::emit_tcp_eth` writes the Ethernet header of a TCP segment to an
IPv4 hop itself: the destination `send_to` answered, the link's address,
and type 0800, in the first 14 octets. That is what the link's
`wrap_resolved` writes for an IPv4 hop, and it changes no link state:

* `wrap_resolved_v4`: the 14 octets and the rest of the buffer as it was,
  the link unchanged;
* `wrap_after_send_to_v4`: the link's `wrap`, on the link before
  `send_to`, writes them and leaves the link `send_to` left. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkDriven

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- **L3.** For an IPv4 hop on Ethernet, `wrap_resolved` writes the
destination, the link's address and type 0800 in the first 14 octets,
leaves the rest of the buffer, and changes nothing in the link. -/
theorem wrap_resolved_v4 (s : Link M A N O N6 R6 D6 Ow OU) (eth : s.medium = .Ethernet) (now : U64)
    {rq : fictionet_interface_packets.Frame U32} {a : Std.Array U8 4#usize} (hop : rq.next_hop = .V4 a)
    (dst : Std.Array U8 6#usize) (out : Slice U8) (room : 14 ≤ out.length) :
    ∃ out', Link.wrap_resolved mem s now rq dst out = ok (s, out') ∧
      out'.val = dst.val ++ s.address.val ++ [8#u8, 0#u8] ++ out.val.drop 14 ∧
      out'.length = out.length := by
  obtain ⟨out', write, written⟩ :=
    LinkStationSend.ok_of_spec (LinkStationSend.write_header_spec out dst s.address IPV4 room)
  have kind : ether_type rq.next_hop = ok IPV4 := by
    rw [LinkEffect.ether_type_eq, hop]
    rfl
  refine ⟨out', LinkEffect.wrap_resolved_of_run mem (.v4 eth hop kind write), ?_, ?_⟩
  · rw [written, ipv4_type_octets]
  · have hd : dst.val.length = 6 := dst.property
    have ha : s.address.val.length = 6 := s.address.property
    simp only [Slice.length] at room ⊢
    rw [written, ipv4_type_octets]
    simp only [List.length_append, List.length_drop, hd, ha, List.length_cons, List.length_nil]
    omega

/-- **L3, through `send_to`.** After `send_to` answered `Now mac` for an
IPv4 hop on Ethernet, the link's `wrap` on the link before it writes `mac`,
the link's address and type 0800, and leaves the link `send_to` left. -/
theorem wrap_after_send_to_v4 {s s' : Link M A N O N6 R6 D6 Ow OU} (eth : s.medium = .Ethernet)
    {rq : fictionet_interface_packets.Frame U32} {a : Std.Array U8 4#usize} (hop : rq.next_hop = .V4 a)
    {mac : Std.Array U8 6#usize} (sent : Link.send_to mem s rq = ok (.Now mac, s')) (now : U64)
    (out : Slice U8) (room : 14 ≤ out.length) :
    ∃ out', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now rq out =
        ok (s', out') ∧
      out'.val = mac.val ++ s'.address.val ++ [8#u8, 0#u8] ++ out.val.drop 14 ∧
      out'.length = out.length := by
  have eth' : s'.medium = .Ethernet := by
    obtain ⟨o, -, -, ethC, -⟩ := (send_to_header mem s rq _).mp sent
    cases (LinkEffect.destination_for_send_effect mem s rq.next_hop _).mp (ethC eth) with
    | kept => exact eth
    | remembered _ _ remember =>
      rw [LinkEffect.RememberNeighbourRun.frame mem
        ((LinkEffect.remember_neighbour_effect mem _ _ _).mp remember)]
      exact eth
  rw [send_to_wrap mem sent]
  exact wrap_resolved_v4 mem s' eth' now hop mac out room

end LinkDriven
