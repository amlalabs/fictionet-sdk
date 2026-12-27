import UdpLayer.Lemmas.Rfc.ReceiveQueue
import DatagramsInterface.Effect.DatagramAddresses
import DatagramsInterface.Effect.DatagramDatagram
import DatagramsInterface.Lemmas.Read

/-! # IP's record, read where it lies

`Datagram<()>::ends_in` and `bytes_in` (`crates/interfaces/datagrams`) on an IPv4
packet: the header's addresses and the transport's octets. The examples of
`LayerUdpAcceptance.lean` use them to meet `take_rfc`'s hypotheses on a concrete
packet. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

theorem index_ok (p : Slice U8) (j : Usize) (h : j.val < p.length) :
    Slice.index_usize p j = ok (p.val[j.val]'h) := by
  obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec p j h)
  rw [hv, hvv]

theorem add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.add_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

/-- `addresses` of IP's record `dg` on the IPv4 packet `p`: the source `a`
and destination `b` its header holds at octets 12 and 16. -/
structure V4Addresses (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (p : Slice U8)
    (a b : Std.Array U8 4#usize) : Prop where
  /-- The call. -/
  call : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (.V4 a, .V4 b)
  /-- The source is octets 12 to 15. -/
  src : a.val = (p.val.drop 12).take 4
  /-- The destination is octets 16 to 19. -/
  dst : b.val = (p.val.drop 16).take 4

theorem addresses_v4 (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (p : Slice U8)
    {source destination : U32} (endpoints : dg.endpoints = .V4 source destination)
    (source_matches : (core.num.U32.to_be_bytes source).val = (p.val.drop 12).take 4)
    (destination_matches : (core.num.U32.to_be_bytes destination).val = (p.val.drop 16).take 4) :
    ∃ a b, V4Addresses dg p a b := by
  refine ⟨_, _, { call := ?_, src := source_matches, dst := destination_matches }⟩
  exact DatagramsEffect.datagram_addresses_of_run (.v4 endpoints)

theorem datagram_spec (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (p : Slice U8)
    (hp : dg.packet = p)
    (h1 : dg.start.val ≤ dg.end.val) (h2 : dg.end.val ≤ p.length) :
    ∃ s, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok s ∧
      s.val = p.val.slice dg.start.val dg.end.val := by
  have c1 : (UScalar.cast .Usize dg.start).val = dg.start.val := U32.cast_Usize_val_eq _
  have c2 : (UScalar.cast .Usize dg.end).val = dg.end.val := U32.cast_Usize_val_eq _
  refine ⟨DatagramsEffect.withinSlice dg.packet (UScalar.cast .Usize dg.start)
      (UScalar.cast .Usize dg.end), DatagramsEffect.datagram_datagram_eq dg, ?_⟩
  rw [DatagramsInterface.withinSlice_val, hp, c1, c2, ite_eq_left ⟨h1, h2⟩]

end UdpLayerRfc
