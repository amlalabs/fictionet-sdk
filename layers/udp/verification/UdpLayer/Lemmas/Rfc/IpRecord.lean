import UdpLayer.Lemmas.Rfc.ReceiveQueue
import DatagramsInterface.Effect.DatagramAddresses
import DatagramsInterface.Effect.DatagramDatagram
import DatagramsInterface.Lemmas.Read

/-! # IP's record, read where it lies

`Datagram<()>::ends_in` and `bytes_in` (`interfaces/datagrams`) on an IPv4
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
    (hp : dg.packet = p)
    (h20 : 20 ≤ p.length) (hv : ∀ x, p.val[0]? = some x → x.val / 16 ≠ 6) :
    ∃ a b, V4Addresses dg p a b := by
  have h0' : 0 < p.val.length := by simp only [Slice.length] at h20; omega
  have hhead : p.val.headD 0#u8 = p.val[0]'h0' := by
    have h : ∀ (l : List U8) (hl : 0 < l.length), l.headD 0#u8 = l[0]'hl := by
      intro l hl
      cases l with
      | nil => simp at hl
      | cons _ _ => rfl
    exact h p.val h0'
  have hnv6 : DatagramsEffect.datagramIsIpv6 dg = false := by
    unfold DatagramsEffect.datagramIsIpv6
    rw [hp, hhead, decide_eq_false_iff_not]
    exact hv _ (List.getElem?_eq_getElem h0')
  have hflag : fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header dg = ok false := by
    rw [DatagramsEffect.datagram_has_ipv6_header_eq, hnv6]
  have h12 : (12#usize : Usize).val = 12 := rfl
  have h16 : (16#usize : Usize).val = 16 := rfl
  obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.four_run_val p 12#usize (by scalar_tac)
  obtain ⟨b, hb_run, hbv⟩ := DatagramsInterface.four_run_val p 16#usize (by scalar_tac)
  have hle12 : (12#usize : Usize).val + 4 ≤ p.length := by rw [h12]; omega
  have hle16 : (16#usize : Usize).val + 4 ≤ p.length := by rw [h16]; omega
  rw [ite_eq_left hle12, h12] at hav
  rw [ite_eq_left hle16, h16] at hbv
  refine ⟨a, b, { call := ?_, src := hav, dst := hbv }⟩
  exact DatagramsEffect.datagram_addresses_of_run
    (.v4 hflag (by rw [hp]; exact ha_run) (by rw [hp]; exact hb_run))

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
