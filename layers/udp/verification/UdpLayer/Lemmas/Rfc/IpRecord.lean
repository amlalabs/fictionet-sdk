import UdpLayer.Lemmas.Rfc.ReceiveQueue

/-! # IP's record, read where it lies

`Datagram<()>::ends_in` and `bytes_in` (`interfaces/datagrams`) on an IPv4
packet: the header's addresses and the transport's octets. The examples of
`LayerUdpAcceptance.lean` use them to meet `take_rfc`'s hypotheses on a concrete
packet. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

theorem octet_spec (p : Slice U8) (k : Usize) (h : k.val < p.length) :
    fictionet_interface_datagrams.octet p k = ok (p.val[k.val]'h) := by
  unfold fictionet_interface_datagrams.octet
  have hk : k < Slice.len p := by scalar_tac
  simp only [hk, ↓reduceIte]
  obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec p k h)
  rw [hv, hvv]

theorem index_ok (p : Slice U8) (j : Usize) (h : j.val < p.length) :
    Slice.index_usize p j = ok (p.val[j.val]'h) := by
  obtain ⟨v, hv, hvv⟩ := ok_of_spec' (Slice.index_usize_spec p j h)
  rw [hv, hvv]

theorem add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec' (Usize.add_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem four_spec (p : Slice U8) (k : Usize) (h : k.val + 4 ≤ p.length) :
    ∃ a, fictionet_interface_datagrams.four p k = ok a ∧ a.val = (p.val.drop k.val).take 4 := by
  have hp := p.property
  obtain ⟨i, hi, hiv⟩ := add_ok k 4#usize (by scalar_tac)
  obtain ⟨i3, hi3, hi3v⟩ := add_ok k 1#usize (by scalar_tac)
  obtain ⟨i5, hi5, hi5v⟩ := add_ok k 2#usize (by scalar_tac)
  obtain ⟨i7, hi7, hi7v⟩ := add_ok k 3#usize (by scalar_tac)
  have hn : ¬ (i > Slice.len p) := by
    have := slice_len_val p
    have : i.val ≤ (Slice.len p).val := by simp at hiv; omega
    scalar_tac
  have l0 : k.val < p.length := by omega
  have l1 : i3.val < p.length := by simp at hi3v; omega
  have l2 : i5.val < p.length := by simp at hi5v; omega
  have l3 : i7.val < p.length := by simp at hi7v; omega
  refine ⟨Std.Array.make 4#usize [p.val[k.val], p.val[i3.val], p.val[i5.val], p.val[i7.val]] (by simp),
    ?_, ?_⟩
  · have hn' : ¬ p.val.length < i.val := by simp at hiv; simp only [Slice.length] at h; omega
    unfold fictionet_interface_datagrams.four
    simp [hi, hn', index_ok p k l0, hi3, index_ok p i3 l1, hi5, index_ok p i5 l2, hi7,
      index_ok p i7 l3]
  · simp only [Std.Array.make]
    simp at hi3v hi5v hi7v
    have e : ∀ (l : List U8) (n : Nat) (h : n + 4 ≤ l.length),
        (l.drop n).take 4 = [l[n], l[n+1], l[n+2], l[n+3]] := by
      intro l n h
      apply List.ext_getElem
      · simp; omega
      · intro j h1 h2
        simp only [List.length_cons, List.length_nil] at h2
        simp only [List.getElem_take, List.getElem_drop]
        rcases j with _ | _ | _ | _ | j
        · rfl
        · rfl
        · rfl
        · rfl
        · omega
    rw [e _ _ h]
    simp [hi3v, hi5v, hi7v]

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
  have z : (0#usize).val = 0 := rfl
  have h0 : (0#usize).val < p.length := by omega
  have h0' : 0 < p.val.length := by simp only [Slice.length] at h20; omega
  obtain ⟨s, hs, hsv, -⟩ := ok_of_spec' (U8.ShiftRight_IScalar_spec (p.val[0]'h0') 4#i32
    (by decide) (by decide))
  have hn6 : s ≠ 6#u8 := by
    intro e
    have := congrArg UScalar.val e
    rw [hsv, show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at this
    exact hv _ (List.getElem?_eq_getElem h0') this
  obtain ⟨a, ha, hav⟩ := four_spec p 12#usize (by
    have : (12#usize).val = 12 := rfl; simp only [Slice.length] at h20 ⊢; omega)
  obtain ⟨b, hb, hbv⟩ := four_spec p 16#usize (by
    have : (16#usize).val = 16 := rfl; simp only [Slice.length] at h20 ⊢; omega)
  refine ⟨a, b, { call := ?_, src := hav, dst := hbv }⟩
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
    fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header
  rw [hp, octet_spec p 0#usize h0]
  simp [z, hs, bind_ok, hn6, ha, hb]

theorem datagram_spec (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (p : Slice U8)
    (hp : dg.packet = p)
    (h1 : dg.start.val ≤ dg.end.val) (h2 : dg.end.val ≤ p.length) :
    ∃ s, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok s ∧
      s.val = p.val.slice dg.start.val dg.end.val := by
  have c1 : (UScalar.cast .Usize dg.start).val = dg.start.val := U32.cast_Usize_val_eq _
  have c2 : (UScalar.cast .Usize dg.end).val = dg.end.val := U32.cast_Usize_val_eq _
  obtain ⟨t, ht, htv, -⟩ := ok_of_spec' (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := UScalar.cast .Usize dg.start, «end» := UScalar.cast .Usize dg.end } :
      core.ops.range.Range Usize) p (by show (UScalar.cast .Usize dg.start).val ≤ (UScalar.cast .Usize dg.end).val; omega)
      (by show (UScalar.cast .Usize dg.end).val ≤ p.length; omega))
  refine ⟨t, ?_, by rw [htv]; simp only [c1, c2]⟩
  unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram fictionet_interface_datagrams.within
  rw [hp]
  have hn1 : ¬ (UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end) := by
    intro h; have : (UScalar.cast .Usize dg.end).val < (UScalar.cast .Usize dg.start).val := h; omega
  have hn2 : ¬ (UScalar.cast .Usize dg.end > Slice.len p) := by
    intro h; have : (Slice.len p).val < (UScalar.cast .Usize dg.end).val := h
    rw [slice_len_val] at this; omega
  simp only [lift, bind_ok, hn1, hn2, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    Slice.index_SliceIndexRangeUsizeSliceInst, ht]

end UdpLayerRfc
