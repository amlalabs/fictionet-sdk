import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.StationSend

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

This file: `copy_from_slice_u8_spec`, `ndwire_write_spec`, `ndwire_write_eth_spec`, `ndwire_write_eth_parts`, `state_at_self`, `owedArps_remove_nd`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdWire

theorem copy_from_slice_u8_spec (dst src : Slice U8) (h : dst.length = src.length) :
    ∃ r, core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok r ∧ r.val = src.val := by
  have sp : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src ⦃ r => r.val = src.val ⦄ := by
    step*
  exact LinkStationSend.ok_of_spec sp

/-- Writing the IPv6 packet for a valid `NdOut` produces the exact 40-byte IPv6 header
followed by the ICMPv6 bytes emitted by `PutMessage`, matching `Ipv6PacketMatches`. -/
theorem ndwire_write_spec
    {maxMtu : Nat}
    (out : ndwire.NdOut) (link : Std.Array U8 6#usize) (p : Slice U8)
    (s : _root_.Link.Nd.Sender) (cause : _root_.Link.Nd.Cause)
    (hwf : s.WellFormedUpTo maxMtu)
    (hmac : link.val.map _root_.Link.ofWire = s.mac.toList)
    (hk_opt : out.option = .Target → (LinkNdEmitRfc.kindOf out.header) = .neighborAdvertisement)
    (hlen : p.val.length = 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out)
    (hspec_ok :
      let ip : _root_.Link.Nd.IpFields :=
        ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩
      let opts := optRawList out link
      _root_.Link.Nd.isUnspecified ip.dst = false ∧
      _root_.Link.Nd.isLoopback ip.dst = false ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧
      40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ≤ s.linkMtu ∧
      match LinkNdEmitRfc.bodyOf out.header with
      | .rs =>
        (s.assigned ip.src ∨ (_root_.Link.Nd.isUnspecified ip.src ∧ ¬ ∃ a, s.assigned a)) ∧
        (_root_.Link.Nd.isUnspecified ip.src →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = false) ∧
        ip.dst = _root_.Link.Nd.allRouters
      | .ns target =>
        (s.assigned ip.src ∨ (_root_.Link.Nd.isUnspecified ip.src ∧ s.dadInProgress target)) ∧
        (ip.dst = _root_.Link.Nd.solicitedNode target ∨ ip.dst = target) ∧
        _root_.Link.Nd.isMulticast target = false ∧
        _root_.Link.Nd.isUnspecified target = false ∧
        _root_.Link.Nd.isLoopback target = false ∧
        (_root_.Link.Nd.isUnspecified ip.src →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = false ∧
          _root_.Link.Nd.isSolicitedNode ip.dst = true) ∧
        (_root_.Link.Nd.isUnspecified ip.src = false → _root_.Link.Nd.isMulticast ip.dst →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = true)
      | .na router solicited override target =>
        s.assigned ip.src ∧
        (router = true ↔ s.role = .router) ∧
        _root_.Link.Nd.isMulticast target = false ∧
        (_root_.Link.Nd.isMulticast ip.dst → solicited = false) ∧
        match cause with
        | .answers nsIp ns =>
          _root_.Link.byteAt ns 0 = _root_.Link.Nd.Kind.neighborSolicitation.type ∧
          _root_.Link.Nd.commonBroken .neighborSolicitation nsIp ns = [] ∧
          ip.dst = (if _root_.Link.Nd.isUnspecified nsIp.src then _root_.Link.Nd.allNodes else nsIp.src) ∧
          solicited = !_root_.Link.Nd.isUnspecified nsIp.src ∧
          target = _root_.Link.Nd.ip6At ns 8 ∧
          (s.assigned (_root_.Link.Nd.ip6At ns 8) ∨ s.proxied (_root_.Link.Nd.ip6At ns 8)) ∧
          ¬ s.dadInProgress (_root_.Link.Nd.ip6At ns 8) ∧
          (_root_.Link.Nd.isMulticast nsIp.dst →
            _root_.Link.Nd.hasOption opts _root_.Link.Nd.optTargetLinkAddr = true) ∧
          (s.proxied target → override = false)
        | _ => False
      | _ => False) :
    let ip : _root_.Link.Nd.IpFields :=
      ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩
    ∃ (p' : Slice U8) (W : List U8),
      ndwire.write out link p = ok p' ∧
      p'.val.length = p.val.length ∧
      W.length = (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ∧
      _root_.Link.Nd.EncodesUpTo maxMtu s cause (LinkNdEmitRfc.bodyOf out.header) (optRawList out link)
        ip (W.map _root_.Link.ofWire) ∧
      _root_.Link.Nd.Ipv6PacketMatches {} true ip (W.map _root_.Link.ofWire)
        (p'.val.map _root_.Link.ofWire) := by
  intro ip
  have hplen_le88 : p.val.length ≤ 88 := by
    rw [hlen]
    cases out.header <;> cases ho : out.option <;>
      simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, ho]
  let s' : _root_.Link.Nd.Sender :=
    { s with linkMtu := max _root_.Link.Nd.minLinkMtu (min s.linkMtu _root_.Link.Nd.maxEthernetMtu) }
  have hwf' : s'.WellFormed :=
    ⟨le_max_left _ _, by dsimp only [s', _root_.Link.Nd.minLinkMtu, _root_.Link.Nd.maxEthernetMtu]; omega,
      hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
  obtain ⟨arr, len, sl, pm, W, hoop, hsl, hslv, hpm, -, hwrites, hWlen, henc⟩ :=
    ndwire_put_message_ok out link s' cause hwf' hmac hk_opt
      ⟨hspec_ok.1, hspec_ok.2.1, hspec_ok.2.2.1,
        by have := hwf'.1; have : _root_.Link.Nd.minLinkMtu = 1280 := rfl; omega,
        hspec_ok.2.2.2.2⟩
  have henc_up : _root_.Link.Nd.EncodesUpTo maxMtu s cause (LinkNdEmitRfc.bodyOf out.header) (optRawList out link)
      ip (W.map _root_.Link.ofWire) :=
    ⟨hwf, by simp [_root_.Link.Nd.IpFields.packetSize, ip, hWlen]; have := hspec_ok.2.2.2.1; omega, henc⟩
  have hplen_ge40 : 40 ≤ p.val.length := by omega
  have hp_len_eq : p.len.val = p.val.length := Slice.len_val p
  obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := p.len) (y := ndwire.IPV6_HEADER)
      (by simp [ndwire.IPV6_HEADER]; omega))
  have hi1_eq : i1.val = (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out := by
    simp [ndwire.IPV6_HEADER] at hi1v; omega
  let payload : U16 := UScalar.cast .U16 i1
  have hpay_val : payload.val = W.length := by
    rw [UScalar.cast_val_eq]
    have : i1.val < 65536 := by omega
    simp only [UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega), hi1_eq, hWlen]
  -- Step 1: p[0..4] = 0x6000_0000_u32.to_be_bytes()
  obtain ⟨⟨s1, back0⟩, hidx0, hs1v, hs1l, hback0⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := 0#usize, «end» := 4#usize } p (by decide) (by simp [Slice.length]; omega))
  let a0 := core.num.U32.to_be_bytes 1610612736#u32
  have ha0v : a0.val = [96#u8, 0#u8, 0#u8, 0#u8] := by
    rw [to_be_bytes4_val]; decide
  obtain ⟨s3, hcp0, hs3v⟩ := copy_from_slice_u8_spec s1 a0.to_slice
    (by simp [Slice.length, Array.val_to_slice, a0.property] at hs1l ⊢; omega)
  let p1 := back0 s3
  have hss : ∀ (sl : Slice U8) (k : Nat) (x : Slice U8),
      (sl.setSlice! k x).val = sl.val.setSlice! k x.val := fun _ _ _ => by simp [Slice.setSlice!]
  have hp1v : p1.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ p.val.drop 4 := by
    dsimp only [p1]
    rw [hback0 s3, hss]
    have hs3' : s3.val = [96#u8, 0#u8, 0#u8, 0#u8] := by
      simpa [Array.val_to_slice, ha0v] using hs3v
    dsimp only
    rw [hs3', LinkStationSend.setSlice_eq p.val [96#u8, 0#u8, 0#u8, 0#u8] (0#usize).val (by simp; omega)]
    simp
  have hp1_len : p1.val.length = p.val.length := by rw [hp1v]; simp; omega
  -- Step 2: p1[4..6] = payload.to_be_bytes()
  obtain ⟨⟨s4, back1⟩, hidx1, hs4v, hs4l, hback1⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := 4#usize, «end» := 6#usize } p1 (by decide) (by simp [Slice.length, hp1_len]; omega))
  let a1 := core.num.U16.to_be_bytes payload
  have ha1v : a1.val = Wire.beBytes 2 payload.val := LinkStationSend.to_be16 payload
  have ha1_len : a1.val.length = 2 := a1.property
  obtain ⟨s6, hcp1, hs6v⟩ := copy_from_slice_u8_spec s4 a1.to_slice
    (by simp [Slice.length, Array.val_to_slice, ha1_len] at hs4l ⊢; omega)
  let p2 := back1 s6
  have hp2v : p2.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ p.val.drop 6 := by
    dsimp only [p2]
    rw [hback1 s6, hss]
    have hs6' : s6.val = a1.val := by simpa [Array.val_to_slice] using hs6v
    dsimp only
    rw [hs6', LinkStationSend.setSlice_eq p1.val a1.val (4#usize).val (by rw [hp1_len, ha1_len]; simp; omega)]
    rw [hp1v]
    simp [ha1_len, List.drop_drop]
  have hp2_len : p2.val.length = p.val.length := by rw [hp2v]; simp [ha1_len]; omega
  -- Step 3: p2[6] = 58, p3[7] = 255
  obtain ⟨p3, hp3, hp3v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec p2 6#usize ndwire.ICMP6 (by simp [Slice.length, hp2_len]; omega))
  have hp3_val : p3.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8] ++ p.val.drop 7 := by
    rw [hp3v, slice_set_val, hp2v]
    let x6 : U8 := p.val[6]'(by omega)
    have h6 : p.val.drop 6 = x6 :: p.val.drop 7 := List.drop_eq_getElem_cons (by omega)
    have hl6 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val).length = 6 := by simp [ha1_len]
    have h6v : (6#usize).val = 6 := rfl
    rw [h6, h6v, ← hl6, list_set_append_eq]
    simp [ndwire.ICMP6, List.append_assoc]
  have hp3_len : p3.val.length = p.val.length := by rw [hp3_val]; simp [ha1_len]; omega
  obtain ⟨p4, hp4, hp4v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec p3 7#usize fictionet_proto_link.ndp.HOP_LIMIT
      (by simp [Slice.length, hp3_len]; omega))
  have hp4_val : p4.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ p.val.drop 8 := by
    rw [hp4v, slice_set_val, hp3_val]
    let x7 : U8 := p.val[7]'(by omega)
    have h7 : p.val.drop 7 = x7 :: p.val.drop 8 := List.drop_eq_getElem_cons (by omega)
    have hl7 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8]).length = 7 := by simp [ha1_len]
    have h7v : (7#usize).val = 7 := rfl
    rw [h7, h7v, ← hl7, list_set_append_eq]
    simp [fictionet_proto_link.ndp.HOP_LIMIT, List.append_assoc]
  have hp4_len : p4.val.length = p.val.length := by rw [hp4_val]; simp [ha1_len]; omega
  -- Step 4: p4[8..24] = out.source.to_be_bytes()
  obtain ⟨⟨s7, back2⟩, hidx2, hs7v, hs7l, hback2⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := 8#usize, «end» := 24#usize } p4 (by decide) (by simp [Slice.length, hp4_len]; omega))
  let a2 := core.num.U128.to_be_bytes out.source
  have ha2_len : a2.val.length = 16 := a2.property
  obtain ⟨s9, hcp2, hs9v⟩ := copy_from_slice_u8_spec s7 a2.to_slice
    (by simp [Slice.length, Array.val_to_slice, ha2_len] at hs7l ⊢; omega)
  let p5 := back2 s9
  have hp5v : p5.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val ++ p.val.drop 24 := by
    dsimp only [p5]
    rw [hback2 s9, hss]
    have hs9' : s9.val = a2.val := by simpa [Array.val_to_slice] using hs9v
    dsimp only
    rw [hs9', LinkStationSend.setSlice_eq p4.val a2.val (8#usize).val (by rw [hp4_len, ha2_len]; simp; omega)]
    rw [hp4_val]
    have hl8 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8]).length = 8 := by
      simp [ha1_len]
    have h8v : (8#usize).val = 8 := rfl
    rw [h8v, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hl8,
        List.drop_drop]
    simp [ha2_len]
  have hp5_len : p5.val.length = p.val.length := by rw [hp5v]; simp [ha1_len, ha2_len]; omega
  -- Step 5: p5[24..40] = out.destination.to_be_bytes()
  obtain ⟨⟨s10, back3⟩, hidx3, hs10v, hs10l, hback3⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := 24#usize, «end» := 40#usize } p5 (by decide) (by simp [Slice.length, hp5_len]; omega))
  let a3 := core.num.U128.to_be_bytes out.destination
  have ha3_len : a3.val.length = 16 := a3.property
  obtain ⟨s12, hcp3, hs12v⟩ := copy_from_slice_u8_spec s10 a3.to_slice
    (by simp [Slice.length, Array.val_to_slice, ha3_len] at hs10l ⊢; omega)
  let p6 := back3 s12
  let hdrU8 : List U8 := [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val ++ a3.val
  have hhdr_len : hdrU8.length = 40 := by
    simp [hdrU8, ha1_len, ha2_len, ha3_len]
  have hp6v : p6.val = hdrU8 ++ p.val.drop 40 := by
    dsimp only [p6]
    rw [hback3 s12, hss]
    have hs12' : s12.val = a3.val := by simpa [Array.val_to_slice] using hs12v
    dsimp only
    rw [hs12', LinkStationSend.setSlice_eq p5.val a3.val (24#usize).val (by rw [hp5_len, ha3_len]; simp; omega)]
    rw [hp5v]
    have hl24 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val).length = 24 := by
      simp [ha1_len, ha2_len]
    have h24v : (24#usize).val = 24 := rfl
    rw [h24v, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
        List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hl24,
        List.drop_drop]
    simp [hdrU8, ha3_len]
  have hp6_len : p6.val.length = p.val.length := by rw [hp6v, List.length_append, hhdr_len]; simp; omega
  -- Step 6: p6[40..] via PutMessage.emit
  obtain ⟨⟨s13, back4⟩, hidx4, hs13v, hs13l, hback4⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      { start := ndwire.IPV6_HEADER } p6 (by simp [Slice.length, hp6_len, ndwire.IPV6_HEADER]; omega))
  have hs13_len : s13.val.length = W.length := by
    have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [ndwire.IPV6_HEADER]
    rw [hs13v, List.length_drop, hp6_len, h40]; omega
  obtain ⟨R, hR0, hRstep⟩ := (LinkRfc.writes_iff _ _ _).mp hwrites
  obtain ⟨n, done, pm2, s14, hemit, hn, hs14v, -, -⟩ := hRstep pm W hR0 s13
  have hn_eq : n.val = W.length := by rw [hn, hs13_len, Nat.min_self]
  have hs14_eq : s14.val = W := by
    rw [hs14v, hn_eq, List.take_of_length_le (le_refl _),
        List.drop_of_length_le (by rw [hs13_len]), List.append_nil]
  let p' := back4 s14
  have hp'v : p'.val = hdrU8 ++ W := by
    dsimp only [p']
    rw [hback4 s14]
    have h40v : ndwire.IPV6_HEADER.val = 40 := by simp [ndwire.IPV6_HEADER]
    dsimp only
    rw [hs14_eq, LinkStationSend.setSlice_eq p6.val W ndwire.IPV6_HEADER.val
        (by rw [h40v, hp6_len]; omega)]
    have hp6_le : p6.val.length ≤ 40 + W.length := by rw [hp6_len]; omega
    rw [h40v, List.drop_of_length_le hp6_le, List.append_nil, hp6v,
        List.take_append_of_le_length (by rw [hhdr_len]),
        List.take_of_length_le (by rw [hhdr_len])]
  have hrun : ndwire.write out link p = ok p' := by
    have hidx0' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := 0#usize, «end» := 4#usize } = ok (s1, back0) := hidx0
    have hidx1' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) p1 { start := 4#usize, «end» := 6#usize } = ok (s4, back1) := hidx1
    have hidx2' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) p4 { start := 8#usize, «end» := 24#usize } = ok (s7, back2) := hidx2
    have hidx3' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) p5 { start := 24#usize, «end» := 40#usize } = ok (s10, back3) := hidx3
    have hidx4' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p6 { start := ndwire.IPV6_HEADER } = ok (s13, back4) := hidx4
    have hpm' : fictionet_proto_link.ndp.PutMessage.new
        { source := out.source, destination := out.destination,
          hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
          extension_length := 0#usize, security_overhead := 0#usize,
          checksum_destination := none } out.header sl = ok (.Ok pm) := hpm
    unfold ndwire.write ndwire.sent_envelope
    rw [hoop, bind_pair_ok, Std.bind_ok, hsl, Std.bind_ok, hpm', Std.bind_ok]
    dsimp only
    rw [hi1, Std.bind_ok]
    simp only [lift, Std.bind_ok]
    have hemit' : fictionet_proto_link.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit pm s13 =
        ok ((n, done), pm2, s14) := hemit
    rw [hidx0', bind_pair_ok, hcp0, Std.bind_ok, hidx1', bind_pair_ok, hcp1, Std.bind_ok,
      hp3, Std.bind_ok, hp4, Std.bind_ok, hidx2', bind_pair_ok, hcp2, Std.bind_ok,
      hidx3', bind_pair_ok, hcp3, Std.bind_ok, hidx4', bind_pair_ok, hemit', Std.bind_ok]
    rfl
  refine ⟨p', W, hrun, by rw [hp'v, List.length_append, hhdr_len]; omega, hWlen, henc_up, ?_⟩
  -- Prove `Ipv6PacketMatches {} true ip (W.map Link.ofWire) (p'.val.map Link.ofWire)`
  have ha1_pair : a1.val = [Wire.byte (payload.val / 256), Wire.byte payload.val] := by
    simp [ha1v, Wire.beBytes]
  refine ⟨hdrU8.map _root_.Link.ofWire, W.map _root_.Link.ofWire, none,
    by rw [hp'v, List.map_append], by simp [hhdr_len], ?_, ?_, ?_, ?_, ?_, ?_, by simp [ip], by simp [ip]⟩
  · simp only [hdrU8, byteAt_map, List.cons_append, List.nil_append, List.getD_cons_zero]
    rfl
  · rw [be16At_map]
    simp only [hdrU8, ha1_pair, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, List.length_map]
    have hlt65536 : payload.val < 65536 := payload.hBounds
    rw [Wire.byte_val, Wire.byte_val, LinkNdEmitRfc.be16_number payload.val hlt65536, hpay_val]
  · simp only [hdrU8, ha1_pair, byteAt_map, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.getD_cons_succ, ip]
    rfl
  · have h := LinkNdEmitRfc.ip6At_at ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8]) a3.val out.source
    have ha2v : a2.val = Wire.beBytes 16 out.source.val := to_be_bytes16_val out.source
    have hlen8 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8]).length = 8 := by
      simp [ha1_len]
    have hhdr_split : hdrU8 = ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8]) ++
        Wire.beBytes 16 out.source.val ++ a3.val := by
      simp only [hdrU8, ha2v]
    rw [hhdr_split, ← hlen8, h]
    simp [ip, ip6Of_eq_ip6, LinkNdEmitRfc.addr, LinkRfc.ip6At_beBytes]
  · have h := LinkNdEmitRfc.ip6At_at ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val) [] out.destination
    have ha3v : a3.val = Wire.beBytes 16 out.destination.val := to_be_bytes16_val out.destination
    have hlen24 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val).length = 24 := by
      simp [ha1_len, ha2_len]
    have hhdr_split : hdrU8 = ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val) ++
        Wire.beBytes 16 out.destination.val ++ [] := by
      simp only [hdrU8, ha3v, List.append_nil]
    rw [hhdr_split, ← hlen24, h]
    simp [ip, ip6Of_eq_ip6, LinkNdEmitRfc.addr, LinkRfc.ip6At_beBytes]
  · have h6 : _root_.Link.byteAt (hdrU8.map _root_.Link.ofWire) 6 = 58 := by
      simp only [hdrU8, ha1_pair, byteAt_map, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ]; rfl
    rw [h6]
    exact .upper true

/-- Full Ethernet + IPv6 + ND framing: `write_header` followed by `ndwire.write` on a buffer
of length `14 + packet_len msg` produces bytes satisfying `Link.Nd.EncodesInEthernet`. -/
theorem ndwire_write_eth_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (msg : ndwire.NdOut) (out : Slice U8) (cause : _root_.Link.Nd.Cause)
    (hlen : out.val.length = 14 + 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg)
    (hmcast_to : _root_.Link.Nd.isMulticast (ip6Of msg.destination) = true →
      macOf msg.to = _root_.Link.Nd.multicastMac (ip6Of msg.destination))
    (hk_opt : msg.option = .Target → (LinkNdEmitRfc.kindOf msg.header) = .neighborAdvertisement)
    (hspec_ok :
      let snd := q.nd.sender c
      let ip : _root_.Link.Nd.IpFields :=
        ⟨ip6Of msg.source, ip6Of msg.destination, 255, [], 0, none⟩
      let opts := optRawList msg s.address
      _root_.Link.Nd.isUnspecified ip.dst = false ∧
      _root_.Link.Nd.isLoopback ip.dst = false ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧
      40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg ≤ snd.linkMtu ∧
      match LinkNdEmitRfc.bodyOf msg.header with
      | .rs =>
        (snd.assigned ip.src ∨ (_root_.Link.Nd.isUnspecified ip.src ∧ ¬ ∃ a, snd.assigned a)) ∧
        (_root_.Link.Nd.isUnspecified ip.src →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = false) ∧
        ip.dst = _root_.Link.Nd.allRouters
      | .ns target =>
        (snd.assigned ip.src ∨ (_root_.Link.Nd.isUnspecified ip.src ∧ snd.dadInProgress target)) ∧
        (ip.dst = _root_.Link.Nd.solicitedNode target ∨ ip.dst = target) ∧
        _root_.Link.Nd.isMulticast target = false ∧
        _root_.Link.Nd.isUnspecified target = false ∧
        _root_.Link.Nd.isLoopback target = false ∧
        (_root_.Link.Nd.isUnspecified ip.src →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = false ∧
          _root_.Link.Nd.isSolicitedNode ip.dst = true) ∧
        (_root_.Link.Nd.isUnspecified ip.src = false → _root_.Link.Nd.isMulticast ip.dst →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = true)
      | .na router solicited override target =>
        snd.assigned ip.src ∧
        (router = true ↔ snd.role = .router) ∧
        _root_.Link.Nd.isMulticast target = false ∧
        (_root_.Link.Nd.isMulticast ip.dst → solicited = false) ∧
        match cause with
        | .answers nsIp ns =>
          _root_.Link.byteAt ns 0 = _root_.Link.Nd.Kind.neighborSolicitation.type ∧
          _root_.Link.Nd.commonBroken .neighborSolicitation nsIp ns = [] ∧
          ip.dst = (if _root_.Link.Nd.isUnspecified nsIp.src then _root_.Link.Nd.allNodes else nsIp.src) ∧
          solicited = !_root_.Link.Nd.isUnspecified nsIp.src ∧
          target = _root_.Link.Nd.ip6At ns 8 ∧
          (snd.assigned (_root_.Link.Nd.ip6At ns 8) ∨ snd.proxied (_root_.Link.Nd.ip6At ns 8)) ∧
          ¬ snd.dadInProgress (_root_.Link.Nd.ip6At ns 8) ∧
          (_root_.Link.Nd.isMulticast nsIp.dst →
            _root_.Link.Nd.hasOption opts _root_.Link.Nd.optTargetLinkAddr = true) ∧
          (snd.proxied target → override = false)
        | _ => False
      | _ => False) :
    let ip : _root_.Link.Nd.IpFields :=
      ⟨ip6Of msg.source, ip6Of msg.destination, 255, [], 0, none⟩
    ∃ (out' : Slice U8) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request),
      (do
        let out1 ← write_header out msg.to s.address IPV6
        let (sl, back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
        let sl1 ← ndwire.write msg s.address sl
        ok (back sl1)) = ok out' ∧
      out'.val.length = out.val.length ∧
      r.dst = macOf msg.to ∧
      r.src = c.station.recog.station ∧
      r.tag = none ∧
      _root_.Link.Nd.EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) cause (LinkNdEmitRfc.bodyOf msg.header)
        (optRawList msg s.address) ip icmp r (out'.val.map _root_.Link.ofWire) := by
  intro ip
  have hwf := sender_wellFormed inv
  have hmac : s.address.val.map _root_.Link.ofWire = (q.nd.sender c).mac.toList := by
    change s.address.val.map _root_.Link.ofWire = c.station.recog.station.toList
    rw [inv.station_mac, macOf_toList]
  have hfl_ge8 : 8 ≤ (LinkNdEmitRfc.kindOf msg.header).fixedLen := by
    cases msg.header <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
  have hfl_le40 : (LinkNdEmitRfc.kindOf msg.header).fixedLen ≤ 40 := by
    cases msg.header <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
  have hol_le8 : optLen msg ≤ 8 := by cases ho : msg.option <;> simp [optLen, ho]
  obtain ⟨out1, hout1, hout1v, hout1l⟩ := write_header_spec out msg.to s.address IPV6
    (by simp [Slice.length, hlen]; omega)
  have hout1_len : out1.val.length = out.val.length := by simpa [Slice.length] using hout1l
  obtain ⟨⟨sl, back⟩, hidx, hslv, hsll, hback⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      { start := HEADER } out1 (by simp [Slice.length, HEADER, hout1_len, hlen]; omega))
  have hsl_len : sl.val.length = 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg := by
    rw [hslv, List.length_drop, hout1_len, hlen]; simp [HEADER]; omega
  obtain ⟨sl1, W, hsl1, hsl1_len, hWlen, henc, hpm⟩ :=
    ndwire_write_spec msg s.address sl (q.nd.sender c) cause hwf hmac hk_opt hsl_len hspec_ok
  let out' := back sl1
  have hout'v : out'.val = msg.to.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val ++ sl1.val := by
    rw [hback sl1]
    have h14 : HEADER.val = 14 := by simp [HEADER]
    rw [LinkStationSend.setSlice_eq out1.val sl1.val HEADER.val
        (by rw [h14, hsl1_len, hsl_len, hout1_len, hlen]; omega)]
    rw [h14]
    have htake : out1.val.take 14 = msg.to.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val := by
      rw [hout1v]
      have h14l : (msg.to.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val).length = 14 := by
        simp [msg.to.property, s.address.property, (core.num.U16.to_be_bytes IPV6).property]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : out1.val.drop (14 + sl1.val.length) = [] :=
      List.drop_of_length_le (by rw [hsl1_len, hsl_len, hout1_len, hlen]; omega)
    rw [htake, hdrop, List.append_nil]
  have hout'_len : out'.val.length = out.val.length := by
    have hto6 : msg.to.val.length = 6 := msg.to.property
    have hsa6 : s.address.val.length = 6 := s.address.property
    have hbv2 : (core.num.U16.to_be_bytes IPV6).val.length = 2 := (core.num.U16.to_be_bytes IPV6).property
    rw [hout'v]
    simp only [List.length_append, hto6, hsa6, hbv2, hsl1_len, hsl_len, hlen]
    omega
  let pkt := sl1.val.map _root_.Link.ofWire
  let r : _root_.Link.Eth.Request :=
    ⟨macOf msg.to, c.station.recog.station, none, .typed _root_.Link.Eth.etherTypeIPv6 pkt⟩
  have hrun :
      (do
        let out1' ← write_header out msg.to s.address IPV6
        let (sl', back') ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1' { start := HEADER }
        let sl1' ← ndwire.write msg s.address sl'
        ok (back' sl1')) = ok out' := by
    have hidx' : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER } = ok (sl, back) := hidx
    rw [hout1, Std.bind_ok, hidx', bind_pair_ok, hsl1, Std.bind_ok]
  refine ⟨out', W.map _root_.Link.ofWire, r, hrun, hout'_len, rfl, rfl, rfl, ?_⟩
  refine ⟨henc, rfl, ⟨⟨pkt, rfl⟩, rfl, fun hm => hmcast_to hm⟩, ?_, pkt, rfl, hpm, Or.inl rfl⟩
  -- `Eth.Encodes r (out'.val.map Link.ofWire)` with zero padding (frame length ≥ 62 ≥ 60)
  have hhdr : _root_.Link.Eth.header r =
      (msg.to.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val).map _root_.Link.ofWire := by
    change _root_.Link.Eth.header ⟨macOf msg.to, c.station.recog.station, none,
      .typed _root_.Link.Eth.etherTypeIPv6 pkt⟩ = _
    rw [ipv6_header_bytes, inv.station_mac, macOf_toList, macOf_toList]
    simp [List.map_append]
  have hframe : out'.val.map _root_.Link.ofWire = _root_.Link.Eth.header r ++ pkt ++ [] := by
    rw [hout'v, hhdr, List.append_nil, List.map_append]
  have hfl_bounds : 8 ≤ (LinkNdEmitRfc.kindOf msg.header).fixedLen ∧
      (LinkNdEmitRfc.kindOf msg.header).fixedLen ≤ 40 := by
    cases msg.header <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
  have hopt_le : optLen msg ≤ 8 := by unfold optLen; cases msg.option <;> decide
  have hpkt_len : pkt.length = 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg := by
    simp only [pkt, List.length_map, hsl1_len, hsl_len]
  refine ⟨c.station.recog.station_individual, (fun _ h => by cases h), ?_, ?_,
    (fun _ h => by cases h), [], ?_, hframe⟩
  · intro et d h
    cases h
    have hmtu_ge : 1280 ≤ c.deviceMtu := by
      rw [inv.device_mtu_eq]; exact Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
    exact ⟨by decide, by decide, by omega⟩
  · intro _ d h
    cases h
  · unfold _root_.Link.Eth.padLengthOk
    left
    have hmin : _root_.Link.Eth.minFrameNoFcs = 60 := rfl
    rw [hmin]
    simp only [r, _root_.Link.Eth.Client.data, hpkt_len, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, List.length_nil]
    exact ⟨by omega, by simp⟩

/-- Decomposed form of `ndwire_write_eth_spec`: exposes the intermediate `write_header`,
`index_mut`, and `ndwire.write` steps directly. -/
theorem ndwire_write_eth_parts
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (msg : ndwire.NdOut) (out : Slice U8) (cause : _root_.Link.Nd.Cause)
    (hlen : out.val.length = 14 + 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg)
    (hmcast_to : _root_.Link.Nd.isMulticast (ip6Of msg.destination) = true →
      macOf msg.to = _root_.Link.Nd.multicastMac (ip6Of msg.destination))
    (hk_opt : msg.option = .Target →
      (LinkNdEmitRfc.kindOf msg.header) = .neighborAdvertisement)
    (hspec_ok :
      let snd := q.nd.sender c
      let ip : _root_.Link.Nd.IpFields :=
        ⟨ip6Of msg.source, ip6Of msg.destination, 255, [], 0, none⟩
      let opts := optRawList msg s.address
      _root_.Link.Nd.isUnspecified ip.dst = false ∧
      _root_.Link.Nd.isLoopback ip.dst = false ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧
      40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg ≤ snd.linkMtu ∧
      match LinkNdEmitRfc.bodyOf msg.header with
      | .rs =>
        (snd.assigned ip.src ∨ (_root_.Link.Nd.isUnspecified ip.src ∧ ¬ ∃ a, snd.assigned a)) ∧
        (_root_.Link.Nd.isUnspecified ip.src →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = false) ∧
        ip.dst = _root_.Link.Nd.allRouters
      | .ns target =>
        (snd.assigned ip.src ∨ (_root_.Link.Nd.isUnspecified ip.src ∧ snd.dadInProgress target)) ∧
        (ip.dst = _root_.Link.Nd.solicitedNode target ∨ ip.dst = target) ∧
        _root_.Link.Nd.isMulticast target = false ∧
        _root_.Link.Nd.isUnspecified target = false ∧
        _root_.Link.Nd.isLoopback target = false ∧
        (_root_.Link.Nd.isUnspecified ip.src →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = false ∧
          _root_.Link.Nd.isSolicitedNode ip.dst = true) ∧
        (_root_.Link.Nd.isUnspecified ip.src = false → _root_.Link.Nd.isMulticast ip.dst →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = true)
      | .na router solicited override target =>
        snd.assigned ip.src ∧
        (router = true ↔ snd.role = .router) ∧
        _root_.Link.Nd.isMulticast target = false ∧
        (_root_.Link.Nd.isMulticast ip.dst → solicited = false) ∧
        match cause with
        | .answers nsIp ns =>
          _root_.Link.byteAt ns 0 = _root_.Link.Nd.Kind.neighborSolicitation.type ∧
          _root_.Link.Nd.commonBroken .neighborSolicitation nsIp ns = [] ∧
          ip.dst = (if _root_.Link.Nd.isUnspecified nsIp.src then _root_.Link.Nd.allNodes else nsIp.src) ∧
          solicited = !_root_.Link.Nd.isUnspecified nsIp.src ∧
          target = _root_.Link.Nd.ip6At ns 8 ∧
          (snd.assigned (_root_.Link.Nd.ip6At ns 8) ∨ snd.proxied (_root_.Link.Nd.ip6At ns 8)) ∧
          ¬ snd.dadInProgress (_root_.Link.Nd.ip6At ns 8) ∧
          (_root_.Link.Nd.isMulticast nsIp.dst →
            _root_.Link.Nd.hasOption opts _root_.Link.Nd.optTargetLinkAddr = true) ∧
          (snd.proxied target → override = false)
        | _ => False
      | _ => False) :
    let ip : _root_.Link.Nd.IpFields :=
      ⟨ip6Of msg.source, ip6Of msg.destination, 255, [], 0, none⟩
    ∃ (out1 sl : Slice U8) (back : Slice U8 → Slice U8) (sl1 : Slice U8)
      (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request),
      write_header out msg.to s.address IPV6 = ok out1 ∧
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER } = ok (sl, back) ∧
      ndwire.write msg s.address sl = ok sl1 ∧
      (back sl1).val.length = out.val.length ∧
      r.dst = macOf msg.to ∧
      r.src = c.station.recog.station ∧
      r.tag = none ∧
      _root_.Link.Nd.EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) cause (LinkNdEmitRfc.bodyOf msg.header)
        (optRawList msg s.address) ip icmp r ((back sl1).val.map _root_.Link.ofWire) := by
  intro ip
  obtain ⟨out', icmp, r, hrun, hout'_len, hrdst, hrsrc, hrtag, henc⟩ :=
    ndwire_write_eth_spec inv msg out cause hlen hmcast_to hk_opt hspec_ok
  obtain ⟨out1, hout1, hout1v, hout1_len⟩ := write_header_spec out msg.to s.address IPV6
    (by simp only [Slice.length]; omega)
  obtain ⟨⟨sl, back⟩, hidx, hslv, hsl_len, hback⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      { start := HEADER } out1 (by simp [Slice.length, hout1_len, HEADER]; omega))
  have hidx' : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER } = ok (sl, back) := hidx
  have hsl_val_len : sl.val.length = 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg := by
    have h14 : HEADER.val = 14 := by simp [HEADER]
    simp only [Slice.length] at hout1_len
    rw [hslv, List.length_drop, hout1_len, h14]; omega
  obtain ⟨sl1, W, hsl1, -, -, -, -⟩ :=
    ndwire_write_spec msg s.address sl (q.nd.sender c) cause (sender_wellFormed inv)
      (by rw [← macOf_toList, ← inv.station_mac]; rfl) hk_opt hsl_val_len hspec_ok
  rw [hout1, Std.bind_ok, hidx', bind_pair_ok, hsl1, Std.bind_ok, ok.injEq] at hrun
  subst hrun
  exact ⟨out1, sl, back, sl1, icmp, r, hout1, hidx', hsl1, hout'_len, hrdst, hrsrc, hrtag, henc⟩

/-! ## Part 2: Emitting a queued ND NA (`Owed.Nd`) -/

/-- Helper: `q.at s.now.val = q` when `q.arp.clock = s.now.val`. -/
theorem state_at_self {q : _root_.Link.Calls.State} {t : Nat} (h : q.arp.clock = t) :
    q.at t = q := by
  cases q with
  | mk arp addrs4 dups nd =>
    cases arp with
    | mk tbl owed asked clk =>
      simp only at h
      subst h
      rfl

/-- Helper: `owedArps` is unchanged when removing an `Owed.Nd` element from the list. -/
theorem owedArps_remove_nd (pre post : List Owed) (out : ndwire.NdOut) :
    owedArps (pre ++ .Nd out :: post) = owedArps (pre ++ post) := by
  simp [owedArps, List.filterMap_append]

/-- Helper: `owedNds` removes `out` when removing `.Nd out`. -/
theorem owedNds_remove_nd (pre post : List Owed) (out : ndwire.NdOut) :
    owedNds (pre ++ .Nd out :: post) = owedNds pre ++ out :: owedNds post := by
  simp [owedNds, List.filterMap_append]

/-- What `forall₂_split_cons` gives about `y1`, `y`, `y2`. -/
structure Forall₂SplitConsPost (α : Type) (β : Type) (R : α → β → Prop) (l1 : List α) (l2 : List α) (a : α) (ys : List β) (y1 : List β) (y : β) (y2 : List β) : Prop where
  split : ys = y1 ++ y :: y2
  rel : R a y
  forall2 : List.Forall₂ R (l1 ++ l2) (y1 ++ y2)

/-- Helper: splitting a `Forall₂` along an append+cons on the left list. -/
theorem forall₂_split_cons {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {a : α} {ys : List β}
    (h : List.Forall₂ R (l1 ++ a :: l2) ys) :
    ∃ y1 y y2, Forall₂SplitConsPost α β R l1 l2 a ys y1 y y2 := by
  induction l1 generalizing ys with
  | nil =>
    cases h with
    | cons ha h2 => exact ⟨[], _, _, { split := rfl, rel := ha, forall2 := h2 }⟩
  | cons x xs ih =>
    cases h with
    | cons hx hrest =>
      obtain ⟨y1, y, y2, rfl, ha, h12⟩ := ih hrest
      exact ⟨_ :: y1, y, y2, { split := rfl, rel := ha, forall2 := .cons hx h12 }⟩

/-! ## Part 3: On-demand ND frame emission (`ready_*`, `nd_ready_len`, `emit_*`, `write_nd_ready`) -/

theorem u8_saturating_add_val (x y : U8) :
    (core.num.U8.saturating_add x y).val = min 255 (x.val + y.val) := by
  have h := UScalar.saturating_add_val_eq x y
  change (core.num.U8.saturating_add x y).val = min (UScalar.max .U8) (x.val + y.val) at h
  have hmax : (UScalar.max .U8 : Nat) = 255 := by
    simp only [UScalar.max, UScalarTy.numBits]; decide
  omega

theorem activeAt_min_u64_max (n : Nat) :
    activeAt (min U64.max n) = activeAt n := by
  simp only [activeAt]
  have := u64_max_nat
  omega

theorem nd_owned_spec (ndState : ArrayNd) (hlen : ndState.own_len.val ≤ 4) :
    ∃ sl : Slice nd.Own,
      nd.Nd.owned Mem ndState = ok sl ∧
      sl.val = ndState.own.val.take ndState.own_len.val ∧
      sl.val.length = ndState.own_len.val := by
  unfold nd.Nd.owned
  rw [mem_own_ref, Std.bind_ok]
  have h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own)
      ndState.own.to_slice { «end» := ndState.own_len } =
      core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := ndState.own_len }
        ndState.own.to_slice := rfl
  rw [h]
  obtain ⟨sl, hsl, hslv⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := ndState.own_len }
      ndState.own.to_slice (by simp [Slice.length, Array.val_to_slice, ndState.own.property]; exact hlen))
  have hown4 : ndState.own.val.length = 4 := ndState.own.property
  refine ⟨sl, hsl, by simpa [Array.val_to_slice] using hslv.1, ?_⟩
  rw [show sl.val = ndState.own.val.take ndState.own_len.val by simpa [Array.val_to_slice] using hslv.1,
    List.length_take, hown4]
  omega

theorem nd_cache_len_spec (ndState : ArrayNd) :
    nd.Nd.cache_len Mem ndState = ok 8#usize := by
  unfold nd.Nd.cache_len
  rw [mem_cache_ref, Std.bind_ok]
  have hl : (Slice.len ndState.cache.to_slice).val = (8#usize).val := by
    rw [Slice.len_val, Slice.length, Array.val_to_slice, ndState.cache.property]
  exact congrArg ok (UScalar.eq_of_val_eq hl)

theorem ns_ready_spec (s : ArrayLink) (ns_spaced_from : When) (now : U64) :
    discovery.Link.ns_ready Mem s ns_spaced_from now =
      ok (match ns_spaced_from with
        | .Never => true
        | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) := by
  unfold discovery.Link.ns_ready
  exact when_elapsed_spec _ _ _

theorem ns_ready_at_spec (s : ArrayLink) (ns_spaced_from : When) :
    ∃ r, discovery.Link.ns_ready_at Mem s ns_spaced_from = ok r ∧
      r.val = whenReady ns_spaced_from s.nd.retrans_ms.val := by
  unfold discovery.Link.ns_ready_at
  obtain ⟨r, hr, hrv⟩ := when_ready_at_spec ns_spaced_from s.nd.retrans_ms
  exact ⟨r, hr, by simpa [whenReady] using hrv⟩

theorem nd_assigned_source_loop_spec (owned : Slice nd.Own) (k : Usize) (hk : k.val ≤ owned.val.length) :
    ∃ src, nd.Nd.assigned_source_loop owned k = ok src ∧
      ((∃ i, k.val ≤ i ∧ i < owned.val.length ∧
          ∃ o, owned.val[i]? = some o ∧ o.state = .Assigned ∧ o.address = src ∧
          ∀ j, k.val ≤ j → j < i → ∀ o', owned.val[j]? = some o' → o'.state ≠ .Assigned) ∨
       (src = 0#u128 ∧ ∀ i, k.val ≤ i → i < owned.val.length →
          ∀ o, owned.val[i]? = some o → o.state ≠ .Assigned)) := by
  generalize hn : owned.val.length - k.val = n
  induction n generalizing k with
  | zero =>
    unfold nd.Nd.assigned_source_loop
    have hge : ¬ (k < Slice.len owned) := by
      intro hlt
      have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    exact ⟨0#u128, rfl, Or.inr ⟨rfl, fun i h1 h2 => by omega⟩⟩
  | succ m ih =>
    unfold nd.Nd.assigned_source_loop
    have hlt_nat : k.val < owned.val.length := by omega
    have hlt : k < Slice.len owned := by
      have : k.val < (Slice.len owned).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨o, hidx, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned k (by simpa [Slice.length] using hlt_nat))
    have ho_get : owned.val[k.val]? = some o := by
      rw [List.getElem?_eq_getElem hlt_nat, ho_eq]
    rw [hidx, Std.bind_ok]
    cases hst : o.state with
    | Assigned =>
      simp only [Std.bind_ok, ↓reduceIte]
      exact ⟨o.address, rfl, Or.inl ⟨k.val, le_refl _, hlt_nat, o, ho_get, hst, rfl, fun j h1 h2 => by omega⟩⟩
    | Tentative =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      rw [hk1, Std.bind_ok]
      obtain ⟨src, hrec, hspec⟩ := ih k1 (by omega) (by omega)
      refine ⟨src, hrec, ?_⟩
      rcases hspec with ⟨i, hki, hilt, o', ho', host, hoaddr, hprev⟩ | ⟨h0, hnone⟩
      · refine Or.inl ⟨i, by omega, hilt, o', ho', host, hoaddr, fun j hkj hji o'' ho'' => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [ho_get] at ho''; cases ho''; rw [hst]; intro hc; cases hc
        · exact hprev j (by omega) hji o'' ho''
      · refine Or.inr ⟨h0, fun i hki hilt o'' ho'' => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [ho_get] at ho''; cases ho''; rw [hst]; intro hc; cases hc
        · exact hnone i (by omega) hilt o'' ho''
    | Duplicate =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      rw [hk1, Std.bind_ok]
      obtain ⟨src, hrec, hspec⟩ := ih k1 (by omega) (by omega)
      refine ⟨src, hrec, ?_⟩
      rcases hspec with ⟨i, hki, hilt, o', ho', host, hoaddr, hprev⟩ | ⟨h0, hnone⟩
      · refine Or.inl ⟨i, by omega, hilt, o', ho', host, hoaddr, fun j hkj hji o'' ho'' => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [ho_get] at ho''; cases ho''; rw [hst]; intro hc; cases hc
        · exact hprev j (by omega) hji o'' ho''
      · refine Or.inr ⟨h0, fun i hki hilt o'' ho'' => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [ho_get] at ho''; cases ho''; rw [hst]; intro hc; cases hc
        · exact hnone i (by omega) hilt o'' ho''

theorem nd_assigned_source_spec (ndState : ArrayNd) (hlen : ndState.own_len.val ≤ 4) :
    ∃ src, nd.Nd.assigned_source Mem ndState = ok src ∧
      ((∃ i < ndState.own_len.val, ∃ o, ndState.own.val[i]? = some o ∧
          o.state = .Assigned ∧ o.address = src) ∨
       (src = 0#u128 ∧ ∀ i < ndState.own_len.val, ∀ o, ndState.own.val[i]? = some o →
          o.state ≠ .Assigned)) := by
  unfold nd.Nd.assigned_source
  obtain ⟨owned, hown, hownv, hownl⟩ := nd_owned_spec ndState hlen
  rw [hown, Std.bind_ok]
  obtain ⟨src, hloop, hspec⟩ := nd_assigned_source_loop_spec owned 0#usize (by simp)
  refine ⟨src, hloop, ?_⟩
  have hget : ∀ i < ndState.own_len.val, owned.val[i]? = ndState.own.val[i]? := by
    intro i hi; rw [hownv, List.getElem?_take_of_lt hi]
  rcases hspec with ⟨i, -, hilt, o, ho, hst, haddr, -⟩ | ⟨h0, hnone⟩
  · rw [hownl] at hilt
    exact Or.inl ⟨i, hilt, o, by rw [← hget i hilt]; exact ho, hst, haddr⟩
  · refine Or.inr ⟨h0, fun i hi o ho => ?_⟩
    exact hnone i (Nat.zero_le _) (by omega) o (by rw [hget i hi]; exact ho)

theorem assigned_source_iff_assigned {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {src : U128}
    (hsrc : nd.Nd.assigned_source Mem s.nd = ok src) :
    (src ≠ 0#u128 → q.nd.assigned (ip6Of src) = true) ∧
    (src = 0#u128 → ∀ a, q.nd.assigned a = false) := by
  obtain ⟨src', hsrc', hspec⟩ := nd_assigned_source_spec s.nd inv.own_len_le
  rw [hsrc] at hsrc'; rw [ok.injEq] at hsrc'; subst hsrc'
  constructor
  · intro hne
    rcases hspec with ⟨i, hi, o, ho, hst, haddr⟩ | ⟨h0, -⟩
    · have hmem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
        have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
        have hlt : i < (s.nd.own.val.take s.nd.own_len.val).length := by
          rw [List.length_take, hlen4]; have := inv.own_len_le; omega
        have hi4 : i < s.nd.own.val.length := by have := inv.own_len_le; omega
        have hget : (s.nd.own.val.take s.nd.own_len.val)[i] = o := by
          rw [List.getElem_take]
          have h1 := List.getElem?_eq_getElem hi4
          rw [ho] at h1; exact (Option.some.inj h1).symm
        rw [← hget]; exact List.getElem_mem hlt
      simp only [_root_.Link.Calls.NdState.assigned, inv.own_eq, List.any_eq_true, List.mem_filterMap]
      refine ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩,
        ⟨o, hmem, by simp [hst]⟩, by simp [haddr]⟩
    · exact absurd h0 hne
  · intro h0 a
    rcases hspec with ⟨i, hi, o, ho, hst, haddr⟩ | ⟨-, hnone⟩
    · exfalso
      have := (inv.own_nonzero i hi o ho).1
      exact this (haddr.trans h0)
    · cases ha : q.nd.assigned a
      · rfl
      · exfalso
        simp only [_root_.Link.Calls.NdState.assigned, inv.own_eq, List.any_eq_true, List.mem_filterMap] at ha
        obtain ⟨x, ⟨o, ho, hfm⟩, hx⟩ := ha
        cases hst : o.state <;> simp only [hst, Option.some.injEq, reduceCtorEq] at hfm
        · subst hfm; simp at hx
        · subst hfm
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
          have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
          rw [List.length_take, hlen4] at hi
          have hi_lt : i < s.nd.own_len.val := by have := inv.own_len_le; omega
          rw [List.getElem_take] at hst
          exact hnone i hi_lt _ (List.getElem?_eq_getElem (by omega)) hst

end LinkLayerNdWire
