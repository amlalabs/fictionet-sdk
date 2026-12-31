import CodecMeaning.Checksum.Folding
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Constants
import LinkWire.Constants

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

Proves the ND wire encoding and transmit paths of `lm.State` (`Link lm.mem`)
against `Link.Calls.Step`, `Link.Nd.EncodesInEthernet`, `Link.Nd.Ipv6Encodes`,
and `StateInv`:

1. ND wire helpers & Ethernet framing: `write_header_spec`, `ndwire_fixed_len_spec`,
   `ndwire_packet_len_spec`, `owed_len_of_spec`, `ndwire_writable_spec`,
   `ndwire_write_eth_spec`.
2. Emitting a queued ND NA (`Owed.Nd`): `owed_na_emit_spec`.
3. On-demand ND frame emission: `ready_dad_spec`, `ready_ns_spec`, `ready_rs_spec`,
   `nd_ready_len_spec`, `emit_dad_spec`, `emit_ns_spec`, `emit_rs_spec`,
   `write_nd_ready_spec`, and `next_due_spec`.
4. IPv6 `destination`, `header`, and `wrap`: `destination_v6_spec`,
   `header_v6_spec`, `wrap_v6_eth_spec`.

This file: `ip6Of_eq_ip6`, `to_be_bytes16_eq`, `to_be_bytes16_val`, `solicited_node_spec`, `group_link_spec`, `write_header_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerNdWire

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Part 1: ND wire helpers & Ethernet framing -/

theorem ip6Of_eq_ip6 (a : U128) : ip6Of a = LinkWire.ip6 a.val := by
  rw [← LinkRfc.ip6At_beBytes]; rfl

theorem to_be_bytes16_eq (x : U128) :
    (core.num.U128.to_be_bytes x).val.map _root_.Link.ofWire = bytes16 x := by
  have h := from_be_bytes16_eq (core.num.U128.to_be_bytes x)
  rw [LinkNdSender.be128_from_to x] at h
  exact h.symm

theorem to_be_bytes16_val (x : U128) :
    (core.num.U128.to_be_bytes x).val = Wire.beBytes 16 x.val :=
  map_ofWire_inj (to_be_bytes16_eq x)

/-- What `solicited_node_spec` gives about `g`. -/
structure SolicitedNodeSpecPost (a : U128) (g : Aeneas.Std.U128) : Prop where
  run : nd.solicited_node a = ok g
  ip6_eq : ip6Of g = _root_.Link.Nd.solicitedNode (ip6Of a)
  top_byte : g.val / 2 ^ 120 = 0xff
  ne_zero : g ≠ 0#u128
  ne_one : g ≠ 1#u128

theorem solicited_node_spec (a : U128) :
    ∃ g, SolicitedNodeSpecPost a g := by
  let g : U128 := 338963523518870617245727861372719464448#u128 ||| (a &&& 16777215#u128)
  have hip6 : ip6Of g = _root_.Link.Nd.solicitedNode (ip6Of a) := by
    rw [ip6Of_eq_ip6, ip6Of_eq_ip6]
    exact LinkNdEncode.solicitedNode_u128 a
  have hmcast : _root_.Link.Nd.isMulticast (ip6Of g) = true := by
    rw [hip6]; simp [_root_.Link.Nd.isMulticast, _root_.Link.Nd.solicitedNode]
  have hdiv : g.val / 2 ^ 120 = 0xff := by
    rw [isMulticast_ip6Of] at hmcast
    simpa using hmcast
  have hne0 : g ≠ 0#u128 := by
    intro h; rw [h] at hdiv; simp at hdiv
  have hne1 : g ≠ 1#u128 := by
    intro h; rw [h] at hdiv; simp at hdiv
  refine ⟨g, { run := ?_, ip6_eq := hip6, top_byte := hdiv, ne_zero := hne0, ne_one := hne1 }⟩
  unfold nd.solicited_node
  simp only [lift, Std.bind_ok]; rfl

theorem group_link_spec (g : U128) :
    ∃ m, nd.group_link g = ok m ∧
      macOf m = _root_.Link.Nd.multicastMac (ip6Of g) := by
  unfold nd.group_link
  simp only [lift, Std.bind_ok]
  let bs := core.num.U128.to_be_bytes g
  have hbs : bs.val = Wire.beBytes 16 g.val := to_be_bytes16_val g
  have hbs_len : bs.val.length = 16 := bs.property
  obtain ⟨b12, hb12, hb12v⟩ := LinkStationSend.ok_of_spec
    (Std.Array.index_usize_spec bs 12#usize (by scalar_tac))
  obtain ⟨b13, hb13, hb13v⟩ := LinkStationSend.ok_of_spec
    (Std.Array.index_usize_spec bs 13#usize (by scalar_tac))
  obtain ⟨b14, hb14, hb14v⟩ := LinkStationSend.ok_of_spec
    (Std.Array.index_usize_spec bs 14#usize (by scalar_tac))
  obtain ⟨b15, hb15, hb15v⟩ := LinkStationSend.ok_of_spec
    (Std.Array.index_usize_spec bs 15#usize (by scalar_tac))
  rw [hb12, Std.bind_ok, hb13, Std.bind_ok, hb14, Std.bind_ok, hb15, Std.bind_ok]
  refine ⟨Std.Array.make 6#usize [51#u8, 51#u8, b12, b13, b14, b15], rfl, ?_⟩
  apply Vector.ext
  intro j hj
  simp only [macOf, _root_.Link.Nd.multicastMac, Vector.getElem_ofFn, Std.Array.make,
    Std.Array.from_val]
  have hget : ∀ (k : Nat) (hk : k < 16),
      (ip6Of g)[k] = _root_.Link.ofWire (bs.val[k]'(by omega)) := by
    intro k hk
    have h1 := LinkNdHostRfc.addr_get g.val k hk
    change (ip6Of g)[k] = _root_.Link.ofWire (Wire.byte (g.val / 256 ^ (15 - k))) at h1
    rw [h1]
    congr 1
    have h2 := Wire.beBytes_getElem? 16 g.val k hk
    rw [← hbs, List.getElem?_eq_getElem (by omega)] at h2
    exact (Option.some.inj h2).symm
  have hb12' : b12 = bs.val[12] := hb12v
  have hb13' : b13 = bs.val[13] := hb13v
  have hb14' : b14 = bs.val[14] := hb14v
  have hb15' : b15 = bs.val[15] := hb15v
  interval_cases j
  · rfl
  · rfl
  · rw [hget 12 (by decide), ← hb12']; rfl
  · rw [hget 13 (by decide), ← hb13']; rfl
  · rw [hget 14 (by decide), ← hb14']; rfl
  · rw [hget 15 (by decide), ← hb15']; rfl

theorem write_header_spec (out : Slice U8) (dst src : Std.Array U8 6#usize) (kind : U16)
    (h : 14 ≤ out.length) :
    ∃ out', write_header out dst src kind = ok out' ∧
      out'.val = dst.val ++ src.val ++ (core.num.U16.to_be_bytes kind).val ++ out.val.drop 14 ∧
      out'.length = out.length := by
  obtain ⟨out', hout', hv⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.write_header_spec out dst src kind h)
  refine ⟨out', hout', hv, ?_⟩
  have hd : dst.val.length = 6 := dst.property
  have hs : src.val.length = 6 := src.property
  have hk : (core.num.U16.to_be_bytes kind).val.length = 2 := (core.num.U16.to_be_bytes kind).property
  simp only [Slice.length] at h ⊢
  rw [hv]
  simp only [List.length_append, List.length_drop, hd, hs, hk]
  omega

theorem ipv6_header_bytes (dst src : _root_.Link.Eth.Mac) (d : _root_.Link.Bytes) :
    _root_.Link.Eth.header ⟨dst, src, none, .typed _root_.Link.Eth.etherTypeIPv6 d⟩ =
      dst.toList ++ src.toList ++ (core.num.U16.to_be_bytes IPV6).val.map _root_.Link.ofWire := by
  have e : (IPV6 : U16).val = _root_.Link.Eth.etherTypeIPv6 := by
    simp [LinkEffect.ipv6_eq, _root_.Link.Eth.etherTypeIPv6]
  simp only [_root_.Link.Eth.header, _root_.Link.Eth.Client.lengthType, List.append_nil,
    _root_.Link.u16, LinkStationSend.to_be16, e]

/-- What `ndwire_fixed_len_spec` gives about `n`. -/
structure NdwireFixedLenSpecPost (header : fictionet_proto_link.ndp.Header) (n : Aeneas.Std.Usize) : Prop where
  run : ndwire.fixed_len header = ok n
  len_eq : n.val = (LinkNdEmitRfc.kindOf header).fixedLen
  len_le : n.val ≤ 40
  rs_len : (header = .RouterSolicitation → n = 8#usize)
  ns_len : (∀ t, header = .NeighborSolicitation t → n = 24#usize)
  na_len : (∀ r s o t, header = .NeighborAdvertisement r s o t → n = 24#usize)

theorem ndwire_fixed_len_spec (header : fictionet_proto_link.ndp.Header) :
    ∃ n, NdwireFixedLenSpecPost header n := by
  cases header with
  | RouterSolicitation =>
    exact ⟨8#usize, { run := rfl,
                      len_eq := rfl,
                      len_le := by decide,
                      rs_len := (fun _ => rfl),
                      ns_len := (fun _ h => by cases h),
                      na_len := (fun _ _ _ _ h => by cases h) }⟩
  | RouterAdvertisement _ _ _ _ _ _ =>
    exact ⟨16#usize, { run := rfl,
                       len_eq := rfl,
                       len_le := by decide,
                       rs_len := (fun h => by cases h),
                       ns_len := (fun _ h => by cases h),
                       na_len := (fun _ _ _ _ h => by cases h) }⟩
  | NeighborSolicitation _ =>
    exact ⟨24#usize, { run := rfl,
                       len_eq := rfl,
                       len_le := by decide,
                       rs_len := (fun h => by cases h),
                       ns_len := (fun _ _ => rfl),
                       na_len := (fun _ _ _ _ h => by cases h) }⟩
  | NeighborAdvertisement _ _ _ _ =>
    exact ⟨24#usize, { run := rfl,
                       len_eq := rfl,
                       len_le := by decide,
                       rs_len := (fun h => by cases h),
                       ns_len := (fun _ h => by cases h),
                       na_len := (fun _ _ _ _ _ => rfl) }⟩
  | Redirect _ _ =>
    exact ⟨40#usize, { run := rfl,
                       len_eq := rfl,
                       len_le := by decide,
                       rs_len := (fun h => by cases h),
                       ns_len := (fun _ h => by cases h),
                       na_len := (fun _ _ _ _ h => by cases h) }⟩

/-- Option octet length for an `NdOut`. -/
def optLen (out : ndwire.NdOut) : Nat :=
  match out.option with
  | .Nothing => 0
  | .Source => 8
  | .Target => 8
  | .Nonce => 8

/-- What `ndwire_packet_len_spec` gives about `n`. -/
structure NdwirePacketLenSpecPost (out : ndwire.NdOut) (n : Aeneas.Std.Usize) : Prop where
  run : ndwire.packet_len out = ok n
  len_val : n.val = 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out
  len_ge : 48 ≤ n.val
  len_le : n.val ≤ 88

theorem ndwire_packet_len_spec (out : ndwire.NdOut) :
    ∃ n, NdwirePacketLenSpecPost out n := by
  obtain ⟨fl, fl_post⟩ := ndwire_fixed_len_spec out.header
  have hfl := fl_post.run
  have hflv := fl_post.len_eq
  have hfl40 := fl_post.len_le
  have hfl8 : 8 ≤ fl.val := by
    rw [hflv]
    cases out.header <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
  obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := fl) (by scalar_tac))
  have hi1_eq : i1.val = 40 + fl.val := by omega
  cases ho : out.option with
  | Nothing =>
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 0#usize) (by scalar_tac))
    have hn_eq : n.val = i1.val := by simpa using hnv
    refine ⟨n, { run := ?_, len_val := ?_, len_ge := by omega, len_le := by omega }⟩
    · unfold ndwire.packet_len
      simp only [Std.bind_ok, hfl, hi1, hn, ho]
    · simp only [optLen, ho]; omega
  | Source | Target | Nonce =>
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 8#usize) (by scalar_tac))
    have hn_eq : n.val = i1.val + 8 := by simpa using hnv
    refine ⟨n, { run := ?_, len_val := ?_, len_ge := by omega, len_le := by omega }⟩
    · unfold ndwire.packet_len
      simp only [Std.bind_ok, hfl, hi1, hn, ho]
    · simp only [optLen, ho]; omega

theorem dad_probe_eq (o : nd.Own) (group : U128) (mac : Std.Array U8 6#usize)
    (groupRun : nd.solicited_node o.address = ok group) (macRun : nd.group_link group = ok mac) :
    discovery.dad_probe o = ok
    { header := .NeighborSolicitation o.address
      source := 0#u128, destination := group, «to» := mac,
      option := if o.nonce != 0#u64 then .Nonce else .Nothing, anycast_at := .Never } := by
  unfold discovery.dad_probe
  rw [groupRun, Std.bind_ok, macRun, Std.bind_ok]
  by_cases empty : o.nonce = 0#u64 <;> simp [empty]

theorem dad_probe_opt_len (o : nd.Own) (group : U128) (mac : Std.Array U8 6#usize) :
    optLen
    { header := .NeighborSolicitation o.address
      source := 0#u128
      destination := group, «to» := mac, anycast_at := .Never,
      option := if o.nonce != 0#u64 then .Nonce else .Nothing } =
      if o.nonce = 0#u64 then 0 else 8 := by
  by_cases empty : o.nonce = 0#u64 <;> simp [optLen, empty]

/-- A successful DAD send updates the selected own entry and the next due time. -/
theorem emit_dad_own_update {s s' : lm.State} {now : U64} {idx : Usize} {out out' : Slice U8}
    (run : discovery.Link.emit_dad lm.mem s now idx out = ok (s', out')) :
    ∃ (tested : nd.Own) (back : nd.Own → Slice nd.Own) (sent : U32) (deadline due : U64),
      Slice.index_mut_usize s.nd.own.to_slice idx = ok (tested, back) ∧
      tested.dad.sent + 1#u32 = ok sent ∧
      let updated : nd.Own :=
        { tested with
          dad := { sent := sent }
          deadline := deadline
          last := now
          refused := .Never }
      { s with nd.own := arrayMutBack s.nd.own (back updated), due := due } = s' := by
  unfold discovery.Link.emit_dad at run
  iterate 5 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  simp only [lift, Std.bind_ok] at run
  obtain ⟨deadline, -, run⟩ := Library.bind_ok_inv run
  simp only [link_places, Std.bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨tested, back⟩, selected, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨sent, incremented, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, -, run⟩ := Library.bind_ok_inv run
  exact ⟨tested, back, sent, deadline, due, selected, incremented, (Prod.mk.inj (Result.ok_injective run)).1⟩

/-- What `owed_len_of_spec` gives about `n`. -/
structure OwedLenOfSpecPost (lm : _root_.Link.Calls.LinkMemory) (owed : Owed) (n : Aeneas.Std.Usize) : Prop where
  run : fictionet_layer_link.Link.owed_len_of lm.mem owed = ok n
  len_ge : 60 ≤ n.val
  len_le : n.val ≤ 102
  arp_len : (∀ a, owed = .Arp a → n = MIN_FRAME)
  nd_len : (∀ out, owed = .Nd out → ∃ pl, ndwire.packet_len out = ok pl ∧ n.val = 14 + pl.val)

theorem owed_len_of_spec (owed : Owed) :
    ∃ n, OwedLenOfSpecPost lm owed n := by
  cases owed with
  | Arp a =>
    have h60 : MIN_FRAME.val = 60 := by simp [LinkEffect.min_frame_eq]
    exact ⟨MIN_FRAME, { run := rfl, len_ge := (by omega), len_le := (by omega),
                        arp_len := (fun _ _ => rfl), nd_len := (fun _ h => by cases h) }⟩
  | Nd out =>
    obtain ⟨pl, pl_post⟩ := ndwire_packet_len_spec out
    have hpl := pl_post.run
    have hpl48 := pl_post.len_ge
    have hpl88 := pl_post.len_le
    have h14 : HEADER.val = 14 := by simp [LinkEffect.header_eq]
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by scalar_tac))
    have hn_eq : n.val = 14 + pl.val := by omega
    refine ⟨n, { run := ?_, len_ge := by omega, len_le := by omega,
                 arp_len := (fun _ h => by cases h), nd_len := fun out' h => ?_ }⟩
    · unfold fictionet_layer_link.Link.owed_len_of
      simp only [hpl, Std.bind_ok, hn]
    · cases h; exact ⟨pl, hpl, hn_eq⟩

private theorem ofWire_byte_eq (m : Nat) :
    _root_.Link.ofWire (Wire.byte m) = (m % 256).toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [LinkStationSend.ofWire_toNat, Wire.byte_val]
  simp [UInt8.toNat_ofNat']

theorem nonce_octets_spec (nonce : U64) :
    ∃ a : Std.Array U8 6#usize,
      ndwire.nonce_octets nonce = ok a ∧
      a.val = Wire.beBytes 6 nonce.val ∧
      a.val.map _root_.Link.ofWire = (_root_.Link.Nd.Host.nonceRawOption nonce.val).body := by
  let bytes := core.num.U64.to_be_bytes nonce
  have number : Wire.beNat bytes.val = nonce.val := by
    have digits := core.num.U64.to_be_bytes.step_spec nonce
    simp only [lift, WP.spec_ok] at digits
    have mapped : (nonce.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = nonce.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [show bytes = core.num.U64.to_be_bytes nonce from rfl, digits,
      ← CodecMeaning.fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 64) (by decide)]
    rfl
  have full : bytes.val = Wire.beBytes 8 nonce.val := by
    have inverse := Wire.beBytes_beNat bytes.val
    rw [bytes.property, number] at inverse
    exact inverse.symm
  have run : ndwire.nonce_octets nonce ⦃ res => res.val = Wire.beBytes 6 nonce.val ⦄ := by
    unfold ndwire.nonce_octets
    simp only [lift, Std.bind_ok]
    step*
    simp only [Std.Array.make_val]
    simp_all [bytes, Wire.beBytes, List.getElem_cons_zero, List.getElem_cons_succ]
  obtain ⟨a, ha, hval⟩ := LinkStationSend.ok_of_spec run
  refine ⟨a, ha, hval, ?_⟩
  rw [hval]
  simp only [Wire.beBytes, List.map_cons, List.map_nil, ofWire_byte_eq,
    _root_.Link.Nd.Host.nonceRawOption]
  norm_num

theorem six_octet_option_spec (kind : U8) (data : Std.Array U8 6#usize) :
    ∃ a : Std.Array U8 8#usize,
      ndwire.six_octet_option kind data = ok a ∧
      a.val = [kind, 1#u8] ++ data.val := by
  have hl : data.val.length = 6 := data.property
  obtain ⟨b0, b1, b2, b3, b4, b5, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 : U8, data.val = [b0, b1, b2, b3, b4, b5] := by
    match h : data.val, hl with
    | [x0, x1, x2, x3, x4, x5], _ => exact ⟨x0, x1, x2, x3, x4, x5, rfl⟩
  have hidx : ∀ (k : Usize) (hk : k.val < 6),
      Std.Array.index_usize data k = ok (data.val[k.val]'(by omega)) :=
    fun k hk => LinkNdHostRfc.index6 data k hk
  let arr := Std.Array.make 8#usize [kind, 1#u8, b0, b1, b2, b3, b4, b5]
  refine ⟨arr, ?_, by simp [arr, Std.Array.make, Std.Array.from_val, hb]⟩
  unfold ndwire.six_octet_option
  simp only [hidx 0#usize (by decide), hidx 1#usize (by decide), hidx 2#usize (by decide),
    hidx 3#usize (by decide), hidx 4#usize (by decide), hidx 5#usize (by decide),
    Std.bind_ok, hb, arr]
  rfl

/-- Expected wire octets for the single option of `out`. -/
def optBytes (out : ndwire.NdOut) (link : Std.Array U8 6#usize) : List U8 :=
  match out.option with
  | .Nothing => []
  | .Source => [1#u8, 1#u8] ++ link.val
  | .Target => [2#u8, 1#u8] ++ link.val
  | .Nonce => [14#u8, 1#u8] ++ link.val

/-- Expected `RawOption` list for `out`. -/
def optRawList (out : ndwire.NdOut) (link : Std.Array U8 6#usize) : List _root_.Link.Nd.RawOption :=
  match out.option with
  | .Nothing => []
  | .Source => [⟨1, 1, link.val.map _root_.Link.ofWire⟩]
  | .Target => [⟨2, 1, link.val.map _root_.Link.ofWire⟩]
  | .Nonce => [⟨14, 1, link.val.map _root_.Link.ofWire⟩]

theorem optBytes_length (out : ndwire.NdOut) (link : Std.Array U8 6#usize) :
    (optBytes out link).length = optLen out := by
  have hl : link.val.length = 6 := link.property
  cases ho : out.option <;> simp [optBytes, optLen, ho, hl]

theorem optRawList_flatMap (out : ndwire.NdOut) (link : Std.Array U8 6#usize) :
    (optRawList out link).flatMap _root_.Link.Nd.RawOption.bytes =
      (optBytes out link).map _root_.Link.ofWire := by
  have h1 : UInt8.ofNat 1 = _root_.Link.ofWire 1#u8 := by decide
  have h2 : UInt8.ofNat 2 = _root_.Link.ofWire 2#u8 := by decide
  have h14 : UInt8.ofNat 14 = _root_.Link.ofWire 14#u8 := by decide
  cases ho : out.option <;>
    simp [optRawList, optBytes, ho, _root_.Link.Nd.RawOption.bytes, h1, h2, h14]

theorem optRawList_senderOk (out : ndwire.NdOut) (link : Std.Array U8 6#usize) :
    ∀ o ∈ optRawList out link, _root_.Link.Nd.optionSenderOk o := by
  have hl : link.val.length = 6 := link.property
  cases ho : out.option with
  | Nothing => intro o h; simp [optRawList, ho] at h
  | Source =>
    intro o h
    simp only [optRawList, ho, List.mem_singleton] at h
    rcases h with rfl
    refine ⟨by simp, by simp, by simp, by simp [hl], fun _ => ⟨rfl, by simp [hl]⟩,
      fun h => by simp [_root_.Link.Nd.optPrefixInfo] at h,
      fun h => by simp [_root_.Link.Nd.optRedirectedHeader] at h,
      fun h => by simp [_root_.Link.Nd.optMtu] at h⟩
  | Target =>
    intro o h
    simp only [optRawList, ho, List.mem_singleton] at h
    rcases h with rfl
    refine ⟨by simp, by simp, by simp, by simp [hl], fun _ => ⟨rfl, by simp [hl]⟩,
      fun h => by simp [_root_.Link.Nd.optPrefixInfo] at h,
      fun h => by simp [_root_.Link.Nd.optRedirectedHeader] at h,
      fun h => by simp [_root_.Link.Nd.optMtu] at h⟩
  | Nonce =>
    intro o h
    simp only [optRawList, ho, List.mem_singleton] at h
    subst h
    simp [_root_.Link.Nd.optionSenderOk, _root_.Link.Nd.optSourceLinkAddr,
      _root_.Link.Nd.optTargetLinkAddr, _root_.Link.Nd.optPrefixInfo, _root_.Link.Nd.optRedirectedHeader,
      _root_.Link.Nd.optMtu, hl]

theorem isUnspecified_eq_iff (a : _root_.Link.Nd.Ip6) :
    _root_.Link.Nd.isUnspecified a = true ↔ a = _root_.Link.Nd.unspecified := by
  constructor
  · intro h
    have hall : ∀ (i : Nat) (hi : i < 16), a[i] = 0 := by
      simpa [_root_.Link.Nd.isUnspecified] using h
    have h0 : ∀ (j : Fin 16), _root_.Link.Nd.unspecified[j.val] = 0 := by decide
    apply Vector.ext
    intro i hi
    rw [hall i hi, (h0 ⟨i, hi⟩).symm]
  · rintro rfl; decide

theorem optRawList_linkAddrOk (out : ndwire.NdOut) (link : Std.Array U8 6#usize)
    (s : _root_.Link.Nd.Sender) (cause : _root_.Link.Nd.Cause) (k : _root_.Link.Nd.Kind)
    (hmac : out.option = .Source ∨ out.option = .Target →
      link.val.map _root_.Link.ofWire = s.mac.toList)
    (hk : out.option = .Target → k = .neighborAdvertisement) :
    ∀ o ∈ optRawList out link, _root_.Link.Nd.linkAddrOk s cause k o := by
  cases ho : out.option with
  | Nothing => intro o h; simp [optRawList, ho] at h
  | Source =>
    intro o h
    simp only [optRawList, ho, List.mem_singleton] at h; subst h
    exact ⟨fun _ => hmac (Or.inl ho), fun h => by simp [_root_.Link.Nd.optTargetLinkAddr] at h⟩
  | Target =>
    intro o h
    simp only [optRawList, ho, List.mem_singleton] at h; subst h
    refine ⟨fun h => by simp [_root_.Link.Nd.optSourceLinkAddr] at h, fun _ => ?_⟩
    rw [hk ho]; exact hmac (Or.inr ho)
  | Nonce =>
    intro o h
    simp only [optRawList, ho, List.mem_singleton] at h; subst h
    exact ⟨fun h => by simp [_root_.Link.Nd.optSourceLinkAddr] at h,
      fun h => by simp [_root_.Link.Nd.optTargetLinkAddr] at h⟩

theorem opts_eq_optRawList (out : ndwire.NdOut) (link : Std.Array U8 6#usize)
    (opts : List _root_.Link.Nd.RawOption)
    (hflat : opts.flatMap _root_.Link.Nd.RawOption.bytes = (optBytes out link).map _root_.Link.ofWire)
    (hok : ∀ o ∈ opts, _root_.Link.Nd.optionSenderOk o) :
    opts = optRawList out link := by
  have hl : link.val.length = 6 := link.property
  have hraw_len : ∀ o ∈ opts, (_root_.Link.Nd.RawOption.bytes o).length = 8 * o.len ∧ 8 ≤ 8 * o.len := by
    intro o ho
    obtain ⟨_, hge1, _, hbl, _⟩ := hok o ho
    simp only [_root_.Link.Nd.RawOption.bytes, List.length_cons, hbl]
    omega
  cases hopt : out.option with
  | Nothing =>
    simp only [optBytes, optRawList, hopt, List.map_nil] at hflat ⊢
    cases opts with
    | nil => rfl
    | cons o rest =>
      have hlen := congrArg List.length hflat
      have h8 := (hraw_len o (List.mem_cons_self ..)).1
      have hge := (hraw_len o (List.mem_cons_self ..)).2
      simp only [List.flatMap_cons, List.length_append, List.length_nil] at hlen
      omega
  | Source | Target | Nonce =>
    cases opts with
    | nil =>
      have hlen := congrArg List.length hflat
      simp [optBytes, hopt, hl] at hlen
    | cons o rest =>
      have hlen := congrArg List.length hflat
      simp only [List.flatMap_cons, List.length_append, List.length_map, optBytes, hopt,
        List.length_cons, List.length_nil, hl] at hlen
      have ⟨ho_len, ho_ge⟩ := hraw_len o (List.mem_cons_self ..)
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons o2 r2 =>
          have ⟨ho2_len, ho2_ge⟩ := hraw_len o2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          simp only [List.flatMap_cons, List.length_append] at hlen
          omega
      subst hrest_nil
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, _root_.Link.Nd.RawOption.bytes,
        optBytes, hopt, List.cons_append, List.nil_append, List.map_cons, List.cons.injEq] at hflat
      have hlt256 : o.type < 256 := (hok o (List.mem_cons_self ..)).1
      have hlen1 : o.len = 1 := by omega
      have h1 := congrArg UInt8.toNat hflat.1
      have hnat : (UInt8.ofNat o.type).toNat = o.type := by
        simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt256]
      rw [hnat, LinkStationSend.ofWire_toNat] at h1
      cases o with
      | mk ty ln bd =>
        simp only at h1 hlen1 hflat
        simp only [optRawList, hopt, List.cons.injEq, and_true]
        rw [h1, hlen1, hflat.2.2]; rfl

theorem array_index_range_to_spec (arr : Std.Array U8 8#usize) (len : Usize) (hlen : len.val ≤ 8) :
    ∃ sl : Slice U8,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) arr { «end» := len } = ok sl ∧
      sl.val = arr.val.take len.val := by
  have h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) arr { «end» := len } =
      core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := len } arr.to_slice := rfl
  rw [h]
  obtain ⟨sl, hsl, hslv⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := len }
      arr.to_slice (by simp [Slice.length, Array.val_to_slice, arr.property]; exact hlen))
  exact ⟨sl, hsl, by simpa [Array.val_to_slice] using hslv.1⟩

theorem bind_pair_ok {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [Std.bind_ok]; rfl

theorem list_set_append_eq {α : Type} (l1 l2 : List α) (x y : α) :
    (l1 ++ x :: l2).set l1.length y = l1 ++ y :: l2 := by
  induction l1 with
  | nil => rfl
  | cons a tail ih => simp [ih]

/-- What `option_slice_spec` gives about `arr`, `len`, `sl`. -/
structure OptionSliceSpecPost (out : ndwire.NdOut) (link : Std.Array U8 6#usize) (arr : Std.Array U8 8#usize) (len : Usize) (sl : Slice U8) : Prop where
  run : ndwire.option_octets out link = ok (arr, len)
  sliced : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) arr { «end» := len } = ok sl
  bytes_eq : sl.val = optBytes out link

theorem option_slice_spec (out : ndwire.NdOut) (link : Std.Array U8 6#usize) :
    ∃ (arr : Std.Array U8 8#usize) (len : Usize) (sl : Slice U8), OptionSliceSpecPost out link arr len sl := by
  have six (kind : U8)
      (read : ∀ arr, ndwire.six_octet_option kind link = ok arr → ndwire.option_octets out link = ok (arr, 8#usize))
      (bytes : optBytes out link = [kind, 1#u8] ++ link.val) :
      ∃ arr len sl, OptionSliceSpecPost out link arr len sl := by
    obtain ⟨arr, encoded, octets⟩ := six_octet_option_spec kind link
    obtain ⟨sl, sliced, val⟩ := array_index_range_to_spec arr 8#usize (by decide)
    refine ⟨arr, 8#usize, sl, ⟨read arr encoded, sliced, ?_⟩⟩
    rw [val, List.take_of_length_le (by rw [arr.property]), octets, bytes]
  cases ho : out.option with
  | Nothing =>
    let arr := Std.Array.repeat 8#usize 0#u8
    obtain ⟨sl, hsl, hslv⟩ := array_index_range_to_spec arr 0#usize (by decide)
    refine ⟨arr, 0#usize, sl, { run := by simp [ndwire.option_octets, ho, arr],
                                sliced := hsl,
                                bytes_eq := ?_ }⟩
    simp [optBytes, ho, hslv]
  | Source =>
    exact six fictionet_proto_link.ndp.option.SOURCE_LINK_LAYER
      (fun _ h => by simp [ndwire.option_octets, ho, h])
      (by simp [optBytes, ho, LinkWire.option_source_link_layer_eq])
  | Target =>
    exact six fictionet_proto_link.ndp.option.TARGET_LINK_LAYER
      (fun _ h => by simp [ndwire.option_octets, ho, h])
      (by simp [optBytes, ho, LinkWire.option_target_link_layer_eq])
  | Nonce =>
    exact six fictionet_proto_link.ndp.option.NONCE
      (fun _ h => by simp [ndwire.option_octets, ho, h])
      (by simp [optBytes, ho, LinkWire.option_nonce_eq])

/-- `q.nd.sender c` is well-formed up to `c.station.deviceMtu` under `StateInv c s q`. -/
theorem sender_wellFormed {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    (q.nd.sender c).WellFormedUpTo c.deviceMtu := by
  have hown_len : s.nd.own_len.val ≤ 4 := inv.own_len_le
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hmem_own : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val,
      o.address ≠ 0#u128 ∧ o.address ≠ 1#u128 ∧ o.address.val / 2 ^ 120 ≠ 0xff := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    rw [List.length_take, hown4] at hi
    have hi_lt : i < s.nd.own_len.val := by omega
    rw [List.getElem_take]
    exact inv.own_nonzero i hi_lt _ (List.getElem?_eq_getElem (by omega))
  have hass_mem : ∀ a, q.nd.assigned a = true →
      ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned ∧ ip6Of o.address = a := by
    intro a ha
    simp only [_root_.Link.Calls.NdState.assigned, inv.own_eq, List.any_eq_true,
      List.mem_filterMap] at ha
    obtain ⟨x, ⟨o, ho, hfm⟩, hx⟩ := ha
    cases hst : o.state <;> simp only [hst, Option.some.injEq, reduceCtorEq] at hfm
    · subst hfm; simp at hx
    · subst hfm; simp only [Bool.and_true, beq_iff_eq] at hx
      exact ⟨o, ho, hst, hx⟩
  have htent_mem : ∀ a, q.nd.tentative a = true →
      ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Tentative ∧ ip6Of o.address = a := by
    intro a ht
    simp only [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test,
      Option.isSome_iff_exists, inv.own_eq, List.findSome?_eq_some_iff] at ht
    obtain ⟨d, pre, x, post, hsplit, hx, -⟩ := ht
    have hx_mem : x ∈ q.nd.own := by rw [inv.own_eq, hsplit]; simp
    rw [inv.own_eq, List.mem_filterMap] at hx_mem
    obtain ⟨o, ho, hfm⟩ := hx_mem
    cases hst : o.state <;> simp only [hst, Option.some.injEq, reduceCtorEq] at hfm
    · subst hfm
      by_cases heq : ip6Of o.address = a
      · exact ⟨o, ho, hst, heq⟩
      · simp [heq] at hx
    · subst hfm
      by_cases heq : ip6Of o.address = a <;> simp [heq] at hx
  refine ⟨?_, ?_, c.station.recog.station_individual, ?_, ?_⟩
  · rw [show (q.nd.sender c).linkMtu = q.nd.vars.linkMtu from rfl, inv.vars_eq]
    exact inv.mtu_bounds.1
  · rw [show (q.nd.sender c).linkMtu = q.nd.vars.linkMtu from rfl, inv.vars_eq, inv.device_mtu_eq]
    exact inv.mtu_bounds.2
  · intro a ha
    have hex : ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, ip6Of o.address = a := by
      rcases ha with ha | hfalse | ht
      · obtain ⟨o, ho, -, heq⟩ := hass_mem a ha; exact ⟨o, ho, heq⟩
      · exact False.elim hfalse
      · obtain ⟨o, ho, -, heq⟩ := htent_mem a ht; exact ⟨o, ho, heq⟩
    obtain ⟨o, ho, rfl⟩ := hex
    obtain ⟨h0, h1, hm⟩ := hmem_own o ho
    rw [isUnspecified_ip6Of, isLoopback_ip6Of, isMulticast_ip6Of]
    simp only [h0, h1, hm, decide_false, and_self]
  · intro a ht ha
    obtain ⟨o1, ho1, hst1, heq1⟩ := htent_mem a ht
    obtain ⟨o2, ho2, hst2, heq2⟩ := hass_mem a ha
    have haddr : o1.address = o2.address := ip6Of_inj (heq1.trans heq2.symm)
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem ho1
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem ho2
    have hi_eq : i1 = i2 := by
      have hnd := inv.own_nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have hlen1 : i1 < ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length := by
        rw [List.length_map]; exact hi1
      have hlen2 : i2 < ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length := by
        rw [List.length_map]; exact hi2
      have hge := @hnd ⟨i1, hlen1⟩ ⟨i2, hlen2⟩ (by
        simp only [List.getElem_map]
        exact haddr)
      exact Fin.mk.inj hge
    subst hi_eq
    rw [hst1] at hst2; cases hst2

/-- `q.nd.solicitationSender c` is well-formed up to `c.deviceMtu` under `StateInv c s q`. -/
theorem solicitationSender_wellFormed {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    (q.nd.solicitationSender c).WellFormedUpTo c.deviceMtu := by
  have hwf := sender_wellFormed inv
  have hsub : ∀ a, q.nd.assignedUnicast a = true → q.nd.assigned a = true := by
    intro a ha
    unfold _root_.Link.Calls.NdState.assignedUnicast at ha
    unfold _root_.Link.Calls.NdState.assigned
    rw [List.any_eq_true] at ha ⊢
    obtain ⟨o, ho, hp⟩ := ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨o, ho, by simp [hp.1.1, hp.2]⟩
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun a ha => hwf.2.2.2.1 a ?_, fun a ht ha => hwf.2.2.2.2 a ht (hsub a ha)⟩
  rcases ha with ha | hf | ht
  · exact Or.inl (hsub a ha)
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr ht)

/-- Packet and sender obligations shared by the IPv6 and Ethernet writers. -/
def WritePreconditions (out : ndwire.NdOut) (data : Std.Array U8 6#usize)
    (s : _root_.Link.Nd.Sender) (cause : _root_.Link.Nd.Cause) : Prop :=
  let ip : _root_.Link.Nd.IpFields :=
    ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩
  let opts := optRawList out data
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
    (match cause with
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
    | _ => False)
  | _ => False

/-- Build a witness ICMPv6 buffer with the right checksum for `LinkNdFixed.wireOf c H ++ opts`,
showing that if the policy for `Encodes` holds, `PutMessage.new` MUST succeed (cannot return `.Err`),
and therefore `ndwire.writable out link = ok true` and `PutMessage.new` returns `.Ok pm` whose
emitted bytes satisfy `Link.Nd.Encodes`. -/
theorem ndwire_put_message_ok
    (out : ndwire.NdOut) (link : Std.Array U8 6#usize)
    (s : _root_.Link.Nd.Sender) (cause : _root_.Link.Nd.Cause)
    (hwf : s.WellFormed)
    (hmac : out.option = .Source ∨ out.option = .Target →
      link.val.map _root_.Link.ofWire = s.mac.toList)
    (hk_opt : out.option = .Target → (LinkNdEmitRfc.kindOf out.header) = .neighborAdvertisement)
    (hspec_ok : WritePreconditions out link s cause) :
    let ip : _root_.Link.Nd.IpFields :=
      ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩
    ∃ (arr : Std.Array U8 8#usize) (len : Usize) (sl : Slice U8)
      (pm : fictionet_proto_link.ndp.PutMessage) (W : List U8),
      ndwire.option_octets out link = ok (arr, len) ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) arr { «end» := len } = ok sl ∧
      sl.val = optBytes out link ∧
      fictionet_proto_link.ndp.PutMessage.new
        { source := out.source, destination := out.destination,
          hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
          extension_length := 0#usize, security_overhead := 0#usize,
          checksum_destination := none } out.header sl = ok (.Ok pm) ∧
      ndwire.writable out link = ok true ∧
      CodecMeaning.Writes fictionet_proto_link.ndp.PutMessage.Insts.Fictionet_codecEmitEmit pm W ∧
      W.length = (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ∧
      _root_.Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf out.header) (optRawList out link)
        ip (W.map _root_.Link.ofWire) := by
  intro ip
  obtain ⟨arr, len, sl, option_slice_post⟩ := option_slice_spec out link
  have hoop := option_slice_post.run
  have hsl := option_slice_post.sliced
  have hslv := option_slice_post.bytes_eq
  let env : fictionet_proto_link.ndp.Envelope :=
    { source := out.source, destination := out.destination,
      hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
      extension_length := 0#usize, security_overhead := 0#usize,
      checksum_destination := none }
  have hhop : ip.hopLimit = env.hop_limit.val := by
    simp [ip, env, LinkWire.hop_limit_eq]
  obtain ⟨r, hr, hrspec⟩ := LinkRfc.nd_put_message_rfc env out.header sl ip
    rfl rfl hhop rfl rfl
  have hkind_eq : (LinkNdEmitRfc.bodyOf out.header).kind = LinkNdEmitRfc.kindOf out.header := by
    cases out.header <;> rfl
  have hlen_bound : (LinkNdEmitRfc.bodyOf out.header).kind.fixedLen + sl.val.length ≤ 4294967295 := by
    rw [hkind_eq, hslv, optBytes_length]
    cases hh : out.header <;> cases ho : out.option <;>
      simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, ho]
  cases r with
  | Err e =>
    exfalso
    -- Construct a concrete witness `icmp` meeting `Link.Nd.Encodes`
    let cNat := 65535 - _root_.Link.Nd.onesSum
      (_root_.Link.Nd.pseudoHeader ip.src ip.pseudoDestination
          (LinkNdFixed.wireOf 0#u16 out.header ++ sl.val).length ++
        (LinkNdFixed.wireOf 0#u16 out.header ++ sl.val).map _root_.Link.ofWire)
    let c : U16 := BitVec.ofNat 16 cNat #uscalar
    have hc_lt : cNat < 65536 := by omega
    have hc_val : c.val = cNat := by
      show (BitVec.ofNat 16 cNat).toNat = cNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]
    let W0 := LinkNdFixed.wireOf c out.header ++ sl.val
    let icmp0 := W0.map _root_.Link.ofWire
    have hfl_len : (LinkNdFixed.wireOf c out.header).length =
        (LinkNdEmitRfc.kindOf out.header).fixedLen := by
      rw [LinkNdFixed.wireOf_length, LinkNdEmitRfc.wireLen_val]
    have hdrop : icmp0.drop (LinkNdEmitRfc.bodyOf out.header).kind.fixedLen = sl.val.map _root_.Link.ofWire := by
      simp only [icmp0, W0, hkind_eq, List.map_append, List.drop_append]
      rw [List.drop_eq_nil_of_le (by rw [List.length_map, hfl_len]), List.nil_append,
        List.length_map, hfl_len, Nat.sub_self, List.drop_zero]
    have hreads := LinkNdEmitRfc.reads out.header c
    have hlen_icmp : icmp0.length = (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out := by
      rw [List.length_map, List.length_append, hfl_len, hslv, optBytes_length]
    have hbyte_pre : ∀ i < (LinkNdEmitRfc.kindOf out.header).fixedLen,
        _root_.Link.byteAt icmp0 i =
          _root_.Link.byteAt ((LinkNdFixed.wireOf c out.header).map _root_.Link.ofWire) i := by
      intro i hi
      simp only [icmp0, W0]
      exact LinkNdEmitRfc.byteAt_append_left _ _ i (by rw [hfl_len]; exact hi)
    have hfl_ge8 : 8 ≤ (LinkNdEmitRfc.kindOf out.header).fixedLen := by
      cases out.header <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
    have hty0 : _root_.Link.byteAt icmp0 0 = (LinkNdEmitRfc.kindOf out.header).type := by
      rw [hbyte_pre 0 (by omega)]
      have hk := hreads.kind
      generalize hx : _root_.Link.byteAt ((LinkNdFixed.wireOf c out.header).map _root_.Link.ofWire) 0 = b at hk ⊢
      unfold _root_.Link.Nd.kindOf at hk
      split at hk <;> simp at hk <;> rw [← hk] <;> rfl
    have hcd0 : _root_.Link.byteAt icmp0 1 = 0 := by
      rw [hbyte_pre 1 (by omega)]; exact hreads.code
    have hcsum0 : _root_.Link.be16At icmp0 2 = _root_.Link.Nd.checksumFor ip icmp0 := by
      unfold _root_.Link.be16At
      rw [hbyte_pre 2 (by omega), hbyte_pre 3 (by omega)]
      have h1 : _root_.Link.be16At ((LinkNdFixed.wireOf c out.header).map _root_.Link.ofWire) 2 = c.val :=
        hreads.checksum
      unfold _root_.Link.be16At at h1
      rw [h1, hc_val]
      exact (LinkNdEncode.checksumFor_wire_eq ip c out.header sl.val).symm
    have hres0 : _root_.Link.Nd.fixedReservedZero (LinkNdEmitRfc.kindOf out.header) icmp0 := by
      have hrv := hreads.reserved
      have hbp : ∀ i < (LinkNdEmitRfc.kindOf out.header).fixedLen,
          _root_.Link.byteAt icmp0 i =
            _root_.Link.byteAt ((LinkNdFixed.wireOf c out.header).map _root_.Link.ofWire) i :=
        hbyte_pre
      cases hh : out.header with
      | RouterSolicitation =>
        rw [hh] at hrv hbp
        intro i h4 h8
        rw [hbp i (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]; omega)]
        exact hrv i h4 h8
      | RouterAdvertisement _ _ _ _ _ _ =>
        exfalso; simp [WritePreconditions, hh, LinkNdEmitRfc.bodyOf] at hspec_ok
      | NeighborSolicitation _ =>
        rw [hh] at hrv hbp
        intro i h4 h8
        rw [hbp i (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]; omega)]
        exact hrv i h4 h8
      | NeighborAdvertisement _ _ _ _ =>
        rw [hh] at hrv hbp
        exact ⟨by rw [hbp 4 (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen])]; exact hrv.1,
          fun i h5 h8 => by rw [hbp i (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]; omega)]; exact hrv.2 i h5 h8⟩
      | Redirect _ _ =>
        exfalso; simp [WritePreconditions, hh, LinkNdEmitRfc.bodyOf] at hspec_ok
    have hbody0 : _root_.Link.Nd.bodyOf (LinkNdEmitRfc.kindOf out.header) icmp0 =
        LinkNdEmitRfc.bodyOf out.header := by
      have hb_pre := hreads.body
      have hbyte_take : ∀ i < (LinkNdEmitRfc.kindOf out.header).fixedLen,
          icmp0.getD i 0 = ((LinkNdFixed.wireOf c out.header).map _root_.Link.ofWire).getD i 0 := by
        intro i hi
        have h := hbyte_pre i hi
        unfold _root_.Link.byteAt at h
        exact UInt8.toNat_inj.mp h
      have hip6_eq : ∀ off, off + 16 ≤ (LinkNdEmitRfc.kindOf out.header).fixedLen →
          _root_.Link.Nd.ip6At icmp0 off =
            _root_.Link.Nd.ip6At ((LinkNdFixed.wireOf c out.header).map _root_.Link.ofWire) off := by
        intro off hoff
        apply Vector.ext; intro j hj
        simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn]
        exact hbyte_take (off + j) (by omega)
      cases hh : out.header with
      | RouterSolicitation => rfl
      | RouterAdvertisement _ _ _ _ _ _ => exfalso; simp [WritePreconditions, hh, LinkNdEmitRfc.bodyOf] at hspec_ok
      | NeighborSolicitation _ =>
        rw [hh] at hb_pre hip6_eq
        simp only [_root_.Link.Nd.bodyOf, LinkNdEmitRfc.kindOf] at hb_pre ⊢
        rw [hip6_eq 8 (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen])]; exact hb_pre
      | NeighborAdvertisement _ _ _ _ =>
        rw [hh] at hb_pre hbyte_pre hip6_eq
        simp only [_root_.Link.Nd.bodyOf, LinkNdEmitRfc.kindOf] at hb_pre ⊢
        rw [hbyte_pre 4 (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]),
          hip6_eq 8 (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen])]; exact hb_pre
      | Redirect _ _ => exfalso; simp [WritePreconditions, hh, LinkNdEmitRfc.bodyOf] at hspec_ok
    have henc0 : _root_.Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf out.header)
        (optRawList out link) ip icmp0 := by
      obtain ⟨hnu, hnl_d, hnl_s, hmtu, hpol⟩ := hspec_ok
      refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_, hcsum0, ?_, rfl, hnu, hnl_d, hnl_s, ?_, ?_⟩
      · rw [hkind_eq, hlen_icmp]; omega
      · rw [hkind_eq]; exact hty0
      · exact hcd0
      · rw [hkind_eq]; exact hbody0
      · rw [hdrop, hslv, optRawList_flatMap]
      · rw [hkind_eq]; exact hres0
      · intro o ho
        exact ⟨optRawList_senderOk out link o ho,
          optRawList_linkAddrOk out link s cause _ hmac (by rw [hkind_eq]; exact hk_opt) o ho⟩
      · simp only [_root_.Link.Nd.IpFields.packetSize, ip, List.length_nil, Nat.add_zero, hlen_icmp]
        omega
      · cases hh : out.header with
        | RouterSolicitation => simp only [hh, LinkNdEmitRfc.bodyOf] at hpol ⊢; exact hpol
        | RouterAdvertisement _ _ _ _ _ _ => simp only [hh, LinkNdEmitRfc.bodyOf] at hpol
        | NeighborSolicitation _ => simp only [hh, LinkNdEmitRfc.bodyOf] at hpol ⊢; exact hpol
        | NeighborAdvertisement _ _ _ _ =>
          simp only [hh, LinkNdEmitRfc.bodyOf] at hpol ⊢
          refine ⟨hpol.1, hpol.2.1, hpol.2.2.1, hpol.2.2.2.1, ?_⟩
          cases cause with
          | answers nsIp ns => exact hpol.2.2.2.2
          | _ => exact False.elim hpol.2.2.2.2
        | Redirect _ _ => simp only [hh, LinkNdEmitRfc.bodyOf] at hpol
    exact hrspec hlen_bound s cause (optRawList out link) icmp0 hdrop henc0
  | Ok pm =>
    obtain ⟨W, opts, hwrites, -, hlenW, -, -, -, -, hopts_flat, hopts_sl, -, -, hok_opts, -, henc_fn⟩ := hrspec
    have hopts_eq : opts = optRawList out link :=
      opts_eq_optRawList out link opts (by rw [← hopts_flat, hopts_sl, hslv]) hok_opts
    subst hopts_eq
    have hWlen : W.length = (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out := by
      have hlenW' : (W.map _root_.Link.ofWire).length =
          (LinkNdEmitRfc.bodyOf out.header).kind.fixedLen + sl.val.length := hlenW
      rw [List.length_map, hkind_eq, hslv, optBytes_length] at hlenW'
      exact hlenW'
    have hwr : ndwire.writable out link = ok true := by
      unfold ndwire.writable ndwire.sent_envelope
      have hr' : fictionet_proto_link.ndp.PutMessage.new
          { source := out.source, destination := out.destination,
            hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
            extension_length := 0#usize, security_overhead := 0#usize,
            checksum_destination := none } out.header sl = ok (.Ok pm) := hr
      rw [hoop, bind_pair_ok, Std.bind_ok, hsl, Std.bind_ok, hr', Std.bind_ok]
      rfl
    obtain ⟨hnu, hnl_d, hnl_s, hmtu, hpol⟩ := hspec_ok
    have henc : _root_.Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf out.header)
        (optRawList out link) ip (W.map _root_.Link.ofWire) := by
      apply henc_fn s cause hwf
      · simp only [_root_.Link.Nd.IpFields.packetSize, ip, List.length_nil, Nat.add_zero,
          List.length_map, hWlen]
        omega
      · intro o ho
        have hkk : (LinkNdEmitRfc.bodyOf out.header).kind = LinkNdEmitRfc.kindOf out.header := hkind_eq
        exact optRawList_linkAddrOk out link s cause _ hmac (fun h => by change (LinkNdEmitRfc.bodyOf out.header).kind = _; rw [hkk]; exact hk_opt h) o ho
      · cases hh : out.header with
        | RouterSolicitation => simp only [hh, LinkNdEmitRfc.bodyOf] at hpol ⊢; exact ⟨hpol.1, hpol.2.2⟩
        | RouterAdvertisement _ _ _ _ _ _ => simp only [hh, LinkNdEmitRfc.bodyOf] at hpol
        | NeighborSolicitation _ => simp only [hh, LinkNdEmitRfc.bodyOf] at hpol ⊢; exact ⟨hpol.1, hpol.2.1, hpol.2.2.2.2.2.2⟩
        | NeighborAdvertisement _ _ _ _ =>
          simp only [hh, LinkNdEmitRfc.bodyOf] at hpol ⊢
          refine ⟨hpol.1, hpol.2.1, ?_⟩
          cases cause with
          | answers nsIp ns => exact hpol.2.2.2.2
          | _ => exact False.elim hpol.2.2.2.2
        | Redirect _ _ => simp only [hh, LinkNdEmitRfc.bodyOf] at hpol
    exact ⟨arr, len, sl, pm, W, hoop, hsl, hslv, hr, hwr, (LinkRfc.writes_iff _ _ _).mpr hwrites,
      hWlen, henc⟩

/-- `ndwire.writable` accepts every valid NA, DAD NS, NUD NS, or RS message. -/
theorem ndwire_writable_spec {maxMtu : Nat}
    (out : ndwire.NdOut) (link : Std.Array U8 6#usize)
    (s : _root_.Link.Nd.Sender) (cause : _root_.Link.Nd.Cause)
    (hwf : s.WellFormedUpTo maxMtu)
    (hmac : out.option = .Source ∨ out.option = .Target →
      link.val.map _root_.Link.ofWire = s.mac.toList)
    (hk_opt : out.option = .Target → (LinkNdEmitRfc.kindOf out.header) = .neighborAdvertisement)
    (hspec_ok : WritePreconditions out link s cause) :
    ndwire.writable out link = ok true := by
  let s' : _root_.Link.Nd.Sender :=
    { s with linkMtu := max _root_.Link.Nd.minLinkMtu (min s.linkMtu _root_.Link.Nd.maxEthernetMtu) }
  have hwf' : s'.WellFormed :=
    ⟨le_max_left _ _, by dsimp only [s', _root_.Link.Nd.minLinkMtu, _root_.Link.Nd.maxEthernetMtu]; omega,
      hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
  have hlen88 : 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ≤ 88 := by
    cases out.header <;> cases ho : out.option <;>
      simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, ho]
  obtain ⟨_, _, _, _, _, _, _, _, _, hwr, -⟩ :=
    ndwire_put_message_ok out link s' cause hwf' hmac hk_opt
      ⟨hspec_ok.1, hspec_ok.2.1, hspec_ok.2.2.1,
        by have := hwf'.1; have : _root_.Link.Nd.minLinkMtu = 1280 := rfl; omega,
        hspec_ok.2.2.2.2⟩
  exact hwr

end LinkLayerNdWire
