import LinkLayer.Inv.State
import LinkLayer.Lemmas.Receive
import LinkLayer.Step.Arp
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.Nd.HostRfc
import LinkRfc

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

Proves the ND wire encoding and transmit paths of `ArrayLink` (`Link Mem`)
against `Link.Calls.Step`, `Link.Nd.EncodesInEthernet`, `Link.Nd.Ipv6Encodes`,
and `StateInv`:

1. ND wire helpers & Ethernet framing: `write_header_spec`, `ndwire_fixed_len_spec`,
   `ndwire_packet_len_spec`, `owed_len_of_spec`, `ndwire_writable_spec`,
   `ndwire_write_eth_spec`.
2. Emitting a queued ND NA (`Owed.Nd`): `owed_na_emit_spec`.
3. On-demand ND frame emission: `ready_dad_spec`, `ready_ns_spec`, `ready_rs_spec`,
   `nd_ready_len_spec`, `emit_dad_spec`, `emit_ns_spec`, `emit_rs_spec`,
   `write_nd_ready_spec`, and `next_due_spec`.
4. IPv6 `destination`, `stale_would_fill_active`, `header`, and `wrap`:
   `destination_v6_spec`, `stale_would_fill_active_spec`, `header_v6_spec`,
   `wrap_v6_eth_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdWire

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

theorem solicited_node_spec (a : U128) :
    ∃ g, nd.solicited_node a = ok g ∧
      ip6Of g = _root_.Link.Nd.solicitedNode (ip6Of a) ∧
      g.val / 2 ^ 120 = 0xff ∧
      g ≠ 0#u128 ∧ g ≠ 1#u128 := by
  unfold nd.solicited_node
  simp only [lift, Std.bind_ok]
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
  exact ⟨g, rfl, hip6, hdiv, hne0, hne1⟩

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
    simp [IPV6, _root_.Link.Eth.etherTypeIPv6]
  simp only [_root_.Link.Eth.header, _root_.Link.Eth.Client.lengthType, List.append_nil,
    _root_.Link.u16, LinkStationSend.to_be16, e]

theorem ndwire_fixed_len_spec (header : fictionet_proto_link.ndp.Header) :
    ∃ n, ndwire.fixed_len header = ok n ∧
      n.val = (LinkNdEmitRfc.kindOf header).fixedLen ∧
      n.val ≤ 40 ∧
      (header = .RouterSolicitation → n = 8#usize) ∧
      (∀ t, header = .NeighborSolicitation t → n = 24#usize) ∧
      (∀ r s o t, header = .NeighborAdvertisement r s o t → n = 24#usize) := by
  cases header with
  | RouterSolicitation =>
    exact ⟨8#usize, rfl, rfl, by decide, (fun _ => rfl), (fun _ h => by cases h),
      (fun _ _ _ _ h => by cases h)⟩
  | RouterAdvertisement _ _ _ _ _ _ =>
    exact ⟨16#usize, rfl, rfl, by decide, (fun h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ h => by cases h)⟩
  | NeighborSolicitation _ =>
    exact ⟨24#usize, rfl, rfl, by decide, (fun h => by cases h), (fun _ _ => rfl),
      (fun _ _ _ _ h => by cases h)⟩
  | NeighborAdvertisement _ _ _ _ =>
    exact ⟨24#usize, rfl, rfl, by decide, (fun h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ _ => rfl)⟩
  | Redirect _ _ =>
    exact ⟨40#usize, rfl, rfl, by decide, (fun h => by cases h), (fun _ h => by cases h),
      (fun _ _ _ _ h => by cases h)⟩

/-- Option octet length for an `NdOut`. -/
def optLen (out : ndwire.NdOut) : Nat :=
  match out.option with
  | .Nothing => 0
  | .Source => 8
  | .Target => 8

theorem ndwire_packet_len_spec (out : ndwire.NdOut) :
    ∃ n, ndwire.packet_len out = ok n ∧
      n.val = 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ∧
      48 ≤ n.val ∧ n.val ≤ 88 := by
  unfold ndwire.packet_len
  obtain ⟨fl, hfl, hflv, hfl40, -, -, -⟩ := ndwire_fixed_len_spec out.header
  have hfl8 : 8 ≤ fl.val := by
    rw [hflv]
    cases out.header <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [ndwire.IPV6_HEADER]
  obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := fl) (by scalar_tac))
  have hi1_eq : i1.val = 40 + fl.val := by omega
  cases ho : out.option with
  | Nothing =>
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 0#usize) (by scalar_tac))
    have hn_eq : n.val = i1.val := by simpa using hnv
    refine ⟨n, ?_, ?_, by omega, by omega⟩
    · simp only [Std.bind_ok, hfl, hi1, hn]
    · simp only [optLen, ho]; omega
  | Source | Target =>
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 8#usize) (by scalar_tac))
    have hn_eq : n.val = i1.val + 8 := by simpa using hnv
    refine ⟨n, ?_, ?_, by omega, by omega⟩
    · simp only [Std.bind_ok, hfl, hi1, hn]
    · simp only [optLen, ho]; omega

theorem owed_len_of_spec (owed : Owed) :
    ∃ n, fictionet_layer_link.Link.owed_len_of Mem owed = ok n ∧
      60 ≤ n.val ∧ n.val ≤ 1514 ∧
      (∀ a, owed = .Arp a → n = MIN_FRAME) ∧
      (∀ out, owed = .Nd out → ∃ pl, ndwire.packet_len out = ok pl ∧ n.val = 14 + pl.val) := by
  cases owed with
  | Arp a =>
    have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
    refine ⟨MIN_FRAME, rfl, by omega, by omega, (fun _ _ => rfl), (fun _ h => by cases h)⟩
  | Nd out =>
    unfold fictionet_layer_link.Link.owed_len_of
    obtain ⟨pl, hpl, -, hpl48, hpl88⟩ := ndwire_packet_len_spec out
    have h14 : HEADER.val = 14 := by simp [HEADER]
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by scalar_tac))
    have hn_eq : n.val = 14 + pl.val := by omega
    refine ⟨n, ?_, by omega, by omega, (fun _ h => by cases h), fun out' h => ?_⟩
    · simp only [hpl, Std.bind_ok, hn]
    · cases h; exact ⟨pl, hpl, hn_eq⟩

/-- Expected wire octets for the single link-layer address option of `out`. -/
def optBytes (out : ndwire.NdOut) (link : Std.Array U8 6#usize) : List U8 :=
  match out.option with
  | .Nothing => []
  | .Source => [1#u8, 1#u8] ++ link.val
  | .Target => [2#u8, 1#u8] ++ link.val

/-- Expected `RawOption` list for `out`. -/
def optRawList (out : ndwire.NdOut) (link : Std.Array U8 6#usize) : List _root_.Link.Nd.RawOption :=
  match out.option with
  | .Nothing => []
  | .Source => [⟨1, 1, link.val.map _root_.Link.ofWire⟩]
  | .Target => [⟨2, 1, link.val.map _root_.Link.ofWire⟩]

theorem optBytes_length (out : ndwire.NdOut) (link : Std.Array U8 6#usize) :
    (optBytes out link).length = optLen out := by
  have hl : link.val.length = 6 := link.property
  cases ho : out.option <;> simp [optBytes, optLen, ho, hl]

theorem optRawList_flatMap (out : ndwire.NdOut) (link : Std.Array U8 6#usize) :
    (optRawList out link).flatMap _root_.Link.Nd.RawOption.bytes =
      (optBytes out link).map _root_.Link.ofWire := by
  have h1 : UInt8.ofNat 1 = _root_.Link.ofWire 1#u8 := by decide
  have h2 : UInt8.ofNat 2 = _root_.Link.ofWire 2#u8 := by decide
  cases ho : out.option <;>
    simp [optRawList, optBytes, ho, _root_.Link.Nd.RawOption.bytes, h1, h2]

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
    (hmac : link.val.map _root_.Link.ofWire = s.mac.toList)
    (hk : out.option = .Target → k = .neighborAdvertisement) :
    ∀ o ∈ optRawList out link, _root_.Link.Nd.linkAddrOk s cause k o := by
  cases ho : out.option with
  | Nothing => intro o h; simp [optRawList, ho] at h
  | Source =>
    intro o h
    simp only [optRawList, ho, List.mem_singleton] at h; subst h
    exact ⟨fun _ => hmac, fun h => by simp [_root_.Link.Nd.optTargetLinkAddr] at h⟩
  | Target =>
    intro o h
    simp only [optRawList, ho, List.mem_singleton] at h; subst h
    refine ⟨fun h => by simp [_root_.Link.Nd.optSourceLinkAddr] at h, fun _ => ?_⟩
    rw [hk ho]; exact hmac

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
  | Source | Target =>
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

theorem option_slice_spec (out : ndwire.NdOut) (link : Std.Array U8 6#usize) :
    ∃ (arr : Std.Array U8 8#usize) (len : Usize) (sl : Slice U8),
      ndwire.option_octets out link = ok (arr, len) ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) arr { «end» := len } = ok sl ∧
      sl.val = optBytes out link := by
  have hl : link.val.length = 6 := link.property
  obtain ⟨b0, b1, b2, b3, b4, b5, hb⟩ :
      ∃ b0 b1 b2 b3 b4 b5 : U8, link.val = [b0, b1, b2, b3, b4, b5] := by
    match h : link.val, hl with
    | [x0, x1, x2, x3, x4, x5], _ => exact ⟨x0, x1, x2, x3, x4, x5, rfl⟩
  have hidx : ∀ (k : Usize) (hk : k.val < 6),
      Std.Array.index_usize link k = ok (link.val[k.val]'(by omega)) :=
    fun k hk => LinkNdHostRfc.index6 link k hk
  cases ho : out.option with
  | Nothing =>
    let arr := Std.Array.repeat 8#usize 0#u8
    obtain ⟨sl, hsl, hslv⟩ := array_index_range_to_spec arr 0#usize (by decide)
    refine ⟨arr, 0#usize, sl, by simp [ndwire.option_octets, ho, arr], hsl, ?_⟩
    simp [optBytes, ho, hslv]
  | Source =>
    let arr := Std.Array.make 8#usize
      [fictionet_proto_link.ndp.option.SOURCE_LINK_LAYER, 1#u8, b0, b1, b2, b3, b4, b5]
    have hoop : ndwire.option_octets out link = ok (arr, 8#usize) := by
      unfold ndwire.option_octets
      simp only [ho, hidx 0#usize (by decide), hidx 1#usize (by decide), hidx 2#usize (by decide),
        hidx 3#usize (by decide), hidx 4#usize (by decide), hidx 5#usize (by decide),
        Std.bind_ok, hb, List.getElem_cons_zero, List.getElem_cons_succ, arr]
      rfl
    obtain ⟨sl, hsl, hslv⟩ := array_index_range_to_spec arr 8#usize (by decide)
    refine ⟨arr, 8#usize, sl, hoop, hsl, ?_⟩
    simp only [arr, Std.Array.make, Std.Array.from_val,
      fictionet_proto_link.ndp.option.SOURCE_LINK_LAYER] at hslv
    simp [optBytes, ho, hb, hslv]
  | Target =>
    let arr := Std.Array.make 8#usize
      [fictionet_proto_link.ndp.option.TARGET_LINK_LAYER, 1#u8, b0, b1, b2, b3, b4, b5]
    have hoop : ndwire.option_octets out link = ok (arr, 8#usize) := by
      unfold ndwire.option_octets
      simp only [ho, hidx 0#usize (by decide), hidx 1#usize (by decide), hidx 2#usize (by decide),
        hidx 3#usize (by decide), hidx 4#usize (by decide), hidx 5#usize (by decide),
        Std.bind_ok, hb, List.getElem_cons_zero, List.getElem_cons_succ, arr]
      rfl
    obtain ⟨sl, hsl, hslv⟩ := array_index_range_to_spec arr 8#usize (by decide)
    refine ⟨arr, 8#usize, sl, hoop, hsl, ?_⟩
    simp only [arr, Std.Array.make, Std.Array.from_val,
      fictionet_proto_link.ndp.option.TARGET_LINK_LAYER] at hslv
    simp [optBytes, ho, hb, hslv]

/-- `q.nd.sender c` is well-formed under `StateInv c s q`. -/
theorem sender_wellFormed {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    (q.nd.sender c).WellFormed := by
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
  · rw [show (q.nd.sender c).linkMtu = q.nd.vars.linkMtu from rfl, inv.vars_eq]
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

/-- Build a witness ICMPv6 buffer with the right checksum for `LinkNdFixed.wireOf c H ++ opts`,
showing that if the policy for `Encodes` holds, `PutMessage.new` MUST succeed (cannot return `.Err`),
and therefore `ndwire.writable out link = ok true` and `PutMessage.new` returns `.Ok pm` whose
emitted bytes satisfy `Link.Nd.Encodes`. -/
theorem ndwire_put_message_ok
    (out : ndwire.NdOut) (link : Std.Array U8 6#usize)
    (s : _root_.Link.Nd.Sender) (cause : _root_.Link.Nd.Cause)
    (hwf : s.WellFormed)
    (hmac : link.val.map _root_.Link.ofWire = s.mac.toList)
    (hk_opt : out.option = .Target → (LinkNdEmitRfc.kindOf out.header) = .neighborAdvertisement)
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
  obtain ⟨arr, len, sl, hoop, hsl, hslv⟩ := option_slice_spec out link
  let env : fictionet_proto_link.ndp.Envelope :=
    { source := out.source, destination := out.destination,
      hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
      extension_length := 0#usize, security_overhead := 0#usize,
      checksum_destination := none }
  have hhop : ip.hopLimit = env.hop_limit.val := by
    simp [ip, env, fictionet_proto_link.ndp.HOP_LIMIT]
  obtain ⟨r, hr, hrspec⟩ := LinkRfc.nd_put_message_rfc env out.header sl ip
    rfl rfl hhop rfl rfl
  have hkind_eq : (LinkNdEmitRfc.bodyOf out.header).kind = LinkNdEmitRfc.kindOf out.header := by
    cases out.header <;> rfl
  have hlen_bound : (LinkNdEmitRfc.bodyOf out.header).kind.fixedLen + sl.val.length ≤ 4294967295 := by
    rw [hkind_eq, hslv, optBytes_length]
    cases hh : out.header <;> cases ho : out.option <;>
      simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, hh, ho]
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
        exfalso; simp [hh, LinkNdEmitRfc.bodyOf] at hspec_ok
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
        exfalso; simp [hh, LinkNdEmitRfc.bodyOf] at hspec_ok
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
      | RouterAdvertisement _ _ _ _ _ _ => exfalso; simp [hh, LinkNdEmitRfc.bodyOf] at hspec_ok
      | NeighborSolicitation _ =>
        rw [hh] at hb_pre hip6_eq
        simp only [_root_.Link.Nd.bodyOf, LinkNdEmitRfc.kindOf] at hb_pre ⊢
        rw [hip6_eq 8 (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen])]; exact hb_pre
      | NeighborAdvertisement _ _ _ _ =>
        rw [hh] at hb_pre hbyte_pre hip6_eq
        simp only [_root_.Link.Nd.bodyOf, LinkNdEmitRfc.kindOf] at hb_pre ⊢
        rw [hbyte_pre 4 (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]),
          hip6_eq 8 (by simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen])]; exact hb_pre
      | Redirect _ _ => exfalso; simp [hh, LinkNdEmitRfc.bodyOf] at hspec_ok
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
theorem ndwire_writable_spec
    (out : ndwire.NdOut) (link : Std.Array U8 6#usize)
    (s : _root_.Link.Nd.Sender) (cause : _root_.Link.Nd.Cause)
    (hwf : s.WellFormed)
    (hmac : link.val.map _root_.Link.ofWire = s.mac.toList)
    (hk_opt : out.option = .Target → (LinkNdEmitRfc.kindOf out.header) = .neighborAdvertisement)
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
    ndwire.writable out link = ok true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hwr, -⟩ :=
    ndwire_put_message_ok out link s cause hwf hmac hk_opt hspec_ok
  exact hwr

theorem copy_from_slice_u8_spec (dst src : Slice U8) (h : dst.length = src.length) :
    ∃ r, core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok r ∧ r.val = src.val := by
  have sp : core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src ⦃ r => r.val = src.val ⦄ := by
    step*
  exact LinkStationSend.ok_of_spec sp

/-- Writing the IPv6 packet for a valid `NdOut` produces the exact 40-byte IPv6 header
followed by the ICMPv6 bytes emitted by `PutMessage`, matching `Ipv6PacketMatches`. -/
theorem ndwire_write_spec
    (out : ndwire.NdOut) (link : Std.Array U8 6#usize) (p : Slice U8)
    (s : _root_.Link.Nd.Sender) (cause : _root_.Link.Nd.Cause)
    (hwf : s.WellFormed)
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
      _root_.Link.Nd.Encodes s cause (LinkNdEmitRfc.bodyOf out.header) (optRawList out link)
        ip (W.map _root_.Link.ofWire) ∧
      _root_.Link.Nd.Ipv6PacketMatches {} true ip (W.map _root_.Link.ofWire)
        (p'.val.map _root_.Link.ofWire) := by
  intro ip
  obtain ⟨arr, len, sl, pm, W, hoop, hsl, hslv, hpm, -, hwrites, hWlen, henc⟩ :=
    ndwire_put_message_ok out link s cause hwf hmac hk_opt hspec_ok
  have hplen_ge40 : 40 ≤ p.val.length := by omega
  have hplen_le88 : p.val.length ≤ 88 := by
    rw [hlen]
    cases hh : out.header <;> cases ho : out.option <;>
      simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, hh, ho]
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
    simp only [UScalar.size, UScalarTy.numBits]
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
    simp [ha1_len, List.take_append, List.drop_append, List.drop_drop]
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
  refine ⟨p', W, hrun, by rw [hp'v, List.length_append, hhdr_len]; omega, hWlen, henc, ?_⟩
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
      _root_.Link.Nd.EncodesInEthernet (q.nd.sender c) cause (LinkNdEmitRfc.bodyOf msg.header)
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
    simp only [Slice.setSlice!, Slice.from_val]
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
  refine ⟨c.station.recog.station_individual, ?_, (fun _ h => by cases h), ?_, ?_,
    (fun _ h => by cases h), [], ?_, hframe⟩
  · have hto6 : msg.to.val.length = 6 := msg.to.property
    have hsa6 : s.address.val.length = 6 := s.address.property
    have hbv2 : (core.num.U16.to_be_bytes IPV6).val.length = 2 := (core.num.U16.to_be_bytes IPV6).property
    rw [hhdr]
    have hlim : _root_.Link.Eth.FrameLimit.envelope.withoutFcs = 1996 := by
      simp [_root_.Link.Eth.FrameLimit.withoutFcs, _root_.Link.Eth.FrameLimit.envelope]
    simp only [r, hlim, List.length_map, List.length_append, hto6, hsa6, hbv2,
      _root_.Link.Eth.Client.data, hpkt_len]
    omega
  · intro et d h
    cases h
    decide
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
      _root_.Link.Nd.EncodesInEthernet (q.nd.sender c) cause (LinkNdEmitRfc.bodyOf msg.header)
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

/-- `ndwire.writable` for a Neighbor Advertisement guarantees the destination is neither
unspecified, loopback, nor multicast when `solicited = true`. -/
theorem na_writable_dst_ok (out : ndwire.NdOut) (link : Std.Array U8 6#usize)
    (router solicited override : Bool) (target : U128)
    (hhdr : out.header = .NeighborAdvertisement router solicited override target)
    (hw : ndwire.writable out link = ok true) :
    out.destination ≠ 0#u128 ∧
    out.destination ≠ 1#u128 ∧
    (solicited = true → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false) := by
  obtain ⟨arr, len, sl, hoop, hsl, -⟩ := option_slice_spec out link
  let env : fictionet_proto_link.ndp.Envelope :=
    { source := out.source, destination := out.destination,
      hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
      extension_length := 0#usize, security_overhead := 0#usize,
      checksum_destination := none }
  let ip : _root_.Link.Nd.IpFields :=
    ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩
  have hinv_wire : (_root_.Link.toWire ∘ _root_.Link.ofWire) = id := by
    funext x; cases x; rfl
  obtain ⟨r, hr, hrspec⟩ := LinkNdEncode.put_message_refines env out.header sl ip
    (ip6Of_eq_ip6 _) (ip6Of_eq_ip6 _) (by simp [ip, env, fictionet_proto_link.ndp.HOP_LIMIT])
    (by simp [ip, env, ip6Of_toList, bytes16, List.map_map, hinv_wire])
    (by simp [ip, LinkNdChecksum.destination, env, _root_.Link.Nd.IpFields.pseudoDestination,
      ip6Of_toList, bytes16, List.map_map, hinv_wire])
  have hr' : fictionet_proto_link.ndp.PutMessage.new
      { source := out.source, destination := out.destination,
        hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
        extension_length := 0#usize, security_overhead := 0#usize,
        checksum_destination := none } out.header sl = ok r := hr
  unfold ndwire.writable ndwire.sent_envelope at hw
  rw [hoop, bind_pair_ok, Std.bind_ok, hsl, Std.bind_ok, hr', Std.bind_ok] at hw
  cases r with
  | Err _ => simp [core.result.Result.is_ok] at hw
  | Ok pm =>
    obtain ⟨-, -, hav, hsent, -⟩ := hrspec
    have h01 : out.destination ≠ 0#u128 ∧ out.destination ≠ 1#u128 := by
      unfold fictionet_proto_link.ndp.sent_header at hsent
      simp only [env] at hsent
      by_cases h0 : out.destination = 0#u128
      · simp [h0] at hsent
      · by_cases h1 : out.destination = 1#u128
        · simp [h0, h1] at hsent
        · exact ⟨h0, h1⟩
    refine ⟨h01.1, h01.2, fun hsol => ?_⟩
    rw [hhdr] at hav
    exact hav.2 hsol

/-- Helper: `owedArps` is unchanged when removing an `Owed.Nd` element from the list. -/
theorem owedArps_remove_nd (pre post : List Owed) (out : ndwire.NdOut) :
    owedArps (pre ++ .Nd out :: post) = owedArps (pre ++ post) := by
  simp [owedArps, List.filterMap_append]

/-- Helper: `owedNds` removes `out` when removing `.Nd out`. -/
theorem owedNds_remove_nd (pre post : List Owed) (out : ndwire.NdOut) :
    owedNds (pre ++ .Nd out :: post) = owedNds pre ++ out :: owedNds post := by
  simp [owedNds, List.filterMap_append]

/-- Helper: `unresolvedCount` does not increase when removing an element. -/
theorem unresolvedCount_remove_le (pre post : List Owed) (x : Owed) :
    unresolvedCount (pre ++ post) ≤ unresolvedCount (pre ++ x :: post) := by
  simp only [unresolvedCount, List.countP_append, List.countP_cons]
  omega

/-- Helper: splitting a `Forall₂` along an append+cons on the left list. -/
theorem forall₂_split_cons {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {a : α} {ys : List β}
    (h : List.Forall₂ R (l1 ++ a :: l2) ys) :
    ∃ y1 y y2, ys = y1 ++ y :: y2 ∧ R a y ∧ List.Forall₂ R (l1 ++ l2) (y1 ++ y2) := by
  induction l1 generalizing ys with
  | nil =>
    cases h with
    | cons ha h2 => exact ⟨[], _, _, rfl, ha, h2⟩
  | cons x xs ih =>
    cases h with
    | cons hx hrest =>
      obtain ⟨y1, y, y2, rfl, ha, h12⟩ := ih hrest
      exact ⟨_ :: y1, y, y2, rfl, ha, .cons hx h12⟩

/-- Emitting a queued ND NA (`Owed.Nd out`) popped at offset `ready`:
proves `ndwire.writable out s.address = ok true`, writes the Ethernet + IPv6 + ND NA frame into
`outBuf` of length `14 + packet_len out`, steps `Link.Calls.Step c q (.na s.now.val sol ...) q'`,
and preserves `StateInv c s' q'`. -/
theorem owed_na_emit_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (ready : Usize) (outBuf : Slice U8)
    (hready : ready.val < s.owed_len.val)
    (out : ndwire.NdOut)
    (hitem : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[ready.val]? = some (.Nd out))
    (hknown : out.target_link = .Known)
    (hanycast : ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val ≤ t0.val + 1000)
    (hunicast : _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
      ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧
        en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to))
    (hlen : ∃ pl, ndwire.packet_len out = ok pl ∧ outBuf.val.length = 14 + pl.val) :
    ∃ s' outBuf' sol reply opts ip icmp r q',
      fictionet_layer_link.Link.pop_owed Mem s ready = ok (.Nd out, s') ∧
      ndwire.writable out s.address = ok true ∧
      (do
        let out1 ← write_header outBuf out.to s.address IPV6
        let (sl, back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
        let sl1 ← ndwire.write out s.address sl
        ok (back sl1)) = ok outBuf' ∧
      outBuf'.val.length = outBuf.val.length ∧
      _root_.Link.Calls.Step c q
        (.na s.now.val sol reply opts ip icmp r (outBuf'.val.map _root_.Link.ofWire)) q' ∧
      StateInv c s' q' := by
  obtain ⟨item, s', hpop, hs'_st, hs'_len, hs'_eq, hsplit, hring'⟩ :=
    pop_owed_spec s ready inv.owed_start_lt inv.owed_len_le hready
  have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
    simp [ringElems]
  have hitem_eq : item = .Nd out := by
    have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[ready.val]? = some item := by
      have h1 := congrArg (fun l => l[ready.val]?) hsplit
      have ht : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take ready.val).length = ready.val := by
        rw [List.length_take, hrl]; omega
      rw [List.getElem?_append_right (by omega), ht, Nat.sub_self] at h1
      simpa using h1
    rw [hitem] at hget
    exact (Option.some.inj hget).symm
  subst hitem_eq
  let preOwed := (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take ready.val
  let postOwed := (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (ready.val + 1)
  have hsplit' : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
      preOwed ++ .Nd out :: postOwed := hsplit
  have hring'' : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      preOwed ++ postOwed := hring'
  -- Extract matching `sol ∈ live` from `inv.owed_nd_rel`
  obtain ⟨dropped, live, howedNa, hdropped, hlive⟩ := inv.owed_nd_rel
  rw [hsplit', owedNds_remove_nd] at hlive
  obtain ⟨live1, sol, live2, hlive_eq, hrel, hlive'⟩ := forall₂_split_cons hlive
  -- Unpack `NdNaRel`
  obtain ⟨hsol_rec, ⟨target, htarget_ip6, hout_hdr, hout_src⟩, hout_dst, hout_opt,
    hout_tl, hout_any, hsol_ass, hsol_nm, hsol_nu, hsol_nl, hsol_nsm, hsol_ty, hsol_cb, hsol_tgt⟩ := hrel
  let anyc := q.nd.own.any fun o => o.address == sol.target && o.anycast
  let rep := _root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target anyc false true
  -- Destination properties from `NdNaRel`'s non-loopback / non-multicast `sol.ip.src`
  have hrep_dst : rep.destination =
      if _root_.Link.Nd.isUnspecified sol.ip.src then _root_.Link.Nd.allNodes else sol.ip.src := by
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · have hne : sol.ip.src ≠ _root_.Link.Nd.unspecified := fun e => by rw [e] at hu; revert hu; decide
      simp [rep, _root_.Link.Nd.Host.naReply, hne]
    · have heq : sol.ip.src = _root_.Link.Nd.unspecified := (isUnspecified_eq_iff _).mp hu
      simp [rep, _root_.Link.Nd.Host.naReply, heq]
  have hrep_sol : rep.solicited = !_root_.Link.Nd.isUnspecified sol.ip.src := by
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · have hne : sol.ip.src ≠ _root_.Link.Nd.unspecified := fun e => by rw [e] at hu; revert hu; decide
      simp [rep, _root_.Link.Nd.Host.naReply, hne]
    · have heq : sol.ip.src = _root_.Link.Nd.unspecified := (isUnspecified_eq_iff _).mp hu
      simp [rep, _root_.Link.Nd.Host.naReply, heq]
  have hdst_nu : _root_.Link.Nd.isUnspecified (ip6Of out.destination) = false := by
    rw [hout_dst, hrep_dst]
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · simpa using hu
    · simp only [↓reduceIte]; decide
  have hdst_nl : _root_.Link.Nd.isLoopback (ip6Of out.destination) = false := by
    rw [hout_dst, hrep_dst]
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · simpa using hsol_nl
    · simp only [↓reduceIte]; decide
  have hdst_msol : _root_.Link.Nd.isMulticast (ip6Of out.destination) = true → rep.solicited = false := by
    intro hm
    rw [hout_dst, hrep_dst] at hm
    rw [hrep_sol]
    cases hu : _root_.Link.Nd.isUnspecified sol.ip.src
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      rw [hsol_nsm] at hm; cases hm
    · rfl
  -- Length check for `ndwire_write_eth_spec`
  obtain ⟨pl, hpl, hbuf_len⟩ := hlen
  obtain ⟨pl', hpl', hplv, -, -⟩ := ndwire_packet_len_spec out
  rw [hpl] at hpl'; rw [ok.injEq] at hpl'; subst hpl'
  have houtBuf_len : outBuf.val.length =
      14 + 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out := by omega
  have hmcast_to : _root_.Link.Nd.isMulticast (ip6Of out.destination) = true →
      macOf out.to = _root_.Link.Nd.multicastMac (ip6Of out.destination) := by
    intro hm
    rw [hknown] at hout_tl
    rw [hout_dst] at hm ⊢
    simpa [hm] using hout_tl
  have hk_opt : out.option = .Target →
      LinkNdEmitRfc.kindOf out.header = .neighborAdvertisement := by
    intro _; rw [hout_hdr]; rfl
  have hwf := sender_wellFormed inv
  have hsrc_ass : (q.nd.sender c).assigned (ip6Of out.source) := by
    change q.nd.assigned (ip6Of out.source) = true
    rw [hout_src, htarget_ip6]; exact hsol_ass
  have hsrc_wf := hwf.2.2.2.1 (ip6Of out.source) (Or.inl hsrc_ass)
  have hnot_dad : ¬ (q.nd.sender c).dadInProgress sol.target := fun hd =>
    hwf.2.2.2.2 sol.target hd hsol_ass
  have hmtu_fit : 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ≤ (q.nd.sender c).linkMtu := by
    change 40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ≤ q.nd.vars.linkMtu
    rw [inv.vars_eq, hout_hdr]
    have := inv.mtu_bounds.1
    cases ho : out.option <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, ho] <;> omega
  have hrep_tlla_has : _root_.Link.Nd.hasOption (optRawList out s.address) _root_.Link.Nd.optTargetLinkAddr =
      rep.tlla.isSome := by
    have hout_opt' : out.option = if rep.tlla.isSome then .Target else .Nothing := hout_opt
    unfold optRawList
    rw [hout_opt']
    cases hts : rep.tlla.isSome <;> simp [_root_.Link.Nd.hasOption, _root_.Link.Nd.optTargetLinkAddr]
  have hspec_ok :
      let ip : _root_.Link.Nd.IpFields :=
        ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩
      let opts := optRawList out s.address
      _root_.Link.Nd.isUnspecified ip.dst = false ∧
      _root_.Link.Nd.isLoopback ip.dst = false ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧
      40 + (LinkNdEmitRfc.kindOf out.header).fixedLen + optLen out ≤ (q.nd.sender c).linkMtu ∧
      match LinkNdEmitRfc.bodyOf out.header with
      | .rs =>
        ((q.nd.sender c).assigned ip.src ∨
          (_root_.Link.Nd.isUnspecified ip.src ∧ ¬ ∃ a, (q.nd.sender c).assigned a)) ∧
        (_root_.Link.Nd.isUnspecified ip.src →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optSourceLinkAddr = false) ∧
        ip.dst = _root_.Link.Nd.allRouters
      | .ns target =>
        ((q.nd.sender c).assigned ip.src ∨
          (_root_.Link.Nd.isUnspecified ip.src ∧ (q.nd.sender c).dadInProgress target)) ∧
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
        (q.nd.sender c).assigned ip.src ∧
        (router = true ↔ (q.nd.sender c).role = .router) ∧
        _root_.Link.Nd.isMulticast target = false ∧
        (_root_.Link.Nd.isMulticast ip.dst → solicited = false) ∧
        _root_.Link.byteAt sol.icmp 0 = _root_.Link.Nd.Kind.neighborSolicitation.type ∧
        _root_.Link.Nd.commonBroken .neighborSolicitation sol.ip sol.icmp = [] ∧
        ip.dst = (if _root_.Link.Nd.isUnspecified sol.ip.src then _root_.Link.Nd.allNodes else sol.ip.src) ∧
        solicited = !_root_.Link.Nd.isUnspecified sol.ip.src ∧
        target = _root_.Link.Nd.ip6At sol.icmp 8 ∧
        ((q.nd.sender c).assigned (_root_.Link.Nd.ip6At sol.icmp 8) ∨
          (q.nd.sender c).proxied (_root_.Link.Nd.ip6At sol.icmp 8)) ∧
        ¬ (q.nd.sender c).dadInProgress (_root_.Link.Nd.ip6At sol.icmp 8) ∧
        (_root_.Link.Nd.isMulticast sol.ip.dst →
          _root_.Link.Nd.hasOption opts _root_.Link.Nd.optTargetLinkAddr = true) ∧
        ((q.nd.sender c).proxied target → override = false)
      | _ => False := by
    refine ⟨hdst_nu, hdst_nl, hsrc_wf.2.1, hmtu_fit, ?_⟩
    rw [hout_hdr]
    simp only [LinkNdEmitRfc.bodyOf, LinkNdEmitRfc.addr]
    have ht_eq : _root_.Link.Nd.ip6At ((Wire.beBytes 16 target.val).map _root_.Link.ofWire) 0 = sol.target :=
      htarget_ip6
    rw [ht_eq]
    refine ⟨hsrc_ass, by simp [rep, _root_.Link.Nd.Host.naReply, _root_.Link.Calls.NdState.sender],
      hsol_nm, hdst_msol, hsol_ty, hsol_cb, ?_, ?_, hsol_tgt.symm, ?_, ?_, ?_, fun h => False.elim h⟩
    · rw [hout_dst, hrep_dst]
    · exact hrep_sol
    · left; rw [hsol_tgt]; exact hsol_ass
    · rw [hsol_tgt]; exact hnot_dad
    · intro _; rw [hrep_tlla_has]; simp [rep, _root_.Link.Nd.Host.naReply]
  have hwritable : ndwire.writable out s.address = ok true :=
    ndwire_writable_spec out s.address (q.nd.sender c) (.answers sol.ip sol.icmp) hwf
      (by rw [← macOf_toList, ← inv.station_mac]; rfl) hk_opt hspec_ok
  obtain ⟨outBuf', icmp, r, hwrite, hbuf'_len, hrdst, hrsrc, hrtag, hencEth⟩ :=
    ndwire_write_eth_spec inv out outBuf (.answers sol.ip sol.icmp) houtBuf_len hmcast_to hk_opt hspec_ok
  rw [hout_hdr] at hencEth
  simp only [LinkNdEmitRfc.bodyOf, LinkNdEmitRfc.addr] at hencEth
  have ht_eq : _root_.Link.Nd.ip6At ((Wire.beBytes 16 target.val).map _root_.Link.ofWire) 0 = sol.target :=
    htarget_ip6
  rw [ht_eq] at hencEth
  have hrep_target : rep.target = sol.target := rfl
  rw [← hrep_target] at hencEth
  -- Split `q.nd.owedNa` around `sol` via `howedNa : q.nd.owedNa.Perm (dropped ++ live)`
  have hsol_mem : sol ∈ q.nd.owedNa :=
    howedNa.mem_iff.mpr (by rw [hlive_eq]; simp)
  obtain ⟨preNa, postNa, hna_split⟩ := List.append_of_mem hsol_mem
  have hperm_post : (preNa ++ postNa).Perm (dropped ++ (live1 ++ live2)) := by
    have h1 : (sol :: (preNa ++ postNa)).Perm (preNa ++ sol :: postNa) := List.perm_middle.symm
    have h2 : (preNa ++ sol :: postNa).Perm ((dropped ++ live1) ++ sol :: live2) := by
      rw [← hna_split, List.append_assoc]; simpa [hlive_eq] using howedNa
    have h3 : ((dropped ++ live1) ++ sol :: live2).Perm (sol :: ((dropped ++ live1) ++ live2)) :=
      List.perm_middle
    have h4 : (sol :: (preNa ++ postNa)).Perm (sol :: (dropped ++ (live1 ++ live2))) := by
      rw [← List.append_assoc]; exact (h1.trans h2).trans h3
    exact h4.cons_inv
  -- Build `Step.na`
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd with owedNa := preNa ++ postNa, missedDeadline := m } }
  have hanswers : _root_.Link.Nd.Host.Answers false c.station.recog.station
      (fun a => q.nd.own.any fun o => o.address == a && o.anycast) (fun _ => false)
      [(sol.received, sol.ip.src, sol.ip.dst, sol.target)] [(s.now.val, rep)] := by
    refine ⟨id, Function.injective_id, fun i => ?_⟩
    fin_cases i
    refine ⟨by rw [← inv.clock_eq]; exact hsol_rec, ?_, true, ?_⟩
    · intro ha
      simp only [Bool.or_false] at ha
      have ha' : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := ha
      rw [ha'] at hout_any
      simp only [↓reduceIte] at hout_any
      obtain ⟨t0, ht0_at, ht0_val⟩ := hout_any
      have hle := hanycast t0 ht0_at
      change s.now.val ≤ sol.received + _root_.Link.Nd.Host.maxAnycastDelayTime
      simp only [_root_.Link.Nd.Host.maxAnycastDelayTime]
      omega
    · simp only [rep, anyc, inv.station_mac]; rfl
  have hstep : _root_.Link.Calls.Step c q
      (.na s.now.val sol rep (optRawList out s.address)
        ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩ icmp r
        (outBuf'.val.map _root_.Link.ofWire)) q' := by
    refine ⟨by rw [inv.clock_eq], inv.bareIp_false, inv.ipv6_enabled, preNa, postNa, m, hna_split, hm,
      hanswers, hencEth, hout_dst, ?_, hrep_tlla_has, rfl⟩
    · intro hnm
      obtain ⟨en, hcache, hreach, hlink⟩ := hunicast hnm
      exact ⟨en, macOf out.to, hcache, hreach, hlink, hrdst⟩
  -- Preserve `StateInv c s' q'`
  have hinv' : StateInv c s' q' := by
    have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
    have hq'_eq : q' = { q with nd := { q.nd with owedNa := preNa ++ postNa, missedDeadline := m } } := by
      dsimp only [q']; rw [hq_at]
    rw [hq'_eq, hs'_eq]
    refine
      { inv with
        owed_start_lt := hs'_st
        owed_len_le := by dsimp only; rw [hs'_len]; have := inv.owed_len_le; omega
        owed_arp_rel := by
          rw [hring'', ← owedArps_remove_nd preOwed postOwed out, ← hsplit']
          exact inv.owed_arp_rel
        owed_nd_rel := by
          refine ⟨dropped, live1 ++ live2, hperm_post, fun x hx => ?_, ?_⟩
          · rcases hdropped x hx with hmd | hrest
            · exact Or.inl (hm.mpr (Or.inl hmd))
            · exact Or.inr hrest
          · rw [hring'', owedNds, List.filterMap_append]
            exact hlive'.imp fun {o1 o2} h => by
              simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h }
  exact ⟨s', outBuf', sol, rep, optRawList out s.address,
    ⟨ip6Of out.source, ip6Of out.destination, 255, [], 0, none⟩, icmp, r, q',
    hpop, hwritable, hwrite, hbuf'_len, hstep, hinv'⟩

/-! ## Part 3: On-demand ND frame emission (`ready_*`, `nd_ready_len`, `emit_*`, `write_nd_ready`) -/

theorem u8_saturating_add_val (x y : U8) :
    (core.num.U8.saturating_add x y).val = min 255 (x.val + y.val) := by
  have h := UScalar.saturating_add_val_eq x y
  change (core.num.U8.saturating_add x y).val = min (UScalar.max .U8) (x.val + y.val) at h
  have hmax : (UScalar.max .U8 : Nat) = 255 := by
    simp only [UScalar.max, UScalar.size, UScalarTy.numBits]; decide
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

/-! ### `next_due` specification -/

theorem next_due_loop0_spec (due : U64) (owned : Slice nd.Own) (k : Usize)
    (hk : k.val ≤ owned.val.length) :
    ∃ d, discovery.Link.next_due_loop0 due owned k = ok d ∧
      d.val ≤ due.val ∧
      ∀ i, k.val ≤ i → i < owned.val.length → ∀ o, owned.val[i]? = some o →
        o.state = .Tentative → d.val ≤ o.deadline.val := by
  generalize hn : owned.val.length - k.val = n
  induction n generalizing due k with
  | zero =>
    unfold discovery.Link.next_due_loop0
    have hge : ¬ (k < Slice.len owned) := by
      intro hlt; have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    exact ⟨due, rfl, le_refl _, fun i h1 h2 => by omega⟩
  | succ m ih =>
    unfold discovery.Link.next_due_loop0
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
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    cases hst : o.state with
    | Tentative =>
      simp only [Std.bind_ok, Bool.true_and]
      by_cases hcmp : o.deadline < due
      · simp only [hcmp, decide_true, ↓reduceIte, Std.bind_ok, hk1]
        have hlt_d : o.deadline.val < due.val := by scalar_tac
        obtain ⟨d, hrec, hdle, hall⟩ := ih o.deadline k1 (by omega) (by omega)
        refine ⟨d, hrec, by omega, fun i hki hilt o' ho' host => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [ho_get] at ho'; cases ho'; exact hdle
        · exact hall i (by omega) hilt o' ho' host
      · simp only [hcmp, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1]
        have hge_d : due.val ≤ o.deadline.val := by
          by_contra h; apply hcmp; scalar_tac
        obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
        refine ⟨d, hrec, hdle, fun i hki hilt o' ho' host => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [ho_get] at ho'; cases ho'; omega
        · exact hall i (by omega) hilt o' ho' host
    | Assigned =>
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
      obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
      refine ⟨d, hrec, hdle, fun i hki hilt o' ho' host => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [ho_get] at ho'; cases ho'; rw [hst] at host; cases host
      · exact hall i (by omega) hilt o' ho' host
    | Duplicate =>
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
      obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
      refine ⟨d, hrec, hdle, fun i hki hilt o' ho' host => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [ho_get] at ho'; cases ho'; rw [hst] at host; cases host
      · exact hall i (by omega) hilt o' ho' host

theorem next_due_loop1_spec (s : ArrayLink) (due : U64) (cache : Slice nd.Neighbour6) (k : Usize)
    (hk : k.val ≤ cache.val.length) :
    ∃ d, discovery.Link.next_due_loop1 Mem s.medium s.address s.addresses s.addresses_len
        s.ipv4_broadcasts s.neighbours s.keep_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
        s.nd.link_mtu s.nd.dad_transmits s.nd.loopback s.nd.solicitations s.nd.solicit_at
        s.nd.seed s.nd.generation s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len
        s.owed_up s.owed_up_start s.owed_up_len s.now s.due s.unheld_since s.arp_due
        due cache k = ok d ∧
      d.val ≤ due.val ∧
      ∀ i, k.val ≤ i → i < cache.val.length → ∀ n, cache.val[i]? = some n →
        n.address ≠ 0#u128 →
        d.val ≤ n.deadline.val ∧
        (n.want_ns ≠ .Nothing →
          d.val ≤ activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)) := by
  generalize hm : cache.val.length - k.val = m
  induction m generalizing due k with
  | zero =>
    unfold discovery.Link.next_due_loop1
    have hge : ¬ (k < Slice.len cache) := by
      intro hlt; have : k.val < (Slice.len cache).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    exact ⟨due, rfl, le_refl _, fun i h1 h2 => by omega⟩
  | succ m' ih =>
    unfold discovery.Link.next_due_loop1
    have hlt_nat : k.val < cache.val.length := by omega
    have hlt : k < Slice.len cache := by
      have : k.val < (Slice.len cache).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨n, hidx, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simpa [Slice.length] using hlt_nat))
    have hn_get : cache.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem hlt_nat, hn_eq]
    rw [hidx, Std.bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    by_cases hnz : n.address != 0#u128
    · simp only [hnz, ↓reduceIte]
      have hne0 : n.address ≠ 0#u128 := by simpa [bne_iff_ne] using hnz
      let due2 := if n.deadline < due then n.deadline else due
      have hdue2_le_due : due2.val ≤ due.val := by
        dsimp only [due2]; split <;> rename_i h
        · have : n.deadline.val < due.val := by scalar_tac
          omega
        · exact le_refl _
      have hdue2_le_dl : due2.val ≤ n.deadline.val := by
        dsimp only [due2]; split <;> rename_i h
        · exact le_refl _
        · by_contra hlt'; apply h; scalar_tac
      have hstep_due2 : (if n.deadline < due then ok n.deadline else ok due) = ok due2 := by
        dsimp only [due2]; split <;> rfl
      rw [hstep_due2, Std.bind_ok]
      cases hwn : n.want_ns with
      | Nothing =>
        simp only [Std.bind_ok, ↓reduceIte, hk1]
        obtain ⟨d, hrec, hdle, hall⟩ := ih due2 k1 (by omega) (by omega)
        refine ⟨d, hrec, by omega, fun i hki hilt n' hn' hn'0 => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [hn_get] at hn'; cases hn'
          exact ⟨by omega, fun h => absurd hwn h⟩
        · exact hall i (by omega) hilt n' hn' hn'0
      | Multicast =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ra, hra, hrav⟩ := ns_ready_at_spec s n.ns_spaced_from
        have hra' : discovery.Link.ns_ready_at Mem
            { medium := s.medium, address := s.address, addresses := s.addresses,
              addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts,
              neighbours := s.neighbours, keep_ms := s.keep_ms,
              nd :=
                { own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache,
                  routers := s.nd.routers, base_reachable_ms := s.nd.base_reachable_ms,
                  reachable_ms := s.nd.reachable_ms, retrans_ms := s.nd.retrans_ms,
                  cur_hop_limit := s.nd.cur_hop_limit, link_mtu := s.nd.link_mtu,
                  dad_transmits := s.nd.dad_transmits, loopback := s.nd.loopback,
                  solicitations := s.nd.solicitations, solicit_at := s.nd.solicit_at,
                  seed := s.nd.seed, generation := s.nd.generation, dests := s.nd.dests,
                  enabled := s.nd.enabled, enabled_at := s.nd.enabled_at, rs_delay := s.nd.rs_delay,
                  last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld, dest_next := s.nd.dest_next },
              owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
              owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
              now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due }
            n.ns_spaced_from = ok ra := hra
        obtain ⟨act, hact, hactv, -⟩ := active_at_val ra
        simp only [hra', hact, Std.bind_ok]
        let due1 := if act < due2 then act else due2
        have hstep_due1 : (if act < due2 then ok act else ok due2) = ok due1 := by
          dsimp only [due1]; split <;> rfl
        have hdue1_le_due2 : due1.val ≤ due2.val := by
          dsimp only [due1]; split <;> rename_i h
          · have : act.val < due2.val := by scalar_tac
            omega
          · exact le_refl _
        have hdue1_le_act : due1.val ≤ act.val := by
          dsimp only [due1]; split <;> rename_i h
          · exact le_refl _
          · by_contra hlt'; apply h; scalar_tac
        simp only [hstep_due1, hk1, Std.bind_ok]
        obtain ⟨d, hrec, hdle, hall⟩ := ih due1 k1 (by omega) (by omega)
        refine ⟨d, hrec, by omega, fun i hki hilt n' hn' hn'0 => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [hn_get] at hn'; cases hn'
          refine ⟨by omega, fun _ => ?_⟩
          have : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) = act.val := by
            rw [hactv, hrav]; rfl
          omega
        · exact hall i (by omega) hilt n' hn' hn'0
      | Unicast =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨ra, hra, hrav⟩ := ns_ready_at_spec s n.ns_spaced_from
        have hra' : discovery.Link.ns_ready_at Mem
            { medium := s.medium, address := s.address, addresses := s.addresses,
              addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts,
              neighbours := s.neighbours, keep_ms := s.keep_ms,
              nd :=
                { own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache,
                  routers := s.nd.routers, base_reachable_ms := s.nd.base_reachable_ms,
                  reachable_ms := s.nd.reachable_ms, retrans_ms := s.nd.retrans_ms,
                  cur_hop_limit := s.nd.cur_hop_limit, link_mtu := s.nd.link_mtu,
                  dad_transmits := s.nd.dad_transmits, loopback := s.nd.loopback,
                  solicitations := s.nd.solicitations, solicit_at := s.nd.solicit_at,
                  seed := s.nd.seed, generation := s.nd.generation, dests := s.nd.dests,
                  enabled := s.nd.enabled, enabled_at := s.nd.enabled_at, rs_delay := s.nd.rs_delay,
                  last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld, dest_next := s.nd.dest_next },
              owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
              owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
              now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due }
            n.ns_spaced_from = ok ra := hra
        obtain ⟨act, hact, hactv, -⟩ := active_at_val ra
        simp only [hra', hact, Std.bind_ok]
        let due1 := if act < due2 then act else due2
        have hstep_due1 : (if act < due2 then ok act else ok due2) = ok due1 := by
          dsimp only [due1]; split <;> rfl
        have hdue1_le_due2 : due1.val ≤ due2.val := by
          dsimp only [due1]; split <;> rename_i h
          · have : act.val < due2.val := by scalar_tac
            omega
          · exact le_refl _
        have hdue1_le_act : due1.val ≤ act.val := by
          dsimp only [due1]; split <;> rename_i h
          · exact le_refl _
          · by_contra hlt'; apply h; scalar_tac
        simp only [hstep_due1, hk1, Std.bind_ok]
        obtain ⟨d, hrec, hdle, hall⟩ := ih due1 k1 (by omega) (by omega)
        refine ⟨d, hrec, by omega, fun i hki hilt n' hn' hn'0 => ?_⟩
        by_cases hik : i = k.val
        · subst hik; rw [hn_get] at hn'; cases hn'
          refine ⟨by omega, fun _ => ?_⟩
          have : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) = act.val := by
            rw [hactv, hrav]; rfl
          omega
        · exact hall i (by omega) hilt n' hn' hn'0
    · simp only [hnz, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1]
      have hz0 : n.address = 0#u128 := by simp only [bne_iff_ne, not_not] at hnz; exact hnz
      obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
      refine ⟨d, hrec, hdle, fun i hki hilt n' hn' hn'0 => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [hn_get] at hn'; cases hn'; exact absurd hz0 hn'0
      · exact hall i (by omega) hilt n' hn' hn'0

theorem next_due_loop2_spec (due : U64) (routers : Slice nd.Router6) (k : Usize)
    (hk : k.val ≤ routers.val.length) :
    ∃ d, discovery.Link.next_due_loop2 due routers k = ok d ∧
      d.val ≤ due.val ∧
      ∀ i, k.val ≤ i → i < routers.val.length → ∀ r, routers.val[i]? = some r →
        r.address ≠ 0#u128 → d.val ≤ r.until.val := by
  generalize hm : routers.val.length - k.val = m
  induction m generalizing due k with
  | zero =>
    unfold discovery.Link.next_due_loop2
    have hge : ¬ (k < Slice.len routers) := by
      intro hlt; have : k.val < (Slice.len routers).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    exact ⟨due, rfl, le_refl _, fun i h1 h2 => by omega⟩
  | succ m' ih =>
    unfold discovery.Link.next_due_loop2
    have hlt_nat : k.val < routers.val.length := by omega
    have hlt : k < Slice.len routers := by
      have : k.val < (Slice.len routers).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨r, hidx, hr_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec routers k (by simpa [Slice.length] using hlt_nat))
    have hr_get : routers.val[k.val]? = some r := by
      rw [List.getElem?_eq_getElem hlt_nat, hr_eq]
    rw [hidx, Std.bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    by_cases hcond : (r.address != 0#u128) && decide (r.until < due)
    · have hcond' : ((r.address != 0#u128) && (r.until < due)) = true := by simpa using hcond
      simp only [hcond', ↓reduceIte, Std.bind_ok, hk1]
      have hlt_r : r.until.val < due.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        scalar_tac
      obtain ⟨d, hrec, hdle, hall⟩ := ih r.until k1 (by omega) (by omega)
      refine ⟨d, hrec, by omega, fun i hki hilt r' hr' hr'0 => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [hr_get] at hr'; cases hr'; exact hdle
      · exact hall i (by omega) hilt r' hr' hr'0
    · have hcond' : ((r.address != 0#u128) && (r.until < due)) = false := by
        cases hc : ((r.address != 0#u128) && decide (r.until < due))
        · simp [hc]
        · exact absurd hc hcond
      simp only [hcond', Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1]
      obtain ⟨d, hrec, hdle, hall⟩ := ih due k1 (by omega) (by omega)
      refine ⟨d, hrec, hdle, fun i hki hilt r' hr' hr'0 => ?_⟩
      by_cases hik : i = k.val
      · subst hik; rw [hr_get] at hr'; cases hr'
        have hnz : (r.address != 0#u128) = true := bne_iff_ne.mpr hr'0
        have hnotlt : ¬ (r.until < due) := by
          intro hlt; apply hcond; simp [hnz, hlt]
        have hle : due.val ≤ r.until.val := by by_contra h; apply hnotlt; scalar_tac
        omega
      · exact hall i (by omega) hilt r' hr' hr'0

theorem next_due_spec (s : ArrayLink) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ d, discovery.Link.next_due Mem s = ok d ∧ dueBound { s with due := d } := by
  unfold discovery.Link.next_due
  obtain ⟨owned, hown, hownv, hownl⟩ := nd_owned_spec s.nd hlen
  obtain ⟨d0, hd0, hd0_le, hd0_own⟩ := next_due_loop0_spec s.nd.solicit_at owned 0#usize (by simp)
  obtain ⟨d1, hd1, hd1_le, hd1_cache⟩ := next_due_loop1_spec s d0 s.nd.cache.to_slice 0#usize (by simp)
  obtain ⟨d2, hd2, hd2_le, hd2_rtr⟩ := next_due_loop2_spec d1 s.nd.routers.to_slice 0#usize (by simp)
  refine ⟨d2, ?_, ?_⟩
  · rw [hown, Std.bind_ok, hd0, Std.bind_ok, mem_cache_ref, Std.bind_ok,
        hd1, Std.bind_ok, mem_routers_ref, Std.bind_ok, hd2]
  · dsimp only [dueBound]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi o ho hst
      have hi' : i < owned.val.length := by omega
      have ho' : owned.val[i]? = some o := by rw [hownv, List.getElem?_take_of_lt hi]; exact ho
      have := hd0_own i (by simp) hi' o ho' hst
      omega
    · intro n hn hnz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
      have hi' : i < s.nd.cache.to_slice.val.length := by simpa [Array.val_to_slice] using hi
      have hn' : s.nd.cache.to_slice.val[i]? = some (s.nd.cache.val[i]'hi) := by
        simp [Array.val_to_slice, List.getElem?_eq_getElem hi]
      obtain ⟨h1, h2⟩ := hd1_cache i (by simp) hi' _ hn' hnz
      exact ⟨by omega, fun hw => by have := h2 hw; omega⟩
    · intro r hr hnz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      have hi' : i < s.nd.routers.to_slice.val.length := by simpa [Array.val_to_slice] using hi
      have hr' : s.nd.routers.to_slice.val[i]? = some (s.nd.routers.val[i]'hi) := by
        simp [Array.val_to_slice, List.getElem?_eq_getElem hi]
      exact hd2_rtr i (by simp) hi' _ hr' hnz

/-! ### `ready_dad`, `ready_ns`, `ready_rs`, `nd_ready_len` -/

/-- A refused solicitation of `o` was refused at least `retrans` before `now`
(true when none was refused). -/
def dadRefusedPassed (retrans now : U64) (o : nd.Own) : Prop :=
  ∀ t : U64, o.refused = .At t → t.val + retrans.val ≤ now.val

def dadReadyPred (retrans now : U64) (transmits : U32) (o : nd.Own) : Prop :=
  o.state = .Tentative ∧ o.dad.sent.val < transmits.val ∧
    (o.dad.sent.val = 0 ∨ o.last.val + retrans.val ≤ now.val) ∧
    dadRefusedPassed retrans now o

theorem dad_ready_cond (retrans now : U64) (transmits : U32) (o : nd.Own)
    (hst : o.state = .Tentative) :
    (decide (o.dad.sent < transmits) &&
      ((decide (o.dad.sent = 0#u32) || decide (o.last.val + retrans.val ≤ now.val)) &&
        (match o.refused with
         | .Never => true
         | .At t => decide (t.val + retrans.val ≤ now.val)))) = true ↔
      dadReadyPred retrans now transmits o := by
  unfold dadReadyPred dadRefusedPassed
  have hs : (o.dad.sent = 0#u32) ↔ o.dad.sent.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have hl : (o.dad.sent < transmits) ↔ o.dad.sent.val < transmits.val := by
    constructor <;> intro h <;> scalar_tac
  cases hr : o.refused <;> simp [hs, hl, hst]

theorem ready_dad_loop_spec (now : U64) (transmits : U32) (retrans : U64) (owned : Slice nd.Own)
    (k : Usize) (hk : k.val ≤ owned.val.length) :
    ∃ idx, discovery.Link.ready_dad_loop now transmits retrans owned k = ok idx ∧
      k.val ≤ idx.val ∧ idx.val ≤ owned.val.length ∧
      (idx.val < owned.val.length → ∃ o, owned.val[idx.val]? = some o ∧
        dadReadyPred retrans now transmits o) ∧
      (∀ j, k.val ≤ j → j < idx.val → ∀ o, owned.val[j]? = some o →
        ¬ dadReadyPred retrans now transmits o) := by
  generalize hm : owned.val.length - k.val = m
  induction m generalizing k with
  | zero =>
    unfold discovery.Link.ready_dad_loop
    have hge : ¬ (k < Slice.len owned) := by
      intro hlt; have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    simp only [hge, ↓reduceIte]
    have hlen_eq : (Slice.len owned).val = owned.val.length := by simp [Slice.len_val, Slice.length]
    refine ⟨Slice.len owned, rfl, by omega, by omega,
      fun h => by omega, fun j h1 h2 => by omega⟩
  | succ m' ih =>
    unfold discovery.Link.ready_dad_loop
    have hlt_nat : k.val < owned.val.length := by omega
    have hlt : k < Slice.len owned := by
      have : k.val < (Slice.len owned).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨o, hidx, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned k (by simpa [Slice.length] using hlt_nat))
    have ho_get : owned.val[k.val]? = some o := by
      rw [List.getElem?_eq_getElem hlt_nat, ho_eq]
    rw [hidx, Std.bind_ok, elapsed_spec, Std.bind_ok, when_elapsed_spec, Std.bind_ok]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    have hnext : ∀ (hc : ¬ dadReadyPred retrans now transmits o),
        ∃ idx, discovery.Link.ready_dad_loop now transmits retrans owned k1 = ok idx ∧
          k.val ≤ idx.val ∧ idx.val ≤ owned.val.length ∧
          (idx.val < owned.val.length → ∃ o, owned.val[idx.val]? = some o ∧
            dadReadyPred retrans now transmits o) ∧
          (∀ j, k.val ≤ j → j < idx.val → ∀ o, owned.val[j]? = some o →
            ¬ dadReadyPred retrans now transmits o) := by
      intro hc
      obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
      refine ⟨idx, hrec, by omega, hile, hfound, fun j hkj hjidx o' ho' => ?_⟩
      by_cases hjk : j = k.val
      · subst hjk; rw [ho_get] at ho'; cases ho'; exact hc
      · exact hprev j (by omega) hjidx o' ho'
    have hnot_tent : o.state ≠ .Tentative → ¬ dadReadyPred retrans now transmits o :=
      fun h hc => h hc.1
    cases hst : o.state with
    | Tentative =>
      simp only [Std.bind_ok, Bool.true_and]
      split_ifs with hcond
      · have hc := (dad_ready_cond retrans now transmits o hst).mp hcond
        exact ⟨k, rfl, le_refl _, by omega, fun _ => ⟨o, ho_get, hc⟩, fun j h1 h2 => by omega⟩
      · (try simp only [hk1, Std.bind_ok])
        exact hnext (fun h => hcond ((dad_ready_cond retrans now transmits o hst).mpr h))
    | Assigned =>
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
      exact hnext (hnot_tent (by rw [hst]; intro h; cases h))
    | Duplicate =>
      simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
      exact hnext (hnot_tent (by rw [hst]; intro h; cases h))

theorem ready_dad_spec (s : ArrayLink) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ idx, discovery.Link.ready_dad Mem s now = ok idx ∧
      idx.val ≤ s.nd.own_len.val ∧
      (idx.val < s.nd.own_len.val → ∃ o, s.nd.own.val[idx.val]? = some o ∧
        o.state = .Tentative ∧ o.dad.sent.val < s.nd.dad_transmits.val ∧
        (o.dad.sent.val = 0 ∨ o.last.val + s.nd.retrans_ms.val ≤ now.val) ∧
        dadRefusedPassed s.nd.retrans_ms now o) ∧
      (∀ j < idx.val, ∀ o, s.nd.own.val[j]? = some o →
        ¬ (o.state = .Tentative ∧ o.dad.sent.val < s.nd.dad_transmits.val ∧
          (o.dad.sent.val = 0 ∨ o.last.val + s.nd.retrans_ms.val ≤ now.val) ∧
          dadRefusedPassed s.nd.retrans_ms now o)) := by
  unfold discovery.Link.ready_dad
  simp only [lift, Std.bind_ok]
  let tr : U32 := core.convert.num.FromU32U8.from s.nd.dad_transmits
  have htr : tr.val = s.nd.dad_transmits.val := by
    simp only [tr, core.convert.num.FromU32U8.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
    have hlt8 := s.nd.dad_transmits.hBounds
    simp only [UScalar.size, UScalarTy.numBits] at hlt8
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨owned, hown, hownv, hownl⟩ := nd_owned_spec s.nd hlen
  rw [hown, Std.bind_ok]
  obtain ⟨idx, hloop, -, hile, hfound, hprev⟩ :=
    ready_dad_loop_spec now tr s.nd.retrans_ms owned 0#usize (by simp)
  refine ⟨idx, hloop, by omega, ?_, ?_⟩
  · intro hlt
    obtain ⟨o, ho, h1, h2, h3, h4⟩ := hfound (by omega)
    rw [hownv, List.getElem?_take_of_lt hlt] at ho
    exact ⟨o, ho, h1, by omega, h3, h4⟩
  · intro j hj o ho hpred
    have hj_lt : j < s.nd.own_len.val := by omega
    have ho' : owned.val[j]? = some o := by rw [hownv, List.getElem?_take_of_lt hj_lt]; exact ho
    exact hprev j (by simp) hj o ho' ⟨hpred.1, by omega, hpred.2.2.1, hpred.2.2.2⟩

def nsReadyPred (s : ArrayLink) (now : U64) (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 ∧ n.want_ns ≠ .Nothing ∧
    match n.ns_spaced_from with
    | .Never => True
    | .At t => t.val + s.nd.retrans_ms.val ≤ now.val

theorem ready_ns_loop_spec (s : ArrayLink) (now : U64) (count : Usize) (cache : Slice nd.Neighbour6)
    (k : Usize) (hcnt : count.val = cache.val.length) (hk : k.val ≤ count.val) :
    ∃ idx, discovery.Link.ready_ns_loop Mem s.medium s.address s.addresses s.addresses_len
        s.ipv4_broadcasts s.neighbours s.keep_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers
        s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
        s.nd.link_mtu s.nd.dad_transmits s.nd.loopback s.nd.solicitations s.nd.solicit_at
        s.nd.seed s.nd.generation s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len
        s.owed_up s.owed_up_start s.owed_up_len s.now s.due s.unheld_since s.arp_due
        now count cache k = ok idx ∧
      k.val ≤ idx.val ∧ idx.val ≤ count.val ∧
      (idx.val < count.val → ∃ n, cache.val[idx.val]? = some n ∧ nsReadyPred s now n) ∧
      (∀ j, k.val ≤ j → j < idx.val → ∀ n, cache.val[j]? = some n → ¬ nsReadyPred s now n) := by
  generalize hm : count.val - k.val = m
  induction m generalizing k with
  | zero =>
    unfold discovery.Link.ready_ns_loop
    have hge : ¬ (k < count) := by
      intro hlt
      have : k.val < count.val := by scalar_tac
      omega
    simp only [hge, ↓reduceIte]
    exact ⟨count, rfl, by omega, le_refl _, fun h => by omega, fun j h1 h2 => by omega⟩
  | succ m' ih =>
    unfold discovery.Link.ready_ns_loop
    have hlt_nat : k.val < count.val := by omega
    have hlt : k < count := by scalar_tac
    simp only [hlt, ↓reduceIte]
    obtain ⟨n, hidx, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simp [Slice.length]; omega))
    have hn_get : cache.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem (by omega), hn_eq]
    rw [hidx, Std.bind_ok]
    have hnsr : discovery.Link.ns_ready Mem
        { medium := s.medium, address := s.address, addresses := s.addresses,
          addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts,
              neighbours := s.neighbours, keep_ms := s.keep_ms,
          nd :=
            { own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache,
              routers := s.nd.routers, base_reachable_ms := s.nd.base_reachable_ms,
              reachable_ms := s.nd.reachable_ms, retrans_ms := s.nd.retrans_ms,
              cur_hop_limit := s.nd.cur_hop_limit, link_mtu := s.nd.link_mtu,
              dad_transmits := s.nd.dad_transmits, loopback := s.nd.loopback,
              solicitations := s.nd.solicitations, solicit_at := s.nd.solicit_at,
              seed := s.nd.seed, generation := s.nd.generation, dests := s.nd.dests,
              enabled := s.nd.enabled, enabled_at := s.nd.enabled_at, rs_delay := s.nd.rs_delay,
              last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld, dest_next := s.nd.dest_next },
          owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
          owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
          now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due }
        n.ns_spaced_from now =
        ok (match n.ns_spaced_from with
          | .Never => true
          | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) := ns_ready_spec s n.ns_spaced_from now
    cases hwn : n.want_ns with
    | Nothing =>
      simp only [Std.bind_ok, hnsr, not_true_eq_false, decide_false, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      rw [hk1, Std.bind_ok]
      obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
      refine ⟨idx, hrec, by omega, hile, hfound, fun j hkj hjidx n' hn' => ?_⟩
      by_cases hjk : j = k.val
      · subst hjk; rw [hn_get] at hn'; cases hn'; rintro ⟨-, h, -⟩; exact h hwn
      · exact hprev j (by omega) hjidx n' hn'
    | Multicast =>
      simp only [Std.bind_ok, hnsr, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
      let b1 := match n.ns_spaced_from with
        | .Never => true
        | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)
      have hb1_iff : b1 = true ↔ match n.ns_spaced_from with
          | .Never => True | .At t => t.val + s.nd.retrans_ms.val ≤ now.val := by
        dsimp only [b1]; cases n.ns_spaced_from <;> simp
      by_cases hc : ((n.address != 0#u128) && b1) = true
      · simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = true from hc,
          ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨k, rfl, le_refl _, by omega,
          fun _ => ⟨n, hn_get, hc.1, (by rw [hwn]; intro h; cases h), hb1_iff.mp hc.2⟩,
          fun j h1 h2 => by omega⟩
      · have hcf : ((n.address != 0#u128) && b1) = false := by
          cases hb : ((n.address != 0#u128) && b1)
          · rfl
          · exact absurd hb hc
        simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = false from hcf,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1_eq : k1.val = k.val + 1 := hk1v
        rw [hk1, Std.bind_ok]
        obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
        refine ⟨idx, hrec, by omega, hile, hfound, fun j hkj hjidx n' hn' => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [hn_get] at hn'; cases hn'
          rintro ⟨h1, -, h3⟩
          apply hc; simp [bne_iff_ne.mpr h1, hb1_iff.mpr h3]
        · exact hprev j (by omega) hjidx n' hn'
    | Unicast =>
      simp only [Std.bind_ok, hnsr, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
      let b1 := match n.ns_spaced_from with
        | .Never => true
        | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)
      have hb1_iff : b1 = true ↔ match n.ns_spaced_from with
          | .Never => True | .At t => t.val + s.nd.retrans_ms.val ≤ now.val := by
        dsimp only [b1]; cases n.ns_spaced_from <;> simp
      by_cases hc : ((n.address != 0#u128) && b1) = true
      · simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = true from hc,
          ↓reduceIte]
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨k, rfl, le_refl _, by omega,
          fun _ => ⟨n, hn_get, hc.1, (by rw [hwn]; intro h; cases h), hb1_iff.mp hc.2⟩,
          fun j h1 h2 => by omega⟩
      · have hcf : ((n.address != 0#u128) && b1) = false := by
          cases hb : ((n.address != 0#u128) && b1)
          · rfl
          · exact absurd hb hc
        simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = false from hcf,
          Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1_eq : k1.val = k.val + 1 := hk1v
        rw [hk1, Std.bind_ok]
        obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
        refine ⟨idx, hrec, by omega, hile, hfound, fun j hkj hjidx n' hn' => ?_⟩
        by_cases hjk : j = k.val
        · subst hjk; rw [hn_get] at hn'; cases hn'
          rintro ⟨h1, -, h3⟩
          apply hc; simp [bne_iff_ne.mpr h1, hb1_iff.mpr h3]
        · exact hprev j (by omega) hjidx n' hn'

theorem ready_ns_spec (s : ArrayLink) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ idx src, nd.Nd.assigned_source Mem s.nd = ok src ∧
      discovery.Link.ready_ns Mem s now = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → src ≠ 0#u128 ∧ ∃ n, s.nd.cache.val[idx.val]? = some n ∧ nsReadyPred s now n) ∧
      (idx.val = 8 → src = 0#u128 ∨
        ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n → ¬ nsReadyPred s now n) := by
  obtain ⟨src, hsrc, -⟩ := nd_assigned_source_spec s.nd hlen
  by_cases h0 : src = 0#u128
  · refine ⟨8#usize, 0#u128, by rw [← h0]; exact hsrc, ?_, (by simp),
      fun h => by simp at h, fun _ => Or.inl rfl⟩
    unfold discovery.Link.ready_ns
    rw [nd_cache_len_spec, Std.bind_ok, hsrc, Std.bind_ok]
    simp only [h0, ↓reduceIte]
  · obtain ⟨idx, hloop, -, hile, hfound, hprev⟩ := ready_ns_loop_spec s now 8#usize
      s.nd.cache.to_slice 0#usize (by simp [Array.val_to_slice, s.nd.cache.property]) (by decide)
    refine ⟨idx, src, hsrc, ?_, hile, ?_, ?_⟩
    · unfold discovery.Link.ready_ns
      rw [nd_cache_len_spec, Std.bind_ok, hsrc, Std.bind_ok]
      simp only [h0, ↓reduceIte, mem_cache_ref, array_as_ref_eq, Std.bind_ok]
      exact hloop
    · intro hlt
      obtain ⟨n, hn, hp⟩ := hfound hlt
      exact ⟨h0, n, by simpa [Array.val_to_slice] using hn, hp⟩
    · intro heq
      right; intro j hj n hn
      exact hprev j (by simp) (by omega) n (by simpa [Array.val_to_slice] using hn)

def rsReadyPred (s : ArrayLink) (now : U64) : Prop :=
  s.nd.solicit_at ≠ core.num.U64.MAX ∧
  s.nd.solicitations.val < 3 ∧
  ((s.nd.solicitations = 0#u8 ∧
    s.nd.enabled_at.val + s.nd.rs_delay.val ≤ now.val ∧
    now.val ≤ s.nd.enabled_at.val + 1000) ∨
   (s.nd.solicitations ≠ 0#u8 ∧
    match s.nd.last_rs with
    | .Never => True
    | .At t => t.val + 4000 ≤ now.val))

theorem ready_rs_spec (s : ArrayLink) (now : U64) :
    ∃ b, discovery.Link.ready_rs Mem s now = ok b ∧
      (b = true ↔ rsReadyPred s now) := by
  unfold discovery.Link.ready_rs
  have hmax3 : nd.MAX_RTR_SOLICITATIONS = 3#u8 := by simp [nd.MAX_RTR_SOLICITATIONS]
  have hdel1000 : nd.MAX_RTR_SOLICITATION_DELAY_MS = 1000#u64 := by
    simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]
  have hint4000 : nd.RTR_SOLICITATION_INTERVAL_MS = 4000#u64 := by
    simp [nd.RTR_SOLICITATION_INTERVAL_MS]
  by_cases hstop : (s.nd.solicit_at = core.num.U64.MAX) ∨ (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)
  · have hcond : (decide (s.nd.solicit_at = core.num.U64.MAX) ||
        decide (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hstop
    simp only [hcond, ↓reduceIte]
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    rcases hstop with h1 | h2
    · exact hp.1 h1
    · rw [hmax3] at h2
      have hge3 : 3 ≤ s.nd.solicitations.val := by scalar_tac
      have := hp.2.1; omega
  · obtain ⟨hstop1, hstop2⟩ := not_or.mp hstop
    have hcond : (decide (s.nd.solicit_at = core.num.U64.MAX) ||
        decide (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨hstop1, hstop2⟩
    have hlt3 : s.nd.solicitations.val < 3 := by
      rw [hmax3] at hstop2; by_contra h; apply hstop2; scalar_tac
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hs0 : s.nd.solicitations = 0#u8
    · simp only [hs0, ↓reduceIte]
      obtain ⟨i1001, hi1001, hi1001v⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64) (by rw [hdel1000]; scalar_tac))
      rw [elapsed_spec, Std.bind_ok, hi1001, Std.bind_ok, elapsed_spec, Std.bind_ok]
      have hi1001_nat : i1001.val = 1001 := by rw [hdel1000] at hi1001v; simp at hi1001v; omega
      refine ⟨decide (s.nd.enabled_at.val + s.nd.rs_delay.val ≤ now.val) &&
          decide (¬ decide (s.nd.enabled_at.val + i1001.val ≤ now.val) = true), rfl, ?_⟩
      simp only [rsReadyPred, Bool.and_eq_true, decide_eq_true_eq,
        hs0, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hstop1, by decide, h1, by omega⟩
      · rintro ⟨-, -, h1, h2⟩; exact ⟨h1, by omega⟩
    · simp only [hs0, ↓reduceIte, when_elapsed_spec]
      refine ⟨match s.nd.last_rs with
          | .Never => true
          | .At t => decide (t.val + nd.RTR_SOLICITATION_INTERVAL_MS.val ≤ now.val), rfl, ?_⟩
      simp only [rsReadyPred, hs0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      have h4000v : nd.RTR_SOLICITATION_INTERVAL_MS.val = 4000 := by rw [hint4000]; rfl
      rw [h4000v]
      cases hlr : s.nd.last_rs <;> simp [hstop1, hlt3]

theorem nd_ready_len_spec (s : ArrayLink) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ len dad ns src rs,
      discovery.Link.ready_dad Mem s now = ok dad ∧
      discovery.Link.ready_ns Mem s now = ok ns ∧
      nd.Nd.assigned_source Mem s.nd = ok src ∧
      discovery.Link.ready_rs Mem s now = ok rs ∧
      discovery.Link.nd_ready_len Mem s now = ok len ∧
      len.val ≤ 86 ∧
      (dad.val < s.nd.own_len.val → len.val = 78) ∧
      (dad.val = s.nd.own_len.val → ns.val < 8 → len.val = 86) ∧
      (dad.val = s.nd.own_len.val → ns.val = 8 → rs = true →
        len.val = if src = 0#u128 then 62 else 70) ∧
      (dad.val = s.nd.own_len.val → ns.val = 8 → rs = false → len.val = 0) ∧
      (len.val = 0 ↔ dad.val = s.nd.own_len.val ∧ ns.val = 8 ∧ rs = false) := by
  obtain ⟨dad, hdad, hdad_le, -, -⟩ := ready_dad_spec s now hlen
  obtain ⟨ns, src, hsrc, hns, hns_le, -, -⟩ := ready_ns_spec s now hlen
  obtain ⟨rs, hrs, -⟩ := ready_rs_spec s now
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [ndwire.IPV6_HEADER]
  by_cases h1 : dad < s.nd.own_len
  · have h1v : dad.val < s.nd.own_len.val := by scalar_tac
    obtain ⟨i54, hi54, hi54v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
    obtain ⟨i78, hi78, hi78v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i54) (y := 24#usize) (by scalar_tac))
    have h78 : i78.val = 78 := by simp at hi78v; omega
    refine ⟨i78, dad, ns, src, rs, hdad, hns, hsrc, hrs, ?_, by omega,
      fun _ => h78, fun h => by omega, fun h => by omega, fun h => by omega, by omega⟩
    unfold discovery.Link.nd_ready_len
    rw [hdad, Std.bind_ok]
    simp only [h1, ↓reduceIte, hi54, Std.bind_ok, hi78]
  · have h1v : dad.val = s.nd.own_len.val := by
      have : ¬ dad.val < s.nd.own_len.val := fun h => h1 (by scalar_tac)
      omega
    by_cases h2 : ns < 8#usize
    · have h2v : ns.val < 8 := by scalar_tac
      obtain ⟨i54, hi54, hi54v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
      obtain ⟨i78, hi78, hi78v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := i54) (y := 24#usize) (by scalar_tac))
      obtain ⟨i86, hi86, hi86v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := i78) (y := 8#usize) (by scalar_tac))
      have h86 : i86.val = 86 := by simp at hi78v hi86v; omega
      refine ⟨i86, dad, ns, src, rs, hdad, hns, hsrc, hrs, ?_, by omega,
        fun h => by omega, fun _ _ => h86, fun _ h => by omega, fun _ h => by omega, by omega⟩
      unfold discovery.Link.nd_ready_len
      rw [hdad, Std.bind_ok]
      simp only [h1, ↓reduceIte]
      rw [hns, Std.bind_ok, nd_cache_len_spec, Std.bind_ok]
      simp only [h2, ↓reduceIte, hi54, Std.bind_ok, hi78, hi86]
    · have h2v : ns.val = 8 := by
        have : ¬ ns.val < 8 := fun h => h2 (by scalar_tac)
        omega
      cases hrs_val : rs
      · refine ⟨0#usize, dad, ns, src, false, hdad, hns, hsrc, by simpa [hrs_val] using hrs, ?_,
          (by simp), (fun h => by omega), (fun _ h => by omega), (fun _ _ h => by cases h),
          (fun _ _ _ => rfl), (by simp [h1v, h2v])⟩
        unfold discovery.Link.nd_ready_len
        rw [hdad, Std.bind_ok]
        simp only [h1, ↓reduceIte]
        rw [hns, Std.bind_ok, nd_cache_len_spec, Std.bind_ok]
        simp only [h2, ↓reduceIte]
        rw [hrs, Std.bind_ok, hrs_val]; rfl
      · let opt : Usize := if src = 0#u128 then 0#usize else 8#usize
        have hopt_ok : (if src = 0#u128 then ok 0#usize else ok 8#usize) = ok opt := by
          dsimp only [opt]; split <;> rfl
        have hoptv : opt.val = if src = 0#u128 then 0 else 8 := by
          dsimp only [opt]; split <;> rfl
        obtain ⟨i54, hi54, hi54v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
        obtain ⟨i62, hi62, hi62v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := i54) (y := 8#usize) (by scalar_tac))
        obtain ⟨ilen, hilen, hilenv⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := i62) (y := opt) (by
            have : opt.val ≤ 8 := by rw [hoptv]; split <;> omega
            scalar_tac))
        have hlv : ilen.val = if src = 0#u128 then 62 else 70 := by
          simp at hi62v; rw [hilenv, hoptv]; split <;> omega
        refine ⟨ilen, dad, ns, src, true, hdad, hns, hsrc, by simpa [hrs_val] using hrs, ?_,
          (by rw [hlv]; split <;> omega), (fun h => by omega), (fun _ h => by omega),
          (fun _ _ _ => hlv), (fun _ _ h => by cases h), (by rw [hlv]; split <;> simp)⟩
        unfold discovery.Link.nd_ready_len
        rw [hdad, Std.bind_ok]
        simp only [h1, ↓reduceIte]
        rw [hns, Std.bind_ok, nd_cache_len_spec, Std.bind_ok]
        simp only [h2, ↓reduceIte]
        rw [hrs, Std.bind_ok, hrs_val]
        simp only [↓reduceIte, hsrc, Std.bind_ok, hopt_ok, hi54, hi62, hilen]

/-! ### `emit_dad`, `emit_ns`, `emit_rs`, `write_nd_ready` -/

theorem setTest_own_at {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize) (o : nd.Own) (hidx : idx.val < s.nd.own_len.val)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative)
    (sent' : U32) (deadline' last' : U64) (refused' : When) :
    let o' : nd.Own :=
      { o with dad := { o.dad with sent := sent' }, deadline := deadline', last := last', refused := refused' }
    let own' : List nd.Own := s.nd.own.val.set idx.val o'
    (q.nd.setTest (ip6Of o.address) ⟨sent'.val, o.dad.received.val⟩).own =
      (own'.take s.nd.own_len.val).filterMap fun x =>
        match x.state with
        | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none := by
  intro o' own'
  simp only [_root_.Link.Calls.NdState.setTest, inv.own_eq]
  have htake_set : own'.take s.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set idx.val o' := by
    simp only [own', List.take_set]
  rw [htake_set]
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlen_take : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hlen4]; have := inv.own_len_le; omega
  have hget_take : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by omega) = o := by
    rw [List.getElem_take]
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by have := inv.own_len_le; omega)
    rw [ho] at h1; exact (Option.some.inj h1).symm
  have hsplit := List.take_append_drop idx.val (s.nd.own.val.take s.nd.own_len.val)
  have hdrop : (s.nd.own.val.take s.nd.own_len.val).drop idx.val =
      o :: (s.nd.own.val.take s.nd.own_len.val).drop (idx.val + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), hget_take]
  let l1 := (s.nd.own.val.take s.nd.own_len.val).take idx.val
  let l2 := (s.nd.own.val.take s.nd.own_len.val).drop (idx.val + 1)
  have hlist : s.nd.own.val.take s.nd.own_len.val = l1 ++ o :: l2 := by
    dsimp only [l1, l2]; rw [← hdrop, hsplit]
  have hl1_len : l1.length = idx.val := by dsimp only [l1]; rw [List.length_take, hlen_take]; omega
  have hset_list : (s.nd.own.val.take s.nd.own_len.val).set idx.val o' = l1 ++ o' :: l2 := by
    rw [hlist, ← hl1_len, list_set_append_eq]
  have hnodup := inv.own_nodup
  rw [hlist, List.map_append, List.map_cons, List.nodup_append] at hnodup
  have hne_l1 : ∀ x ∈ l1, x.address ≠ o.address := fun x hx heq =>
    hnodup.2.2 x.address (List.mem_map_of_mem hx) o.address (List.mem_cons_self ..) heq
  have hne_l2 : ∀ x ∈ l2, x.address ≠ o.address := fun x hx heq =>
    (List.nodup_cons.mp hnodup.2.1).1 (by rw [← heq]; exact List.mem_map_of_mem hx)
  let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  let g : _root_.Link.Nd.Host.OwnAddress → _root_.Link.Nd.Host.OwnAddress := fun x =>
    if x.address = ip6Of o.address then
      match x.status with
      | .tentative _ => { x with status := .tentative ⟨sent'.val, o.dad.received.val⟩ }
      | .assigned _ => x
    else x
  have hmap_id : ∀ (l : List nd.Own), (∀ x ∈ l, x.address ≠ o.address) →
      (l.filterMap f).map g = l.filterMap f := by
    have haux : ∀ (xs : List _root_.Link.Nd.Host.OwnAddress), (∀ y ∈ xs, g y = y) → xs.map g = xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a ys ih =>
        simp only [List.map_cons, hxs a (List.mem_cons_self ..),
          ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))]
    intro l hl
    apply haux
    intro y hy
    rw [List.mem_filterMap] at hy
    obtain ⟨x, hx, hfx⟩ := hy
    have hne : ip6Of x.address ≠ ip6Of o.address := fun e => hl x hx (ip6Of_inj e)
    cases hxs : x.state <;> simp only [f, hxs, Option.some.injEq, reduceCtorEq] at hfx <;>
      (subst hfx; simp [g, hne])
  change ((s.nd.own.val.take s.nd.own_len.val).filterMap f).map g =
    ((s.nd.own.val.take s.nd.own_len.val).set idx.val o').filterMap f
  rw [hset_list, hlist, List.filterMap_append, List.filterMap_append, List.map_append,
      hmap_id l1 hne_l1, List.filterMap_cons, List.filterMap_cons]
  dsimp only [f, o']
  rw [hst]
  rw [List.map_cons, hmap_id l2 hne_l2]
  simp only [g, ↓reduceIte]
  rfl

theorem emit_dad_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize) (out : Slice U8)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o)
    (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hrefused : dadRefusedPassed s.nd.retrans_ms s.now o)
    (hlen : out.val.length = 78) :
    ∃ s' out' opts ip icmp r q',
      discovery.Link.emit_dad Mem s s.now idx out = ok (s', out') ∧
      out'.val.length = 78 ∧
      _root_.Link.Calls.Step c q
        (.dadNs s.now.val (ip6Of o.address) opts ip icmp r (out'.val.map _root_.Link.ofWire)) q' ∧
      StateInv c s' q' := by
  have hsent0 : o.dad.sent.val = 0 := by have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hidx4 : idx.val < 4 := by have := inv.own_len_le; omega
  have hnonzero := inv.own_nonzero idx.val hidx o ho
  have hdad_inv := inv.own_dad_inv idx.val hidx o ho hst
  have hdad0 := hdad_inv.2.2.2.1 hsent0
  -- Build the ND message
  obtain ⟨group, hgroup, hgroup_ip6, -, -, -⟩ := solicited_node_spec o.address
  obtain ⟨macArr, hmacArr, hmacArr_eq⟩ := group_link_spec group
  let msg : ndwire.NdOut :=
    { header := .NeighborSolicitation o.address,
      source := 0#u128,
      destination := group,
      «to» := macArr,
      option := .Nothing,
      anycast_at := .Never,
      target_link := .Known }
  -- Prove `q.nd.test (ip6Of o.address) = some ⟨0, o.dad.received.val⟩`
  have htest_o : q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, o.dad.received.val⟩ := by
    have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4]; have := inv.own_len_le; omega
    have hget : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by omega) = o := by
      rw [List.getElem_take]
      have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
      rw [ho] at h1; exact (Option.some.inj h1).symm
    let l1 := (s.nd.own.val.take s.nd.own_len.val).take idx.val
    let l2 := (s.nd.own.val.take s.nd.own_len.val).drop (idx.val + 1)
    have hlist : s.nd.own.val.take s.nd.own_len.val = l1 ++ o :: l2 := by
      dsimp only [l1, l2]
      rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
    have hnodup := inv.own_nodup
    rw [hlist, List.map_append, List.map_cons, List.nodup_append] at hnodup
    have hne_l1 : ∀ x ∈ l1, x.address ≠ o.address := fun x hx heq =>
      hnodup.2.2 x.address (List.mem_map_of_mem hx) o.address (List.mem_cons_self ..) heq
    simp only [_root_.Link.Calls.NdState.test, inv.own_eq, hlist, List.filterMap_append,
      List.filterMap_cons, hst]
    rw [List.findSome?_append]
    let fOwn : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none
    have hnone1 : (l1.filterMap fOwn).findSome? (fun (x : _root_.Link.Nd.Host.OwnAddress) =>
          if x.address = ip6Of o.address then match x.status with | .tentative d => some d | .assigned _ => none else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro y hy
      rw [List.mem_filterMap] at hy
      obtain ⟨x, hx, hfx⟩ := hy
      have hne : ip6Of x.address ≠ ip6Of o.address := fun e => hne_l1 x hx (ip6Of_inj e)
      cases hxs : x.state <;> simp only [fOwn, hxs, Option.some.injEq, reduceCtorEq] at hfx <;>
        (subst hfx; simp [hne])
    change ((l1.filterMap fOwn).findSome? (fun (x : _root_.Link.Nd.Host.OwnAddress) =>
      if x.address = ip6Of o.address then match x.status with | .tentative d => some d | .assigned _ => none else none)).or _ = _
    rw [hnone1]; simp
  -- Write Ethernet + IPv6 + DAD NS via `ndwire_write_eth_parts`
  have hdst_sn : ip6Of group = _root_.Link.Nd.solicitedNode (ip6Of o.address) := hgroup_ip6
  have hdst_is_sn : _root_.Link.Nd.isSolicitedNode (ip6Of group) = true := by
    rw [hdst_sn]
    unfold _root_.Link.Nd.isSolicitedNode _root_.Link.Nd.solicitedNode
    simp only [beq_iff_eq]
    apply Vector.ext
    intro j hj
    by_cases h13 : j < 13
    · simp [h13]
    · interval_cases j <;> simp
  have hdst_mcast : _root_.Link.Nd.isMulticast (ip6Of group) = true := by
    rw [hdst_sn]; unfold _root_.Link.Nd.isMulticast _root_.Link.Nd.solicitedNode; simp
  have hdst_nu : _root_.Link.Nd.isUnspecified (ip6Of group) = false := by
    cases hu : _root_.Link.Nd.isUnspecified (ip6Of group)
    · rfl
    · exfalso
      have heq : ip6Of group = _root_.Link.Nd.unspecified := (isUnspecified_eq_iff _).mp hu
      rw [heq] at hdst_mcast; revert hdst_mcast; decide
  have hdst_nl : _root_.Link.Nd.isLoopback (ip6Of group) = false := by
    cases hl : _root_.Link.Nd.isLoopback (ip6Of group)
    · rfl
    · exfalso
      have heq : ip6Of group = _root_.Link.Nd.loopback := beq_iff_eq.mp hl
      rw [heq] at hdst_mcast; revert hdst_mcast; decide
  have hdad_in_prog : (q.nd.sender c).dadInProgress (ip6Of o.address) := by
    change q.nd.tentative (ip6Of o.address) = true
    simp [_root_.Link.Calls.NdState.tentative, htest_o]
  obtain ⟨out1, sl, back, sl1, icmp, r, hout1, hidx_sl, hsl1, hout'_len, hrdst, hrsrc, hrtag, hencEth⟩ :=
    ndwire_write_eth_parts inv msg out .none
      (by simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, hlen])
      (fun _ => hmacArr_eq)
      (fun h => by simp [msg] at h)
      (by
        refine ⟨hdst_nu, hdst_nl, by dsimp only [msg]; rw [isLoopback_ip6Of]; decide, ?_, ?_⟩
        · change 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg ≤ q.nd.vars.linkMtu
          rw [inv.vars_eq]; have := inv.mtu_bounds.1
          simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen]; omega
        · have haddr_ip6 : LinkNdEmitRfc.addr o.address = ip6Of o.address := rfl
          simp only [msg, LinkNdEmitRfc.bodyOf, haddr_ip6]
          refine ⟨Or.inr ⟨by rw [isUnspecified_ip6Of]; rfl, hdad_in_prog⟩, Or.inl hdst_sn,
            by rw [isMulticast_ip6Of, decide_eq_false_iff_not]; exact hnonzero.2.2,
            by rw [isUnspecified_ip6Of, decide_eq_false_iff_not]; exact hnonzero.1,
            by rw [isLoopback_ip6Of, decide_eq_false_iff_not]; exact hnonzero.2.1,
            fun _ => ⟨by simp [optRawList, _root_.Link.Nd.hasOption], hdst_is_sn⟩,
            fun h => by rw [isUnspecified_ip6Of] at h; simp at h⟩)
  let out' := back sl1
  -- Execute remaining steps of `emit_dad`
  obtain ⟨o_idx, ho_idx, ho_idx_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.own.to_slice idx (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
  have ho_eq : o_idx = o := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1
    have h2 : o_idx = s.nd.own.val[idx.val] := by simpa [Array.val_to_slice] using ho_idx_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [ho_eq] at ho_idx
  obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  obtain ⟨⟨tested, imback⟩, him, htested_eq, hback_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.own.to_slice idx (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
  have htested_is_o : tested = o := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1
    have h2 : tested = s.nd.own.val[idx.val] := by simpa [Array.val_to_slice] using htested_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [htested_is_o] at him
  obtain ⟨sent1, hsent1, hsent1v⟩ := LinkStationSend.ok_of_spec
    (U32.add_spec (x := o.dad.sent) (y := 1#u32) (by scalar_tac))
  let o' : nd.Own :=
    { o with dad := { o.dad with sent := sent1 }, deadline := dl, last := s.now, refused := .Never }
  let s4 := imback o'
  have hs4_val : s4.val = s.nd.own.val.set idx.val o' := by
    dsimp only [s4]; rw [hback_eq]; simp [Array.val_to_slice, slice_set_val]
  let ownArr' := arrayMutBack s.nd.own s4
  have hownArr'_val : ownArr'.val = s.nd.own.val.set idx.val o' := by
    dsimp only [ownArr']; rw [arrayMutBack_val _ _ (by rw [hs4_val, List.length_set, hown4]; simp), hs4_val]
  let s_mid : ArrayLink := { s with nd := { s.nd with own := ownArr' } }
  obtain ⟨due', hdue', hdue'_bound⟩ := next_due_spec s_mid inv.own_len_le
  let s' : ArrayLink := { s with nd := { s.nd with own := ownArr' }, due := due' }
  have hrun : discovery.Link.emit_dad Mem s s.now idx out = ok (s', out') := by
    unfold discovery.Link.emit_dad
    have hsl1' : ndwire.write msg s.address sl = ok sl1 := hsl1
    rw [mem_own_ref, Std.bind_ok, ho_idx, Std.bind_ok, hgroup, Std.bind_ok, hmacArr, Std.bind_ok,
        hout1, Std.bind_ok, hidx_sl, bind_pair_ok, hsl1', Std.bind_ok]
    simp only [lift, Std.bind_ok]
    rw [hdl, Std.bind_ok, array_as_mut_eq, bind_pair_ok, him, bind_pair_ok,
        hsent1, Std.bind_ok, hdue', Std.bind_ok]
  -- Build `Step.dadNs`
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd.setTest (ip6Of o.address) ⟨o.dad.sent.val + 1, o.dad.received.val⟩ with
      dadTimes := fun x => if x = ip6Of o.address then q.nd.dadTimes x ++ [s.now.val] else q.nd.dadTimes x
      dadRefused := fun x => if x = ip6Of o.address then none else q.nd.dadRefused x
      missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.dadNs s.now.val (ip6Of o.address) (optRawList msg s.address)
        ⟨ip6Of 0#u128, ip6Of group, 255, [], 0, none⟩ icmp r
        (out'.val.map _root_.Link.ofWire)) q' := by
    have haddr_ip6 : LinkNdEmitRfc.addr o.address = ip6Of o.address := rfl
    refine ⟨by rw [inv.clock_eq], inv.bareIp_false, inv.ipv6_enabled, ⟨o.dad.sent.val, o.dad.received.val⟩, htest_o,
      by rw [inv.transmits_eq]; exact hsent, ?_, ip6Of_zero, hdst_sn, ?_, m, hm, rfl⟩
    · rw [hdad0.1]
      have href := (inv.own_refused_inv idx.val hidx o ho hst).1
      have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
      cases hr : o.refused with
      | Never =>
        rw [hr] at href
        simp only [List.getLast?_nil, _root_.Link.Calls.NdState.dadRetryAt, href]
        exact max_le hdad_inv.2.2.1 (Nat.zero_le _)
      | At t =>
        rw [hr] at href
        simp only [List.getLast?_nil, _root_.Link.Calls.NdState.dadRetryAt, href, hrt]
        exact max_le hdad_inv.2.2.1 (hrefused t hr)
    · simpa [msg, LinkNdEmitRfc.bodyOf, haddr_ip6] using hencEth
  -- Preserve `StateInv c s' q'`
  have hinv' : StateInv c s' q' := by
    have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
    have hq'_own : q'.nd.own =
        (s'.nd.own.val.take s'.nd.own_len.val).filterMap fun x =>
          match x.state with
          | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
          | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
          | .Duplicate => none := by
      have h1 := setTest_own_at inv idx o hidx ho hst sent1 dl s.now .Never
      dsimp only [q', s']
      rw [hownArr'_val]
      simpa [hsent1v] using h1
    have hown_any_eq : ∀ a, (q'.nd.own.any fun x => x.address == a && x.anycast) =
        (q.nd.own.any fun x => x.address == a && x.anycast) := by
      intro a
      change ((q.nd.setTest (ip6Of o.address) ⟨o.dad.sent.val + 1, o.dad.received.val⟩).own.any
        fun x => x.address == a && x.anycast) = (q.nd.own.any fun x => x.address == a && x.anycast)
      dsimp only [_root_.Link.Calls.NdState.setTest]
      rw [List.any_map]
      apply congrArg (fun f => List.any q.nd.own f)
      funext x
      dsimp only [Function.comp_def]
      split <;> (try cases x.status) <;> rfl
    have hown_ass_eq : ∀ a, q'.nd.assigned a = q.nd.assigned a := by
      intro a
      change ((q.nd.setTest (ip6Of o.address) ⟨o.dad.sent.val + 1, o.dad.received.val⟩).own.any
        fun x => x.address == a && match x.status with | .assigned _ => true | .tentative _ => false) =
        (q.nd.own.any fun x => x.address == a && match x.status with | .assigned _ => true | .tentative _ => false)
      dsimp only [_root_.Link.Calls.NdState.setTest]
      rw [List.any_map]
      apply congrArg (fun f => List.any q.nd.own f)
      funext x
      dsimp only [Function.comp_def]
      split
      · cases hx : x.status <;> simp [hx]
      · rfl
    refine
      { medium := inv.medium
        bareIp_false := inv.bareIp_false
        maxAddrs4_eq := inv.maxAddrs4_eq
        maxAddrs6_eq := inv.maxAddrs6_eq
        maxOwedUp_eq := inv.maxOwedUp_eq
        maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
        supportsLifetimes_eq := inv.supportsLifetimes_eq
        station_hrd := inv.station_hrd
        station_hw := inv.station_hw
        station_mac := inv.station_mac
        station_active := inv.station_active
        station_promisc := inv.station_promisc
        station_timeout := inv.station_timeout
        station_broadcasts := inv.station_broadcasts
        keep_ms_eq := inv.keep_ms_eq
        transmits_eq := inv.transmits_eq
        dad_one := inv.dad_one
        loopback_c := inv.loopback_c
        loopback_s := inv.loopback_s
        timerSlack_eq := inv.timerSlack_eq
        clock_eq := by dsimp only [q', s']; rw [hq_at]; exact inv.clock_eq
        addrs4_len := inv.addrs4_len
        addrs4_nodup := inv.addrs4_nodup
        addrs4_eq := by dsimp only [q', s']; rw [hq_at]; exact inv.addrs4_eq
        nb_nodup := inv.nb_nodup
        nb_resolved_in_table := by dsimp only [q', s']; rw [hq_at]; exact inv.nb_resolved_in_table
        table_in_nb := by dsimp only [q', s']; rw [hq_at]; exact inv.table_in_nb
        table_pro := by dsimp only [q', s']; rw [hq_at]; exact inv.table_pro
        table_nodup := by dsimp only [q', s']; rw [hq_at]; exact inv.table_nodup
        asked_bound := by dsimp only [q', s']; rw [hq_at]; exact inv.asked_bound
        asked_spacing := by dsimp only [q', s']; rw [hq_at]; exact inv.asked_spacing
        nb_asked_le := inv.nb_asked_le
        unheld_le := inv.unheld_le
        arp_due_bound := inv.arp_due_bound
        nb_want_unicast := inv.nb_want_unicast
        nb_arp_unresolved_wanted := inv.nb_arp_unresolved_wanted
        nb_arp_attempts := by simpa only [q', s', hq_at, ArpFailureAttemptHistory] using inv.nb_arp_attempts
        nb_arp_waiting := by simpa only [q', s', hq_at] using inv.nb_arp_waiting
        nb_arp_cooldown := by simpa only [q', s', hq_at] using inv.nb_arp_cooldown
        owed_start_lt := inv.owed_start_lt
        owed_len_le := inv.owed_len_le
        owed_arp_rel := by dsimp only [q', s']; rw [hq_at]; exact inv.owed_arp_rel
        owed_nd_rel := by
          obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
          refine ⟨dropped, live, hperm, fun x hx => ?_, ?_⟩
          · rcases hdrop x hx with hmd | ⟨ha, hb, hc⟩
            · exact Or.inl (hm.mpr (Or.inl hmd))
            · exact Or.inr ⟨by rw [hown_any_eq]; exact ha, hb, hc⟩
          · exact hlive.imp fun {o1 o2} h => by
              dsimp only [NdNaRel, s'] at h ⊢
              rw [hown_any_eq, hown_ass_eq]
              have hclk : q'.arp.clock = q.arp.clock := by dsimp only [q']; rw [hq_at]
              rw [hclk]
              exact h
        owed_up_start_lt := inv.owed_up_start_lt
        owed_up_len_le := inv.owed_up_len_le
        owed_up_eq := inv.owed_up_eq
        ipv6_enabled := inv.ipv6_enabled
        own_len_le := inv.own_len_le
        own_nonzero := by
          intro i hi x hx
          dsimp only [s'] at hi hx; rw [hownArr'_val, List.getElem?_set] at hx
          split at hx
          · rename_i heq
            simp only [show idx.val < s.nd.own.val.length by omega, ↓reduceIte] at hx
            cases hx; exact hnonzero
          · exact inv.own_nonzero i hi x hx
        own_nodup := by
          dsimp only [s']; rw [hownArr'_val, List.take_set]
          have hmap_set : ((s.nd.own.val.take s.nd.own_len.val).set idx.val o').map nd.Own.address =
              (s.nd.own.val.take s.nd.own_len.val).map nd.Own.address := by
            rw [List.map_set]
            have hget : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[idx.val]? = some o.address := by
              rw [List.getElem?_map, List.getElem?_take_of_lt hidx, ho]; rfl
            apply List.ext_getElem (by simp)
            intro i h1 h2
            by_cases hi : i = idx.val
            · subst hi; rw [List.getElem_set_self]
              have := List.getElem?_eq_getElem h2
              rw [hget] at this; exact Option.some.inj this
            · rw [List.getElem_set_ne (Ne.symm hi)]
          rw [hmap_set]; exact inv.own_nodup
        own_eq := hq'_own
        dups_mem := by
          intro a
          dsimp only [q', s']; rw [hq_at, inv.dups_mem a, hownArr'_val, List.take_set]
          constructor
          · rintro ⟨x, hx, hxd, hxa⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            have hne : i ≠ idx.val := by
              intro heq; subst heq
              rw [List.getElem_take] at hxd
              have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
              rw [ho] at h1; rw [(Option.some.inj h1).symm, hst] at hxd; cases hxd
            refine ⟨((s.nd.own.val.take s.nd.own_len.val).set idx.val o')[i]'(by rw [List.length_set]; exact hi),
              List.getElem_mem _, ?_, ?_⟩
            · rw [List.getElem_set_ne (Ne.symm hne)]; exact hxd
            · rw [List.getElem_set_ne (Ne.symm hne)]; exact hxa
          · rintro ⟨x, hx, hxd, hxa⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            rw [List.length_set] at hi
            by_cases heq : i = idx.val
            · subst heq; rw [List.getElem_set_self] at hxd; simp [o', hst] at hxd
            · rw [List.getElem_set_ne (Ne.symm heq)] at hxd hxa
              exact ⟨(s.nd.own.val.take s.nd.own_len.val)[i]'hi, List.getElem_mem hi, hxd, hxa⟩
        dups_false := by dsimp only [q']; rw [hq_at]; exact inv.dups_false
        own_dad_inv := by
          intro i hi x hx hxs
          dsimp only [s', q'] at hi hx ⊢
          rw [hownArr'_val, List.getElem?_set] at hx
          by_cases heq : idx.val = i
          · subst heq
            simp only [show idx.val < s.nd.own.val.length by omega, ↓reduceIte] at hx
            cases hx
            refine ⟨by simp [o', hsent1v, hsent0], by simp [o', hdad_inv.2.1], hdad_inv.2.2.1,
              fun h => by simp [o', hsent1v, hsent0] at h,
              fun _ => ?_⟩
            refine ⟨?_, le_refl _, ?_⟩
            · simp [o', hdad0.1]
            · simp only [o', hdlv, u64_saturating_add_val]
              exact activeAt_min_u64_max _
          · simp only [heq, ↓reduceIte] at hx
            have hne_addr : x.address ≠ o.address := by
              have hnodup := inv.own_nodup
              have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
                rw [List.length_take, hown4]; have := inv.own_len_le; omega
              have hmap_len : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length = s.nd.own_len.val := by
                rw [List.length_map, htake_len]
              have hgx : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[i]'(by omega) = x.address := by
                simp only [List.getElem_map, List.getElem_take]
                have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := i) (by have := inv.own_len_le; omega)
                rw [hx] at h1; exact congrArg nd.Own.address (Option.some.inj h1).symm
              have hgo : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[idx.val]'(by omega) = o.address := by
                simp only [List.getElem_map, List.getElem_take]
                have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
                rw [ho] at h1; exact congrArg nd.Own.address (Option.some.inj h1).symm
              intro e
              have hinj := List.nodup_iff_injective_getElem.mp hnodup
              have hfin : (⟨i, by omega⟩ : Fin ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length) =
                  ⟨idx.val, by omega⟩ := hinj (by dsimp only; rw [hgx, hgo, e])
              exact heq (congrArg Fin.val hfin).symm
            have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne_addr (ip6Of_inj e)
            simpa [hne_ip, _root_.Link.Calls.NdState.setTest] using inv.own_dad_inv i hi x hx hxs
        own_refused_inv := by
          intro i hi x hx hxs
          dsimp only [s', q'] at hi hx ⊢
          rw [hownArr'_val, List.getElem?_set] at hx
          by_cases heq : idx.val = i
          · subst heq
            simp only [show idx.val < s.nd.own.val.length by omega, ↓reduceIte] at hx
            cases hx
            refine ⟨by simp [o'], fun t ht => by simp [o'] at ht⟩
          · simp only [heq, ↓reduceIte] at hx
            have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e =>
              inv.own_addr_ne hi hidx (Ne.symm heq) hx ho (ip6Of_inj e)
            have h := inv.own_refused_inv i hi x hx hxs
            refine ⟨by simpa [hne_ip] using h.1, fun t ht => ?_⟩
            obtain ⟨h0, h1, h2⟩ := h.2 t ht
            exact ⟨h0, by simpa [hne_ip, _root_.Link.Calls.State.at, _root_.Link.Calls.NdState.setTest] using h1, h2⟩
        active_count_lt := inv.active_count_lt
        cache_nodup := inv.cache_nodup
        cache_nonmcast := inv.cache_nonmcast
        cache_eq := inv.cache_eq
        cache_fields := inv.cache_fields
        cache_failed := inv.cache_failed
        nd_cooldown := inv.nd_cooldown
        owedNs_perm := inv.owedNs_perm
        nsTimes_bound := inv.nsTimes_bound
        ns_unheld_le := inv.ns_unheld_le
        cache_spaced_le_since := inv.cache_spaced_le_since
        retransChangedAt_le := inv.retransChangedAt_le
        routers_nodup := inv.routers_nodup
        routers_eq := inv.routers_eq
        routers_fields := inv.routers_fields
        dests_nodup := inv.dests_nodup
        dests_nonmcast := inv.dests_nonmcast
        dest_next_lt := inv.dest_next_lt
        dests_eq := inv.dests_eq
        vars_eq := inv.vars_eq
        mtu_bounds := inv.mtu_bounds
        retrans_bounds := inv.retrans_bounds
        reachable_bounds := inv.reachable_bounds
        enabled_eq := inv.enabled_eq
        enabled_inv := inv.enabled_inv
        rs_len := inv.rs_len
        rs_last := inv.rs_last
        rs_solicit_at := inv.rs_solicit_at
        due_bound := hdue'_bound }
  exact ⟨s', out', optRawList msg s.address, ⟨ip6Of 0#u128, ip6Of group, 255, [], 0, none⟩,
    icmp, r, q', hrun, by rw [hout'_len, hlen], hstep, hinv'⟩

/-- The reading's test of a tentative address held at `idx`. -/
theorem test_of_own_at {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize) (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative) :
    q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, o.dad.received.val⟩ := by
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hle4 := inv.own_len_le
  have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4]; have := inv.own_len_le; omega
  have hget : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by omega) = o := by
    rw [List.getElem_take]
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1; exact (Option.some.inj h1).symm
  let l1 := (s.nd.own.val.take s.nd.own_len.val).take idx.val
  let l2 := (s.nd.own.val.take s.nd.own_len.val).drop (idx.val + 1)
  have hlist : s.nd.own.val.take s.nd.own_len.val = l1 ++ o :: l2 := by
    dsimp only [l1, l2]
    rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hnodup := inv.own_nodup
  rw [hlist, List.map_append, List.map_cons, List.nodup_append] at hnodup
  have hne_l1 : ∀ x ∈ l1, x.address ≠ o.address := fun x hx heq =>
    hnodup.2.2 x.address (List.mem_map_of_mem hx) o.address (List.mem_cons_self ..) heq
  simp only [_root_.Link.Calls.NdState.test, inv.own_eq, hlist, List.filterMap_append,
    List.filterMap_cons, hst]
  rw [List.findSome?_append]
  let fOwn : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  have hnone1 : (l1.filterMap fOwn).findSome? (fun (x : _root_.Link.Nd.Host.OwnAddress) =>
        if x.address = ip6Of o.address then match x.status with | .tentative d => some d | .assigned _ => none else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro y hy
    rw [List.mem_filterMap] at hy
    obtain ⟨x, hx, hfx⟩ := hy
    have hne : ip6Of x.address ≠ ip6Of o.address := fun e => hne_l1 x hx (ip6Of_inj e)
    cases hxs : x.state <;> simp only [fOwn, hxs, Option.some.injEq, reduceCtorEq] at hfx <;>
      (subst hfx; simp [hne])
  change ((l1.filterMap fOwn).findSome? (fun (x : _root_.Link.Nd.Host.OwnAddress) =>
    if x.address = ip6Of o.address then match x.status with | .tentative d => some d | .assigned _ => none else none)).or _ = _
  rw [hnone1]; simp

/-- The filtered reading of the interface's addresses ignores a test's
deadline and refusal time. -/
theorem own_read_set_deadline (l : List nd.Own) (i : Nat) (o : nd.Own) (dl : U64) (w : When)
    (hi : l[i]? = some o) :
    (l.set i { o with deadline := dl, refused := w }).filterMap (fun x =>
        match x.state with
        | .Tentative => some (⟨ip6Of x.address, x.anycast,
            .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩ : _root_.Link.Nd.Host.OwnAddress)
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none) =
      l.filterMap (fun x =>
        match x.state with
        | .Tentative => some (⟨ip6Of x.address, x.anycast,
            .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩ : _root_.Link.Nd.Host.OwnAddress)
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [List.set_cons_zero, List.filterMap_cons]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.set_cons_succ, List.filterMap_cons, ih k hi]

/-- The layer below refused the DAD solicitation of the tentative address at
`idx`, which was ready at `s.now`: `dad_refused` keeps its count, notes the
refusal time and sets the next try `RetransTimer` later, as the reading's
refused `dadNs` says. -/
theorem dad_refused_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o)
    (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hrefused : dadRefusedPassed s.nd.retrans_ms s.now o)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    ∃ s', discovery.Link.dad_refused Mem s s.now idx = ok s' ∧
      _root_.Link.Calls.StepOwn c q (.dadNs s.now.val (ip6Of o.address))
        { q with nd := { q.nd with
          dadRefused := fun x => if x = ip6Of o.address then some s.now.val else q.nd.dadRefused x
          missedDeadline := m } } ∧
      StateInv c s' { q with nd := { q.nd with
          dadRefused := fun x => if x = ip6Of o.address then some s.now.val else q.nd.dadRefused x
          missedDeadline := m } } ∧
      s' = { s with nd := { s.nd with own := s'.nd.own }, due := s'.due } ∧
      ∃ dl : U64, s'.nd.own.val = s.nd.own.val.set idx.val { o with deadline := dl, refused := .At s.now } := by
  have hsent0 : o.dad.sent.val = 0 := by
    have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hle4 := inv.own_len_le
  have hdad_inv := inv.own_dad_inv idx.val hidx o ho hst
  have hdad0 := hdad_inv.2.2.2.1 hsent0
  have href := inv.own_refused_inv idx.val hidx o ho hst
  have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
  have htest_o : q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, o.dad.received.val⟩ :=
    test_of_own_at inv idx hidx o ho hst
  obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  obtain ⟨⟨tested, imback⟩, him, htested_eq, hback_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.own.to_slice idx (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
  have htested_is_o : tested = o := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1
    have h2 : tested = s.nd.own.val[idx.val] := by simpa [Array.val_to_slice] using htested_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [htested_is_o] at him
  let o' : nd.Own := { o with deadline := dl, refused := .At s.now }
  let s4 := imback o'
  have hs4_val : s4.val = s.nd.own.val.set idx.val o' := by
    dsimp only [s4]; rw [hback_eq]; simp [Array.val_to_slice, slice_set_val]
  let ownArr' := arrayMutBack s.nd.own s4
  have hownArr'_val : ownArr'.val = s.nd.own.val.set idx.val o' := by
    dsimp only [ownArr']; rw [arrayMutBack_val _ _ (by rw [hs4_val, List.length_set, hown4]; simp), hs4_val]
  let s_mid : ArrayLink := { s with nd := { s.nd with own := ownArr' } }
  obtain ⟨due', hdue', hdue'_bound⟩ := next_due_spec s_mid inv.own_len_le
  let s' : ArrayLink := { s with nd := { s.nd with own := ownArr' }, due := due' }
  have hrun : discovery.Link.dad_refused Mem s s.now idx = ok s' := by
    unfold discovery.Link.dad_refused
    simp only [lift, Std.bind_ok]
    rw [hdl, Std.bind_ok]
    (try rw [mem_own_mut])
    rw [array_as_mut_eq, bind_pair_ok, him, bind_pair_ok, hdue', Std.bind_ok]
  refine ⟨s', hrun, ?_, ?_, rfl, dl, hownArr'_val⟩
  · -- the reading's refused `dadNs`
    refine ⟨by rw [inv.clock_eq], inv.bareIp_false, inv.ipv6_enabled, ⟨o.dad.sent.val, o.dad.received.val⟩,
      htest_o, by rw [inv.transmits_eq]; exact hsent, ?_, m, hm, by rw [hq_at]⟩
    rw [hdad0.1]
    have hr1 := href.1
    cases hr : o.refused with
    | Never =>
      rw [hr] at hr1
      simp only [List.getLast?_nil, _root_.Link.Calls.NdState.dadRetryAt, hr1]
      exact max_le hdad_inv.2.2.1 (Nat.zero_le _)
    | At t =>
      rw [hr] at hr1
      simp only [List.getLast?_nil, _root_.Link.Calls.NdState.dadRetryAt, hr1, hrt]
      exact max_le hdad_inv.2.2.1 (hrefused t hr)
  · -- the invariant
    have inv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
    have htake : (ownArr'.val.take s.nd.own_len.val) =
        (s.nd.own.val.take s.nd.own_len.val).set idx.val o' := by
      rw [hownArr'_val, List.take_set]
    have ho_take : (s.nd.own.val.take s.nd.own_len.val)[idx.val]? = some o := by
      rw [List.getElem?_take_of_lt hidx]; exact ho
    have hL : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by
        rw [List.length_take]; omega) = o :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ho_take)
    have hidx4 : idx.val < s.nd.own.val.length := by omega
    exact
      { inv_m with
        own_nonzero := fun i hi x hx => by
          dsimp only [s'] at hi hx
          rw [hownArr'_val, List.getElem?_set] at hx
          by_cases heq : idx.val = i
          · subst heq
            simp only [hidx4, ↓reduceIte, Option.some.injEq] at hx
            subst hx; exact inv.own_nonzero idx.val hidx o ho
          · simp only [heq, ↓reduceIte] at hx
            exact inv.own_nonzero i hi x hx
        own_nodup := by
          dsimp only [s']
          rw [htake, List.map_set]
          have he : o'.address = ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[idx.val]'(by
              rw [List.length_map, List.length_take]; omega) := by
            rw [List.getElem_map, hL]
          rw [he, List.set_getElem_self]
          exact inv.own_nodup
        own_eq := by
          dsimp only [s']
          rw [htake, inv.own_eq]
          exact (own_read_set_deadline _ idx.val o dl (.At s.now) ho_take).symm
        dups_mem := fun a => by
          dsimp only [s']
          rw [inv.dups_mem a, htake]
          constructor
          · rintro ⟨x, hx, hxd, hxa⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            by_cases hji : j = idx.val
            · subst hji
              have hmem := List.getElem_mem (l := (s.nd.own.val.take s.nd.own_len.val).set idx.val o')
                (by rw [List.length_set]; exact hj)
              rw [List.getElem_set_self] at hmem
              rw [hL] at hxd hxa
              exact ⟨o', hmem, hxd, hxa⟩
            · refine ⟨_, List.getElem_mem (by rw [List.length_set]; exact hj), ?_, ?_⟩
              · rw [List.getElem_set_ne (Ne.symm hji)]; exact hxd
              · rw [List.getElem_set_ne (Ne.symm hji)]; exact hxa
          · rintro ⟨x, hx, hxd, hxa⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            rw [List.length_set] at hj
            by_cases hji : j = idx.val
            · subst hji
              rw [List.getElem_set_self] at hxd hxa
              exact ⟨_, List.getElem_mem hj, by rw [hL]; exact hxd, by rw [hL]; exact hxa⟩
            · rw [List.getElem_set_ne (Ne.symm hji)] at hxd hxa
              exact ⟨_, List.getElem_mem hj, hxd, hxa⟩
        own_dad_inv := fun i hi x hx hxs => by
          dsimp only [s'] at hi hx ⊢
          rw [hownArr'_val, List.getElem?_set] at hx
          by_cases heq : idx.val = i
          · subst heq
            simp only [hidx4, ↓reduceIte, Option.some.injEq] at hx
            subst hx
            refine ⟨hdad_inv.1, hdad_inv.2.1, hdad_inv.2.2.1, fun _ => ⟨hdad0.1, ?_⟩,
              fun h => by simp only [o'] at h; omega⟩
            simp only [o', ownRetryAt]
            rw [hdlv, u64_saturating_add_val]
            unfold activeAt
            have := hdad_inv.2.2.1
            omega
          · simp only [heq, ↓reduceIte] at hx
            exact inv.own_dad_inv i hi x hx hxs
        own_refused_inv := fun i hi x hx hxs => by
          dsimp only [s'] at hi hx ⊢
          rw [hownArr'_val, List.getElem?_set] at hx
          by_cases heq : idx.val = i
          · subst heq
            simp only [hidx4, ↓reduceIte, Option.some.injEq] at hx
            subst hx
            refine ⟨by simp [o'], fun t ht => ?_⟩
            simp only [o', When.At.injEq] at ht; subst ht
            exact ⟨hsent0, hdad_inv.2.2.1, le_refl _⟩
          · simp only [heq, ↓reduceIte] at hx
            have hne : ip6Of x.address ≠ ip6Of o.address := fun e =>
              inv.own_addr_ne hi hidx (Ne.symm heq) hx ho (ip6Of_inj e)
            have h := inv.own_refused_inv i hi x hx hxs
            exact ⟨by simpa [hne] using h.1, h.2⟩
        due_bound := hdue'_bound }

private theorem nd_model_read_at {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) (hnz : addr ≠ 0#u128)
    {i : Nat} {n : nd.Neighbour6} (hi : i < 8) (hn : s.nd.cache.val[i]? = some n) (hna : n.address = addr) :
    q.nd.cache (ip6Of addr) = (if n.failed then none else some (readEntry n.entry)) := by
  rw [inv.cache_eq (ip6Of addr)]
  have hcache8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  have hget : s.nd.cache.val[i]'(by omega) = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := i) (by omega)
    rw [hn] at h1; exact (Option.some.inj h1).symm
  let l1 := s.nd.cache.val.take i
  let l2 := s.nd.cache.val.drop (i + 1)
  have hsplit : s.nd.cache.val = l1 ++ n :: l2 := by
    dsimp only [l1, l2]; rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hnone1 : l1.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj_lt : j < i := by dsimp only [l1] at hj; rw [List.length_take, hcache8] at hj; omega
    have hgx : s.nd.cache.val[j]? = some (l1[j]'hj) := by
      dsimp only [l1]; rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
    intro hxz hip
    exact inv.cache_nodup j i (by omega) hi (by omega) _ n hgx hn hxz (by rw [hna]; exact hnz)
      (by rw [hna]; exact ip6Of_inj hip)
  rw [hsplit, List.find?_append, hnone1]
  simp [hna, hnz]


theorem emit_ns_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (out : Slice U8)
    (hplace : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n)
    (hready : nsReadyPred s s.now n)
    (src : U128) (hsrc : nd.Nd.assigned_source Mem s.nd = ok src) (hsrc_nz : src ≠ 0#u128)
    (hlen : out.val.length = 86) :
    ∃ s' out' act opts ip icmp r q',
      discovery.Link.emit_ns Mem s s.now place out = ok (s', out') ∧
      out'.val.length = 86 ∧
      _root_.Link.Calls.Step c q
        (.ns s.now.val (ip6Of n.address) act opts ip icmp r (out'.val.map _root_.Link.ofWire)) q' ∧
      StateInv c s' q' := by
  have hcache8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  have hn_mem : n ∈ s.nd.cache.val := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
    rw [hn] at h1; rw [Option.some.inj h1]; exact List.getElem_mem (by omega)
  obtain ⟨hn_nz, hn_want, hn_time⟩ := hready
  have hn_live : n.failed = false := by
    cases failed : n.failed with
    | false => rfl
    | true => exact (hn_want (inv.cache_failed n hn_mem hn_nz failed).2.1).elim
  have hcf := inv.cache_fields n hn_mem hn_nz
  have hnm := inv.cache_nonmcast n hn_mem hn_nz
  obtain ⟨hsent_lt3, hreach_ip⟩ := hcf.2.2.2.2.2.2.1 hn_want
  have hne1 : n.address ≠ 1#u128 :=
    hcf.2.2.2.2.2.2.2.1 (by rcases hreach_ip with h | h <;> simp [h])
  have hsrc_ass : q.nd.assigned (ip6Of src) = true :=
    (assigned_source_iff_assigned inv hsrc).1 hsrc_nz
  have hwf := sender_wellFormed inv
  have hsrc_wf := hwf.2.2.2.1 (ip6Of src) (Or.inl hsrc_ass)
  -- `q.nd.cache (ip6Of n.address) = some (readEntry n.entry)`
  have hcache_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
    simpa [hn_live] using nd_model_read_at inv n.address hn_nz hplace hn rfl
  -- Determine `act`, `destination`, `to`, and `NsAddressed` + `ndwire_write_eth_parts`
  have hact_cases :
      ∃ (act : _root_.Link.Nd.Host.Action) (dst : U128) (toMac : Std.Array U8 6#usize),
        readSolicit n.want_ns = some act ∧
        (match n.want_ns with
          | .Nothing => ok (n.entry, n.address, n.entry.link)
          | .Multicast => do
              let group ← nd.solicited_node n.address
              let a ← nd.group_link group
              ok (n.entry, group, a)
          | .Unicast => ok (n.entry, n.address, n.entry.link)) = ok (n.entry, dst, toMac) ∧
        (match act with
          | .multicastNs => ip6Of dst = _root_.Link.Nd.solicitedNode (ip6Of n.address) ∧
              macOf toMac = _root_.Link.Nd.multicastMac (ip6Of dst)
          | .unicastNs => dst = n.address ∧ n.entry.reach ≠ nd.Reach.Incomplete ∧
              toMac = n.entry.link
          | _ => False) := by
    cases hwn : n.want_ns with
    | Nothing => exact absurd hwn hn_want
    | Multicast =>
      obtain ⟨group, hgroup, hgroup_ip6, -, -, -⟩ := solicited_node_spec n.address
      obtain ⟨macArr, hmacArr, hmacArr_eq⟩ := group_link_spec group
      exact ⟨.multicastNs, group, macArr, rfl,
        by simp only [hgroup, hmacArr, Std.bind_ok], ⟨hgroup_ip6, hmacArr_eq⟩⟩
    | Unicast =>
      exact ⟨.unicastNs, n.address, n.entry.link, rfl, rfl,
        ⟨rfl, hcf.2.2.2.2.1 hwn, rfl⟩⟩
  obtain ⟨act, dst, toMac, hact_read, hbranch, hact_props⟩ := hact_cases
  let msg : ndwire.NdOut :=
    { header := .NeighborSolicitation n.address,
      source := src,
      destination := dst,
      «to» := toMac,
      option := .Source,
      anycast_at := .Never,
      target_link := .Known }
  have hdst_ok : _root_.Link.Nd.isUnspecified (ip6Of dst) = false ∧
      _root_.Link.Nd.isLoopback (ip6Of dst) = false ∧
      (ip6Of dst = _root_.Link.Nd.solicitedNode (ip6Of n.address) ∨ ip6Of dst = ip6Of n.address) ∧
      (_root_.Link.Nd.isMulticast (ip6Of dst) = true → macOf toMac = _root_.Link.Nd.multicastMac (ip6Of dst)) := by
    cases act with
    | multicastNs =>
      obtain ⟨hsn, hmac⟩ := hact_props
      have hm : _root_.Link.Nd.isMulticast (ip6Of dst) = true := by
        rw [hsn]; unfold _root_.Link.Nd.isMulticast _root_.Link.Nd.solicitedNode; simp
      refine ⟨?_, ?_, Or.inl hsn, fun _ => hmac⟩
      · cases hu : _root_.Link.Nd.isUnspecified (ip6Of dst)
        · rfl
        · exfalso; have heq : ip6Of dst = _root_.Link.Nd.unspecified := (isUnspecified_eq_iff _).mp hu
          rw [heq] at hm; revert hm; decide
      · cases hl : _root_.Link.Nd.isLoopback (ip6Of dst)
        · rfl
        · exfalso; have heq : ip6Of dst = _root_.Link.Nd.loopback := beq_iff_eq.mp hl
          rw [heq] at hm; revert hm; decide
    | unicastNs =>
      obtain ⟨rfl, -, -⟩ := hact_props
      refine ⟨by rw [isUnspecified_ip6Of, decide_eq_false_iff_not]; exact hn_nz,
        by rw [isLoopback_ip6Of, decide_eq_false_iff_not]; exact hne1, Or.inr rfl,
        fun hm => by rw [isMulticast_ip6Of, decide_eq_true_eq] at hm; exact False.elim (hnm hm)⟩
    | _ => exact False.elim hact_props
  obtain ⟨out1, sl, back, sl1, icmp, r, hout1, hidx_sl, hsl1, hout'_len, hrdst, hrsrc, hrtag, hencEth⟩ :=
    ndwire_write_eth_parts inv msg out .none
      (by simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, hlen])
      hdst_ok.2.2.2
      (fun h => by simp [msg] at h)
      (by
        refine ⟨hdst_ok.1, hdst_ok.2.1, hsrc_wf.2.1, ?_, ?_⟩
        · change 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg ≤ q.nd.vars.linkMtu
          rw [inv.vars_eq]; have := inv.mtu_bounds.1
          simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen]; omega
        · have haddr_ip6 : LinkNdEmitRfc.addr n.address = ip6Of n.address := rfl
          simp only [msg, LinkNdEmitRfc.bodyOf, haddr_ip6]
          refine ⟨Or.inl hsrc_ass, hdst_ok.2.2.1,
            (by rw [isMulticast_ip6Of, decide_eq_false_iff_not]; exact hnm),
            (by rw [isUnspecified_ip6Of, decide_eq_false_iff_not]; exact hn_nz),
            (by rw [isLoopback_ip6Of, decide_eq_false_iff_not]; exact hne1),
            (fun hu => by rw [hsrc_wf.1] at hu; cases hu),
            (fun _ _ => by simp [optRawList, _root_.Link.Nd.hasOption, _root_.Link.Nd.optSourceLinkAddr])⟩)
  let out' := back sl1
  -- Execute remaining steps of `emit_ns`
  obtain ⟨n_idx, hn_idx, hn_idx_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; omega))
  have hn_idx_is_n : n_idx = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
    rw [hn] at h1
    have h2 : n_idx = s.nd.cache.val[place.val] := by simpa [Array.val_to_slice] using hn_idx_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [hn_idx_is_n] at hn_idx
  obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  obtain ⟨⟨ent, imback⟩, him, hent_eq, hback_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; omega))
  have hent_is_n : ent = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
    rw [hn] at h1
    have h2 : ent = s.nd.cache.val[place.val] := by simpa [Array.val_to_slice] using hent_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [hent_is_n] at him
  let sent1 := core.num.U8.saturating_add n.sent 1#u8
  have hsent1v : sent1.val = n.sent.val + 1 := by
    dsimp only [sent1]; rw [u8_saturating_add_val]; simp; omega
  let n' : nd.Neighbour6 :=
    { n with since := s.now, deadline := dl, sent := sent1, want_ns := .Nothing, ns_spaced_from := .At s.now }
  let s4 := imback n'
  have hs4_val : s4.val = s.nd.cache.val.set place.val n' := by
    dsimp only [s4]; rw [hback_eq]; simp [Array.val_to_slice, slice_set_val]
  let cacheArr' := arrayMutBack s.nd.cache s4
  have hcacheArr'_val : cacheArr'.val = s.nd.cache.val.set place.val n' := by
    dsimp only [cacheArr']; rw [arrayMutBack_val _ _ (by rw [hs4_val, List.length_set, hcache8]; simp), hs4_val]
  let s_mid : ArrayLink := { s with nd := { s.nd with cache := cacheArr' } }
  obtain ⟨due', hdue', hdue'_bound⟩ := next_due_spec s_mid inv.own_len_le
  let s' : ArrayLink := { s with nd := { s.nd with cache := cacheArr' }, due := due' }
  have hrun : discovery.Link.emit_ns Mem s s.now place out = ok (s', out') := by
    unfold discovery.Link.emit_ns
    have hsl1' : ndwire.write msg s.address sl = ok sl1 := hsl1
    rw [mem_cache_ref, Std.bind_ok, hn_idx, Std.bind_ok, hsrc, Std.bind_ok]
    have hbr' : (match n.want_ns with
        | nd.Solicit.Nothing => ok (n.entry, n.address, n.entry.link)
        | nd.Solicit.Multicast => do
            let group ← nd.solicited_node n.address
            let a ← nd.group_link group
            ok (n.entry, group, a)
        | nd.Solicit.Unicast => ok (n.entry, n.address, n.entry.link)) = ok (n.entry, dst, toMac) := hbranch
    have hbind3 : ∀ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ),
        (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := fun _ _ _ _ => by rw [Std.bind_ok]; rfl
    have hdl_branch : (do
        let i ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms)
        let deadline1 ← discovery.active_at i
        ok (back sl1, deadline1)) = ok (back sl1, dl) := by
      simp only [lift, Std.bind_ok, hdl]
    cases hwn : n.want_ns <;> (
      simp only [hwn] at hbr' ⊢
      rw [hbr', hbind3, hout1, Std.bind_ok, hidx_sl, bind_pair_ok, hsl1', Std.bind_ok]
      rcases hreach_ip with hr | hr <;> (
        simp only [hr, hdl_branch]
        rw [bind_pair_ok, array_as_mut_eq, bind_pair_ok, him, bind_pair_ok]
        simp only [lift, Std.bind_ok]
        rw [hdue', Std.bind_ok]))
  -- Build `Step.ns`
  have howed_mem : (ip6Of n.address, act) ∈ q.nd.owedNs := by
    rw [inv.owedNs_perm.mem_iff, List.mem_filterMap]
    exact ⟨n, hn_mem, by simp [hn_nz, hact_read]⟩
  have hns_addr : _root_.Link.Calls.NsAddressed q.nd (ip6Of n.address) act
      ⟨ip6Of src, ip6Of dst, 255, [], 0, none⟩ r := by
    refine ⟨⟨ip6Of src, hsrc_ass, fun _ => rfl⟩, ?_⟩
    cases act with
    | multicastNs => exact hact_props.1
    | unicastNs =>
      obtain ⟨rfl, hne_inc, rfl⟩ := hact_props
      refine ⟨rfl, readEntry n.entry, macOf n.entry.link, hcache_n, ?_, hrdst⟩
      cases hr : n.entry.reach <;> simp [readEntry, hr] at hne_inc ⊢
    | _ => exact False.elim hact_props
  have hns_spacing : _root_.Link.Nd.Host.NsSpacing q.nd.vars.retransTimer
      ((q.nd.nsTimes (ip6Of n.address)).getLast?.toList ++ [s.now.val]) := by
    cases hgl : (q.nd.nsTimes (ip6Of n.address)).getLast? with
    | none => simp [_root_.Link.Nd.Host.NsSpacing]
    | some t0 =>
      simp [_root_.Link.Nd.Host.NsSpacing]
      have ht0_mem : t0 ∈ q.nd.nsTimes (ip6Of n.address) := List.mem_of_getLast? hgl
      have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
      rw [hrt]
      rcases inv.nsTimes_bound (ip6Of n.address) t0 ht0_mem with
        ⟨n0, hn0_mem, hn0_nz, hn0_ip, l, hl_at, ht0_le⟩ | ⟨hnc, -⟩
      · have hn0_eq : n0 = n := by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn0_mem
          have hj_eq : j = place.val := by
            by_contra hne
            exact inv.cache_nodup j place.val (by omega) hplace hne _ n
              (List.getElem?_eq_getElem hj) hn hn0_nz hn_nz (ip6Of_inj hn0_ip)
          subst hj_eq
          have h1 := List.getElem?_eq_getElem hj; rw [hn] at h1; exact (Option.some.inj h1).symm
        subst hn0_eq
        rw [hl_at] at hn_time
        simp only at hn_time
        omega
      · exact absurd rfl (hnc n hn_mem hn_nz)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (ip6Of n.address, act)
      nsTimes := fun x => if x = ip6Of n.address then q.nd.nsTimes x ++ [s.now.val] else q.nd.nsTimes x
      sent := fun x => if x = ip6Of n.address then q.nd.sent x + 1 else q.nd.sent x
      since := fun x => if x = ip6Of n.address then s.now.val else q.nd.since x
      missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.ns s.now.val (ip6Of n.address) act (optRawList msg s.address)
        ⟨ip6Of src, ip6Of dst, 255, [], 0, none⟩ icmp r
        (out'.val.map _root_.Link.ofWire)) q' := by
    have haddr_ip6 : LinkNdEmitRfc.addr n.address = ip6Of n.address := rfl
    exact ⟨by rw [inv.clock_eq], inv.bareIp_false, inv.ipv6_enabled, howed_mem, hns_addr, hns_spacing,
      by simpa [msg, LinkNdEmitRfc.bodyOf, haddr_ip6] using hencEth,
      m, hm, rfl⟩
  -- Preserve `StateInv c s' q'`
  have hinv' : StateInv c s' q' := by
    have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
    have hsplit_cache : ∃ l1 l2, s.nd.cache.val = l1 ++ n :: l2 ∧ l1.length = place.val ∧
        s'.nd.cache.val = l1 ++ n' :: l2 := by
      have hget : s.nd.cache.val[place.val]'(by omega) = n := by
        have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
        rw [hn] at h1; exact (Option.some.inj h1).symm
      refine ⟨s.nd.cache.val.take place.val, s.nd.cache.val.drop (place.val + 1), ?_, ?_, ?_⟩
      · rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
      · rw [List.length_take, hcache8]; omega
      · dsimp only [s']; rw [hcacheArr'_val]
        have h1 : s.nd.cache.val = s.nd.cache.val.take place.val ++ n :: s.nd.cache.val.drop (place.val + 1) := by
          rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
        conv_lhs => rw [h1]
        have hl : (s.nd.cache.val.take place.val).length = place.val := by rw [List.length_take, hcache8]; omega
        have hset := list_set_append_eq (s.nd.cache.val.take place.val) (s.nd.cache.val.drop (place.val + 1)) n n'
        rwa [hl] at hset
    obtain ⟨c1, c2, hcsplit, hc1_len, hc'split⟩ := hsplit_cache
    refine
      { medium := inv.medium
        bareIp_false := inv.bareIp_false
        maxAddrs4_eq := inv.maxAddrs4_eq
        maxAddrs6_eq := inv.maxAddrs6_eq
        maxOwedUp_eq := inv.maxOwedUp_eq
        maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
        supportsLifetimes_eq := inv.supportsLifetimes_eq
        station_hrd := inv.station_hrd
        station_hw := inv.station_hw
        station_mac := inv.station_mac
        station_active := inv.station_active
        station_promisc := inv.station_promisc
        station_timeout := inv.station_timeout
        station_broadcasts := inv.station_broadcasts
        keep_ms_eq := inv.keep_ms_eq
        transmits_eq := inv.transmits_eq
        dad_one := inv.dad_one
        loopback_c := inv.loopback_c
        loopback_s := inv.loopback_s
        timerSlack_eq := inv.timerSlack_eq
        clock_eq := by dsimp only [q', s']; rw [hq_at]; exact inv.clock_eq
        addrs4_len := inv.addrs4_len
        addrs4_nodup := inv.addrs4_nodup
        addrs4_eq := by dsimp only [q', s']; rw [hq_at]; exact inv.addrs4_eq
        nb_nodup := inv.nb_nodup
        nb_resolved_in_table := by dsimp only [q', s']; rw [hq_at]; exact inv.nb_resolved_in_table
        table_in_nb := by dsimp only [q', s']; rw [hq_at]; exact inv.table_in_nb
        table_pro := by dsimp only [q', s']; rw [hq_at]; exact inv.table_pro
        table_nodup := by dsimp only [q', s']; rw [hq_at]; exact inv.table_nodup
        asked_bound := by dsimp only [q', s']; rw [hq_at]; exact inv.asked_bound
        asked_spacing := by dsimp only [q', s']; rw [hq_at]; exact inv.asked_spacing
        nb_asked_le := inv.nb_asked_le
        unheld_le := inv.unheld_le
        arp_due_bound := inv.arp_due_bound
        nb_want_unicast := inv.nb_want_unicast
        nb_arp_unresolved_wanted := inv.nb_arp_unresolved_wanted
        nb_arp_attempts := by simpa only [q', s', hq_at, ArpFailureAttemptHistory] using inv.nb_arp_attempts
        nb_arp_waiting := by simpa only [q', s', hq_at] using inv.nb_arp_waiting
        nb_arp_cooldown := by simpa only [q', s', hq_at] using inv.nb_arp_cooldown
        owed_start_lt := inv.owed_start_lt
        owed_len_le := inv.owed_len_le
        owed_arp_rel := by dsimp only [q', s']; rw [hq_at]; exact inv.owed_arp_rel
        owed_nd_rel := by
          obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
          refine ⟨dropped, live, hperm, fun x hx => ?_,
            hlive.imp fun {o1 o2} h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q', hq_at] using h⟩
          rcases hdrop x hx with hmd | hrest
          · exact Or.inl (hm.mpr (Or.inl hmd))
          · exact Or.inr hrest
        owed_up_start_lt := inv.owed_up_start_lt
        owed_up_len_le := inv.owed_up_len_le
        owed_up_eq := inv.owed_up_eq
        ipv6_enabled := inv.ipv6_enabled
        own_len_le := inv.own_len_le
        own_nonzero := inv.own_nonzero
        own_nodup := inv.own_nodup
        own_eq := inv.own_eq
        dups_mem := by dsimp only [q']; rw [hq_at]; exact inv.dups_mem
        dups_false := by dsimp only [q']; rw [hq_at]; exact inv.dups_false
        own_dad_inv := inv.own_dad_inv
        own_refused_inv := inv.own_refused_inv
        active_count_lt := by
          have hac : activeCount s'.nd.cache.val = activeCount s.nd.cache.val := by
            rw [hc'split, hcsplit]; simp only [activeCount, List.countP_append, List.countP_cons, n']
          rw [hac]; exact inv.active_count_lt
        cache_nodup := by
          intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
          dsimp only [s'] at hn1 hn2
          rw [hcacheArr'_val, List.getElem?_set] at hn1 hn2
          have hf1 : ∃ m1, s.nd.cache.val[i]? = some m1 ∧ m1.address = n1.address := by
            split at hn1
            · rename_i heq; subst heq
              simp only [show place.val < s.nd.cache.val.length by omega, ↓reduceIte] at hn1
              cases hn1; exact ⟨n, hn, rfl⟩
            · exact ⟨n1, hn1, rfl⟩
          have hf2 : ∃ m2, s.nd.cache.val[j]? = some m2 ∧ m2.address = n2.address := by
            split at hn2
            · rename_i heq; subst heq
              simp only [show place.val < s.nd.cache.val.length by omega, ↓reduceIte] at hn2
              cases hn2; exact ⟨n, hn, rfl⟩
            · exact ⟨n2, hn2, rfl⟩
          obtain ⟨m1, hm1, hm1a⟩ := hf1; obtain ⟨m2, hm2, hm2a⟩ := hf2
          rw [← hm1a, ← hm2a]
          exact inv.cache_nodup i j hi hj hij m1 m2 hm1 hm2 (by rw [hm1a]; exact h1nz) (by rw [hm2a]; exact h2nz)
        cache_nonmcast := by
          intro x hx hxz
          rw [hc'split, List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | rfl | h2
          · exact inv.cache_nonmcast x (by rw [hcsplit]; simp [h1]) hxz
          · exact hnm
          · exact inv.cache_nonmcast x (by rw [hcsplit]; simp [h2]) hxz
        cache_eq := by
          intro a
          rw [inv.cache_eq a, hc'split, hcsplit]
          simp only [List.find?_append, List.find?_cons]
          cases c1.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a)) with
          | some x => rfl
          | none =>
            simp only [Option.or_none, Option.none_or, n']
            cases (n.address != 0#u128 && decide (ip6Of n.address = a)) <;> rfl
        cache_fields := by
          intro x hx hxz
          rw [hc'split, List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | rfl | h2
          · have hmem_old : x ∈ s.nd.cache.val := by rw [hcsplit]; simp [h1]
            have hne_addr : x.address ≠ n.address := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
              have hj_lt : j < place.val := by omega
              have hgx : s.nd.cache.val[j]? = some (c1[j]'hj) := by
                rw [hcsplit, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
              exact inv.cache_nodup j place.val (by omega) hplace (by omega) _ n hgx hn hxz hn_nz
            have hne_ip : ip6Of x.address ≠ ip6Of n.address := fun e => hne_addr (ip6Of_inj e)
            simpa [q', s', cacheDeadline, hne_ip] using inv.cache_fields x hmem_old hxz
          · refine ⟨fun _ => by simp [q', n'], le_refl _,
              fun _ => by simp [q', n', hsent1v, hcf.2.2.1 hn_live],
              by simp [n', hsent1v]; omega,
              fun h => by simp [n'] at h,
              fun h => by simp [n'] at h,
              fun h => by simp [n'] at h,
              fun _ => hne1, ?_, fun t ht => by simp [n'] at ht; rw [← ht]⟩
            intro _
            simp only [cacheDeadline, n', hdlv, u64_saturating_add_val]
            rcases hreach_ip with hr | hr <;> simp only [hr] <;> exact activeAt_min_u64_max _
          · have hmem_old : x ∈ s.nd.cache.val := by rw [hcsplit]; simp [h2]
            have hne_addr : x.address ≠ n.address := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
              have hgx : s.nd.cache.val[place.val + 1 + j]? = some (c2[j]'hj) := by
                rw [hcsplit, List.getElem?_append_right (by omega), hc1_len]
                have : place.val + 1 + j - place.val = j + 1 := by omega
                rw [this, List.getElem?_cons_succ, List.getElem?_eq_getElem hj]
              have hlen_c2 : c2.length = 8 - (place.val + 1) := by
                have := congrArg List.length hcsplit; simp [hcache8, hc1_len] at this; omega
              exact inv.cache_nodup (place.val + 1 + j) place.val (by omega) hplace (by omega) _ n hgx hn hxz hn_nz
            have hne_ip : ip6Of x.address ≠ ip6Of n.address := fun e => hne_addr (ip6Of_inj e)
            simpa [q', s', cacheDeadline, hne_ip] using inv.cache_fields x hmem_old hxz
        cache_failed := by
          intro x member nonzero failed
          rw [hc'split, List.mem_append, List.mem_cons] at member
          rcases member with before | rfl | after
          · exact inv.cache_failed x (by rw [hcsplit]; simp [before]) nonzero failed
          · change n.failed = true at failed
            rw [hn_live] at failed
            contradiction
          · exact inv.cache_failed x (by rw [hcsplit]; simp [after]) nonzero failed
        nd_cooldown := by
          change NdCooldownInv cacheArr'.val s.now.val q'.nd
          rw [hcacheArr'_val]
          refine inv.nd_cooldown.writeWithoutFailure hn ?_ ?_ rfl
          · simp [hn_live]
          · simp [n', hn_live]
        owedNs_perm := by
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) := fun x =>
            if x.address == 0#u128 then none else (readSolicit x.want_ns).map (ip6Of x.address, ·)
          have h1 : s.nd.cache.val.filterMap f = c1.filterMap f ++ (ip6Of n.address, act) :: c2.filterMap f := by
            rw [hcsplit, List.filterMap_append, List.filterMap_cons]
            simp [f, hn_nz, hact_read]
          have h2 : s'.nd.cache.val.filterMap f = c1.filterMap f ++ c2.filterMap f := by
            rw [hc'split, List.filterMap_append, List.filterMap_cons]
            simp [f, n', readSolicit]
          change (q.nd.owedNs.erase (ip6Of n.address, act)).Perm (s'.nd.cache.val.filterMap f)
          rw [h2]
          have hperm0 : q.nd.owedNs.Perm (c1.filterMap f ++ (ip6Of n.address, act) :: c2.filterMap f) := by
            rw [← h1]; exact inv.owedNs_perm
          have hmid : (c1.filterMap f ++ (ip6Of n.address, act) :: c2.filterMap f).Perm
              ((ip6Of n.address, act) :: (c1.filterMap f ++ c2.filterMap f)) := List.perm_middle
          have herase := (hperm0.trans hmid).erase (ip6Of n.address, act)
          simpa [List.erase_cons_head] using herase
        nsTimes_bound := by
          intro a t ht
          dsimp only [q'] at ht
          by_cases ha : a = ip6Of n.address
          · subst ha
            simp only [↓reduceIte, List.mem_append, List.mem_singleton] at ht
            left
            refine ⟨n', by rw [hc'split]; simp, hn_nz, rfl, s.now, rfl, ?_⟩
            rcases ht with hold | rfl
            · rcases inv.nsTimes_bound (ip6Of n.address) t hold with
                ⟨n0, hn0_mem, hn0_nz, hn0_ip, l, hl_at, ht_le⟩ | ⟨hnc, -⟩
              · have := (inv.cache_fields n0 hn0_mem hn0_nz).2.2.2.2.2.2.2.2.2 l hl_at; omega
              · exact absurd rfl (hnc n hn_mem hn_nz)
            · exact le_refl _
          · simp only [ha, ↓reduceIte] at ht
            rcases inv.nsTimes_bound a t ht with
              ⟨n0, hn0_mem, hn0_nz, hn0_ip, l, hl_at, ht_le⟩ | ⟨hnc, hu⟩
            · left
              rw [hcsplit, List.mem_append, List.mem_cons] at hn0_mem
              rcases hn0_mem with h1 | rfl | h2
              · exact ⟨n0, by rw [hc'split]; simp [h1], hn0_nz, hn0_ip, l, hl_at, ht_le⟩
              · exact absurd hn0_ip.symm ha
              · exact ⟨n0, by rw [hc'split]; simp [h2], hn0_nz, hn0_ip, l, hl_at, ht_le⟩
            · refine Or.inr ⟨fun x hx hxz => ?_, hu⟩
              rw [hc'split, List.mem_append, List.mem_cons] at hx
              rcases hx with h1 | rfl | h2
              · exact hnc x (by rw [hcsplit]; simp [h1]) hxz
              · exact fun e => ha e.symm
              · exact hnc x (by rw [hcsplit]; simp [h2]) hxz
        ns_unheld_le := inv.ns_unheld_le
        cache_spaced_le_since := by
          intro x hx hxz l hl
          rw [hc'split, List.mem_append, List.mem_cons] at hx
          rcases hx with h1 | rfl | h2
          · exact inv.cache_spaced_le_since x (by rw [hcsplit]; simp [h1]) hxz l hl
          · simp [n'] at hl ⊢; rw [← hl]
          · exact inv.cache_spaced_le_since x (by rw [hcsplit]; simp [h2]) hxz l hl
        retransChangedAt_le := inv.retransChangedAt_le
        routers_nodup := inv.routers_nodup
        routers_eq := inv.routers_eq
        routers_fields := inv.routers_fields
        dests_nodup := inv.dests_nodup
        dests_nonmcast := inv.dests_nonmcast
        dest_next_lt := inv.dest_next_lt
        dests_eq := inv.dests_eq
        vars_eq := inv.vars_eq
        mtu_bounds := inv.mtu_bounds
        retrans_bounds := inv.retrans_bounds
        reachable_bounds := inv.reachable_bounds
        enabled_eq := inv.enabled_eq
        enabled_inv := inv.enabled_inv
        rs_len := inv.rs_len
        rs_last := inv.rs_last
        rs_solicit_at := inv.rs_solicit_at
        due_bound := hdue'_bound }
  exact ⟨s', out', act, optRawList msg s.address, ⟨ip6Of src, ip6Of dst, 255, [], 0, none⟩,
    icmp, r, q', hrun, by rw [hout'_len, hlen], hstep, hinv'⟩

theorem emit_rs_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (out : Slice U8)
    (hready : rsReadyPred s s.now)
    (src : U128) (hsrc : nd.Nd.assigned_source Mem s.nd = ok src)
    (hlen : out.val.length = if src = 0#u128 then 62 else 70) :
    ∃ s' out' opts ip icmp r q',
      discovery.Link.emit_rs Mem s s.now out = ok (s', out') ∧
      out'.val.length = out.val.length ∧
      _root_.Link.Calls.Step c q
        (.rs s.now.val opts ip icmp r (out'.val.map _root_.Link.ofWire)) q' ∧
      StateInv c s' q' := by
  obtain ⟨hsol_ne, hsol_lt3, hrs_time⟩ := hready
  obtain ⟨hen_yes, hrs_times, hras_lt_delay, hras_no_after⟩ := inv.rs_solicit_at hsol_ne
  obtain ⟨hen_le, -⟩ := inv.enabled_inv.2 hen_yes
  have hq_en : q.nd.enabled = some s.nd.enabled_at.val := by rw [inv.enabled_eq, hen_yes]
  -- Build the RS message
  let opt : ndwire.LinkOption := if src = 0#u128 then .Nothing else .Source
  obtain ⟨macArr, hmacArr, hmacArr_eq⟩ := group_link_spec nd.ALL_ROUTERS
  let msg : ndwire.NdOut :=
    { header := .RouterSolicitation,
      source := src,
      destination := nd.ALL_ROUTERS,
      «to» := macArr,
      option := opt,
      anycast_at := .Never,
      target_link := .Known }
  have hwf := sender_wellFormed inv
  have hsrc_ok : (q.nd.sender c).assigned (ip6Of src) ∨
      (_root_.Link.Nd.isUnspecified (ip6Of src) = true ∧ ¬ ∃ a, (q.nd.sender c).assigned a) := by
    by_cases h0 : src = 0#u128
    · right
      refine ⟨by rw [h0, ip6Of_zero]; rfl, ?_⟩
      rintro ⟨a, ha⟩
      have hff := (assigned_source_iff_assigned inv hsrc).2 h0 a
      change q.nd.assigned a = true at ha
      rw [hff] at ha; cases ha
    · exact Or.inl ((assigned_source_iff_assigned inv hsrc).1 h0)
  have hsrc_nl : _root_.Link.Nd.isLoopback (ip6Of src) = false := by
    rcases hsrc_ok with hass | ⟨hu, -⟩
    · exact (hwf.2.2.2.1 (ip6Of src) (Or.inl hass)).2.1
    · have h0 : src = 0#u128 := by rw [isUnspecified_ip6Of] at hu; simpa using hu
      rw [h0, isLoopback_ip6Of]; decide
  have hlen_msg : out.val.length = 14 + 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg := by
    rw [hlen]; dsimp only [msg, opt]
    by_cases h0 : src = 0#u128 <;>
      simp [h0, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen]
  obtain ⟨out1, sl, back, sl1, icmp, r, hout1, hidx_sl, hsl1, hout'_len, hrdst, hrsrc, hrtag, hencEth⟩ :=
    ndwire_write_eth_parts inv msg out .none hlen_msg
      (fun _ => hmacArr_eq)
      (fun h => by dsimp only [msg, opt] at h; split at h <;> cases h)
      (by
        refine ⟨by change _root_.Link.Nd.isUnspecified (ip6Of nd.ALL_ROUTERS) = false; rw [ip6Of_allRouters]; decide,
          by change _root_.Link.Nd.isLoopback (ip6Of nd.ALL_ROUTERS) = false; rw [ip6Of_allRouters]; decide,
          hsrc_nl, ?_, ?_⟩
        · change 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg ≤ q.nd.vars.linkMtu
          rw [inv.vars_eq]; have := inv.mtu_bounds.1
          dsimp only [msg, opt]; split <;>
            simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen] <;> omega
        · simp only [msg, LinkNdEmitRfc.bodyOf]
          refine ⟨hsrc_ok, fun hu => ?_, ip6Of_allRouters⟩
          have h0 : src = 0#u128 := by rw [isUnspecified_ip6Of] at hu; simpa using hu
          simp [optRawList, opt, h0, _root_.Link.Nd.hasOption])
  let out' := back sl1
  -- Execute remaining steps of `emit_rs`
  obtain ⟨sol1, hsol1, hsol1v⟩ := LinkStationSend.ok_of_spec
    (U8.add_spec (x := s.nd.solicitations) (y := 1#u8) (by scalar_tac))
  have hsol1_eq : sol1.val = s.nd.solicitations.val + 1 := hsol1v
  have hmax3 : nd.MAX_RTR_SOLICITATIONS = 3#u8 := by simp [nd.MAX_RTR_SOLICITATIONS]
  have hint4000 : nd.RTR_SOLICITATION_INTERVAL_MS = 4000#u64 := by
    simp [nd.RTR_SOLICITATION_INTERVAL_MS]
  obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add s.now nd.RTR_SOLICITATION_INTERVAL_MS)
  let solAt' : U64 := if sol1 < nd.MAX_RTR_SOLICITATIONS then dl else core.num.U64.MAX
  let s_mid : ArrayLink :=
    { s with nd := { s.nd with solicitations := sol1, solicit_at := solAt', last_rs := .At s.now } }
  obtain ⟨due', hdue', hdue'_bound⟩ := next_due_spec s_mid inv.own_len_le
  let s' : ArrayLink :=
    { s with nd := { s.nd with solicitations := sol1, solicit_at := solAt', last_rs := .At s.now }, due := due' }
  have hrun : discovery.Link.emit_rs Mem s s.now out = ok (s', out') := by
    unfold discovery.Link.emit_rs
    rw [hsrc, Std.bind_ok]
    have hopt_ok : (if src = 0#u128 then ok ndwire.LinkOption.Nothing else ok ndwire.LinkOption.Source) = ok opt := by
      dsimp only [opt]; split <;> rfl
    have hsl1' : ndwire.write msg s.address sl = ok sl1 := hsl1
    rw [hopt_ok, Std.bind_ok, hmacArr, Std.bind_ok, hout1, Std.bind_ok, hidx_sl, bind_pair_ok,
        hsl1', Std.bind_ok, hsol1, Std.bind_ok]
    have hbranch : (if sol1 < nd.MAX_RTR_SOLICITATIONS then do
        let i2 ← lift (core.num.U64.saturating_add s.now nd.RTR_SOLICITATION_INTERVAL_MS)
        let i3 ← discovery.active_at i2
        ok (back sl1, i3)
      else ok (back sl1, core.num.U64.MAX)) = ok (back sl1, solAt') := by
      dsimp only [solAt']
      split <;> simp only [lift, Std.bind_ok, hdl]
    rw [hbranch, bind_pair_ok, hdue', Std.bind_ok]
  -- Prove `RsTimes s.nd.enabled_at.val (q.nd.rs ++ [s.now.val]) q.nd.ras`
  have hras_lt_now : ∀ a ∈ q.nd.ras, a < s.now.val := by
    intro a ha
    by_cases hs0 : s.nd.solicitations = 0#u8
    · rcases hrs_time with ⟨-, hdel_le, -⟩ | ⟨hsne, -⟩
      · have hlt := hras_lt_delay a ha; omega
      · exact absurd hs0 hsne
    · obtain ⟨l, -, hl_le, hl_all⟩ := inv.rs_last.2 hs0
      have hlen_pos : 0 < q.nd.rs.length := by
        rw [inv.rs_len.1]
        have : s.nd.solicitations.val ≠ 0 := fun e => hs0 (UScalar.eq_of_val_eq e)
        omega
      cases hqrs : q.nd.rs with
      | nil => simp [hqrs] at hlen_pos
      | cons t0 rest =>
        have ht0_mem : t0 ∈ q.nd.rs := by rw [hqrs]; exact List.mem_cons_self ..
        have hnot := hras_no_after a ha t0 ht0_mem
        have ht0_le := hl_all t0 ht0_mem
        omega
  have hrs_times' : _root_.Link.Nd.Host.RsTimes s.nd.enabled_at.val (q.nd.rs ++ [s.now.val]) q.nd.ras := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, inv.rs_len.1,
        _root_.Link.Nd.Host.maxRtrSolicitations]
      omega
    · intro t ht
      rcases hrs_time with ⟨hs0, hdel_le, hle1000⟩ | ⟨hsne, hlr_ok⟩
      · have hnil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by rw [inv.rs_len.1, hs0]; rfl)
        rw [hnil, List.nil_append, List.head?_cons] at ht
        cases ht
        exact ⟨hen_le, by simp only [_root_.Link.Nd.Host.maxRtrSolicitationDelay]; omega⟩
      · have hne_nil : q.nd.rs ≠ [] := fun e => by
          have := inv.rs_len.1; rw [e] at this
          exact hsne (UScalar.eq_of_val_eq (by simpa using this.symm))
        cases hqrs : q.nd.rs with
        | nil => exact absurd hqrs hne_nil
        | cons t0 rest =>
          rw [hqrs, List.cons_append, List.head?_cons] at ht
          cases ht
          exact hrs_times.2.1 t (by rw [hqrs]; simp)
    · rw [List.pairwise_append]
      refine ⟨hrs_times.2.2.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rcases hrs_time with ⟨hs0, -, -⟩ | ⟨hsne, hlr_ok⟩
      · have hnil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by rw [inv.rs_len.1, hs0]; rfl)
        rw [hnil] at ha; cases ha
      · obtain ⟨l, hl_at, -, hl_all⟩ := inv.rs_last.2 hsne
        rw [hl_at] at hlr_ok
        have ha_le := hl_all a ha
        simp only [_root_.Link.Nd.Host.rtrSolicitationInterval]
        omega
    · intro s0 hs0 a ha s1 hs1 hle
      have ha_lt := hras_lt_now a ha
      simp only [List.mem_append, List.mem_singleton] at hs0 hs1
      rcases hs0 with h0 | rfl
      · exact absurd hle (hras_no_after a ha s0 h0)
      · omega
  -- Build `Step.rs`
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd with rs := q.nd.rs ++ [s.now.val], missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.rs s.now.val (optRawList msg s.address)
        ⟨ip6Of src, ip6Of nd.ALL_ROUTERS, 255, [], 0, none⟩ icmp r
        (out'.val.map _root_.Link.ofWire)) q' :=
    ⟨by rw [inv.clock_eq], inv.bareIp_false, inv.ipv6_enabled,
      ⟨s.nd.enabled_at.val, Or.inl hq_en, hrs_times'⟩, ip6Of_allRouters,
      by simpa [msg, LinkNdEmitRfc.bodyOf] using hencEth, m, hm, rfl⟩
  -- Preserve `StateInv c s' q'`
  have hinv' : StateInv c s' q' := by
    have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
    have hq'_eq : q' = { q with nd := { q.nd with rs := q.nd.rs ++ [s.now.val], missedDeadline := m } } := by
      dsimp only [q']; rw [hq_at]
    rw [hq'_eq]
    refine
      { inv with
        owed_nd_rel := by
          obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
          refine ⟨dropped, live, hperm, fun x hx => ?_,
            hlive.imp fun {o1 o2} h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
          rcases hdrop x hx with hmd | hrest
          · exact Or.inl (hm.mpr (Or.inl hmd))
          · exact Or.inr hrest
        enabled_inv := ⟨(fun hno => by rw [hen_yes] at hno; cases hno), inv.enabled_inv.2⟩
        rs_len := by
          dsimp only [s']; rw [List.length_append, List.length_singleton, inv.rs_len.1, hsol1_eq]
          exact ⟨rfl, by omega, inv.rs_len.2.2⟩
        rs_last := by
          dsimp only [s']
          refine ⟨(fun h0 => by
              have : sol1.val = 0 := by rw [h0]; rfl
              omega),
            fun _ => ⟨s.now, rfl, le_refl _, fun t ht => ?_⟩⟩
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with hold | rfl
          · by_cases hs0 : s.nd.solicitations = 0#u8
            · have hnil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by rw [inv.rs_len.1, hs0]; rfl)
              rw [hnil] at hold; cases hold
            · obtain ⟨l, -, hl_le, hl_all⟩ := inv.rs_last.2 hs0
              have := hl_all t hold; omega
          · exact le_refl _
        rs_solicit_at := fun _ => ⟨hen_yes, hrs_times', hras_lt_delay, fun a ha t ht => by
          have ha_lt := hras_lt_now a ha
          simp only [List.mem_append, List.mem_singleton] at ht
          rcases ht with hold | rfl
          · exact hras_no_after a ha t hold
          · omega⟩
        due_bound := hdue'_bound }
  exact ⟨s', out', optRawList msg s.address, ⟨ip6Of src, ip6Of nd.ALL_ROUTERS, 255, [], 0, none⟩,
    icmp, r, q', hrun, hout'_len, hstep, hinv'⟩

/-- Complete spec of `discovery.Link.write_nd_ready`: when `nd_ready_len s s.now = ok len` with
`len.val > 0` and `out.length = len.val`, writes the highest-priority ready ND frame (DAD NS,
neighbor NS, or RS), returns `ok (true, s', out')`, steps `Link.Calls.Step c q ev q'` with
`down = [.frame (out'.val.map Link.ofWire)]`, `below = []`, `above = []`, `up = []`,
`time = some s.now.val`, and preserves `StateInv c s' q'`. -/
theorem write_nd_ready_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (out : Slice U8) (len : Usize)
    (hlen_ready : discovery.Link.nd_ready_len Mem s s.now = ok len)
    (hpos : 0 < len.val)
    (hbuf : out.val.length = len.val) :
    ∃ s' out' ev q',
      discovery.Link.write_nd_ready Mem s s.now out = ok (true, s', out') ∧
      out'.val.length = len.val ∧
      _root_.Link.Calls.Step c q ev q' ∧
      (_root_.Link.Calls.rfc c).below ev = [] ∧
      (_root_.Link.Calls.rfc c).above ev = [] ∧
      (_root_.Link.Calls.rfc c).up ev = [] ∧
      (_root_.Link.Calls.rfc c).down ev = [.frame (out'.val.map _root_.Link.ofWire)] ∧
      (_root_.Link.Calls.rfc c).time ev = some s.now.val ∧
      StateInv c s' q' := by
  obtain ⟨len', dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl, -, hdad_l, hns_l, hrs_l, h0_l, -⟩ :=
    nd_ready_len_spec s s.now inv.own_len_le
  rw [hlen_ready] at hrl; rw [ok.injEq] at hrl; subst hrl
  obtain ⟨dad', hdad', hdad_le, hdad_found, -⟩ := ready_dad_spec s s.now inv.own_len_le
  rw [hdad] at hdad'; rw [ok.injEq] at hdad'; subst hdad'
  obtain ⟨ns', src', hsrc', hns', hns_le, hns_found, -⟩ := ready_ns_spec s s.now inv.own_len_le
  rw [hsrc] at hsrc'; rw [ok.injEq] at hsrc'; subst hsrc'
  rw [hns] at hns'; rw [ok.injEq] at hns'; subst hns'
  obtain ⟨rs', hrs', hrs_iff⟩ := ready_rs_spec s s.now
  rw [hrs] at hrs'; rw [ok.injEq] at hrs'; subst hrs'
  unfold discovery.Link.write_nd_ready
  rw [hdad, Std.bind_ok]
  by_cases h1 : dad < s.nd.own_len
  · have h1v : dad.val < s.nd.own_len.val := by scalar_tac
    simp only [h1, ↓reduceIte]
    have h78 : len.val = 78 := hdad_l h1v
    obtain ⟨o, ho, hst, hsent, -, hrefd⟩ := hdad_found h1v
    obtain ⟨s', out', opts, ip, icmp, r, q', hemit, hout'_len, hstep, hinv'⟩ :=
      emit_dad_spec inv dad out h1v o ho hst hsent hrefd (by omega)
    rw [hemit, Std.bind_ok]
    exact ⟨s', out', .dadNs s.now.val (ip6Of o.address) opts ip icmp r (out'.val.map _root_.Link.ofWire),
      q', rfl, by omega, hstep, rfl, rfl, rfl, rfl, rfl, hinv'⟩
  · have h1v : dad.val = s.nd.own_len.val := by
      have : ¬ dad.val < s.nd.own_len.val := fun h => h1 (by scalar_tac)
      omega
    simp only [h1, ↓reduceIte, hns, Std.bind_ok, nd_cache_len_spec]
    by_cases h2 : ns < 8#usize
    · have h2v : ns.val < 8 := by scalar_tac
      simp only [h2, ↓reduceIte]
      have h86 : len.val = 86 := hns_l h1v h2v
      obtain ⟨hsrc_nz, n, hn, hns_p⟩ := hns_found h2v
      obtain ⟨s', out', act, opts, ip, icmp, r, q', hemit, hout'_len, hstep, hinv'⟩ :=
        emit_ns_spec inv ns out h2v n hn hns_p src hsrc hsrc_nz (by omega)
      rw [hemit, Std.bind_ok]
      exact ⟨s', out', .ns s.now.val (ip6Of n.address) act opts ip icmp r (out'.val.map _root_.Link.ofWire),
        q', rfl, by omega, hstep, rfl, rfl, rfl, rfl, rfl, hinv'⟩
    · have h2v : ns.val = 8 := by
        have : ¬ ns.val < 8 := fun h => h2 (by scalar_tac)
        omega
      simp only [h2, ↓reduceIte, hrs, Std.bind_ok]
      cases hrs_val : rs
      · exfalso; have := h0_l h1v h2v hrs_val; omega
      · simp only [↓reduceIte]
        have hlen_rs : len.val = if src = 0#u128 then 62 else 70 := hrs_l h1v h2v hrs_val
        have hrs_p : rsReadyPred s s.now := hrs_iff.mp hrs_val
        obtain ⟨s', out', opts, ip, icmp, r, q', hemit, hout'_len, hstep, hinv'⟩ :=
          emit_rs_spec inv out hrs_p src hsrc (by omega)
        rw [hemit, Std.bind_ok]
        exact ⟨s', out', .rs s.now.val opts ip icmp r (out'.val.map _root_.Link.ofWire),
          q', rfl, by omega, hstep, rfl, rfl, rfl, rfl, rfl, hinv'⟩

/-! ## Part 4: IPv6 `header` and `wrap` -/

/-! ### `nd.Nd` lookup and count helpers -/

theorem nd_has_tentative_loop_spec (owned : Slice nd.Own) (k : Usize)
    (hk : k.val ≤ owned.val.length) :
    ∃ b, nd.Nd.has_tentative_loop owned k = ok b ∧
      (b = true ↔ ∃ i, k.val ≤ i ∧ i < owned.val.length ∧
        ∃ o, owned.val[i]? = some o ∧ o.state = .Tentative) := by
  suffices ∀ (n : Nat) (k : Usize), k.val ≤ owned.val.length → owned.val.length - k.val = n →
      ∃ b, nd.Nd.has_tentative_loop owned k = ok b ∧
        (b = true ↔ ∃ i, k.val ≤ i ∧ i < owned.val.length ∧
          ∃ o, owned.val[i]? = some o ∧ o.state = .Tentative) from
    this (owned.val.length - k.val) k hk rfl
  intro n
  induction n with
  | zero =>
    intro k hk hdiff
    have hkeq : k.val = owned.val.length := by omega
    have hlt : ¬ (k < Slice.len owned) := by
      intro h; have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    refine ⟨false, ?_, ?_⟩
    · unfold nd.Nd.has_tentative_loop; simp only [hlt, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff]; rintro ⟨i, hi1, hi2, -⟩; omega
  | succ m ih =>
    intro k hk hdiff
    have hklt : k.val < owned.val.length := by omega
    have hlt : k < Slice.len owned := by
      have hlen_eq : (Slice.len owned).val = owned.val.length := by simp [Slice.len_val, Slice.length]
      scalar_tac
    obtain ⟨o, ho, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned k (by simp [Slice.length]; exact hklt))
    have ho_get : owned.val[k.val]? = some o := by
      rw [List.getElem?_eq_getElem hklt, ho_eq]
    cases hst : o.state with
    | Tentative =>
      refine ⟨true, ?_, ?_⟩
      · unfold nd.Nd.has_tentative_loop
        simp only [hlt, ↓reduceIte, ho, Std.bind_ok, hst]
      · simp only [true_iff]
        exact ⟨k.val, le_refl _, hklt, o, ho_get, hst⟩
    | Assigned | Duplicate =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by
          have : owned.val.length ≤ Usize.max := owned.property
          scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      obtain ⟨b, hrec, hb_iff⟩ := ih k1 (by omega) (by omega)
      refine ⟨b, ?_, ?_⟩
      · unfold nd.Nd.has_tentative_loop
        simp only [hlt, ↓reduceIte, ho, Std.bind_ok, hst, Bool.false_eq_true, hk1]
        exact hrec
      · rw [hb_iff]
        constructor
        · rintro ⟨i, hi1, hi2, o', ho', hst'⟩
          exact ⟨i, by omega, hi2, o', ho', hst'⟩
        · rintro ⟨i, hi1, hi2, o', ho', hst'⟩
          by_cases hik : i = k.val
          · subst hik; rw [ho_get] at ho'; cases ho'; rw [hst] at hst'; cases hst'
          · exact ⟨i, by omega, hi2, o', ho', hst'⟩

theorem nd_has_tentative_spec (ndState : nd.Nd memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize)
      (Std.Array nd.Router6 2#usize) (Std.Array Owed 8#usize))
    (hlen : ndState.own_len.val ≤ 4) :
    ∃ b, nd.Nd.has_tentative Mem ndState = ok b ∧
      (b = true ↔ ∃ i < ndState.own_len.val, ∃ o, ndState.own.val[i]? = some o ∧ o.state = .Tentative) := by
  unfold nd.Nd.has_tentative
  obtain ⟨owned, hown, hownv, hownl⟩ := nd_owned_spec ndState hlen
  rw [hown, Std.bind_ok]
  obtain ⟨b, hloop, hb_iff⟩ := nd_has_tentative_loop_spec owned 0#usize (by simp)
  refine ⟨b, hloop, ?_⟩
  rw [hb_iff]
  constructor
  · rintro ⟨i, -, hi, o, ho, hst⟩
    rw [hownl] at hi
    rw [hownv, List.getElem?_take_of_lt hi] at ho
    exact ⟨i, hi, o, ho, hst⟩
  · rintro ⟨i, hi, o, ho, hst⟩
    exact ⟨i, by simp, by omega, o, by rw [hownv, List.getElem?_take_of_lt hi]; exact ho, hst⟩

theorem nd_has_tentative_iff_own {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {b : Bool} (h : nd.Nd.has_tentative Mem s.nd = ok b) :
    b = true ↔ ∃ o ∈ q.nd.own, ∃ d, o.status = .tentative d := by
  obtain ⟨b', hb', hb_iff⟩ := nd_has_tentative_spec s.nd inv.own_len_le
  rw [h, ok.injEq] at hb'; subst hb'
  rw [hb_iff, inv.own_eq]
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlen := inv.own_len_le
  constructor
  · rintro ⟨i, hi, o, ho, hst⟩
    have hmem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
      have h1 : (s.nd.own.val.take s.nd.own_len.val)[i]? = some o := by
        rw [List.getElem?_take_of_lt hi]; exact ho
      have hlen_t : i < (s.nd.own.val.take s.nd.own_len.val).length := by
        rw [List.length_take, hown4]; omega
      have h2 := List.getElem?_eq_getElem hlen_t
      rw [h1] at h2; rw [Option.some.inj h2]; exact List.getElem_mem hlen_t
    refine ⟨⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩, ?_,
      ⟨o.dad.sent.val, o.dad.received.val⟩, rfl⟩
    rw [List.mem_filterMap]
    exact ⟨o, hmem, by simp [hst]⟩
  · rintro ⟨o, ho, d, hd⟩
    rw [List.mem_filterMap] at ho
    obtain ⟨x, hx, hfx⟩ := ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_lt : i < s.nd.own_len.val := by
      rw [List.length_take, hown4] at hi; omega
    have hx_get : s.nd.own.val[i]? = some ((s.nd.own.val.take s.nd.own_len.val)[i]'hi) := by
      rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    cases hxs : ((s.nd.own.val.take s.nd.own_len.val)[i]'hi).state with
    | Tentative => exact ⟨i, hi_lt, _, hx_get, hxs⟩
    | Assigned =>
      rw [hxs] at hfx
      cases hfx; cases hd
    | Duplicate =>
      rw [hxs] at hfx
      cases hfx

theorem nd_place_loop_spec (addr : U128) (cache : Slice nd.Neighbour6) (k : Usize)
    (hlen : cache.val.length = 8) (hk : k.val ≤ 8) :
    ∃ idx, nd.Nd.place_loop addr cache k = ok idx ∧
      k.val ≤ idx.val ∧ idx.val ≤ 8 ∧
      (idx.val < 8 → ∃ n, cache.val[idx.val]? = some n ∧ n.address = addr) ∧
      (∀ j, k.val ≤ j → j < idx.val → ∀ n, cache.val[j]? = some n → n.address ≠ addr) := by
  suffices ∀ (m : Nat) (k : Usize), k.val ≤ 8 → 8 - k.val = m →
      ∃ idx, nd.Nd.place_loop addr cache k = ok idx ∧
        k.val ≤ idx.val ∧ idx.val ≤ 8 ∧
        (idx.val < 8 → ∃ n, cache.val[idx.val]? = some n ∧ n.address = addr) ∧
        (∀ j, k.val ≤ j → j < idx.val → ∀ n, cache.val[j]? = some n → n.address ≠ addr) from
    this (8 - k.val) k hk rfl
  intro m
  induction m with
  | zero =>
    intro k hk hdiff
    have hkeq : k.val = 8 := by omega
    have hlt : ¬ (k < Slice.len cache) := by
      intro h; have : k.val < (Slice.len cache).val := by scalar_tac
      simp only [Slice.len_val, Slice.length, hlen] at this; omega
    have hlen8 : (Slice.len cache).val = 8 := by simp [Slice.len_val, Slice.length, hlen]
    refine ⟨Slice.len cache, ?_, by omega, by omega, fun h => by omega, fun j hj1 hj2 => by omega⟩
    unfold nd.Nd.place_loop; simp only [hlt, ↓reduceIte]
  | succ m ih =>
    intro k hk hdiff
    have hklt : k.val < 8 := by omega
    have hlt : k < Slice.len cache := by
      have hlen8 : (Slice.len cache).val = 8 := by simp [Slice.len_val, Slice.length, hlen]
      scalar_tac
    obtain ⟨n, hn, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simp [Slice.length, hlen]; exact hklt))
    have hn_get : cache.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem (by omega), hn_eq]
    by_cases heq : n.address = addr
    · refine ⟨k, ?_, le_refl _, by omega, fun _ => ⟨n, hn_get, heq⟩, fun j hj1 hj2 => by omega⟩
      unfold nd.Nd.place_loop; simp only [hlt, ↓reduceIte, hn, Std.bind_ok, heq]
    · obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      obtain ⟨idx, hrec, hki, hile, hfound, hprev⟩ := ih k1 (by omega) (by omega)
      refine ⟨idx, ?_, by omega, hile, hfound, fun j hj1 hj2 n' hn' => ?_⟩
      · unfold nd.Nd.place_loop
        simp only [hlt, ↓reduceIte, hn, Std.bind_ok, heq, hk1]
        exact hrec
      · by_cases hjk : j = k.val
        · subst hjk; rw [hn_get] at hn'; cases hn'; exact heq
        · exact hprev j (by omega) hj2 n' hn'

theorem nd_place_spec (ndState : nd.Nd memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize)
      (Std.Array nd.Router6 2#usize) (Std.Array Owed 8#usize)) (addr : U128) :
    ∃ idx, nd.Nd.place Mem ndState addr = ok idx ∧
      idx.val ≤ 8 ∧
      (idx.val < 8 → addr ≠ 0#u128 ∧ ∃ n, ndState.cache.val[idx.val]? = some n ∧ n.address = addr) ∧
      (idx.val = 8 → addr = 0#u128 ∨
        ∀ j < 8, ∀ n, ndState.cache.val[j]? = some n → n.address ≠ addr) := by
  have hlen8 : (Slice.len ndState.cache.to_slice).val = 8 := by
    simp [Slice.len_val, Slice.length, Array.val_to_slice, ndState.cache.property]
  by_cases h0 : addr = 0#u128
  · refine ⟨Slice.len ndState.cache.to_slice, ?_, by omega, fun h => by omega, fun _ => Or.inl h0⟩
    unfold nd.Nd.place
    simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, h0, ↓reduceIte]
  · obtain ⟨idx, hloop, -, hile, hfound, hprev⟩ := nd_place_loop_spec addr ndState.cache.to_slice 0#usize
      (by simp [Array.val_to_slice, ndState.cache.property]) (by decide)
    refine ⟨idx, ?_, hile, ?_, ?_⟩
    · unfold nd.Nd.place
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, h0, ↓reduceIte]
      exact hloop
    · intro hlt
      obtain ⟨n, hn, hna⟩ := hfound hlt
      exact ⟨h0, n, by simpa [Array.val_to_slice] using hn, hna⟩
    · intro heq; right; intro j hj n hn
      exact hprev j (by simp) (by omega) n (by simpa [Array.val_to_slice] using hn)

/-- IPv6 resolution cooldown reads the selected native neighbor and its
deadline. An absent slot cannot report a cooldown. -/
theorem resolution_failed6_read (s : ArrayLink) (a : Std.Array U8 16#usize) :
    ∃ place failed, nd.Nd.place Mem s.nd (core.num.U128.from_be_bytes a) = ok place ∧
      Link.resolution_failed Mem s (.V6 a) = ok failed ∧
      (failed = true ↔ ∃ n, s.nd.cache.val[place.val]? = some n ∧
        n.failed = true ∧ s.now.val < n.deadline.val) := by
  obtain ⟨place, readPlace, _, _, _⟩ := nd_place_spec s.nd (core.num.U128.from_be_bytes a)
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice nd.Neighbour6)
      s.nd.cache.to_slice place = ok s.nd.cache.val[place.val]? := by
    change ok s.nd.cache.to_slice.val[place.val]? = _
    rw [Array.val_to_slice]
  have run : Link.resolution_failed Mem s (.V6 a) =
      core.option.Option.is_some_and
        (Link.resolution_failed.closure.Insts.CoreOpsFunctionFnOnceTupleShared0Neighbour6Bool Mem)
        s.nd.cache.val[place.val]? s := by
    unfold Link.resolution_failed
    simp only [mem_cache_ref, array_as_ref_eq, lift, Std.bind_ok, readPlace, get]
  cases readRow : s.nd.cache.val[place.val]? with
  | none =>
    exact ⟨place, false, readPlace, by simp [run, readRow, core.option.Option.is_some_and],
      by simp [readRow]⟩
  | some row =>
    refine ⟨place, row.failed && decide (s.now.val < row.deadline.val), readPlace, ?_, ?_⟩
    · have compare : (s.now < row.deadline) ↔ s.now.val < row.deadline.val := by
        constructor <;> intro h <;> scalar_tac
      rw [run, readRow]
      simp only [Std.bind_ok, core.option.Option.is_some_and_some,
        Link.resolution_failed.closure.Insts.CoreOpsFunctionFnOnceTupleShared0Neighbour6Bool,
        Link.resolution_failed.closure.Insts.CoreOpsFunctionFnOnceTupleShared0Neighbour6Bool.call_once]
      cases row.failed <;> simp [compare]
    · simp [readRow]

/-- Over a uniquely keyed cache, the current IPv6 cooldown is exactly the
live failed row for that hop. -/
theorem resolution_failed6_lookup {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (a : Std.Array U8 16#usize)
    (nonzero : core.num.U128.from_be_bytes a ≠ 0#u128) :
    ∃ failed, Link.resolution_failed Mem s (.V6 a) = ok failed ∧
      (failed = true ↔ ∃ n ∈ s.nd.cache.val, n.address = core.num.U128.from_be_bytes a ∧
        n.failed = true ∧ s.now.val < n.deadline.val) := by
  obtain ⟨place, failed, readPlace, run, check⟩ := resolution_failed6_read s a
  obtain ⟨hit, choose, bound, found, absent⟩ := nd_place_spec s.nd (core.num.U128.from_be_bytes a)
  rw [readPlace, ok.injEq] at choose
  have samePlace : hit = place := choose.symm
  subst hit
  have size : s.nd.cache.val.length = 8 := s.nd.cache.property
  refine ⟨failed, run, ?_⟩
  rw [check]
  constructor
  · rintro ⟨row, selected, status, deadline⟩
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    obtain ⟨_, other, readOther, address⟩ := found (by omega)
    rw [selected] at readOther
    obtain rfl := Option.some.inj readOther
    exact ⟨row, List.mem_of_getElem? selected, address, status, deadline⟩
  · rintro ⟨row, mem, address, status, deadline⟩
    obtain ⟨j, jBound, rfl⟩ := List.getElem_of_mem mem
    have here := List.getElem?_eq_getElem jBound
    have slot : place.val < 8 := by
      by_contra notInside
      exact (absent (by omega)).resolve_left nonzero j (by omega) _ here address
    obtain ⟨_, other, selected, otherAddress⟩ := found slot
    have same : place.val = j := by
      by_contra different
      exact inv.cache_nodup place.val j slot (by omega) different other _ selected here
        (otherAddress ▸ nonzero) (address ▸ nonzero) (otherAddress.trans address.symm)
    rw [same, here] at selected
    obtain rfl := Option.some.inj selected
    exact ⟨_, by rw [same]; exact here, status, deadline⟩

theorem nd_entry_spec (ndState : nd.Nd memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize)
      (Std.Array nd.Router6 2#usize) (Std.Array Owed 8#usize)) (addr : U128) :
    ∃ oe, nd.Nd.entry Mem ndState addr = ok oe ∧
      (∀ en, oe = some en → addr ≠ 0#u128 ∧
        ∃ i < 8, ∃ n, ndState.cache.val[i]? = some n ∧ n.address = addr ∧ n.entry = en ∧ n.failed = false) ∧
      (oe = none → addr = 0#u128 ∨
        (∀ j < 8, ∀ n, ndState.cache.val[j]? = some n → n.address ≠ addr) ∨
        ∃ i < 8, ∃ n, ndState.cache.val[i]? = some n ∧ n.address = addr ∧ n.failed = true) := by
  obtain ⟨idx, hpl, hile, hfound, hnone⟩ := nd_place_spec ndState addr
  have hlen8 : (Slice.len ndState.cache.to_slice).val = 8 := by
    simp [Slice.len_val, Slice.length, Array.val_to_slice, ndState.cache.property]
  by_cases heq : idx = Slice.len ndState.cache.to_slice
  · have h8 : idx.val = 8 := by rw [heq, hlen8]
    refine ⟨none, ?_, (fun _ h => by cases h), fun _ => ?_⟩
    swap
    · exact (hnone h8).imp_right Or.inl
    unfold nd.Nd.entry
    rw [hpl, Std.bind_ok, mem_cache_ref, Std.bind_ok]
    simp only [heq, ↓reduceIte]
  · have hlt : idx.val < 8 := by
      have hne : idx.val ≠ (Slice.len ndState.cache.to_slice).val := fun e => heq (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨hnz, n, hn, hna⟩ := hfound hlt
    obtain ⟨n', hn', hn'_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec ndState.cache.to_slice idx
        (by simp [Slice.length, Array.val_to_slice, ndState.cache.property]; exact hlt))
    have hn'_is_n : n' = n := by
      have h8c : ndState.cache.val.length = 8 := ndState.cache.property
      have h1 := List.getElem?_eq_getElem (l := ndState.cache.val) (i := idx.val) (by omega)
      rw [hn] at h1
      have h2 : n' = ndState.cache.val[idx.val]'(by omega) := by simpa [Array.val_to_slice] using hn'_eq
      rw [h2]; exact (Option.some.inj h1).symm
    rw [hn'_is_n] at hn'
    cases failed : n.failed with
    | false =>
      refine ⟨some n.entry, ?_, ?_, fun h => by cases h⟩
      · unfold nd.Nd.entry
        rw [hpl, Std.bind_ok, mem_cache_ref, Std.bind_ok]
        simp only [heq, ↓reduceIte, hn', Std.bind_ok, failed, Bool.false_eq_true]
      · rintro en ⟨rfl⟩
        exact ⟨hnz, idx.val, hlt, n, hn, hna, rfl, failed⟩
    | true =>
      refine ⟨none, ?_, (fun _ h => by cases h),
        fun _ => Or.inr (Or.inr ⟨idx.val, hlt, n, hn, hna, failed⟩)⟩
      unfold nd.Nd.entry
      rw [hpl, Std.bind_ok, mem_cache_ref, Std.bind_ok]
      simp only [heq, ↓reduceIte, hn', Std.bind_ok, failed]

theorem nd_entry_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) {oe : Option nd.Entry}
    (he : nd.Nd.entry Mem s.nd addr = ok oe) (hnz : addr ≠ 0#u128) :
    q.nd.cache (ip6Of addr) = oe.map readEntry := by
  obtain ⟨oe', he', hsome, hnone⟩ := nd_entry_spec s.nd addr
  rw [he, ok.injEq] at he'; subst he'
  have hcache8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  cases oe with
  | none =>
    rcases (hnone rfl).resolve_left hnz with hall | ⟨i, hi, n, hn, hna, failed⟩
    · rw [inv.cache_eq (ip6Of addr)]
      have hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of addr)) = none := by
        rw [List.find?_eq_none]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
        intro _ hip
        exact hall j (by omega) _ (List.getElem?_eq_getElem hj) (ip6Of_inj hip)
      rw [hfind]; rfl
    · simpa [failed] using nd_model_read_at inv addr hnz hi hn hna
  | some en =>
    obtain ⟨-, i, hi, n, hn, hna, rfl, live⟩ := hsome en rfl
    simpa [live] using nd_model_read_at inv addr hnz hi hn hna

theorem nd_resolved_spec (ndState : nd.Nd memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize)
      (Std.Array nd.Router6 2#usize) (Std.Array Owed 8#usize)) (addr : U128) :
    ∃ om, nd.Nd.resolved Mem ndState addr = ok om ∧
      (∀ m, om = some m → ∃ en, nd.Nd.entry Mem ndState addr = ok (some en) ∧
        en.reach ≠ .Incomplete ∧ m = en.link) ∧
      (om = none → ∃ oe, nd.Nd.entry Mem ndState addr = ok oe ∧
        (oe = none ∨ ∃ en, oe = some en ∧ en.reach = .Incomplete)) := by
  obtain ⟨oe, he, -, -⟩ := nd_entry_spec ndState addr
  cases oe with
  | none =>
    refine ⟨none, ?_, (fun _ h => by cases h), fun _ => ⟨none, he, Or.inl rfl⟩⟩
    unfold nd.Nd.resolved; rw [he, Std.bind_ok]
  | some en =>
    cases hr : en.reach with
    | Incomplete =>
      refine ⟨none, ?_, (fun _ h => by cases h), fun _ => ⟨some en, he, Or.inr ⟨en, rfl, hr⟩⟩⟩
      unfold nd.Nd.resolved; rw [he, Std.bind_ok]; simp [hr]
    | Reachable | Stale | Delay | Probe =>
      refine ⟨some en.link, ?_, ?_, (fun h => by cases h)⟩
      · unfold nd.Nd.resolved; rw [he, Std.bind_ok]; simp [hr]
      · intro m hm; cases hm; exact ⟨en, he, by simp [hr], rfl⟩

def isActiveNb (n : nd.Neighbour6) : Bool :=
  n.address != 0#u128 && decide (n.failed ≠ true) && match n.entry.reach with
    | .Incomplete | .Delay | .Probe => true
    | _ => false

/-- The native active-entry count excludes cooled rows. -/
def liveActiveCount (cache : List nd.Neighbour6) : Nat := cache.countP isActiveNb

theorem liveActiveCount_le (cache : List nd.Neighbour6) : liveActiveCount cache ≤ activeCount cache := by
  apply List.countP_mono_left
  intro n _ active
  unfold isActiveNb at active
  rw [show decide (n.failed ≠ true) = !n.failed by cases n.failed <;> rfl] at active
  exact active

theorem nd_active_count_loop_spec (cache : Slice nd.Neighbour6) (cnt k : Usize)
    (hlen : cache.val.length = 8) (hk : k.val ≤ 8)
    (hcnt : cnt.val + (cache.val.drop k.val).countP isActiveNb ≤ 8) :
    ∃ res, nd.Nd.active_count_loop cache cnt k = ok res ∧
      res.val = cnt.val + (cache.val.drop k.val).countP isActiveNb := by
  suffices ∀ (m : Nat) (cnt k : Usize), k.val ≤ 8 → 8 - k.val = m →
      cnt.val + (cache.val.drop k.val).countP isActiveNb ≤ 8 →
      ∃ res, nd.Nd.active_count_loop cache cnt k = ok res ∧
        res.val = cnt.val + (cache.val.drop k.val).countP isActiveNb from
    this (8 - k.val) cnt k hk rfl hcnt
  intro m
  induction m with
  | zero =>
    intro cnt k hk hdiff hcnt
    have hkeq : k.val = 8 := by omega
    have hlt : ¬ (k < Slice.len cache) := by
      intro h; have : k.val < (Slice.len cache).val := by scalar_tac
      simp only [Slice.len_val, Slice.length, hlen] at this; omega
    have hdrop : cache.val.drop k.val = [] := List.drop_of_length_le (by omega)
    refine ⟨cnt, ?_, by rw [hdrop]; simp⟩
    unfold nd.Nd.active_count_loop; simp only [hlt, ↓reduceIte]
  | succ m ih =>
    intro cnt k hk hdiff hcnt
    have hklt : k.val < 8 := by omega
    have hlt : k < Slice.len cache := by
      have hlen8 : (Slice.len cache).val = 8 := by simp [Slice.len_val, Slice.length, hlen]
      scalar_tac
    obtain ⟨n, hn, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simp [Slice.length, hlen]; exact hklt))
    have hdrop : cache.val.drop k.val = n :: cache.val.drop (k.val + 1) := by
      rw [hn_eq]; exact List.drop_eq_getElem_cons (by omega)
    rw [hdrop, List.countP_cons] at hcnt ⊢
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    cases ha : isActiveNb n with
    | true =>
      simp only [ha, ↓reduceIte] at hcnt ⊢
      obtain ⟨cnt1, hcnt1, hcnt1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := cnt) (y := 1#usize) (by scalar_tac))
      have hcnt1_eq : cnt1.val = cnt.val + 1 := hcnt1v
      obtain ⟨res, hrec, hresv⟩ := ih cnt1 k1 (by omega) (by omega) (by rw [hk1_eq]; omega)
      refine ⟨res, ?_, by rw [hk1_eq] at hresv; omega⟩
      unfold nd.Nd.active_count_loop
      simp only [hlt, ↓reduceIte, hn, Std.bind_ok]
      cases hr : n.entry.reach <;> (
        simp only [isActiveNb, hr, Bool.and_true, Bool.and_false] at ha
        simp only [hr, Std.bind_ok, Bool.and_true, Bool.and_false]
        simp only [ha, ↓reduceIte, hcnt1, Std.bind_ok, hk1]
        exact hrec)
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt ⊢
      obtain ⟨res, hrec, hresv⟩ := ih cnt k1 (by omega) (by omega) (by rw [hk1_eq]; omega)
      refine ⟨res, ?_, by rw [hk1_eq] at hresv; exact hresv⟩
      unfold nd.Nd.active_count_loop
      simp only [hlt, ↓reduceIte, hn, Std.bind_ok]
      cases hr : n.entry.reach <;> (
        simp only [isActiveNb, hr, Bool.and_true, Bool.and_false] at ha
        simp only [hr, Std.bind_ok, Bool.and_true, Bool.and_false]
        simp only [ha, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1]
        exact hrec)

theorem nd_active_count_spec (ndState : nd.Nd memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize)
      (Std.Array nd.Router6 2#usize) (Std.Array Owed 8#usize)) :
    ∃ cnt, nd.Nd.active_count Mem ndState = ok cnt ∧ cnt.val = liveActiveCount ndState.cache.val := by
  have hle8 : (ndState.cache.to_slice.val.drop 0).countP isActiveNb ≤ 8 := by
    have := List.countP_le_length (p := isActiveNb) (l := ndState.cache.val)
    simp only [List.drop_zero, Array.val_to_slice, ndState.cache.property] at this ⊢
    exact this
  obtain ⟨cnt, hloop, hcntv⟩ := nd_active_count_loop_spec ndState.cache.to_slice 0#usize 0#usize
    (by simp [Array.val_to_slice, ndState.cache.property]) (by decide) (by simpa using hle8)
  refine ⟨cnt, ?_, ?_⟩
  · unfold nd.Nd.active_count
    simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
    exact hloop
  · have h0 : (0#usize).val = 0 := rfl
    rw [h0, Nat.zero_add, Array.val_to_slice, List.drop_zero] at hcntv
    exact hcntv

/-! ### `destination_v6_spec`, `stale_would_fill_active_spec`, `header_v6_spec` -/

theorem from_be_bytes_get (a : Std.Array U8 16#usize) (j : Nat) (hj : j < 16) :
    (ip6Of (core.num.U128.from_be_bytes a))[j] =
      _root_.Link.ofWire (a.val[j]'(by have h16 : a.val.length = 16 := a.property; omega)) := by
  have h1 := congrArg (fun l => l[j]?) (ip6Of_from_be_bytes a)
  have hlen : a.val.length = 16 := a.property
  rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hj),
      List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, Option.some.injEq] at h1
  simpa [Vector.getElem_toList] using h1

theorem isMulticast_from_be_bytes (a : Std.Array U8 16#usize) :
    _root_.Link.Nd.isMulticast (ip6Of (core.num.U128.from_be_bytes a)) = true ↔
      a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega) = 255#u8 := by
  unfold _root_.Link.Nd.isMulticast
  rw [from_be_bytes_get a 0 (by decide), beq_iff_eq]
  constructor
  · intro h
    apply UScalar.eq_of_val_eq
    have h1 := congrArg UInt8.toNat h
    have hlt := (a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega)).hBounds
    simp only [_root_.Link.ofWire, UInt8.toNat_ofNat, UScalar.size, UScalarTy.numBits] at h1 hlt
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    simpa using h1
  · intro h; rw [h]; rfl

theorem multicastMac_from_be_bytes (a : Std.Array U8 16#usize) :
    let ha : a.val.length = 16 := a.property
    macOf (Std.Array.make 6#usize [51#u8, 51#u8, a.val[12]'(by omega), a.val[13]'(by omega),
        a.val[14]'(by omega), a.val[15]'(by omega)]) =
      _root_.Link.Nd.multicastMac (ip6Of (core.num.U128.from_be_bytes a)) := by
  intro ha
  apply Vector.ext
  intro j hj
  interval_cases j <;>
    simp [macOf, _root_.Link.Nd.multicastMac, from_be_bytes_get, _root_.Link.ofWire]

theorem destination_v6_spec (s : ArrayLink) (a : Std.Array U8 16#usize) :
    let ha : a.val.length = 16 := a.property
    ∃ om, Link.destination Mem s (.V6 a) = ok om ∧
      (a.val[0]'(by omega) = 255#u8 → ∃ macArr, om = some macArr ∧
        macOf macArr = _root_.Link.Nd.multicastMac (ip6Of (core.num.U128.from_be_bytes a))) ∧
      (a.val[0]'(by omega) ≠ 255#u8 →
        Link.destination Mem s (.V6 a) = nd.Nd.resolved Mem s.nd (core.num.U128.from_be_bytes a)) := by
  intro ha
  obtain ⟨b0, hb0, hb0_eq⟩ := LinkStationSend.ok_of_spec
    (Array.index_usize_spec a 0#usize (by simp [ha]))
  by_cases hff : a.val[0]'(by omega) = 255#u8
  · have hb0_ff : b0 = 255#u8 := by rw [hb0_eq]; exact hff
    obtain ⟨b12, hb12, hb12_eq⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec a 12#usize (by simp [ha]))
    obtain ⟨b13, hb13, hb13_eq⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec a 13#usize (by simp [ha]))
    obtain ⟨b14, hb14, hb14_eq⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec a 14#usize (by simp [ha]))
    obtain ⟨b15, hb15, hb15_eq⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec a 15#usize (by simp [ha]))
    let macArr := Std.Array.make 6#usize [51#u8, 51#u8, b12, b13, b14, b15]
    refine ⟨some macArr, ?_, ?_, fun h => absurd hff h⟩
    · unfold Link.destination
      simp only [hb0, Std.bind_ok, hb0_ff, ↓reduceIte, hb12, hb13, hb14, hb15, macArr]
    · intro _
      refine ⟨macArr, rfl, ?_⟩
      simpa [macArr, hb12_eq, hb13_eq, hb14_eq, hb15_eq] using multicastMac_from_be_bytes a
  · have hb0_ne : b0 ≠ 255#u8 := by rw [hb0_eq]; exact hff
    obtain ⟨om, hom, -, -⟩ := nd_resolved_spec s.nd (core.num.U128.from_be_bytes a)
    have hrun : Link.destination Mem s (.V6 a) = ok om := by
      unfold Link.destination
      simp only [hb0, Std.bind_ok, hb0_ne, ↓reduceIte, lift, hom]
    refine ⟨om, hrun, fun h => absurd h hff, fun _ => by rw [hrun, hom]⟩

theorem stale_would_fill_active_spec (s : ArrayLink) (a : Std.Array U8 16#usize) :
    let ha : a.val.length = 16 := a.property
    ∃ b, Link.stale_would_fill_active Mem s (.V6 a) = ok b ∧
      (b = true ↔ a.val[0]'(by omega) ≠ 255#u8 ∧
        (∃ en, nd.Nd.entry Mem s.nd (core.num.U128.from_be_bytes a) = ok (some en) ∧
          (en.reach = .Stale ∨ en.reach = .Reachable)) ∧
        liveActiveCount s.nd.cache.val + 1 ≥ 8) := by
  intro ha
  obtain ⟨b0, hb0, hb0_eq⟩ := LinkStationSend.ok_of_spec
    (Array.index_usize_spec a 0#usize (by simp [ha]))
  by_cases hff : a.val[0]'(by omega) = 255#u8
  · have hb0_ff : b0 = 255#u8 := by rw [hb0_eq]; exact hff
    refine ⟨false, ?_, ?_⟩
    · unfold Link.stale_would_fill_active
      simp only [hb0, Std.bind_ok, hb0_ff, ↓reduceIte]
    · simp only [Bool.false_eq_true, false_iff, not_and]; intro h; exact absurd hff h
  · have hb0_ne : b0 ≠ 255#u8 := by rw [hb0_eq]; exact hff
    obtain ⟨oe, hoe, -, -⟩ := nd_entry_spec s.nd (core.num.U128.from_be_bytes a)
    cases oe with
    | none =>
      refine ⟨false, ?_, ?_⟩
      · unfold Link.stale_would_fill_active
        simp only [hb0, Std.bind_ok, hb0_ne, ↓reduceIte, lift, hoe]
      · simp only [Bool.false_eq_true, false_iff, not_and]
        rintro - ⟨en, hen, -⟩; rw [hoe, ok.injEq] at hen; cases hen
    | some en =>
      obtain ⟨cnt, hcnt, hcntv⟩ := nd_active_count_spec s.nd
      have hcnt_le8 : cnt.val ≤ 8 := by
        rw [hcntv]; unfold liveActiveCount
        have := List.countP_le_length (l := s.nd.cache.val) (p := isActiveNb)
        rw [s.nd.cache.property] at this; exact this
      obtain ⟨cnt1, hcnt1, hcnt1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := cnt) (y := 1#usize) (by scalar_tac))
      have hcnt1_eq : cnt1.val = liveActiveCount s.nd.cache.val + 1 := by
        have : cnt1.val = cnt.val + 1 := hcnt1v
        omega
      let isStale : Bool := match en.reach with | .Stale | .Reachable => true | _ => false
      refine ⟨isStale && decide (cnt1 ≥ 8#usize), ?_, ?_⟩
      · unfold Link.stale_would_fill_active
        simp only [hb0, Std.bind_ok, hb0_ne, ↓reduceIte, lift, hoe]
        cases hr : en.reach <;> simp only [hr, isStale, Std.bind_ok, hcnt, hcnt1, nd_cache_len_spec]
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hst, hge⟩
          refine ⟨hff, ⟨en, hoe, ?_⟩, ?_⟩
          · dsimp only [isStale] at hst; cases hr : en.reach <;> simp [hr] at hst ⊢
          · have : cnt1.val ≥ (8#usize).val := by scalar_tac
            simp at this; omega
        · rintro ⟨-, ⟨en', hen', hr'⟩, hge⟩
          rw [hoe, ok.injEq] at hen'; cases hen'
          refine ⟨by rcases hr' with h | h <;> simp [isStale, h], ?_⟩
          have : cnt1.val ≥ (8#usize).val := by simp; omega
          scalar_tac

/-- Exact IPv6 SEND classification, including a live resolution cooldown
before the source-availability check. -/
theorem header_v6_read (s : ArrayLink) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (hhop : rq.next_hop = .V6 a) (hmed : s.medium = .Ethernet) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq =
      (if rq.bytes > s.nd.link_mtu then
        ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.TooLarge)
      else do
        let addr ← lift (core.num.U128.from_be_bytes a)
        if (addr = 0#u128) || (addr = 1#u128) then
          ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
        else do
          let o ← Link.destination Mem s (.V6 a)
          let b1 := core.option.Option.is_some o
          if b1 then (do
            let b2 ← Link.stale_would_fill_active Mem s (.V6 a)
            if b2 then ok fictionet_core.layer.Sending.Later
            else ok (fictionet_core.layer.Sending.Now { len := HEADER, requested := (), least := MIN_FRAME }))
          else (do
            let failed ← Link.resolution_failed Mem s (.V6 a)
            if failed then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
            else do
              let i ← nd.Nd.assigned_source Mem s.nd
              let b2 ← nd.Nd.has_tentative Mem s.nd
              if (i = 0#u128) && (¬ b2)
              then ok (fictionet_core.layer.Sending.Never fictionet_interface_datagrams.SendRefusal.LocalNetwork)
              else ok fictionet_core.layer.Sending.Later)) := by
  have hs_eth : ({ s with medium := Medium.Ethernet } : ArrayLink) = s := by
    cases s; simp only at hmed; subst hmed; rfl
  have hbind3 : ∀ {α β γ δ : Type} (x : α) (y : β) (z : γ) (f : α → β → γ → Result δ),
      (do let (u, v, w) ← ok (x, y, z); f u v w) = f x y z := fun _ _ _ _ => by rw [Std.bind_ok]; rfl
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  rw [hhop]
  simp only [hbind3, hmed, bind_pair_ok, Bool.false_eq_true, ↓reduceIte, hs_eth]


/-- A live cooldown causes the native header to refuse an unresolved IPv6
next hop before checking for an assigned or tentative source. -/
theorem header_v6_cooldown (s : ArrayLink) (rq : fictionet_interface_packets.Frame U32)
    (a : Std.Array U8 16#usize) (hhop : rq.next_hop = .V6 a) (hmed : s.medium = .Ethernet)
    (fits : ¬ rq.bytes > s.nd.link_mtu)
    (nonzero : core.num.U128.from_be_bytes a ≠ 0#u128)
    (notLoopback : core.num.U128.from_be_bytes a ≠ 1#u128)
    (unresolved : Link.destination Mem s (.V6 a) = ok none)
    (cooling : Link.resolution_failed Mem s (.V6 a) = ok true) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq =
      ok (.Never .LocalNetwork) := by
  rw [header_v6_read s rq a hhop hmed]
  simp [fits, lift, nonzero, notLoopback, unresolved, cooling, core.option.Option.is_some]

theorem header_v6_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a) :
    ∃ o, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok o ∧
      (∀ hd, o = .Now hd →
        hd = ⟨HEADER, (), MIN_FRAME⟩ ∧
        rq.bytes.val ≤ s.nd.link_mtu.val ∧
        core.num.U128.from_be_bytes a ≠ 0#u128 ∧
        core.num.U128.from_be_bytes a ≠ 1#u128 ∧
        (∃ toMac, Link.destination Mem s (.V6 a) = ok (some toMac)) ∧
        Link.stale_would_fill_active Mem s (.V6 a) = ok false) ∧
      (o = .Later →
        rq.bytes.val ≤ s.nd.link_mtu.val ∧
        ((Link.stale_would_fill_active Mem s (.V6 a) = ok true ∧ activeCount s.nd.cache.val = 7) ∨
         (Link.destination Mem s (.V6 a) = ok none ∧
          let addr := core.num.U128.from_be_bytes a
          addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
          (∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧
            (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s.nd = ok true))))) ∧
      (∀ f, o = .Never f →
        _root_.Link.Calls.Step c q
          (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)) q) := by
  have ha16 : a.val.length = 16 := a.property
  have hstart := header_v6_read s rq a hhop inv.medium
  by_cases hbig : rq.bytes > s.nd.link_mtu
  · refine ⟨.Never .TooLarge, ?_, (fun _ h => by cases h), (fun h => by cases h), fun f hf => ?_⟩
    · rw [hstart]; simp only [hbig, ↓reduceIte]
    · cases hf
      have hgt : q.nd.vars.linkMtu < rq.bytes.val := by
        rw [inv.vars_eq]; scalar_tac
      exact ⟨Or.inl ⟨rfl, Or.inr ⟨by simp [ha16], hgt⟩⟩, rfl⟩
  · have hle_mtu : rq.bytes.val ≤ s.nd.link_mtu.val := by
      have : ¬ (rq.bytes.val > s.nd.link_mtu.val) := fun hc => hbig (by scalar_tac)
      omega
    let addr := core.num.U128.from_be_bytes a
    by_cases hspec : (addr = 0#u128) || (addr = 1#u128)
    · refine ⟨.Never .LocalNetwork, ?_, (fun _ h => by cases h), (fun h => by cases h), fun f hf => ?_⟩
      · rw [hstart]; simp only [hbig, ↓reduceIte, lift, Std.bind_ok]
        change (if ((addr = 0#u128) || (addr = 1#u128)) = true then ok _ else _) = ok _
        simp only [hspec, ↓reduceIte]
      · cases hf
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hspec
        have hnot_mcast : _root_.Link.Nd.isMulticast (ip6Of addr) = false := by
          rcases hspec with h0 | h1
          · rw [h0, ip6Of_zero]; decide
          · rw [h1, ip6Of_one]; decide
        rcases hspec with h0 | h1
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a,
            hnot_mcast, Or.inl (by rw [h0, ip6Of_zero])⟩)), rfl⟩
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a,
            hnot_mcast, Or.inr (Or.inl (by rw [h1, ip6Of_one]))⟩)), rfl⟩
    · have hne0 : addr ≠ 0#u128 := fun h0 => hspec (by simp [h0])
      have hne1 : addr ≠ 1#u128 := fun h1 => hspec (by simp [h1])
      obtain ⟨om, hdst, hmcast_dst, hunicast_dst⟩ := destination_v6_spec s a
      cases om with
      | some toMac =>
        obtain ⟨b2, hst, hst_iff⟩ := stale_would_fill_active_spec s a
        cases b2 with
        | true =>
          have hac7 : activeCount s.nd.cache.val = 7 := by
            have hge := (hst_iff.mp rfl).2.2
            have hcount := liveActiveCount_le s.nd.cache.val
            have hlt := inv.active_count_lt
            omega
          refine ⟨.Later, ?_, (fun _ h => by cases h),
            fun _ => ⟨hle_mtu, Or.inl ⟨hst, hac7⟩⟩, (fun _ h => by cases h)⟩
          rw [hstart]; simp only [hbig, ↓reduceIte, lift, Std.bind_ok]
          change (if ((addr = 0#u128) || (addr = 1#u128)) = true then ok _ else _) = ok _
          simp only [hspec, Bool.false_eq_true, ↓reduceIte, hdst, Std.bind_ok,
            core.option.Option.is_some, Option.isSome_some, hst]
        | false =>
          refine ⟨.Now ⟨HEADER, (), MIN_FRAME⟩, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩
          · rw [hstart]; simp only [hbig, ↓reduceIte, lift, Std.bind_ok]
            change (if ((addr = 0#u128) || (addr = 1#u128)) = true then ok _ else _) = ok _
            simp only [hspec, Bool.false_eq_true, ↓reduceIte, hdst, Std.bind_ok,
              core.option.Option.is_some, Option.isSome_some, hst, Bool.false_eq_true]
          · intro hd hhd; cases hhd
            exact ⟨rfl, hle_mtu, hne0, hne1, ⟨toMac, hdst⟩, hst⟩
      | none =>
        have ha0_ne : a.val[0]'(by omega) ≠ 255#u8 := by
          intro hff
          obtain ⟨macArr, hsome, -⟩ := hmcast_dst hff
          cases hsome
        have hnot_mcast : _root_.Link.Nd.isMulticast (ip6Of addr) = false := by
          cases hm : _root_.Link.Nd.isMulticast (ip6Of addr)
          · rfl
          · exact absurd ((isMulticast_from_be_bytes a).mp hm) ha0_ne
        have hdiv_ne : addr.val / 2 ^ 120 ≠ 0xff := by
          rw [isMulticast_ip6Of, decide_eq_false_iff_not] at hnot_mcast
          exact hnot_mcast
        have hres_none : nd.Nd.resolved Mem s.nd addr = ok none := by
          rw [← hunicast_dst ha0_ne, hdst]
        obtain ⟨coolingNow, cooling, seen⟩ := resolution_failed6_lookup inv a hne0
        cases coolingNow with
        | true =>
          refine ⟨.Never .LocalNetwork, header_v6_cooldown s rq a hhop inv.medium
            hbig hne0 hne1 hdst cooling, (fun _ h => by cases h), (fun h => by cases h), ?_⟩
          intro f hf
          cases hf
          obtain ⟨row, member, address, failed, live⟩ := seen.mp rfl
          obtain ⟨index, inside, selected⟩ := List.getElem_of_mem member
          have size : s.nd.cache.val.length = 8 := s.nd.cache.property
          have selectedRow : s.nd.cache.val[index]? = some row := List.getElem?_eq_some_iff.mpr ⟨inside, selected⟩
          have noneCached : q.nd.cache (ip6Of addr) = none := by
            simpa [failed] using nd_model_read_at inv addr hne0 (by omega) selectedRow address
          have active : q.nd.CoolingDown (ip6Of addr) q.arp.clock := by
            rw [inv.clock_eq]
            exact (inv.nd_coolingDown_iff addr hne0).mpr ⟨row, member, address, failed, live⟩
          refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a,
            hnot_mcast, Or.inr (Or.inr ⟨by simp [noneCached], Or.inr ⟨noneCached, active⟩⟩)⟩)), rfl⟩
        | false =>
          obtain ⟨src, hsrc, -⟩ := nd_assigned_source_spec s.nd inv.own_len_le
          obtain ⟨btent, htent, -⟩ := nd_has_tentative_spec s.nd inv.own_len_le
          by_cases href_cond : (src = 0#u128) && (¬ btent)
          · refine ⟨.Never .LocalNetwork, ?_, (fun _ h => by cases h), (fun h => by cases h), fun f hf => ?_⟩
            · rw [hstart]; simp only [hbig, ↓reduceIte, lift, Std.bind_ok]
              change (if ((addr = 0#u128) || (addr = 1#u128)) = true then ok _ else _) = ok _
              simp only [hspec, Bool.false_eq_true, ↓reduceIte, hdst, Std.bind_ok,
                core.option.Option.is_some, Option.isSome_none, cooling, hsrc, htent, Bool.false_eq_true, ↓reduceIte]
              change (if ((src = 0#u128) && (¬ btent)) = true then ok _ else ok _) = ok _
              simp only [href_cond, ↓reduceIte]
            · cases hf
              have hcache_ok : match q.nd.cache (ip6Of addr) with
                  | some en => en.reach = .incomplete
                  | none => true := by
                obtain ⟨om', hom', -, hres_none'⟩ := nd_resolved_spec s.nd addr
                rw [hres_none, ok.injEq] at hom'; subst hom'
                obtain ⟨oe, hoe, hoe_cases⟩ := hres_none' rfl
                rw [nd_entry_stateInv inv addr hoe hne0]
                rcases hoe_cases with rfl | ⟨en, rfl, hinc⟩
                · rfl
                · simp [readEntry, readReach, hinc]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at href_cond
              obtain ⟨hsrc0, hbf⟩ := href_cond
              refine ⟨Or.inr (Or.inr (Or.inr ⟨rfl, ip6Of addr, ip6Of_from_be_bytes a, hnot_mcast,
                Or.inr (Or.inr ⟨hcache_ok, Or.inl ⟨?_, ?_⟩⟩)⟩)), rfl⟩
              · rintro ⟨x, hx⟩
                have hno := (assigned_source_iff_assigned inv hsrc).2 hsrc0 x
                rw [hx] at hno; cases hno
              · intro hown_t
                exact hbf ((nd_has_tentative_iff_own inv htent).2 hown_t)
          · have hcond_neg : src ≠ 0#u128 ∨ btent = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at href_cond
              by_cases hs0 : src = 0#u128
              · right; cases hb : btent
                · exact absurd ⟨hs0, by simp [hb]⟩ href_cond
                · rfl
              · exact Or.inl hs0
            refine ⟨.Later, ?_, (fun _ h => by cases h), fun _ => ?_, (fun _ h => by cases h)⟩
            · rw [hstart]; simp only [hbig, ↓reduceIte, lift, Std.bind_ok]
              change (if ((addr = 0#u128) || (addr = 1#u128)) = true then ok _ else _) = ok _
              simp only [hspec, Bool.false_eq_true, ↓reduceIte, hdst, Std.bind_ok,
                core.option.Option.is_some, Option.isSome_none, cooling, hsrc, htent, Bool.false_eq_true, ↓reduceIte]
              change (if ((src = 0#u128) && (¬ btent)) = true then ok _ else ok _) = ok _
              simp only [href_cond, Bool.false_eq_true, ↓reduceIte]
            · refine ⟨hle_mtu, Or.inr ⟨hdst, hne0, hne1, hdiv_ne, src, hsrc, ?_⟩⟩
              rcases hcond_neg with hs_nz | hbt
              · exact Or.inl hs_nz
              · exact Or.inr (by rw [← hbt]; exact htent)

/-! ### `wrapping6_loop_spec` and `wrap_v6_eth_spec` -/

theorem nat_mul_two_pow_or_eq_add (n : Nat) :
    ∀ x y : Nat, y < 2 ^ n → (x * 2 ^ n) ||| y = x * 2 ^ n + y := by
  induction n with
  | zero =>
    intro x y hy
    have hy0 : y = 0 := by omega
    subst hy0; simp
  | succ k ih =>
    intro x y hy
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_lor]
    cases j with
    | zero =>
      have heven : (x * 2 ^ (k + 1)).testBit 0 = false := by
        rw [Nat.testBit_zero, Nat.pow_succ, ← Nat.mul_assoc]
        simp
      have hadd0 : (x * 2 ^ (k + 1) + y).testBit 0 = y.testBit 0 := by
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.pow_succ, ← Nat.mul_assoc]
        simp [Nat.mul_comm _ 2]
      rw [heven, Bool.false_or, hadd0]
    | succ j' =>
      have h1 : (x * 2 ^ (k + 1)).testBit (j' + 1) = (x * 2 ^ k).testBit j' := by
        rw [Nat.testBit_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]
      have h2 : y.testBit (j' + 1) = (y / 2).testBit j' := Nat.testBit_succ y j'
      have h3 : (x * 2 ^ (k + 1) + y).testBit (j' + 1) = (x * 2 ^ k + y / 2).testBit j' := by
        rw [Nat.testBit_succ, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2,
            Nat.mul_add_div (by decide)]
      rw [h1, h2, h3, ← Nat.testBit_lor, ih x (y / 2) (by rw [Nat.pow_succ] at hy; omega)]

theorem wrapping6_loop_aux (out : Slice U8) :
    ∀ (m : Nat) (acc : U128) (i : Usize),
      i.val ≤ 16 → 16 - i.val = m → acc.val < 2 ^ (8 * i.val) →
      ∃ dst, Link.wrapping6_loop out acc i = ok dst ∧
        dst.val = acc.val * 2 ^ (8 * m) +
          Wire.beNat ((List.range m).map fun k => out.val.getD (38 + i.val + k) 0#u8) := by
  intro m
  induction m with
  | zero =>
    intro acc i hi hdiff hacc
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ (i < 16#usize) := by intro h; scalar_tac
    refine ⟨acc, ?_, by simp [Wire.beNat]⟩
    unfold Link.wrapping6_loop; simp only [hlt, ↓reduceIte]
  | succ m ih =>
    intro acc i hi hdiff hacc
    have hi_lt : i.val < 16 := by omega
    have hlt : i < 16#usize := by
      have : (16#usize).val = 16 := rfl
      scalar_tac
    have h14 : HEADER.val = 14 := by simp [HEADER]
    have h24 : (24#usize).val = 24 := rfl
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := 24#usize) (by scalar_tac))
    have hi1_eq : i1.val = 38 := by omega
    obtain ⟨atIdx, hat, hatv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := i) (by scalar_tac))
    have hat_eq : atIdx.val = 38 + i.val := by omega
    let byte : U8 := out.val.getD (38 + i.val) 0#u8
    have hbyte_run : (if atIdx < Slice.len out then Slice.index_usize out atIdx else ok 0#u8) = ok byte := by
      by_cases hlt_out : atIdx < Slice.len out
      · have hlt_v : atIdx.val < out.val.length := by
          have : atIdx.val < (Slice.len out).val := by scalar_tac
          simp only [Slice.len_val, Slice.length] at this; exact this
        obtain ⟨b, hb, hbeq⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec out atIdx (by simp [Slice.length]; exact hlt_v))
        simp only [hlt_out, ↓reduceIte, hb, ok.injEq, byte]
        rw [hbeq, List.getD_eq_getElem _ _ (by omega)]
        congr 1
      · have hge_v : out.val.length ≤ atIdx.val := by
          have : ¬ (atIdx.val < (Slice.len out).val) := fun h => hlt_out (by scalar_tac)
          simp only [Slice.len_val, Slice.length] at this; omega
        simp only [hlt_out, ↓reduceIte, ok.injEq, byte]
        rw [List.getD_eq_default _ _ (by omega)]
    obtain ⟨i3, hi3, hi3_v, _⟩ := LinkStationSend.ok_of_spec
      (U128.ShiftLeft_IScalar_spec (x := acc) (y := 8#i32) (by decide) (by decide))
    have hi3v : i3.val = acc.val * 256 := by
      have h1 : i3.val = (acc.val <<< 8) % U128.size := by
        simpa [U128.size, UScalar.size, UScalarTy.numBits] using hi3_v
      have hbound : acc.val * 2 ^ 8 < U128.size := by
        have hpow : 2 ^ (8 * i.val) * 2 ^ 8 ≤ 2 ^ 128 := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hsz : U128.size = 2 ^ 128 := by
          simp [U128.size, UScalar.size, U128.numBits, UScalarTy.numBits]
        have : acc.val * 2 ^ 8 < 2 ^ (8 * i.val) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right hacc (by decide)
        omega
      rw [h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hbound]; rfl
    let i4 : UScalar .U128 := core.convert.num.FromU128U8.from byte
    have hi4v : i4.val = byte.val := by
      simp only [i4, core.convert.num.FromU128U8.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
      have hlt8 := byte.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hlt8
      exact Nat.mod_eq_of_lt (by omega)
    let dest1 : UScalar .U128 := i3 ||| i4
    have hdest1v : dest1.val = acc.val * 256 + byte.val := by
      have hor : dest1.val = i3.val ||| i4.val := by
        have hbv : dest1.bv = i3.bv ||| i4.bv := rfl
        change dest1.bv.toNat = i3.bv.toNat ||| i4.bv.toNat
        rw [hbv]; exact BitVec.toNat_or i3.bv i4.bv
      rw [hor, hi3v, hi4v]
      have hlt8 := byte.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hlt8
      exact nat_mul_two_pow_or_eq_add 8 acc.val byte.val (by omega)
    obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi5_eq : i5.val = i.val + 1 := hi5v
    have hdest1_lt : dest1.val < 2 ^ (8 * i5.val) := by
      rw [hdest1v, hi5_eq, Nat.mul_add, Nat.pow_add]
      have hlt8 := byte.hBounds
      simp only [UScalar.size, UScalarTy.numBits] at hlt8
      have : acc.val + 1 ≤ 2 ^ (8 * i.val) := hacc
      have hmul : (acc.val + 1) * 2 ^ 8 ≤ 2 ^ (8 * i.val) * 2 ^ 8 :=
        Nat.mul_le_mul_right _ this
      omega
    obtain ⟨dst, hrec, hdstv⟩ := ih dest1 i5 (by omega) (by omega) hdest1_lt
    refine ⟨dst, ?_, ?_⟩
    · unfold Link.wrapping6_loop
      simp only [hlt, ↓reduceIte, hi1, Std.bind_ok, hat, hbyte_run, hi3, lift, hi5]
      exact hrec
    · have hrange : (List.range (m + 1)).map (fun k => out.val.getD (38 + i.val + k) 0#u8) =
          byte :: (List.range m).map (fun k => out.val.getD (38 + i5.val + k) 0#u8) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left
        intro k _; dsimp only [Function.comp_def]; rw [hi5_eq]; congr 1; omega
      have hbe_cons : ∀ (b : U8) (bs : List U8),
          Wire.beNat (b :: bs) = b.val * 2 ^ (8 * bs.length) + Wire.beNat bs := by
        intro b bs
        have h1 := Wire.beNat_append [b] bs
        simp only [List.singleton_append, Wire.beNat, List.foldl_cons, List.foldl_nil,
          Nat.zero_mul, Nat.zero_add] at h1
        unfold Wire.beNat
        simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
        rw [h1]
        congr 1
        rw [Nat.pow_mul]
      rw [hrange, hbe_cons, List.length_map, List.length_range, hdstv, hdest1v]
      have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
      rw [hpow, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

theorem wrapping6_loop_spec (out : Slice U8) (hlen : 14 ≤ out.val.length) :
    ∃ dst, Link.wrapping6_loop out 0#u128 0#usize = ok dst ∧
      ip6Of dst = _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24 := by
  obtain ⟨dst, hloop, hdstv⟩ := wrapping6_loop_aux out 16 0#u128 0#usize (by decide) rfl (by decide)
  have h0u : (0#u128).val = 0 := rfl
  have h0s : (0#usize).val = 0 := rfl
  rw [h0u, h0s] at hdstv
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hdstv
  refine ⟨dst, hloop, ?_⟩
  let bs : List U8 := (List.range 16).map fun k => out.val.getD (38 + k) 0#u8
  have hbs_len : bs.length = 16 := by simp [bs]
  have hbe : Wire.beBytes 16 dst.val = bs := by
    rw [hdstv]
    have h := Wire.beBytes_beNat bs
    rwa [hbs_len] at h
  apply Vector.ext
  intro j hj
  have h1 : (ip6Of dst)[j] = _root_.Link.ofWire (bs[j]'(by omega)) := by
    have hto := ip6Of_toList dst
    have h2 := congrArg (fun l => l[j]?) hto
    rw [List.getElem?_eq_getElem (by rw [Vector.length_toList]; exact hj),
        bytes16, hbe, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hbs_len]; exact hj),
        Option.map_some, Option.some.injEq] at h2
    simpa [Vector.getElem_toList] using h2
  rw [h1]
  have h2 : bs[j]'(by omega) = out.val.getD (38 + j) 0#u8 := by
    simp [bs]
  rw [h2]
  simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn, _root_.Link.byteAt]
  by_cases hlt : 38 + j < out.val.length
  · have hlt2 : 24 + j < ((out.val.drop 14).map _root_.Link.ofWire).length := by
      rw [List.length_map, List.length_drop]; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt2,
        List.getElem_map, List.getElem_drop]
    congr 2; omega
  · have hge2 : ((out.val.drop 14).map _root_.Link.ofWire).length ≤ 24 + j := by
      rw [List.length_map, List.length_drop]; omega
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ hge2]
    rfl

theorem wrap_v6_eth_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hhdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (hout_ge : hd.len.val ≤ out.length) (hout_eq : out.length - hd.len.val = rq.bytes.val)
    (s1 : ArrayLink) (qa q1 : _root_.Link.Calls.State) (m : Bool)
    (hwrap6 : Link.wrapping6 Mem s now (core.num.U128.from_be_bytes a) out = ok s1)
    (hs1_addr : s1.address = s.address)
    (hqa_clk : qa.arp.clock ≤ max s.now.val (min now.val (U64.max - 1)))
    (hqa_dis : qa.nd.ipv6Disabled = false)
    (hqa_pre : Sending6Pre q qa (ip6Of (core.num.U128.from_be_bytes a)) (max s.now.val (min now.val (U64.max - 1))))
    (hmissed : _root_.Link.Calls.missedAt c qa.nd (max s.now.val (min now.val (U64.max - 1))) m)
    (hq1 :
      let t := max s.now.val (min now.val (U64.max - 1))
      let hop := ip6Of (core.num.U128.from_be_bytes a)
      let dst := _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24
      let qt := { qa.at t with nd := { qa.nd with missedDeadline := m } }
      let q_pre := if _root_.Link.Nd.isMulticast hop || _root_.Link.Nd.isMulticast dst ||
          _root_.Link.Nd.isUnspecified dst then qt
        else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst hop } }
      if _root_.Link.Nd.isMulticast hop then q1 = q_pre
      else ∀ en, qa.nd.cache hop = some en →
        let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
        q1 = { q_pre with nd := (q_pre.nd.setEntry t hop ns.1 false).act hop ns.2 }) :
    ∃ out' r,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s1, out') ∧
      out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      _root_.Link.Calls.Step c qa
        (.send6 (max s.now.val (min now.val (U64.max - 1)))
          ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
          (ip6Of (core.num.U128.from_be_bytes a)) r
          ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0)) q1 := by
  obtain ⟨o, ho, hnow, -, -⟩ := header_v6_spec inv rq a hhop
  rw [hhdr, ok.injEq] at ho; subst ho
  obtain ⟨rfl, hrq_mtu, -, -, ⟨toMac, hdst⟩, -⟩ := hnow _ rfl
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have hout_ge14 : 14 ≤ out.length := by
    change HEADER.val ≤ out.length at hout_ge; omega
  have hout_sub : out.length - 14 = rq.bytes.val := by
    change out.length - HEADER.val = rq.bytes.val at hout_eq; omega
  have hmed : s.medium = Medium.Ethernet := inv.medium
  have hs_eth : ({ s with medium := Medium.Ethernet } : ArrayLink) = s := by
    cases s; simp only at hmed; subst hmed; rfl
  obtain ⟨out', hwh, hwhv, hwh_len⟩ := write_header_spec out toMac s.address IPV6 hout_ge14
  have hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s1, out') := by
    have hwrap_branch : (do
        let i ← lift (core.num.U128.from_be_bytes a)
        let self2 ← Link.wrapping6 Mem s now i out
        ok (self2, fictionet_core.addresses.Address.V6 a)) = ok (s1, .V6 a) := by
      simp only [lift, Std.bind_ok, hwrap6]
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Link.wrap_resolved
    rw [hmed]
    simp [call_time_eq, wrapping6_callNow, hs_eth, hhop, hdst, lift, hwrap6, ether_type, hs1_addr, hwh]
  have hdrop14 : out'.val.drop 14 = out.val.drop 14 := by
    have hto6 : toMac.val.length = 6 := toMac.property
    have hsa6 : s.address.val.length = 6 := s.address.property
    have hbv2 : (core.num.U16.to_be_bytes IPV6).val.length = 2 := (core.num.U16.to_be_bytes IPV6).property
    rw [hwhv]
    have hhdr14 : (toMac.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val).length = 14 := by
      simp [hto6, hsa6, hbv2]
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  let addr := core.num.U128.from_be_bytes a
  let hop := ip6Of addr
  let pkt := (out.val.drop 14).map _root_.Link.ofWire
  let pad := List.replicate (60 - out.length) (0 : UInt8)
  let r : _root_.Link.Eth.Request :=
    ⟨macOf toMac, c.station.recog.station, none, .typed _root_.Link.Eth.etherTypeIPv6 pkt⟩
  let wire := (out'.val.map _root_.Link.ofWire) ++ pad
  have hpkt_len : pkt.length = rq.bytes.val := by
    dsimp only [pkt]; rw [List.length_map, List.length_drop]
    simp only [Slice.length] at hout_ge14 hout_sub; omega
  have hto6 : toMac.val.length = 6 := toMac.property
  have hsa6 : s.address.val.length = 6 := s.address.property
  have hbv2 : (core.num.U16.to_be_bytes IPV6).val.length = 2 := (core.num.U16.to_be_bytes IPV6).property
  -- Prove `Eth.Encodes r wire`
  have heth_enc : _root_.Link.Eth.Encodes r wire := by
    have hhdr : _root_.Link.Eth.header r =
        (toMac.val ++ s.address.val ++ (core.num.U16.to_be_bytes IPV6).val).map _root_.Link.ofWire := by
      change _root_.Link.Eth.header ⟨macOf toMac, c.station.recog.station, none,
        .typed _root_.Link.Eth.etherTypeIPv6 pkt⟩ = _
      rw [ipv6_header_bytes, inv.station_mac, macOf_toList, macOf_toList]
      simp [List.map_append]
    have hframe : wire = _root_.Link.Eth.header r ++ r.body.data ++ pad := by
      dsimp only [wire, r, _root_.Link.Eth.Client.data, pkt]
      rw [hwhv, List.map_append, hhdr]
    have hlim : _root_.Link.Eth.FrameLimit.envelope.withoutFcs = 1996 := by
      simp [_root_.Link.Eth.FrameLimit.withoutFcs, _root_.Link.Eth.FrameLimit.envelope]
    have hmtu_le : s.nd.link_mtu.val ≤ 1500 := inv.mtu_bounds.2
    have hhdr_data_le : (_root_.Link.Eth.header r).length + r.body.data.length ≤
        _root_.Link.Eth.FrameLimit.envelope.withoutFcs := by
      rw [hhdr, hlim]
      simp only [r, List.length_map, List.length_append, hto6, hsa6, hbv2,
        _root_.Link.Eth.Client.data, hpkt_len]
      omega
    have hpad_ok : _root_.Link.Eth.padLengthOk
        (if r.tag.isSome then 18 else 14) r.body.data.length pad.length := by
      unfold _root_.Link.Eth.padLengthOk
      have hmin : _root_.Link.Eth.minFrameNoFcs = 60 := rfl
      rw [hmin]
      simp only [r, _root_.Link.Eth.Client.data, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        pad, List.length_replicate, hpkt_len]
      have hout_len_eq : out.length = 14 + rq.bytes.val := by omega
      rw [hout_len_eq]
      by_cases h60 : 60 ≤ 14 + rq.bytes.val
      · left; omega
      · right; omega
    exact ⟨c.station.recog.station_individual, hhdr_data_le, (fun _ h => by cases h),
      (fun _ _ h => by cases h; decide), (fun _ _ h => by cases h),
      (fun _ h => by cases h), pad, hpad_ok, hframe⟩
  -- Prove `EthFrameOk hop r` and destination relation
  obtain ⟨om', hdst', hmcast_dst, hunicast_dst⟩ := destination_v6_spec s a
  rw [hdst, ok.injEq] at hdst'; subst hdst'
  have hmcast_ok : _root_.Link.Nd.isMulticast hop = true → r.dst = _root_.Link.Nd.multicastMac hop := by
    intro hm
    have ha0 : a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega) = 255#u8 :=
      (isMulticast_from_be_bytes a).mp hm
    obtain ⟨macArr, hsome, hmac⟩ := hmcast_dst ha0
    cases hsome
    exact hmac
  have hipv6_enc : _root_.Link.Nd.Ipv6Encodes q.nd.vars.linkMtu hop pkt r wire := by
    refine ⟨?_, ?_, rfl, ⟨⟨pkt, rfl⟩, rfl, hmcast_ok⟩, heth_enc⟩
    · rw [inv.vars_eq]; exact inv.mtu_bounds.2
    · rw [inv.vars_eq, hpkt_len]; exact hrq_mtu
  have ha0_ne_of : _root_.Link.Nd.isMulticast hop = false →
      a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega) ≠ 255#u8 := by
    intro hmf hff
    have := (isMulticast_from_be_bytes a).mpr hff
    change _root_.Link.Nd.isMulticast hop = true at this
    rw [hmf] at this; cases this
  -- Assemble `Step.send6`
  refine ⟨out', r, hrun, hwh_len, hdrop14, ?_⟩
  refine ⟨hqa_clk, inv.bareIp_false, hqa_dis,
    ip6Of_from_be_bytes a, hqa_pre.2.2.2, rfl, rfl, by rw [hqa_pre.1]; exact hipv6_enc, m, hmissed, ?_⟩
  cases hm : _root_.Link.Nd.isMulticast (ip6Of (core.num.U128.from_be_bytes a)) with
  | true =>
    simp only [hm, ↓reduceIte] at hq1 ⊢
    exact hq1
  | false =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hq1 ⊢
    have ha0_ne : a.val[0]'(by have h16 : a.val.length = 16 := a.property; omega) ≠ 255#u8 :=
      ha0_ne_of hm
    have hres_some : nd.Nd.resolved Mem s.nd (core.num.U128.from_be_bytes a) = ok (some toMac) := by
      rw [← hunicast_dst ha0_ne, hdst]
    obtain ⟨om'', hom'', hres_s, -⟩ := nd_resolved_spec s.nd (core.num.U128.from_be_bytes a)
    rw [hres_some, ok.injEq] at hom''; subst hom''
    obtain ⟨en, hen_ok, hen_ne_inc, hto_eq⟩ := hres_s toMac rfl
    obtain ⟨oe'', hoe'', hsome_en, -⟩ := nd_entry_spec s.nd (core.num.U128.from_be_bytes a)
    rw [hen_ok, ok.injEq] at hoe''; subst hoe''
    obtain ⟨haddr_nz, -⟩ := hsome_en en rfl
    have hcache_hop : q.nd.cache (ip6Of (core.num.U128.from_be_bytes a)) = some (readEntry en) := by
      exact nd_entry_stateInv inv (core.num.U128.from_be_bytes a) hen_ok haddr_nz
    have hreach_ne : (readEntry en).reach ≠ .incomplete := by
      cases hr : en.reach <;> simp [readEntry, readReach, hr] at hen_ne_inc ⊢
    have hlink_some : (readEntry en).linkAddr = some (macOf toMac) := by
      rw [hto_eq]; cases hr : en.reach <;> simp [readEntry, readReach, hr] at hen_ne_inc ⊢
    obtain ⟨e', hcache', hlink', hinc'⟩ := hqa_pre.2.2.1 _ hcache_hop
    exact ⟨e', macOf toMac, hcache', fun h => hreach_ne (hinc'.mp h), hlink'.trans hlink_some, rfl,
      hq1 e' hcache'⟩

end LinkLayerNdWire
