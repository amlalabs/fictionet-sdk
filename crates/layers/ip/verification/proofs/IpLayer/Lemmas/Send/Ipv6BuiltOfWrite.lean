import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.SpecFields.MaySend

/-! # IPv6 write and extension-chain tail lemmas

This file: `Ipv6BuiltOfWrite`, `ipv6_built_of_write`, `walkChain_upper_props`,
`ipv6_encodes_tail_props`, `chainHasFragment_nonext`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `ipv6.write` of the request's header into `out` gives `out'`, whose header carries the request's
addresses, traffic class and next header, with the payload after it, and is the frame the spec builds. -/
structure Ipv6BuiltOfWrite (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (s d : Std.Array U8 16#usize)
    (nh : U128) (out out' : Slice U8) : Prop where
  write_eq : fictionet_proto_ip.ipv6.write out
      { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
        hop_limit := rq.hop_limit.getD c.hop_limit,
        source := core.num.U128.from_be_bytes s, destination := core.num.U128.from_be_bytes d } =
      ok (true, out')
  length_eq : out'.length = out.length
  drop_eq : out'.val.drop 40 = out.val.drop 40
  source_eq : source6 (wire out'.val) = wire s.val
  destination_eq : destination6 (wire out'.val) = wire d.val
  traffic_class_eq : trafficClass6 (wire out'.val) = rq.tos.val
  next_header_eq : v6NextHeader (wire out'.val) = rq.protocol.val
  built : Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (wire (out.val.drop 40)))
    ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩

/-- `ipv6::write` produces an `Ipv6Built` frame when the header checks pass. -/
theorem ipv6_built_of_write (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (s d : Std.Array U8 16#usize)
    (nh : U128) (out : Slice U8)
    (hsrc_eq : rq.source = .V6 s) (hdst_eq : rq.destination = .V6 d) (bare : rq.options.len = 0#u8)
    (h40 : 40 ≤ out.length) (hmax : out.length - 40 ≤ 65535)
    (hp0 : rq.protocol.val ≠ 0) (hp43 : rq.protocol.val ≠ 43) (hp44 : rq.protocol.val ≠ 44)
    (hp46 : rq.protocol.val ≠ 46) (hp50 : rq.protocol.val ≠ 50) (hp51 : rq.protocol.val ≠ 51)
    (hp59 : rq.protocol.val ≠ 59) (hp60 : rq.protocol.val ≠ 60)
    (hd0 : (core.num.U128.from_be_bytes d).val ≠ 0)
    (hd1 : (core.num.U128.from_be_bytes d).val ≠ 1)
    (hdmc : ¬ ((core.num.U128.from_be_bytes d).val / 2 ^ 120 = 255 ∧
      (((core.num.U128.from_be_bytes d).val / 2 ^ 112) % 16 = 0 ∨
        (((core.num.U128.from_be_bytes d).val / 2 ^ 112) % 16 = 1 ∧ c.loopback = false))))
    (hs1 : (core.num.U128.from_be_bytes s).val ≠ 1)
    (hsmc : (core.num.U128.from_be_bytes s).val / 2 ^ 120 ≠ 255)
    (hs_ok : ((core.num.U128.from_be_bytes s).val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
      ((core.num.U128.from_be_bytes s).val ≠ 0 ∧
        e6.held.any (fun e => e.address == core.num.U128.from_be_bytes s) = true)) :
    ∃ out', Ipv6BuiltOfWrite c e4 e6 g4 g6 rq s d nh out out' := by
  let h : fictionet_proto_ip.ipv6.Outgoing :=
    { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
      hop_limit := rq.hop_limit.getD c.hop_limit,
      source := core.num.U128.from_be_bytes s, destination := core.num.U128.from_be_bytes d }
  obtain ⟨⟨flag, out'⟩, hw, hspec⟩ :=
    ok_of_spec (Ipv6Write.ipv6_header_write (protocolConfig6 (hostOf c e4 e6 g4 g6)) out h)
  have hflag : flag = true := by
    cases flag with
    | true => rfl
    | false => exact absurd ⟨h40, hmax, by simp [h]⟩ hspec.2
  subst hflag
  obtain ⟨_, _, _, hlen', hdrop_w, hv6, htc', hfl', hpl', hnh', hhl', hsrc', hdst', henc_fn⟩ := hspec
  dsimp only at hlen' hdrop_w hv6 htc' hfl' hpl' hnh' hhl' hsrc' hdst' henc_fn
  have hdrop_u8 : out'.val.drop 40 = out.val.drop 40 := by
    obtain ⟨⟨fl2, o2⟩, hw2, _, _, hval2⟩ := ok_of_spec (Ipv6Write.ipv6_write_ok out h h40 hmax (by simp [h]))
    rw [hw] at hw2
    simp only [ok.injEq, Prod.mk.injEq] at hw2
    obtain ⟨_, rfl⟩ := hw2
    have hpre : (Wire.beBytes 4
        (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
        Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
        Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val).length = 40 := by
      simp [Wire.length_beBytes]
    have hval2' : out'.val =
        (Wire.beBytes 4 (1610612736 + h.traffic_class.val * 2 ^ 20 + h.flow_label.val) ++
        Wire.beBytes 2 (out.length - 40) ++ [h.next_header, h.hop_limit] ++
        Wire.beBytes 16 h.source.val ++ Wire.beBytes 16 h.destination.val) ++ out.val.drop 40 := by
      simpa [List.append_assoc] using hval2
    rw [hval2', List.drop_left' hpre]
  have hrec : h.next_header.val = nhIcmpv6 ∨ (protocolConfig6 (hostOf c e4 e6 g4 g6)).recognizesUpper h.next_header.val = true := by
    by_cases h58 : rq.protocol.val = 58
    · exact Or.inl h58
    · right; simp [protocolConfig6, hostOf, RfcFormIpReading.ipHostOf, h, h58, hp50, hp51]
  obtain ⟨pk, henc, pktc, _, _, _, pkhl, pksrc, pkdst, pkexts, pktail, pkbody⟩ :=
    henc_fn hrec hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60
  dsimp only [h] at pksrc pkdst pktc pkhl pktail
  set src128 := core.num.U128.from_be_bytes s
  set dst128 := core.num.U128.from_be_bytes d
  have hpk_src : pk.header.src = addr6 (wire s.val) := by
    rw [← u128_from_be_bytes_wire s, addr6_natBytes]
    exact BitVec.eq_of_toNat_eq pksrc
  have hpk_dst : pk.header.dst = addr6 (wire d.val) := by
    rw [← u128_from_be_bytes_wire d, addr6_natBytes]
    exact BitVec.eq_of_toNat_eq pkdst
  have hhl_eq : (rq.hop_limit.getD c.hop_limit).val =
      (rq.hop_limit.map (·.val)).getD (hostOf c e4 e6 g4 g6).defaultHopLimit := by
    cases rq.hop_limit <;> simp [hostOf, RfcFormIpReading.ipHostOf]
  have hmay : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6 g4 g6)) true pk.header := by
    refine Ipv6NodeMaySendFields.spec
        { source_ok := ?_, source_not_multicast := ?_, dest_specified := ?_, dest_scope_ok := ?_,
          loopback_off_network := ?_ }
    · rcases hs_ok with ⟨hs0, _⟩ | ⟨_, hheld⟩
      · exact Or.inr (Or.inl (by rw [pksrc, hs0]; rfl))
      · left
        simp only [nodeAddresses, hostOf_own6, List.any_eq_true, beq_iff_eq] at hheld ⊢
        obtain ⟨e, he, haddr⟩ := hheld
        exact ⟨e, he, by rw [pksrc, haddr]⟩
    · simp only [v6IsMulticast, pksrc, decide_eq_false_iff_not]; exact hsmc
    · simp only [v6Unspecified, pkdst]; exact hd0
    · simp only [v6IsMulticast, v6MulticastScope, pkdst, decide_eq_true_eq]
      exact fun ⟨group, zero⟩ => hdmc ⟨group, .inl zero⟩
    · intro _
      simp only [v6Loopback, v6IsMulticast, v6MulticastScope, pksrc, pkdst, decide_eq_true_eq]
      refine ⟨hs1, hd1, fun ⟨group, one⟩ => ?_⟩
      change c.loopback = true
      exact Bool.of_not_eq_false fun off => hdmc ⟨group, .inr ⟨one, off⟩⟩
  have hunspec : unspecified6 (wire s.val) = true →
      Initialization6Send (sendOf rq (wire (out.val.drop 40))) = true := by
    intro hu
    have hzero : src128.val = 0 := by
      have h1 : natBytes 16 src128.val = wire s.val := u128_from_be_bytes_wire s
      rw [← h1] at hu
      simp only [unspecified6, List.all_eq_true, beq_iff_eq] at hu
      have hall0 : natBytes 16 src128.val = natBytes 16 0 := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        have hmem : (natBytes 16 src128.val)[i] ∈ natBytes 16 src128.val := List.getElem_mem hi1
        have hbi := hu _ hmem
        have hz : (natBytes 16 0)[i] = 0 := by
          simp only [natBytes, List.getElem_map, List.getElem_range]
          simp
        exact hbi.trans hz.symm
      exact natBytes16_inj src128.val 0 (u128_lt _) (by norm_num) hall0
    rcases hs_ok with ⟨_, hinit⟩ | ⟨hnz, _⟩
    · rw [init6_payload rq _ []]; exact hinit
    · exact absurd hzero hnz
  have hsrc6_eq : source6 (wire out'.val) = wire s.val := by
    unfold source6 slice
    have hl : (((wire out'.val).drop 8).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, wire_length]
      have : out'.val.length = out.length := hlen'
      omega
    have hbe : beNat (((wire out'.val).drop 8).take 16) 0 16 = src128.val := by
      have : beNat (wire out'.val) 8 16 = src128.val := by
        change v6Src (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out'.val) = h.source.val
        exact hsrc'
      rw [← this]
      unfold beNat
      apply List.foldl_ext
      intro acc k hk
      have hk' : k < 16 := List.mem_range.mp hk
      simp [byteAt, List.getElem?_drop, hk']
    rw [← beNat_of_wire_length (((wire out'.val).drop 8).take 16) 16 hl, hbe, u128_from_be_bytes_wire]
  have hdst6_eq : destination6 (wire out'.val) = wire d.val := by
    unfold destination6 slice
    have hl : (((wire out'.val).drop 24).take 16).length = 16 := by
      simp only [List.length_take, List.length_drop, wire_length]
      have : out'.val.length = out.length := hlen'
      omega
    have hbe : beNat (((wire out'.val).drop 24).take 16) 0 16 = dst128.val := by
      have : beNat (wire out'.val) 24 16 = dst128.val := by
        change v6Dst (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out'.val) = h.destination.val
        exact hdst'
      rw [← this]
      unfold beNat
      apply List.foldl_ext
      intro acc k hk
      have hk' : k < 16 := List.mem_range.mp hk
      simp [byteAt, List.getElem?_drop, hk']
    rw [← beNat_of_wire_length (((wire out'.val).drop 24).take 16) 16 hl, hbe, u128_from_be_bytes_wire]
  have htc6_eq : trafficClass6 (wire out'.val) = rq.tos.val := by
    have h1 : v6TrafficClass (wire out'.val) = rq.tos.val := by
      change v6TrafficClass (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out'.val) = h.traffic_class.val
      exact htc'
    unfold trafficClass6
    unfold v6TrafficClass at h1
    rw [Ipv6Write.be16_eq, Nat.zero_add] at h1
    have hb0 := Ipv6Write.byteAt_lt (wire out'.val) 0
    have hb1 := Ipv6Write.byteAt_lt (wire out'.val) 1
    omega
  have hnh6_eq : v6NextHeader (wire out'.val) = rq.protocol.val := by
    change v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out'.val) = h.next_header.val
    exact hnh'
  have hbuilt : Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq (wire (out.val.drop 40)))
      ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
    have hs_len : (wire s.val).length = 16 := by rw [wire_length]; exact s.property
    have hd_len : (wire d.val).length = 16 := by rw [wire_length]; exact d.property
    rw [sendOf_bare (by simp [bare, Whole.optionsLength])]
    refine Ipv6BuiltFields.spec (pk := pk) (off := 40)
        { ipv6 := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]),
          source_len := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hs_len),
          destination_len := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hd_len),
          unspecified_initializing := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hunspec),
          encodes := henc, may_send := hmay,
          tail_upper := (by simp [sendOf, RfcFormIpReading.ipSendOf, pktail]),
          options_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, Whole.optionsTaken, slice]),
          no_options := (fun _ => ⟨pkexts, rfl⟩),
          src_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hpk_src),
          dst_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hpk_dst),
          tos_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, pktc]),
          hop_limit_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, pkhl, hhl_eq]),
          payload_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, pkbody, wire_eq]),
          frame_tos := (by simp [sendOf, RfcFormIpReading.ipSendOf]) }
  exact ⟨out',
    { write_eq := hw, length_eq := hlen', drop_eq := hdrop_u8, source_eq := hsrc6_eq,
      destination_eq := hdst6_eq, traffic_class_eq := htc6_eq, next_header_eq := hnh6_eq, built := hbuilt }⟩

/-- `u` is an upper-layer protocol at offset `off`, at least `lo`: not an extension header (Hop-by-Hop 0,
Routing 43, Fragment 44, Destination Options 60), not IPsec (ESP 50, AH 51), not No Next Header (59). -/
structure UpperTail (lo u off : Nat) : Prop where
  off_ge : lo ≤ off
  ne_hop_by_hop : u ≠ 0
  ne_routing : u ≠ 43
  ne_fragment : u ≠ 44
  ne_esp : u ≠ 50
  ne_auth : u ≠ 51
  ne_no_next : u ≠ 59
  ne_destination : u ≠ 60

/-- No IPv6 packet with `Ipv6Encodes` can have an extension header, No Next Header,
or IPsec protocol as its `.upper` tail, and the upper-layer offset is at least `pos`. -/
private theorem walkChain_upper_props (cfg : Ipv6Config) (pl base : Nat) :
    ∀ (n : Nat) (l : Bytes), l.length ≤ n →
      ∀ (nh nhPos : Nat) (fromH : Bool) (pos u off : Nat),
      (walkChain cfg pl nh nhPos fromH pos l base).result = .ok (.upper u off) →
      UpperTail pos u off := by
  intro n
  induction n with
  | zero =>
    intro l hlen nh nhPos fromH pos u off hw
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    unfold walkChain at hw
    by_cases h59 : nh = nhNoNext
    · simp only [h59, ↓reduceIte] at hw; cases hw
    simp only [h59, ↓reduceIte] at hw
    by_cases hmis : nh = nhHopByHop ∧ ¬ fromH = true
    · simp only [hmis, ↓reduceIte] at hw; cases hw
    simp only [hmis, ↓reduceIte] at hw
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · simp only [hext, ↓reduceIte, List.length_nil, show (0 : Nat) < 2 by omega] at hw; cases hw
    simp only [hext, ↓reduceIte] at hw
    by_cases hfrag : nh = nhFragment
    · simp only [hfrag, ↓reduceIte, List.length_nil, show (0 : Nat) < 8 by omega] at hw
      split_ifs at hw
    simp only [hfrag, ↓reduceIte] at hw
    by_cases hah : nh = nhAuth
    · simp only [hah, ↓reduceIte] at hw
      split_ifs at hw; cases hw
    simp only [hah, ↓reduceIte] at hw
    by_cases hesp : nh = 50
    · simp only [hesp, ↓reduceIte] at hw
      split_ifs at hw; cases hw
    simp only [hesp, ↓reduceIte] at hw
    split_ifs at hw
    · simp only [Except.ok.injEq, Ipv6Tail.upper.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      refine {
          off_ge := le_refl _, ne_hop_by_hop := ?_, ne_routing := ?_, ne_fragment := ?_, ne_esp := ?_,
          ne_auth := ?_, ne_no_next := ?_, ne_destination := ?_ } <;>
        simp_all [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
  | succ n ih =>
    intro l hlen nh nhPos fromH pos u off hw
    unfold walkChain at hw
    by_cases h59 : nh = nhNoNext
    · simp only [h59, ↓reduceIte] at hw; cases hw
    simp only [h59, ↓reduceIte] at hw
    by_cases hmis : nh = nhHopByHop ∧ ¬ fromH = true
    · simp only [hmis, ↓reduceIte] at hw; cases hw
    simp only [hmis, ↓reduceIte] at hw
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · simp only [hext, ↓reduceIte] at hw
      by_cases hlt2 : l.length < 2
      · simp only [hlt2, ↓reduceIte] at hw; cases hw
      simp only [hlt2, ↓reduceIte] at hw
      by_cases hsz : 8 + 8 * byteAt l 1 ≤ l.length
      · simp only [hsz, ↓reduceDIte] at hw
        by_cases hrt : nh = nhRouting
        · simp only [hrt, ↓reduceIte] at hw
          split_ifs at hw
          have hrec := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1)) u off hw
          exact { hrec with off_ge := by have := hrec.off_ge; omega }
        · simp only [hrt, ↓reduceIte] at hw
          cases hwo : (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2)
              (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
          | some e => simp only [hwo] at hw; cases hw
          | none =>
            simp only [hwo] at hw
            have hrec := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
              (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1)) u off hw
            exact { hrec with off_ge := by have := hrec.off_ge; omega }
      · simp only [hsz, ↓reduceDIte] at hw; cases hw
    simp only [hext, ↓reduceIte] at hw
    by_cases hfrag : nh = nhFragment
    · simp only [hfrag, ↓reduceIte] at hw
      by_cases hpl : pl > 65535
      · simp only [hpl, ↓reduceIte] at hw; cases hw
      simp only [hpl, ↓reduceIte] at hw
      by_cases hlt8 : l.length < 8
      · simp only [hlt8, ↓reduceDIte] at hw; cases hw
      simp only [hlt8, ↓reduceDIte] at hw
      by_cases hf1 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
      · simp only [hf1] at hw; cases hw
      simp only [hf1, ↓reduceIte] at hw
      by_cases hf2 : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
      · simp only [hf2] at hw
        have hrec := ih (l.drop 8) (by simp [List.length_drop]; omega)
          (byteAt l 0) pos false (pos + 8) u off hw
        exact { hrec with off_ge := by have := hrec.off_ge; omega }
      · simp only [hf2, ↓reduceIte] at hw
        by_cases herrs :
            ((if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
              if (pos - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535 then
                [Ipv6Error.fragmentTooLong (pos + 2)]
              else []) = []
        · simp only [herrs, ↓reduceIte] at hw; cases hw
        · simp only [herrs, ↓reduceIte] at hw; cases hw
    simp only [hfrag, ↓reduceIte] at hw
    by_cases hah : nh = nhAuth
    · simp only [hah, ↓reduceIte] at hw
      split_ifs at hw; cases hw
    simp only [hah, ↓reduceIte] at hw
    by_cases hesp : nh = 50
    · simp only [hesp, ↓reduceIte] at hw
      split_ifs at hw; cases hw
    simp only [hesp, ↓reduceIte] at hw
    split_ifs at hw
    · simp only [Except.ok.injEq, Ipv6Tail.upper.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      refine {
          off_ge := le_refl _, ne_hop_by_hop := ?_, ne_routing := ?_, ne_fragment := ?_, ne_esp := ?_,
          ne_auth := ?_, ne_no_next := ?_, ne_destination := ?_ } <;>
        simp_all [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]

theorem ipv6_encodes_tail_props (cfg : Ipv6Config) (pk : Ipv6Packet) (b : Bytes) (u off : Nat)
    (henc : Ipv6Encodes cfg pk b) (htail : pk.tail = .upper u off) :
    UpperTail 40 u off := by
  have hmean := henc.2.2.1
  unfold ipv6Meaning at hmean
  by_cases hcond : b.length ≥ 40 ∧ b.length ≥ 40 + v6PacketPayloadLength b ∧ v6Version b = 6
  · simp only [hcond, and_self, ↓reduceIte] at hmean
    cases hw : (ipv6Walk cfg.withIpsec b).result with
    | error e => simp [hw] at hmean
    | ok t =>
      simp only [hw, Option.some.injEq] at hmean
      have ht : t = .upper u off := by rw [← htail, ← hmean]
      subst ht
      unfold ipv6Walk at hw
      split_ifs at hw
      · cases hstop : (walkOptions cfg.withIpsec true 40 0 42 (slice b 42 (6 + 8 * byteAt b 41))).stop <;>
          simp only [hstop] at hw <;> cases hw
      · exact walkChain_upper_props cfg.withIpsec _ _ _ _ (le_refl _) _ _ _ _ _ _ hw
  · simp [hcond] at hmean

theorem chainHasFragment_nonext (nh : Nat) (b : Bytes)
    (n0 : nh ≠ 0) (n43 : nh ≠ 43) (n44 : nh ≠ 44) (n51 : nh ≠ 51) (n60 : nh ≠ 60) :
    chainHasFragment nh b = false := by
  unfold chainHasFragment
  simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth, n0, n43, n44, n51, n60]


end IpLayerSend
