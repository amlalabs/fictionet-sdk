import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Effect.Identification4
import IpLayer.Effect.Host.HeaderAnyIp4
import IpLayer.Effect.Ip.Wake
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP send, prepare, emit, unsent, pull, want, wake, max_sizes4, and recoverability

This file: `ipv6_built_of_write`, `walkChain_upper_props`, `ipv6_encodes_tail_props`, `chainHasFragment_nonext`, `wrap4_no_routes`, `wrap6_no_routes`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `ipv6.write` of the request's header into `out` gives `out'`, whose header carries the request's
addresses, traffic class and next header, with the payload after it, and is the frame the spec builds. -/
structure Ipv6BuiltOfWrite (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (s d : Std.Array U8 16#usize)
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
theorem ipv6_built_of_write (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (s d : Std.Array U8 16#usize)
    (nh : U128) (out : Slice U8)
    (hsrc_eq : rq.source = .V6 s) (hdst_eq : rq.destination = .V6 d)
    (h40 : 40 ≤ out.length) (hmax : out.length - 40 ≤ 65535)
    (hp0 : rq.protocol.val ≠ 0) (hp43 : rq.protocol.val ≠ 43) (hp44 : rq.protocol.val ≠ 44)
    (hp46 : rq.protocol.val ≠ 46) (hp50 : rq.protocol.val ≠ 50) (hp51 : rq.protocol.val ≠ 51)
    (hp59 : rq.protocol.val ≠ 59) (hp60 : rq.protocol.val ≠ 60)
    (hd0 : (core.num.U128.from_be_bytes d).val ≠ 0)
    (hd1 : (core.num.U128.from_be_bytes d).val ≠ 1)
    (hdmc : ¬ ((core.num.U128.from_be_bytes d).val / 2 ^ 120 = 255 ∧
      ((core.num.U128.from_be_bytes d).val / 2 ^ 112) % 16 = 0))
    (hs1 : (core.num.U128.from_be_bytes s).val ≠ 1)
    (hsmc : (core.num.U128.from_be_bytes s).val / 2 ^ 120 ≠ 255)
    (hs_ok : ((core.num.U128.from_be_bytes s).val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
      ((core.num.U128.from_be_bytes s).val ≠ 0 ∧
        e6.any (fun e => e.address == core.num.U128.from_be_bytes s) = true)) :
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
      exact hdmc
    · intro _; simp only [v6Loopback, pksrc, pkdst]; exact ⟨hs1, hd1⟩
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
    refine Ipv6BuiltFields.spec (pk := pk) (off := 40)
        { ipv6 := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq]),
          source_len := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hs_len),
          destination_len := (by simp [sendOf, RfcFormIpReading.ipSendOf, hdst_eq, RfcFormIpReading.ipAddrOf]; exact hd_len),
          unspecified_initializing := (by simp [sendOf, RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf]; exact hunspec),
          encodes := henc, may_send := hmay,
          tail_upper := (by simp [sendOf, RfcFormIpReading.ipSendOf, pktail]),
          options_eq := (by simp [sendOf, RfcFormIpReading.ipSendOf, slice]),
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
    cases hw : (ipv6Walk cfg b).result with
    | error e => simp [hw] at hmean
    | ok t =>
      simp only [hw, Option.some.injEq] at hmean
      have ht : t = .upper u off := by rw [← htail, ← hmean]
      subst ht
      unfold ipv6Walk at hw
      split_ifs at hw
      · cases hstop : (walkOptions cfg true 40 0 42 (slice b 42 (6 + 8 * byteAt b 41))).stop <;>
          simp only [hstop] at hw <;> cases hw
      · exact walkChain_upper_props cfg _ _ _ _ (le_refl _) _ _ _ _ _ _ hw
  · simp [hcond] at hmean

theorem chainHasFragment_nonext (nh : Nat) (b : Bytes)
    (n0 : nh ≠ 0) (n43 : nh ≠ 43) (n44 : nh ≠ 44) (n51 : nh ≠ 51) (n60 : nh ≠ 60) :
    chainHasFragment nh b = false := by
  unfold chainHasFragment
  simp [nhFragment, nhHopByHop, nhRouting, nhDestination, nhAuth, n0, n43, n44, n51, n60]

/-! ## `wrap` helpers for IPv4 (with `cache_hop4` & optional redirect eviction) and IPv6 -/

/-- The native mode selector agrees with the requested mode and floor tag. -/
theorem select_df4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View mem h entries) (dst : U32) :
    Host.send_df4 mem h rq.df_mode dst =
    ok (if (sendOf rq []).df4
        (IpLayerPmtu.floorHeld4 entries h.path_mtu_entries.1.val dst h.now
          h.config.path_mtu_expiry_ms.1) then Df.Set else Df.Clear) := by
  rw [IpEffect.send_df4_eq]
  cases mode : rq.df_mode with
  | Dont => simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]
  | Want =>
    rw [IpLayerPmtu.df4_native mem h entries cache dst]
    cases floor : IpLayerPmtu.floorHeld4 entries h.path_mtu_entries.1.val dst h.now
        h.config.path_mtu_expiry_ms.1 <;>
      simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]
  | Do => simp [sendOf, RfcFormIpReading.ipSendOf, Send.df4, mode]

/-- The clock window used by the native allocator is the RFC host MDL. -/
theorem identification_lifetime_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ lifetime, Host.identification_lifetime mem host = ok lifetime ∧
      lifetime.val = max 120000 (max 1 host.config.reassembly_timeout_ms.val) := by
  unfold Host.identification_lifetime
  by_cases greater : host.config.reassembly_timeout_ms.val > 120000
  · have native : host.config.reassembly_timeout_ms > 120000#u64 := greater
    exact ⟨host.config.reassembly_timeout_ms, by simp [native], by omega⟩
  · have native : ¬ host.config.reassembly_timeout_ms > 120000#u64 := greater
    refine ⟨120000#u64, by simp [native], ?_⟩
    change 120000 = max 120000 (max 1 host.config.reassembly_timeout_ms.val)
    omega

/-- `wrap` writes the IPv4 header and updates the clock, cached first hop,
redirect state when appropriate, and identification state for a non-atomic send. -/
structure Wrapped4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 4#usize) (now : U64) (out out' : Slice U8)
    (host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (floorHeld : Bool) (id : U16) : Prop where
  wrap_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
    ok ({ s with host := host_new }, out')
  routes4_len : host_new.routes4_len = s.host.routes4_len
  routes6_len : host_new.routes6_len = s.host.routes6_len
  config : host_new.config = s.host.config
  payload_max : host_new.payload_max = s.host.payload_max
  pmtu6 : host_new.pmtu6 = s.host.pmtu6
  path_mtu_entries : host_new.path_mtu_entries = s.host.path_mtu_entries
  has_pmtu4 : host_new.has_pmtu4 = s.host.has_pmtu4
  has_pmtu6 : host_new.has_pmtu6 = s.host.has_pmtu6
  link_mtu6 : host_new.link_mtu6 = s.host.link_mtu6
  pmtu4 : host_new.pmtu4 = s.host.pmtu4
  ident4_wake : host_new.ident4_wake = s.host.ident4_wake
  six : host_new.six = s.host.six := by rfl
  address_limits : host_new.address_limits = s.host.address_limits := by rfl
  identification :
    ((sendOf rq []).df4 floorHeld = true ∧ host_new.ident4 = s.host.ident4) ∨
      ∃ (lifetime : U64) (issued : Nat),
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        IpLayerId4.Issue s.host.ident4 host_new.ident4
          ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
          host_new.now lifetime id issued
  acquiring4 : host_new.acquiring4 = s.host.acquiring4
  v4 : host_new.v4 = s.host.v4
  v4_len : host_new.v4_len = s.host.v4_len
  v6 : host_new.v6 = s.host.v6
  v6_len : host_new.v6_len = s.host.v6_len
  groups4 : host_new.groups4 = s.host.groups4
  groups4_len : host_new.groups4_len = s.host.groups4_len
  groups6 : host_new.groups6 = s.host.groups6
  groups6_len : host_new.groups6_len = s.host.groups6_len
  last6 : host_new.last6 = s.host.last6
  icmp : host_new.icmp = s.host.icmp
  limit : host_new.limit = s.host.limit
  limit4 : host_new.limit4 = s.host.limit4
  now_val : host_new.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  /-- `IpInv0.last4` for the new host. -/
  last4 : ∀ d' nh', host_new.last4 = (d', some nh') →
    host_new.redirect4_set = false ∧
    ∀ src' tos', src'.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src')) = true →
      hop4For c e4 none src' d' tos' = some nh'
  /-- `IpInv0.last4Redir` for the new host. -/
  last4_redir : host_new.redirect4_set = true → host_new.last4 = (0#u32, none)
  /-- The redirect is kept, or dropped with nothing owed and the request not the redirected one. -/
  redir : redirOf host_new = redirOf s.host ∨
    (∃ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) ∧
      redirOf host_new = none ∧ q.owed = [] ∧
      ¬ (rs = core.num.U32.from_be_bytes sa ∧ rd = core.num.U32.from_be_bytes da ∧ rt = rq.tos))

theorem wrap4_no_routes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 4#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View mem s.host entries)
    (floorHeld : Bool)
    (hfloor : floorHeld = IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      (core.num.U32.from_be_bytes da) (if callNow now > s.host.now then callNow now else s.host.now)
      s.host.config.path_mtu_expiry_ms.1)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hsrc_ok : ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧
        rq.protocol.val = 17 ∧ (core.num.U32.from_be_bytes sa).val = 0 ∧
        (core.num.U32.from_be_bytes da).val = 4294967295) ∨
      ((core.num.U32.from_be_bytes sa).val / 2 ^ 24 ≠ 0 ∧
        e4.any (fun e => e.address == core.num.U32.from_be_bytes sa) = true))
    (id : U16) (after : id4.Identifications)
    (hAllocation :
      let eff := if callNow now > s.host.now then callNow now else s.host.now
      let tuple : id4.Tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
      if (sendOf rq []).df4 floorHeld then id = 0#u16 ∧ after = s.host.ident4
      else ∃ (lifetime : U64) (issued : Nat),
        Host.identification_lifetime mem s.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        id4.Identifications.take s.host.ident4 tuple eff lifetime = ok (some id, after) ∧
        IpLayerId4.Issue s.host.ident4 after tuple eff lifetime id issued)
    (_hdst_nz : (core.num.U32.from_be_bytes da).val / 2 ^ 24 ≠ 0)
    (hw : fictionet_proto_ip.ipv4.write out
        { tos := rq.tos, identification := id,
          dont_fragment := (sendOf rq []).df4 floorHeld, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } = ok (true, out')) :
    ∃ host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
      Wrapped4 mem c e4 s q rq sa da now out out' host_new floorHeld id := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hcfg := hinv.cfgEq
  set src32 := core.num.U32.from_be_bytes sa
  set dst32 := core.num.U32.from_be_bytes da
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_ge : eff.val = max (min now.val (U64.max - 1)) s.host.now.val :=
    ipEff_val now s.host.now
  let hBase : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with config := s.host.config, now := eff }
  let df := (sendOf rq []).df4 floorHeld
  let tuple : id4.Tuple := ⟨src32, dst32, rq.protocol⟩
  let write4 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (flag : Bool) (identification : U16) := do
    let (_, bytes) ← fictionet_proto_ip.ipv4.write out
      { tos := rq.tos, identification, dont_fragment := flag,
        ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
        source := src32, destination := dst32 }
    ok ({ s with host }, bytes)
  let finish (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
    let selected ← Host.send_df4 mem host rq.df_mode dst32
    match selected with
    | .Set => write4 host true 0#u16
    | .Clear =>
      let lifetime ← Host.identification_lifetime mem host
      let (got, ids) ← id4.Identifications.take host.ident4 tuple host.now lifetime
      match got with
      | none =>
        let empty ← core.slice.Slice.is_empty out
        if empty then ok ({ s with host := { host with ident4 := ids } }, out)
        else
          let bytes ← Slice.update out 0#usize 0#u8
          ok ({ s with host := { host with ident4 := ids } }, bytes)
      | some identification => write4 { host with ident4 := ids } false identification
  let sentHost (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := { host with ident4 := after }
  have finish_eq (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (view : IpLayerPmtu.Pmtu4View mem host entries)
      (hhostFloor : floorHeld = IpLayerPmtu.floorHeld4 entries host.path_mtu_entries.1.val
        dst32 host.now host.config.path_mtu_expiry_ms.1)
      (hConfig : host.config = s.host.config) (hNow : host.now = eff)
      (hTable : host.ident4 = s.host.ident4) :
      finish host = ok ({ s with host := sentHost host }, out') := by
    have select := select_df4 mem host rq entries view dst32
    rw [← hhostFloor] at select
    unfold finish
    rw [select, bind_tc_ok]
    by_cases atomic : df = true
    · have mode : (sendOf rq []).df4 floorHeld = true := atomic
      have allocation := hAllocation
      simp only [mode, ↓reduceIte] at allocation
      obtain ⟨idZero, unchanged⟩ := allocation
      simp only [mode, ↓reduceIte, write4]
      have write := hw
      rw [mode, idZero] at write
      rw [write, bind_tc_ok]
      simp only [sentHost, unchanged, ← hTable]
    · have mode : (sendOf rq []).df4 floorHeld = false := Bool.eq_false_iff.mpr atomic
      have allocation := hAllocation
      simp only [mode, Bool.false_eq_true, ↓reduceIte] at allocation
      obtain ⟨lifetime, _, lifetimeCall, _, take, _⟩ := allocation
      have lifeSame : Host.identification_lifetime mem host = ok lifetime := by
        unfold Host.identification_lifetime at lifetimeCall ⊢
        rwa [hConfig]
      have takeThis : id4.Identifications.take host.ident4 tuple host.now lifetime =
          ok (some id, after) := by rwa [hTable, hNow]
      simp only [mode, Bool.false_eq_true, ↓reduceIte, lifeSame, bind_tc_ok, takeThis]
      change write4 (sentHost host) false id = _
      unfold write4
      have write := hw
      rw [mode] at write
      rw [write, bind_tc_ok]
  have identification (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hNow : host.now = eff) :
      (df = true ∧ (sentHost host).ident4 = s.host.ident4) ∨
      ∃ (lifetime : U64) (issued : Nat),
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        IpLayerId4.Issue s.host.ident4 (sentHost host).ident4 tuple host.now lifetime id issued := by
    by_cases atomic : df = true
    · have mode : (sendOf rq []).df4 floorHeld = true := atomic
      have allocation := hAllocation
      simp only [mode, ↓reduceIte] at allocation
      obtain ⟨_, unchanged⟩ := allocation
      exact .inl ⟨atomic, unchanged⟩
    · have mode : (sendOf rq []).df4 floorHeld = false := Bool.eq_false_iff.mpr atomic
      have allocation := hAllocation
      simp only [mode, Bool.false_eq_true, ↓reduceIte] at allocation
      obtain ⟨lifetime, count, _, lifeVal, _, issue⟩ := allocation
      exact .inr ⟨lifetime, count, lifeVal, by rwa [hNow]⟩
  have hstep0 : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
      mem s now rq out = (do
        let host ←
          if (s.host.last4.1 != dst32) = true then
            Host.cache_hop4 mem hBase src32 dst32 rq.tos
          else ok hBase
        finish host) := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    rw [call_time_eq, bind_ok, heff_ok, bind_ok]
    cases hhl : rq.hop_limit with
    | none =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, hBase, src32, dst32, finish, write4, hhl, Option.getD_none]
      have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
      rw [hhl_eq]
      rcases s.host.last4 with ⟨a, b⟩
      rfl
    | some h =>
      simp only [bind_ok, hsrc_eq, hdst_eq, lift, hBase, src32, dst32, finish, write4, hhl, Option.getD_some]
      rcases s.host.last4 with ⟨a, b⟩
      rfl
  by_cases hne_l : (s.host.last4.1 != dst32) = true
  · -- `cache_hop4` runs on `hBase`
    let bNew : Bool :=
      if s.host.redirect4_set then
        if s.host.icmp.len = 0#usize then
          if ((s.host.redirect4_src = src32) && (s.host.redirect4_dst = dst32)) &&
              (s.host.redirect4_tos = rq.tos)
          then true else false
        else true
      else false
    have hbNew_step :
        (if hBase.redirect4_set then do
          let b1 ←
            if hBase.icmp.len = 0#usize then
              if ((hBase.redirect4_src = src32) && (hBase.redirect4_dst = dst32)) &&
                  (hBase.redirect4_tos = rq.tos)
              then ok hBase.redirect4_set else ok false
            else ok hBase.redirect4_set
          ok (hBase.icmp, b1)
         else ok (hBase.icmp, hBase.redirect4_set)) = ok (s.host.icmp, bNew) := by
      dsimp only [bNew, hBase]
      cases hset : s.host.redirect4_set with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        by_cases hlen0 : s.host.icmp.len = 0#usize
        · simp only [hlen0, ↓reduceIte]
          split_ifs <;> simp
        · simp [hlen0]
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show src32 >>> 24#i32 ⦃ r => r.val = src32.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨s16, hs16, _⟩ := ok_of_spec (show src32 >>> 16#i32 ⦃ r => r.val = src32.val / 2 ^ 16 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hredir_rel :
        (bNew = s.host.redirect4_set) ∨
        (s.host.redirect4_set = true ∧ bNew = false ∧ q.owed = [] ∧
          ¬ (s.host.redirect4_src = src32 ∧ s.host.redirect4_dst = dst32 ∧ s.host.redirect4_tos = rq.tos)) := by
      dsimp only [bNew]
      cases hset : s.host.redirect4_set with
      | false => exact Or.inl rfl
      | true =>
        simp only [↓reduceIte]
        by_cases hlen0 : s.host.icmp.len = 0#usize
        · simp only [hlen0, ↓reduceIte]
          by_cases hm : (((s.host.redirect4_src = src32) && (s.host.redirect4_dst = dst32)) &&
              (s.host.redirect4_tos = rq.tos)) = true
          · simp [hm]
          · right
            have hqlen : q.owed.length = s.host.icmp.len.val := hinv.owed.frames_len
            have hqz : q.owed = [] := List.eq_nil_of_length_eq_zero (by rw [hqlen, hlen0]; rfl)
            refine ⟨trivial, by simp [hm], hqz, ?_⟩
            rintro ⟨h1, h2, h3⟩; apply hm; simp [h1, h2, h3]
        · simp [hlen0]
    let cond : Bool :=
      ((((s.host.v4_len = 1#usize) && (¬ bNew)) && (s.host.routes4_len = 0#usize)) &&
        (s24 != 0#u32)) && (s16 != 43518#u32)
    by_cases hcond : cond = true
    · -- `cache_hop4` populates `last4 := (dst32, o)` with `bNew = false`, `v4_len = 1`, `src32 / 2^24 ≠ 0`
      have hcond' := hcond
      simp only [cond, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond'
      obtain ⟨⟨⟨⟨hv4_1, hbNew_f⟩, _⟩, hs24_ne⟩, _⟩ := hcond'
      have hbNew_eq : bNew = false := Bool.eq_false_iff.mpr (by simpa using hbNew_f)
      let hMid : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
        { hBase with icmp := s.host.icmp, redirect4_set := bNew }
      obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop4_for_at_spec mem hMid s4 hs4 hs4le hinv.routes4Empty src32 dst32 rq.tos eff)
      have hredir_mid : redirOf hMid = none := by simp [redirOf, hMid, hbNew_eq]
      rw [hredir_mid, show hMid.config = c from hcfg, show s4.val.take hMid.v4_len.val = e4 from hs4eq] at ho1v
      let host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
        { hBase with last4 := (dst32, o1), icmp := s.host.icmp,
                     last4_until := core.num.U64.MAX, redirect4_set := bNew }
      have hcache_ok : Host.cache_hop4 mem hBase src32 dst32 rq.tos = ok host_new := by
        unfold Host.cache_hop4
        rw [hbNew_step, bind_ok]
        change (src32 >>> 24#i32 >>= fun i1 => src32 >>> 16#i32 >>= fun i2 =>
          if (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (i1 != 0#u32)) && (i2 != 43518#u32)) = true then
            Host.next_hop4_for_at mem hMid src32 dst32 rq.tos hBase.now >>= fun o =>
              ok { hBase with last4 := (dst32, o), icmp := s.host.icmp,
                              last4_until := core.num.U64.MAX, redirect4_set := bNew }
          else
            ok { hBase with last4 := (0#u32, none), icmp := s.host.icmp,
                            last4_until := core.num.U64.MAX, redirect4_set := bNew }) = ok host_new
        rw [hs24, bind_tc_ok, hs16, bind_tc_ok]
        have hcond_eq : (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (s24 != 0#u32)) && (s16 != 43518#u32)) = true := by
          simpa [cond, hBase, Bool.not_eq_true'] using hcond
        rw [hcond_eq]; simp only [↓reduceIte]; rw [ho1, bind_tc_ok]
      -- Since `v4_len = 1` and `src32 / 2^24 ≠ 0`, `e4 = [e0]` with `e0.address = src32`!
      have he4_len : e4.length = 1 := by
        rw [← hs4eq, List.length_take, hv4_1]
        have h1 : (1#usize : Usize).val = 1 := rfl
        have hs4le' : 1 ≤ s4.val.length := by
          have := hs4le; rw [hv4_1, h1] at this; exact this
        rw [h1]; omega
      have hsrc_nz : src32.val / 2 ^ 24 ≠ 0 := fun e =>
        hs24_ne (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
      have hsrc_held : e4.any (fun e => e.address == src32) = true := by
        rcases hsrc_ok with ⟨hz, _⟩ | ⟨_, hh⟩
        · exact absurd hz hsrc_nz
        · exact hh
      refine ⟨sentHost host_new, {
        wrap_eq := ?_, routes4_len := rfl, routes6_len := rfl, config := rfl, payload_max := rfl,
        pmtu6 := rfl, path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl, link_mtu6 := rfl, pmtu4 := rfl,
        ident4_wake := rfl, identification := identification _ rfl, acquiring4 := rfl, v4 := rfl, v4_len := rfl,
        v6 := rfl, v6_len := rfl, groups4 := rfl, groups4_len := rfl, groups6 := rfl,
        groups6_len := rfl, last6 := rfl, icmp := rfl, limit := rfl, limit4 := rfl, now_val := heff_ge,
        last4 := ?_, last4_redir := ?_, redir := ?_ }⟩
      · rw [hstep0, hne_l]; simp only [↓reduceIte]; rw [hcache_ok, bind_ok]
        exact finish_eq host_new cache hfloor rfl rfl rfl
      · intro d' nh' heq'
        injection heq' with hd' hnh'
        subst hd'; rw [ho1v] at hnh'
        refine ⟨hbNew_eq, fun src' tos' _ hheld' => ?_⟩
        -- Because `e4.length = 1`, both `src32` and `src'` equal the unique element's address!
        cases he4 : e4 with
        | nil => rw [he4] at he4_len; simp at he4_len
        | cons e0 rest =>
          have hrest : rest = [] := by rw [he4] at he4_len; simpa using he4_len
          subst hrest
          rw [he4] at hsrc_held hheld' hnh'
          simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq, decide_eq_true_eq] at hsrc_held hheld'
          have hseq : src' = src32 := hheld'.symm.trans hsrc_held
          subst hseq
          -- `hop4For c e4 none` does not depend on `tos`!
          simpa [hop4For] using hnh'
      · intro ht; rw [show host_new.redirect4_set = false from hbNew_eq] at ht; cases ht
      · rcases hredir_rel with hsame | ⟨hset, hbf, hqz, hnm⟩
        · left; simp [redirOf, sentHost, host_new, hBase, hsame]
        · right
          exact ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw,
            by simp [redirOf, hset], by simp [redirOf, sentHost, host_new, hbf], hqz, hnm⟩
    · -- `cache_hop4` takes the `else` branch: `last4 := (0#u32, none)`
      let host_new : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
        { hBase with last4 := (0#u32, none), icmp := s.host.icmp,
                     last4_until := core.num.U64.MAX, redirect4_set := bNew }
      have hcache_ok : Host.cache_hop4 mem hBase src32 dst32 rq.tos = ok host_new := by
        unfold Host.cache_hop4
        rw [hbNew_step, bind_ok]
        change (src32 >>> 24#i32 >>= fun i1 => src32 >>> 16#i32 >>= fun i2 =>
          if (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (i1 != 0#u32)) && (i2 != 43518#u32)) = true then _ else ok host_new) = ok host_new
        rw [hs24, bind_tc_ok, hs16, bind_tc_ok]
        have hcond_f : (((((hBase.v4_len = 1#usize) && !bNew) && (hBase.routes4_len = 0#usize)) &&
            (s24 != 0#u32)) && (s16 != 43518#u32)) = false := by
          have : cond = false := Bool.eq_false_iff.mpr hcond
          simpa [cond, hBase, Bool.not_eq_true'] using this
        rw [hcond_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨sentHost host_new, {
        wrap_eq := ?_, routes4_len := rfl, routes6_len := rfl, config := rfl, payload_max := rfl,
        pmtu6 := rfl, path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl, link_mtu6 := rfl, pmtu4 := rfl,
        ident4_wake := rfl, identification := identification _ rfl, acquiring4 := rfl, v4 := rfl, v4_len := rfl,
        v6 := rfl, v6_len := rfl, groups4 := rfl, groups4_len := rfl, groups6 := rfl,
        groups6_len := rfl, last6 := rfl, icmp := rfl, limit := rfl, limit4 := rfl, now_val := heff_ge,
        last4 := ?_, last4_redir := ?_, redir := ?_ }⟩
      · rw [hstep0, hne_l]; simp only [↓reduceIte]; rw [hcache_ok, bind_ok]
        exact finish_eq host_new cache hfloor rfl rfl rfl
      · intro d' nh' heq'; cases heq'
      · intro _; rfl
      · rcases hredir_rel with hsame | ⟨hset, hbf, hqz, hnm⟩
        · left; simp [redirOf, sentHost, host_new, hBase, hsame]
        · right
          exact ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos, s.host.redirect4_gw,
            by simp [redirOf, hset], by simp [redirOf, sentHost, host_new, hbf], hqz, hnm⟩
  · -- `last4.1 == dst32`: `cache_hop4` does not run (`host_new = hBase`)
    refine ⟨sentHost hBase, {
        wrap_eq := ?_, routes4_len := rfl, routes6_len := rfl, config := rfl, payload_max := rfl,
        pmtu6 := rfl, path_mtu_entries := rfl, has_pmtu4 := rfl, has_pmtu6 := rfl, link_mtu6 := rfl, pmtu4 := rfl,
        ident4_wake := rfl, identification := identification _ rfl, acquiring4 := rfl, v4 := rfl, v4_len := rfl,
        v6 := rfl, v6_len := rfl, groups4 := rfl, groups4_len := rfl, groups6 := rfl,
        groups6_len := rfl, last6 := rfl, icmp := rfl, limit := rfl, limit4 := rfl, now_val := heff_ge,
        last4 := hinv.last4, last4_redir := hinv.last4Redir, redir := Or.inl rfl }⟩
    rw [hstep0, ite_eq_right_iff.mpr (fun h => absurd h hne_l), bind_ok]
    exact finish_eq hBase cache hfloor rfl rfl rfl

/-- `wrap` of an IPv6 request on a host with no static routes: it writes the header into `out` and
changes only the clock, to `eff`, and the cached first hop, to `last6_new`, which stays correct. -/
structure Wrapped6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (now : U64) (out out' : Slice U8)
    (eff : U64) (last6_new : U128 × U128 × Option U128) : Prop where
  wrap_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
    ok ({ s with host := { s.host with now := eff, last6 := last6_new } }, out')
  now_val : eff.val = max (min now.val (U64.max - 1)) s.host.now.val
  /-- `IpInv0.last6` for the new cached first hop. -/
  last6 : ∀ src' dst' nh', last6_new = (src', dst', some nh') →
    e6.any (fun e => decide (e.address = src')) = true ∧
    hop6Of c.gateway6 e6 dst' = some nh'

theorem wrap6_no_routes
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (sa da : Std.Array U8 16#usize) (now : U64) (out out' : Slice U8)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hsrc_eq : rq.source = .V6 sa) (hdst_eq : rq.destination = .V6 da)
    (hw : fictionet_proto_ip.ipv6.write out
        { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
          hop_limit := rq.hop_limit.getD c.hop_limit, source := core.num.U128.from_be_bytes sa,
          destination := core.num.U128.from_be_bytes da } = ok (true, out')) :
    ∃ (eff : U64) (last6_new : U128 × U128 × Option U128),
      Wrapped6 mem c e6 s rq now out out' eff last6_new := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hcfg := hinv.cfgEq
  have hr6_0 : ¬ (s.host.routes6_len > 0#usize) := by rw [hinv.routes6Empty]; scalar_tac
  let src128 := core.num.U128.from_be_bytes sa
  let dst128 := core.num.U128.from_be_bytes da
  let eff : U64 := if callNow now > s.host.now then callNow now else s.host.now
  have heff_ok : (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff := by
    dsimp only [eff]; split_ifs <;> rfl
  have heff_ge : eff.val = max (min now.val (U64.max - 1)) s.host.now.val :=
    ipEff_val now s.host.now
  let hBase : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := { s.host with config := s.host.config, now := eff }
  obtain ⟨last6_new, hlast6_step, hlast6_inv⟩ :
      ∃ l6 : U128 × U128 × Option U128,
        (if (hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128) then do
          let o1 ← Host.next_hop6_v6 mem hBase src128 dst128
          ok (src128, dst128, o1, hBase.last6_until)
         else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) =
          ok (l6.1, l6.2.1, l6.2.2, hBase.last6_until) ∧
        ∀ src' dst' nh', l6 = (src', dst', some nh') →
          e6.any (fun e => decide (e.address = src')) = true ∧
          hop6Of c.gateway6 e6 dst' = some nh' := by
    by_cases hne_l : ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true
    · obtain ⟨o1, ho1, ho1v⟩ :=
        ok_of_spec (next_hop6_v6_spec mem hBase s6 hs6 hs6le hinv.routes6Empty src128 dst128)
      rw [show hBase.config = c from hcfg, show s6.val.take hBase.v6_len.val = e6 from hs6eq] at ho1v
      refine ⟨(src128, dst128, o1), by simp [hne_l, ho1], ?_⟩
      intro src' dst' nh' heq'
      injection heq' with hs' hrest'
      injection hrest' with hd' hnh'
      subst hs'; subst hd'
      rw [ho1v] at hnh'
      by_cases hheld' : e6.any (fun e => decide (e.address = src128)) = true
      · rw [hheld'] at hnh'; exact ⟨hheld', by simpa using hnh'⟩
      · have hhf : e6.any (fun e => decide (e.address = src128)) = false := Bool.eq_false_iff.mpr hheld'
        rw [hhf] at hnh'; simp at hnh'
    · exact ⟨hBase.last6, by simp [hne_l], hinv.last6⟩
  refine ⟨eff, last6_new, { wrap_eq := ?_, now_val := heff_ge, last6 := hlast6_inv }⟩
  have hne6 : (s.host.routes6_len != 0#usize) = false := by rw [hinv.routes6Empty]; rfl
  have hwrap6 : wrap6 mem hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
      ok ({ hBase with last6 := last6_new }, out') := by
    have hw6_step : wrap6 mem hBase rq.tos rq.protocol (rq.hop_limit.getD c.hop_limit) sa da out =
        ((if ((hBase.last6.1 != src128) || (hBase.last6.2.1 != dst128)) = true then do
            let o1 ← Host.next_hop6_v6 mem hBase src128 dst128
            ok (src128, dst128, o1, hBase.last6_until)
          else ok (hBase.last6.1, hBase.last6.2.1, hBase.last6.2.2, hBase.last6_until)) >>=
          fun (i2, i3, o, i4) =>
            fictionet_proto_ip.ipv6.write out
              { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
                hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
            fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o), last6_until := i4 }, out1)) := by
      unfold wrap6
      have hr6_0' : ¬ (hBase.routes6_len > 0#usize) := hr6_0
      have hne6' : (hBase.routes6_len != 0#usize) = false := hne6
      simp only [lift, bind_ok, hr6_0', hne6', Bool.false_eq_true, ↓reduceIte]
      rcases hBase.last6 with ⟨a, b, c0⟩
      change ((if (a != src128) = true then
          Host.next_hop6_v6 mem hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
        else if (b != dst128) = true then
          Host.next_hop6_v6 mem hBase src128 dst128 >>= fun o2 => ok (src128, dst128, o2, hBase.last6_until)
        else ok (a, b, c0, hBase.last6_until)) >>=
        fun (i2, i3, o1, i4) =>
          fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
          fun (_, out1) => ok ({ hBase with last6 := (i2, i3, o1), last6_until := i4 }, out1)) = _
      by_cases h1 : (a != src128) = true
      · simp only [h1, Bool.true_or, ↓reduceIte]; rfl
      · have h1f : (a != src128) = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : (b != dst128) = true
        · simp only [h1f, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; rfl
        · have h2f : (b != dst128) = false := Bool.eq_false_iff.mpr h2
          simp only [h1f, h2f, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hw6_step, hlast6_step, bind_tc_ok]
    rcases hln : last6_new with ⟨a, b, c0⟩
    change (fictionet_proto_ip.ipv6.write out
            { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
              hop_limit := rq.hop_limit.getD c.hop_limit, source := src128, destination := dst128 } >>=
        fun (_, out1) => ok ({ hBase with last6 := (a, b, c0), last6_until := hBase.last6_until }, out1)) = _
    rw [hw, bind_tc_ok]
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
  rw [call_time_eq, bind_ok, heff_ok, bind_ok]
  cases hhl : rq.hop_limit with
  | none =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hhl_eq : s.host.config.hop_limit = c.hop_limit := by rw [hcfg]
    have hwrap6' : wrap6 mem hBase rq.tos rq.protocol c.hop_limit sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem hBase (callNow now) else ok hBase) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol s.host.config.hop_limit sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hhl_eq, hwrap6', bind_tc_ok]
  | some h =>
    simp only [bind_ok, hsrc_eq, hdst_eq]
    have hwrap6' : wrap6 mem hBase rq.tos rq.protocol h sa da out =
        ok ({ hBase with last6 := last6_new }, out') := by simpa [hhl] using hwrap6
    change ((if (s.host.routes6_len != 0#usize) = true then Host.set_now mem hBase (callNow now) else ok hBase) >>=
      fun host1 => wrap6 mem host1 rq.tos rq.protocol h sa da out >>=
        fun (host2, out1) => ok ({ s with host := host2 }, out1)) = _
    rw [hne6]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    rw [hwrap6', bind_tc_ok]

/-! ## Master UNCONDITIONAL specification for `Ip.header`, `Ip.want`, and `Ip.wrap` -/

/-- What `Ip.header` answers on the request `rq`, `o`, and what `Ip.want` and `Ip.wrap` then do. -/
structure HeaderSpecFor
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (o : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal) : Prop where
  header_eq : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header mem s rq = ok o
  /-- `Sending.Now hd`: the header fits the link, and the wrapped request is sent or refused as the spec does. -/
  now : ∀ hd, o = .Now hd →
      hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧
      hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
      (∀ (now : U64) (t : Nat) (out : Slice U8),
        t = max (min now.val (U64.max - 1)) s.host.now.val →
        out.length = hd.len.val + rq.payload.val →
        ∃ s' out' e q',
          Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now rq out =
            ok (s', out') ∧
          out'.length = out.length ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q' ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
            [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
            [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
          (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t ∧
          s'.host.now.val = max (min now.val (U64.max - 1)) s.host.now.val ∧
          s'.host.icmp.count = s.host.icmp.count ∧
          s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧
          IpInv mem c e4 e6 g4 g6 s' q') ∧
      (∀ (_t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
        ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none)
  /-- `Sending.Later`: `want` asks for a wake-up the host will give. -/
  later : o = .Later → ∀ (now : U64) s',
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s' →
      IpEffect.RetryArmed s'.host (max (min now.val (U64.max - 1)) s.host.now.val) ∧
      ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w ∧
        w.val ≠ U64.max
  /-- `Sending.Never f`: the spec refuses the request with `f`. -/
  never : ∀ f, o = .Never f → ∀ _t : Nat,
      ∃ e, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q e q ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.send (sendOf rq (List.replicate rq.payload.val 0))] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
        (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none

/-- Both families arm a finite wake when the header admission asks to retry. -/
theorem header_spec_later
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (later : Host.header_for mem s.host rq = ok .Later)
    {frames : List StackBoundary.Frame} (owed : Owes mem s.host.icmp frames)
    (now : U64) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem s now rq = ok s') :
    IpEffect.RetryArmed s'.host (max (min now.val (U64.max - 1)) s.host.now.val) ∧
      ∃ w, Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w ∧
        w.val ≠ U64.max := by
  obtain ⟨armed, sameQueue⟩ := IpEffect.want_later_armed_with_queue mem s s' now rq later ran
  obtain ⟨front, read, _⟩ := front_spec mem s.host.icmp frames owed
  obtain ⟨w, run, finite⟩ := IpEffect.ip_wake_finite_when_armed mem s'
    ⟨front, by rw [sameQueue]; exact read⟩ armed
  rw [Machines.callNow_val] at armed
  exact ⟨armed, w, run, finite⟩

/-- Shared specification predicate for `Ip.header`, `Ip.want`, and `Ip.wrap`. -/
def HeaderSpecProp
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) : Prop :=
  ∃ o, HeaderSpecFor mem c e4 e6 g4 g6 s q rq o

end IpLayerSend
