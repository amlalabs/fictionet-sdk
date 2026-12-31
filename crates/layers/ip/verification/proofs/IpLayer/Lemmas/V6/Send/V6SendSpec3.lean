import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Lemmas.V6.Send.Goes6
import IpLayer.Lemmas.V6.Send.V6BuildIcmp6
import IpLayer.Effect.Constants
import IpLayer.Effect.Identification6
import IpLayer.Effect.PayloadMax6

/-! # IPv6 ICMPv6 send and cut (`v6.send`, `v6.cut`)

This file: `V6SentPacket`, `V6SentFrame`, `V6SentMessage`, `V6SendPost`, `v6_send_spec_3`, `V6SendPost.whole`,
`cut_spec`, `take_append3`. The host sends the message to the next hop `hop`, if it has one for the destination. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The IPv6 packet `pk` that `v6.send` writes into the frame `f`, by name. -/
structure V6SentPacket (c : Config) (to_ from_ : U128) (x : Icmp6Message) (f : StackBoundary.Frame)
    (pk : Ipv6Packet) : Prop extends IpLayerTop.Written6 pk x f.bytes where
  traffic_class_eq : pk.header.trafficClass = 0
  hop_limit_eq : pk.header.hopLimit.toNat = c.hop_limit.val
  src_eq : pk.header.src = from_.bv
  dst_eq : pk.header.dst = to_.bv
  body_encodes : Icmp6Encodes from_.bv to_.bv x pk.body

/-- The frame `f` with the whole packet that `v6.send` writes for an ICMPv6 message `x` in the pieces `d0`, `d1`, `d2`,
by name. -/
structure V6SentFrame (c : Config) (hop : Option U128) (to_ from_ : U128) (x : Icmp6Message)
    (d0 d1 d2 : Slice U8) (f : StackBoundary.Frame) : Prop where
  length_eq : f.bytes.length = 48 + d0.length + d1.length + d2.length
  src_eq : v6Src f.bytes = from_.val
  goes : Goes6 hop to_ f
  packet : ∃ pk, V6SentPacket c to_ from_ x f pk

/-- The message `m` that `v6.send` owes: it goes whole when its payload fits `path`, else in fragments that fit it, with
the next Identification of the counter `i`. -/
structure V6SentMessage (c : Config) (hop : Option U128) (to_ from_ : U128) (x : Icmp6Message)
    (d0 d1 d2 : Slice U8) (path : Nat) (i i' : id6.Identifications) (m : OwedMessage) : Prop where
  frame : V6SentFrame c hop to_ from_ x d0 d1 d2 m.toFrame
  sound : m.Sound
  gone : m.gone = 0
  leaves : 8 + d0.length + d1.length + d2.length ≤ path ∧ m.piece = 0 ∧ i' = i ∨
    path < 8 + d0.length + d1.length + d2.length ∧ m.piece = (path - 8) / 8 * 8 ∧
      ∃ identification, m.identification = identification.val ∧ IpLayerId6.Took i from_ to_ identification i'

/-- What `v6.send` gives for an ICMPv6 message `msg` in three pieces: the host
`h'` and the message owed, if any. -/
structure V6SendPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (hop : Option U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owed : List StackBoundary.Frame)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message)
    (d0 d1 d2 : Slice U8) (path : Nat)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : Option OwedMessage) : Prop where
  send_ok : v6.send mem host (to_, from_) msg (Array.make 3#usize [d0, d1, d2]) = ok h'
  /-- Only the Identification counter moves besides the queue. -/
  core : HostSameCore { host with ident6 := h'.ident6 } h'
  limit : h'.limit = host.limit
  owes : Owes mem h'.icmp (owed ++ owe.toList.flatMap OwedMessage.frames)
  icmp_count : h'.icmp.count = host.icmp.count
  icmp_most : h'.icmp.most = host.icmp.most
  icmp_size : h'.icmp.size = host.icmp.size
  /-- What is owed has room in its place, and Payload Length can say how long it is. -/
  fits : ∀ m, owe = some m → 48 + d0.length + d1.length + d2.length ≤ min host.icmp.size.val 65575
  /-- Why nothing is owed, or what the owed message is. The match does not
  generalize over the fields above. -/
  outcome : match (generalizing := false) owe with
      | none =>
          h'.ident6 = host.ident6 ∧
          (min host.icmp.size.val 65575 < 48 + d0.length + d1.length + d2.length ∨
            hop = none ∨
            host.icmp.len.val = host.icmp.count.val)
      | some m => V6SentMessage c hop to_ from_ x d0 d1 d2 path host.ident6 h'.ident6 m

/-- The frame of a message: the IPv6 header that `ipv6.write` puts before `x`, with nothing in Traffic Class. -/
private theorem v6_sent_frame {c : Config} {hop : Option U128} {to_ from_ nh : U128} {x : Icmp6Message}
    {d0 d1 d2 out5 out6 : Slice U8} (hcase : hop = some nh)
    (hw6_ok : fictionet_proto_ip.ipv6.write out5
      { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
        hop_limit := c.hop_limit, source := from_, destination := to_ } = ok (true, out6))
    (length : (wire out6.val).length = 48 + d0.length + d1.length + d2.length)
    (body : Icmp6Encodes from_.bv to_.bv x ((wire out5.val).drop 40)) :
    V6SentFrame c hop to_ from_ x d0 d1 d2 ⟨natBytes 16 nh.val, wire out6.val, 0⟩ ∧
      v6TrafficClass (wire out6.val) = 0 ∧ v6NextHeader (wire out6.val) = nhIcmpv6 := by
  let outg : fictionet_proto_ip.ipv6.Outgoing :=
    { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
      hop_limit := c.hop_limit, source := from_, destination := to_ }
  let f : StackBoundary.Frame := ⟨natBytes 16 nh.val, wire out6.val, 0⟩
  have hhdr_gen : ∀ cfg6 : Ipv6Config,
      v6Version f.bytes = 6 ∧ v6TrafficClass f.bytes = 0 ∧ v6Src f.bytes = from_.val ∧ v6Dst f.bytes = to_.val ∧
      (∃ pk, Ipv6Encodes cfg6 pk f.bytes ∧
        pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
        pk.header.hopLimit.toNat = c.hop_limit.val ∧
        pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
        pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
        pk.body = (wire out5.val).drop 40) := by
    intro cfg6
    have hspec6 := Ipv6Write.ipv6_header_write cfg6 out5 outg
    rw [hw6_ok, WP.spec_ok] at hspec6
    dsimp only at hspec6
    have hw6 := IpLayerWire.Ipv6HeaderWritten.of hspec6
    have hv := hw6.version_6; have htc := hw6.traffic_class_eq
    have hsrc_w := hw6.src_eq; have hdst_w := hw6.dst_eq; have henc_fn := hw6.encoded
    have hicmp58 : outg.next_header.val = nhIcmpv6 := by unfold outg nhIcmpv6; rw [IpEffect.v6_ICMP6_eq]; rfl
    obtain ⟨pk, hpk⟩ :=
      henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
        (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
    have henc_pk := hpk.encodes; have hptc := hpk.traffic_class_eq; have hpfl := hpk.flow_label_eq
    have hphl := hpk.hop_limit_eq; have hpsrc := hpk.src_eq; have hpdst := hpk.dst_eq
    have hpexts := hpk.exts_eq; have hptail := hpk.tail_eq; have hpbody := hpk.body_eq
    refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
      BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
      BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
      hpexts, by rw [hicmp58] at hptail; exact hptail,
      hpbody⟩
  obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, pk, henc_c, h1, h2, h3, h4, h5, h6, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
  have htc6_f : trafficClass6 f.bytes = 0 := trafficClass6_of_v6TrafficClass_zero _ htc_f
  have hnh58_f : v6NextHeader f.bytes = nhIcmpv6 := by
    have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
    rw [hw6_ok, WP.spec_ok] at hspec6
    dsimp only at hspec6
    simpa [f, wire, outg, IpEffect.v6_ICMP6_eq, nhIcmpv6] using (IpLayerWire.Ipv6HeaderWritten.of hspec6).next_header_eq
  have goes_f : Goes6 hop to_ f :=
    { length_ge := by rw [length]; omega, version := hv6_f, tos := rfl, next := .inl hnh58_f, destination := hdst_f,
      traffic_class := htc6_f, next_hop := ⟨nh, hcase, rfl⟩ }
  have henc_all_cfg : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk f.bytes := by
    intro cfg6
    obtain ⟨_, _, _, _, pk', henc', _⟩ := hhdr_gen cfg6
    have hwalk_eq : ipv6Walk cfg6.withIpsec f.bytes = ipv6Walk Ipv6Walk.C.withIpsec f.bytes := by
      unfold ipv6Walk
      have hnot0 : v6NextHeader f.bytes ≠ nhHopByHop := by rw [hnh58_f]; decide
      simp only [hnot0, false_and, and_false, ↓reduceIte]
      conv_lhs => rw [walkChain.eq_def]
      conv_rhs => rw [walkChain.eq_def]
      simp [hnh58_f, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
    have hmeq : ipv6Meaning cfg6.withIpsec f.bytes =
        ipv6Meaning Ipv6Walk.C.withIpsec f.bytes := by unfold ipv6Meaning; rw [hwalk_eq]
    have hpk_eq : pk' = pk := Option.some.inj (henc'.2.2.1.symm.trans (hmeq.trans henc_c.2.2.1))
    subst hpk_eq; exact henc'
  exact ⟨
    { length_eq := length, src_eq := hsrc_f, goes := goes_f,
      packet := ⟨pk,
        { encodes := henc_all_cfg, next := hnh58_f, flow_label := h2, exts := h6, tail := h7
          message := by rw [hbody]; exact body.2.1
          traffic_class_eq := h1, hop_limit_eq := h3, src_eq := h4, dst_eq := h5
          body_encodes := by rw [hbody]; exact body }⟩ }, htc_f, hnh58_f⟩

/-- What `v6.send` does with a message in three pieces, when `path` octets fit the path to `to_`. -/
theorem v6_send_spec_3
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (hop : Option U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owed : List StackBoundary.Frame)
    (hml : MemLaws mem) (hcfg : host.config = c)
    (howes : Owes mem host.icmp owed)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (to_ from_ : U128)
    (hnh6 : Host.next_hop6 mem host to_ =
      ok (hop.map fun y => .V6 (core.num.U128.to_be_bytes y)))
    (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message)
    (d0 d1 d2 : Slice U8) (hlen_max : 48 + d0.length + d1.length + d2.length ≤ Usize.max)
    {path : U32} (hpath : Host.payload_max6 mem host to_ = ok path) (hpath_lo : 16 ≤ path.val)
    (hmsg_ok : match msg with
      | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6TimeExceeded code => code.val ≤ 1 ∧ x = .timeExceeded code.bv (wire (d0.val ++ d1.val ++ d2.val))
      | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire (d0.val ++ d1.val ++ d2.val))
      | _ => False)
    (whole : ∀ code quote, x = .destinationUnreachable code quote → 8 + d0.length + d1.length + d2.length ≤ path.val) :
    ∃ (h' : _) (owe : Option OwedMessage),
      V6SendPost mem c hop host owed to_ from_ msg x d0 d1 d2 path.val h' owe := by
  have h40_hdr : v6.HEADER = 40#usize := IpLayerTop.v6_header_eq
  let arr : Std.Array (Slice U8) 3#usize := Array.make 3#usize [d0, d1, d2]
  have hi0 : Array.index_usize arr 0#usize = ok d0 := rfl
  have hi1 : Array.index_usize arr 1#usize = ok d1 := rfl
  have hi2 : Array.index_usize arr 2#usize = ok d2 := rfl
  have h48_add : v6.HEADER + 8#usize = ok 48#usize := by
    rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
    rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
  obtain ⟨at0, hat0, hat0v⟩ :=
      ok_of_spec (Usize.add_spec (x := 48#usize) (y := Slice.len d0) (by change 48 + d0.length ≤ Usize.max; omega))
  have hat0_val : at0.val = 48 + d0.length := hat0v
  obtain ⟨at1, hat1, hat1v⟩ :=
      ok_of_spec (Usize.add_spec (x := at0) (y := Slice.len d1) (by change at0.val + d1.length ≤ Usize.max; omega))
  have hat1_val : at1.val = 48 + d0.length + d1.length := by rw [hat1v, hat0_val]; rfl
  obtain ⟨lenU, hlenU, hlenUv⟩ :=
      ok_of_spec (Usize.add_spec (x := at1) (y := Slice.len d2) (by change at1.val + d2.length ≤ Usize.max; omega))
  have hlenU_val : lenU.val = 48 + d0.length + d1.length + d2.length := by rw [hlenUv, hat1_val]; rfl
  cases hop with
  | none =>
    rw [Option.map_none] at hnh6
    refine ⟨host, none,
      { send_ok := ?_
        core := hostSameCore_refl host
        limit := rfl
        owes := by simpa using howes
        icmp_count := rfl
        icmp_most := rfl
        icmp_size := rfl
        fits := nofun
        outcome := ⟨rfl, .inr (.inl rfl)⟩ }⟩
    unfold v6.send
    exact v6_step_bind h48_add (v6_step_bind hi0 (v6_step_bind hat0 (v6_step_bind hi1 (v6_step_bind hat1
      (v6_step_bind hi2 (v6_step_bind hlenU (v6_step_bind hnh6 rfl)))))))
  | some nh =>
    rw [Option.map_some] at hnh6
    by_cases hfull : host.icmp.len.val = host.icmp.count.val
    · obtain ⟨sback, hslot, hsback⟩ := slot_full mem host.icmp owed howes hadd_cap hfull
      refine ⟨host, none,
        { send_ok := ?_
          core := hostSameCore_refl host
          limit := rfl
          owes := by simpa using howes
          icmp_count := rfl
          icmp_most := rfl
          icmp_size := rfl
          fits := nofun
          outcome := ⟨rfl, .inr (.inr hfull)⟩ }⟩
      unfold v6.send
      exact v6_step_bind h48_add (v6_step_bind hi0 (v6_step_bind hat0 (v6_step_bind hi1 (v6_step_bind hat1
        (v6_step_bind hi2 (v6_step_bind hlenU (v6_step_bind hnh6 (v6_step_bind hslot (by simp [hsback])))))))))
    · have hroom : host.icmp.len.val < host.icmp.count.val := by have := howes.len_le; omega
      obtain ⟨place, sback, hslotPost⟩ := slot_push mem hml host.icmp owed howes hadd_cap hroom
      have hslot := hslotPost.run; have hplen := hslotPost.slot_length
      have hback_all := hslotPost.write_back
      by_cases hlong : place.length < lenU.val
      · have hback := hback_all place hplen
        exact ⟨{ host with icmp := sback (some place) }, none,
          { send_ok := by
              unfold v6.send
              exact v6_step_bind h48_add (v6_step_bind hi0 (v6_step_bind hat0 (v6_step_bind hi1 (v6_step_bind hat1
                (v6_step_bind hi2 (v6_step_bind hlenU (v6_step_bind hnh6 (v6_step_bind hslot (v6_if_t hlong)))))))))
            core := hostSameCore_with_icmp host _ hback.count_eq hback.most_eq
            limit := rfl
            owes := by simpa using hback.owes
            icmp_count := hback.count_eq
            icmp_most := hback.most_eq
            icmp_size := hback.size_eq
            fits := nofun
            outcome := ⟨rfl, .inl (by omega)⟩ }⟩
      have hfit_sz : lenU.val ≤ host.icmp.size.val := by omega
      have hlen_le_pl : lenU.val ≤ place.length := by omega
      obtain ⟨out, back0, h_out_mut_ok, h_out_mut⟩ :=
        range_to_index_mut_ok place { «end» := lenU } hlen_le_pl
      have hout_ok := h_out_mut_ok; have hout_v := h_out_mut.val_eq
      have hout_len := h_out_mut.length_eq; have hback0 := h_out_mut.back_eq
      dsimp only at hout_v hout_len
      obtain ⟨s3, back1, h_s3_mut_ok, h_s3_mut⟩ :=
        range_index_mut_ok out { start := 48#usize, «end» := at0 }
          (by show 48 ≤ at0.val; omega) (by show at0.val ≤ out.length; omega)
      have hs3_ok := h_s3_mut_ok; have hs3_v := h_s3_mut.val_eq
      have hs3_len := h_s3_mut.length_eq; have hback1 := h_s3_mut.back_eq
      dsimp only at hs3_v hs3_len
      obtain ⟨s4, hs4_ok, hs4_v⟩ :=
        ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 d0
          (by rw [hs3_len, hat0_val, show (48#usize : Usize).val = 48 from rfl]; omega))
      let out1 := back1 s4
      have hout1_len : out1.length = lenU.val := by
        have : out1.val.length = out.val.length := by simp [out1, hback1, List.length_setSlice!]
        simpa [Slice.length, hout_len] using this
      obtain ⟨s5, back2, h_s5_mut_ok, h_s5_mut⟩ :=
        range_index_mut_ok out1 { start := at0, «end» := at1 }
          (by show at0.val ≤ at1.val; omega) (by show at1.val ≤ out1.length; omega)
      have hs5_ok := h_s5_mut_ok; have hs5_v := h_s5_mut.val_eq
      have hs5_len := h_s5_mut.length_eq; have hback2 := h_s5_mut.back_eq
      dsimp only at hs5_v hs5_len
      obtain ⟨s6', hs6'_ok, hs6'_v⟩ :=
        ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s5 d1 (by rw [hs5_len, hat0_val, hat1_val]; omega))
      let out2 := back2 s6'
      have hout2_len : out2.length = lenU.val := by
        have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
        simpa [Slice.length, hout1_len] using this
      obtain ⟨s7, back3, h_s7_mut_ok, h_s7_mut⟩ :=
        range_from_index_mut_ok out2 { start := at1 }
          (by show at1.val ≤ out2.length; omega)
      have hs7_ok := h_s7_mut_ok; have hs7_v := h_s7_mut.val_eq
      have hs7_len := h_s7_mut.length_eq; have hback3 := h_s7_mut.back_eq
      dsimp only at hs7_v hs7_len
      obtain ⟨s8, hs8_ok, hs8_v⟩ :=
        ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 d2 (by rw [hs7_len, hout2_len, hlenU_val, hat1_val]; omega))
      let out3 := back3 s8
      have hout3_len : out3.length = lenU.val := by
        have : out3.val.length = out2.val.length := by simp [out3, hback3, List.length_setSlice!]
        simpa [Slice.length, hout2_len] using this
      have hout3_drop48 : out3.val.drop 48 = d0.val ++ d1.val ++ d2.val := by
        have h1v : out1.val = out.val.setSlice! 48 d0.val := by
          simp [out1, hback1, hs4_v, show (48#usize : Usize).val = 48 from rfl]
        have h2v : out2.val = out1.val.setSlice! (48 + d0.val.length) d1.val := by
          have : at0.val = 48 + d0.val.length := hat0_val
          simp [out2, hback2, hs6'_v, this]
        have h3v : out3.val = out2.val.setSlice! (48 + d0.val.length + d1.val.length) d2.val := by
          have : at1.val = 48 + d0.val.length + d1.val.length := hat1_val
          simp [out3, hback3, hs8_v, this]
        rw [h3v, h2v, h1v]
        exact setSlice3_drop48 out.val d0.val d1.val d2.val (by show out.length = _; rw [hout_len, hlenU_val])
      -- Slice `out3[40..]` for `icmp.write` and `icmp.seal6`:
      obtain ⟨s9, back4, h_s9_mut_ok, h_s9_mut⟩ :=
        range_from_index_mut_ok out3 { start := v6.HEADER } (by
          rw [h40_hdr]; show 40 ≤ out3.length; omega)
      have hs9_ok := h_s9_mut_ok; have hs9_v := h_s9_mut.val_eq
      have hs9_len := h_s9_mut.length_eq; have hback4 := h_s9_mut.back_eq
      dsimp only at hs9_v hs9_len
      have hs9_len_eq : s9.length = 8 + d0.length + d1.length + d2.length := by
        rw [hs9_len, hout3_len, hlenU_val, h40_hdr, show (40#usize : Usize).val = 40 from rfl]; omega
      have hs9_drop8 : s9.val.drop 8 = d0.val ++ d1.val ++ d2.val := by
        rw [hs9_v, h40_hdr, show (40#usize : Usize).val = 40 from rfl, List.drop_drop, hout3_drop48]
      have hmsg_valid : (∃ e, msg = .V6EchoReply e) ∨ (∃ code : U8, code.val ≤ 6 ∧ msg = .V6DestinationUnreachable code) ∨
          (∃ code : U8, code.val ≤ 1 ∧ msg = .V6TimeExceeded code) ∨
          (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ msg = .V6ParameterProblem code ptr) := by
        cases msg with
        | V6EchoReply e => exact Or.inl ⟨e, rfl⟩
        | V6DestinationUnreachable code => exact Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩)
        | V6TimeExceeded code => exact Or.inr (Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩))
        | V6ParameterProblem code ptr => exact Or.inr (Or.inr (Or.inr ⟨code, ptr, hmsg_ok.1, rfl⟩))
        | _ => simp at hmsg_ok
      obtain ⟨s10, hs10_ok, hs10_len⟩ := v6_icmp_write_ok_clean msg s9 (by omega) hmsg_valid
      let out4 := back4 s10
      have hout4_len : out4.length = lenU.val := by
        have : out4.val.length = out3.val.length := by simp [out4, hback4, List.length_setSlice!]
        simpa [Slice.length, hout3_len] using this
      obtain ⟨s11, back5, h_s11_mut_ok, h_s11_mut⟩ :=
        range_from_index_mut_ok out4 { start := v6.HEADER } (by
          rw [h40_hdr]; show 40 ≤ out4.length; omega)
      have hs11_ok := h_s11_mut_ok; have hs11_v := h_s11_mut.val_eq
      have hs11_len := h_s11_mut.length_eq; have hback5 := h_s11_mut.back_eq
      dsimp only at hs11_v hs11_len
      have hs11_eq_s10 : s11 = s10 := by
        apply Slice.ext
        rw [hs11_v, h40_hdr]
        simp only [out4, hback4, h40_hdr, show (40#usize : Usize).val = 40 from rfl]
        have h40le : 40 ≤ out3.val.length := by simpa [Slice.length] using (by omega : 40 ≤ out3.length)
        have hls10 : 40 + s10.val.length = out3.val.length := by
          have : s10.val.length = s9.length := hs10_len
          have : out3.val.length = out3.length := rfl
          omega
        unfold List.setSlice!
        rw [List.append_assoc, List.drop_append_of_le_length (by simp [h40le]), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
        rw [List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
      have hws := IcmpWrite.icmp6_write_seal from_ to_ { checksum := 0#u16, message := msg } s9
      rw [hs10_ok, bind_ok] at hws
      obtain ⟨⟨ok_s, s12⟩, hseal_ok, _⟩ := ok_of_spec (IcmpChecksum.icmp6_seal from_ to_ s10)
      change (do let (ok_s, o) ← fictionet_proto_ip.icmp.seal6 from_ to_ s10; ok (core.result.Result.Ok (8#usize, ok_s), o)) ⦃ _ ⦄ at hws
      rw [hseal_ok, bind_ok] at hws
      change ok (core.result.Result.Ok (8#usize, ok_s), s12) ⦃ _ ⦄ at hws
      rw [WP.spec_ok] at hws
      obtain ⟨_, hs12_len, _, henc_i⟩ := hws
      have hseal_s11 : fictionet_proto_ip.icmp.seal6 from_ to_ s11 = ok (ok_s, s12) := by rw [hs11_eq_s10]; exact hseal_ok
      let out5 := back5 s12
      have hout5_len : out5.length = lenU.val := by
        have : out5.val.length = out4.val.length := by simp [out5, hback5, List.length_setSlice!]
        simpa [Slice.length, hout4_len] using this
      have hout5_drop40 : out5.val.drop 40 = s12.val := by
        simp only [out5, hback5, h40_hdr, show (40#usize : Usize).val = 40 from rfl]
        have h40le : 40 ≤ out4.val.length := by simpa [Slice.length] using (by omega : 40 ≤ out4.length)
        have hls12 : 40 + s12.val.length = out4.val.length := by
          have : s12.val.length = s9.length := hs12_len
          have : out4.val.length = out4.length := rfl
          omega
        unfold List.setSlice!
        rw [List.append_assoc, List.drop_append_of_le_length (by simp [h40le]), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
        rw [List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
      let outg : fictionet_proto_ip.ipv6.Outgoing :=
        { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
          hop_limit := c.hop_limit, source := from_, destination := to_ }
      obtain ⟨pathU, hpathU, hpathU_val⟩ : ∃ pathU : Usize,
        lift (UScalar.cast .Usize path) = ok pathU ∧ pathU.val = path.val :=
        ⟨_, rfl, U32.cast_Usize_val_eq path⟩
      obtain ⟨pay, hpay, hpayv⟩ := ok_of_spec (UScalar.sub_spec (x := lenU) (y := v6.HEADER)
        (by rw [h40_hdr]; show 40 ≤ lenU.val; omega))
      have hpay_val : pay.val = 8 + d0.length + d1.length + d2.length := by
        rw [hpayv.1, hlenU_val, h40_hdr]; show _ - 40 = _; omega
      have hsend_if (b : Bool) (o : Slice U8) (wrote : fictionet_proto_ip.ipv6.write out5
          { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
            hop_limit := host.config.hop_limit, source := from_, destination := to_ } = ok (b, o)) :
          v6.send mem host (to_, from_) msg arr =
          (if b = true then (if pay > pathU then do
            let less ← pathU - 8#usize
            let blocks ← less / 8#usize
            let piece ← blocks * 8#usize
            let (identification, ident6) ← id6.Identifications.take host.ident6 from_ to_
            let icmp ← icmp.Icmp.push_fragmented mem (sback (some (back0 o))) lenU (.V6 (core.num.U128.to_be_bytes nh)) piece
              identification
            ok { host with icmp, ident6 }
          else do
            let icmp ← icmp.Icmp.push mem (sback (some (back0 o))) lenU (.V6 (core.num.U128.to_be_bytes nh))
            ok { host with icmp }) else ok { host with icmp := sback (some (back0 o)) }) := by
        unfold v6.send
        refine v6_step_bind h48_add (v6_step_bind hi0 (v6_step_bind hat0 (v6_step_bind hi1 (v6_step_bind hat1
          (v6_step_bind hi2 (v6_step_bind hlenU (v6_step_bind hnh6 (v6_step_bind hslot ((v6_if_f hlong).trans ?_)))))))))
        refine v6_step_bind hout_ok (v6_step_bind hat0 (v6_step_bind hs3_ok (v6_step_bind hs4_ok
          (v6_step_bind hat0 (v6_step_bind hat1 (v6_step_bind hs5_ok (v6_step_bind hs6'_ok
            (v6_step_bind hat1 (v6_step_bind hs7_ok (v6_step_bind hs8_ok (v6_step_bind hs9_ok
              (v6_step_bind hs10_ok ?_))))))))))))
        dsimp only
        refine v6_step_bind hs11_ok (v6_step_bind hseal_s11 (v6_step_bind wrote ?_))
        cases b with
        | false => exact (v6_if_f Bool.false_ne_true).trans (v6_if_f Bool.false_ne_true).symm
        | true =>
        change (if true = true then _ else _) = _
        rw [v6_if_t rfl, v6_if_t rfl]
        exact v6_step_bind ((IpLayerPmtu.payload_max6_with_icmp mem host _ to_).trans hpath)
          (v6_step_bind hpathU (v6_step_bind hpay rfl))
      have hplaced (o : Slice U8) : (back0 o).length = host.icmp.size.val := by
        have : (back0 o).val.length = place.val.length := by simp [hback0, List.length_setSlice!]
        simpa [Slice.length, hplen] using this
      by_cases huge : 65535 < out5.length - 40
      · -- Payload Length cannot say it: the place is given back as it was.
        obtain ⟨_, refused, rfl⟩ := ok_of_spec (Ipv6Write.ipv6_write_false out5 outg (by omega))
        have hback := hback_all (back0 out5) (hplaced out5)
        exact ⟨{ host with icmp := sback (some (back0 out5)) }, none,
          { send_ok := (hsend_if false out5 (by rw [hcfg]; exact refused)).trans (v6_if_f Bool.false_ne_true)
            core := hostSameCore_with_icmp host _ hback.count_eq hback.most_eq
            limit := rfl
            owes := by simpa using hback.owes
            icmp_count := hback.count_eq
            icmp_most := hback.most_eq
            icmp_size := hback.size_eq
            fits := nofun
            outcome := ⟨rfl, .inl (by omega)⟩ }⟩
      have hfits_place : 48 + d0.length + d1.length + d2.length ≤ min host.icmp.size.val 65575 := by omega
      obtain ⟨⟨b6, out6⟩, hw6_ok, hb6_t, hout6_len, _⟩ :=
        ok_of_spec (Ipv6Write.ipv6_write_ok out5 outg (by omega) (by omega) (by change (0#u32 : U32).val < 2 ^ 20; decide))
      dsimp only at hb6_t hout6_len; subst hb6_t
      have hw6_cfg : fictionet_proto_ip.ipv6.write out5
          { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
            hop_limit := host.config.hop_limit, source := from_, destination := to_ } = ok (true, out6) := by
        rw [hcfg]; exact hw6_ok
      let place1 := back0 out6
      have hplace1_len : place1.length = host.icmp.size.val := hplaced out6
      have hsend_eq := (hsend_if true out6 hw6_cfg).trans (v6_if_t rfl)
      have hplace1_take : place1.val.take lenU.val = out6.val := by
        rw [show place1.val = place.val.setSlice! 0 out6.val by simp [place1, hback0]]
        have hl6 : out6.val.length = lenU.val := by simpa [Slice.length] using hout6_len.trans hout5_len
        unfold List.setSlice!
        simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl6, Nat.min_eq_left hlen_le_pl]
        rw [List.take_append_of_le_length (by simp [hl6]), List.take_take, Nat.min_self,
          List.take_of_length_le (by rw [hl6])]
      let f : StackBoundary.Frame := ⟨natBytes 16 nh.val, wire out6.val, 0⟩
      have hf_len : f.bytes.length = 48 + d0.length + d1.length + d2.length := by
        dsimp only [f]; rw [wire_length]; exact (hout6_len.trans hout5_len).trans hlenU_val
      have hx_enc : Icmp6Encodes from_.bv to_.bv x ((wire out5.val).drop 40) := by
        rw [← wire_drop, hout5_drop40]
        have hd8 : (List.map (fun y : U8 => UInt8.ofBitVec y.bv) s9.val).drop 8 = wire (d0.val ++ d1.val ++ d2.val) := by
          rw [← List.map_drop, hs9_drop8]; rfl
        have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
        have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
        have hbv32 : ∀ u : U32, BitVec.ofNat 32 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
        cases msg with
        | V6EchoReply e => simp only at hmsg_ok; subst hmsg_ok; simpa [wire, hd8, hbv16] using henc_i
        | V6DestinationUnreachable code => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
        | V6TimeExceeded code => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
        | V6ParameterProblem code ptr => obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8, hbv32] using henc_i
        | _ => simp at hmsg_ok
      obtain ⟨hframe, htc_f, hnh58_f⟩ : V6SentFrame c (some nh) to_ from_ x d0 d1 d2 f ∧ v6TrafficClass f.bytes = 0 ∧
          v6NextHeader f.bytes = nhIcmpv6 := v6_sent_frame rfl hw6_ok hf_len hx_enc
      have hown : IpLayerTop.HostMessage f.bytes := by
        obtain ⟨pk, packet⟩ := hframe.packet
        refine .icmp6 packet.toWritten6 ?_
        cases msg <;> first | exact hmsg_ok.elim | (subst hmsg_ok; trivial) | (obtain ⟨_, rfl⟩ := hmsg_ok; trivial)
      have hwritten (piece : Usize) (identification : U32) :
          written place1 lenU (.V6 (core.num.U128.to_be_bytes nh)) piece identification =
            { f with piece := piece.val, gone := 0, identification := identification.val } := by
        simp [written, f, addrOf, u128_to_be_bytes_wire, hplace1_take]
      have hplace := hback_all place1 hplace1_len
      by_cases hfits : pay.val ≤ path.val
      · have hends : Whole.endsMessage f = true := by simp [Whole.endsMessage, hframe.goes.version, hnh58_f, nhIcmpv6]
        have hwhole : (⟨addrOf (.V6 (core.num.U128.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f :=
          congrArg OwedMessage.toFrame (hwritten 0#usize 0#u32)
        obtain ⟨icmp', hpushed⟩ := hplace.push lenU (.V6 (core.num.U128.to_be_bytes nh)) hfit_sz (hwhole ▸ hends)
            (hplace1_take ▸ hown)
        have howes' := hpushed.owes
        rw [hwhole] at howes'
        exact ⟨{ host with icmp := icmp' }, some { f with piece := 0, gone := 0, identification := 0 },
          { send_ok := (hsend_eq.trans (v6_if_f (by show ¬ pathU.val < pay.val; omega))).trans (v6_step_bind hpushed.run rfl)
            core := hostSameCore_with_icmp host icmp' hpushed.count_eq hpushed.most_eq
            limit := rfl
            owes := by simpa [OwedMessage.frames_whole] using howes'
            icmp_count := hpushed.count_eq
            icmp_most := hpushed.most_eq
            icmp_size := hpushed.size_eq
            fits := fun _ _ => hfits_place
            outcome := ⟨hframe, ⟨⟨hends, rfl⟩, rfl, hown⟩, rfl, .inl ⟨by omega, rfl, rfl⟩⟩ }⟩
      · obtain ⟨less, hless, hlessv⟩ := ok_of_spec (UScalar.sub_spec (x := pathU) (y := 8#usize)
          (by show 8 ≤ pathU.val; omega))
        obtain ⟨blocks, hblocks, hblocksv⟩ := UScalar.div_spec less (y := 8#usize) (by decide)
        obtain ⟨piece, hpiece, hpiecev⟩ := ok_of_spec (UScalar.mul_spec (x := blocks) (y := 8#usize)
          (by have : less.val / (8#usize : Usize).val * 8 ≤ less.val := Nat.div_mul_le_self _ _
              rw [hblocksv]; scalar_tac))
        have hpiece_val : piece.val = (path.val - 8) / 8 * 8 := by
          rw [hpiecev, hblocksv, hlessv.1, hpathU_val]; rfl
        obtain ⟨identification, ident6, took⟩ := IpLayerId6.took host.ident6 from_ to_
        let m : OwedMessage := { f with piece := piece.val, gone := 0, identification := identification.val }
        have hsound : m.Sound := by
          have hlen : m.nextHop.length = 16 := length_natBytes 16 nh.val
          have hcut : m.piece ≠ 0 := by show piece.val ≠ 0; omega
          refine ⟨?_, rfl, hown⟩
          rw [ite_eq_right hcut]
          exact
            { piece8 := by show piece.val % 8 = 0; omega
              small := by show 8 + piece.val ≤ 65535; omega
              gone8 := rfl
              waiting := by simp only [OwedMessage.header, hlen]; show 40 + 0 < f.bytes.length; omega
              two := by simp only [OwedMessage.header, hlen]; show 40 + piece.val < f.bytes.length; omega
              large := fun four => absurd (hlen.symm.trans four) (by decide)
              undelivered := fun _ type => by
                obtain ⟨_, packet⟩ := hframe.packet
                have written := packet.toWritten6
                obtain ⟨_, is⟩ :=
                  IpLayerOwedSource.encodes6_unreachable (written.encodes Ipv6Walk.C) written.next written.message type
                exact absurd (whole _ _ is) (by omega)
              numbered := identification.bv.isLt
              most := by simp only [OwedMessage.longest, hlen]; show f.bytes.length ≤ 65575; omega
              datagram := .inr ⟨hlen, hframe.goes.version, htc_f⟩ }
        obtain ⟨icmp', hpushed⟩ := hplace.push_fragmented lenU (.V6 (core.num.U128.to_be_bytes nh)) piece identification
          hfit_sz (hwritten piece identification ▸ hsound)
        exact ⟨{ host with icmp := icmp', ident6 }, some m,
          { send_ok := (hsend_eq.trans (v6_if_t (by show pathU.val < pay.val; omega))).trans (v6_step_bind hless
              (v6_step_bind hblocks (v6_step_bind hpiece (v6_step_bind took.run (v6_step_bind hpushed.run rfl)))))
            core := hostSameCore_with_icmp { host with ident6 } icmp' hpushed.count_eq hpushed.most_eq
            limit := rfl
            owes := by have := hpushed.owes; rw [hwritten] at this; simpa using this
            icmp_count := hpushed.count_eq
            icmp_most := hpushed.most_eq
            icmp_size := hpushed.size_eq
            fits := fun _ _ => hfits_place
            outcome := ⟨hframe, hsound, rfl, .inr ⟨by omega, hpiece_val, identification, rfl, took⟩⟩ }⟩

/-- A message whose payload fits the path and whose packet fits its place is one frame. -/
theorem V6SendPost.whole {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config}
    {hop : Option U128}
    {host h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame} {to_ from_ : U128}
    {msg : fictionet_proto_ip.icmp.Message} {x : Icmp6Message} {d0 d1 d2 : Slice U8} {path : Nat}
    {owe : Option OwedMessage} (post : V6SendPost mem c hop host owed to_ from_ msg x d0 d1 d2 path h' owe)
    (fits : 8 + d0.length + d1.length + d2.length ≤ path) :
    h'.ident6 = host.ident6 ∧ owe.toList.flatMap OwedMessage.frames = (owe.map OwedMessage.toFrame).toList := by
  have outcome := post.outcome
  cases owe with
  | none => exact ⟨outcome.1, rfl⟩
  | some m =>
    obtain ⟨_, whole, same⟩ | ⟨long, _⟩ := outcome.leaves
    · exact ⟨same, by simp [OwedMessage.frames_whole whole]⟩
    · omega

/-! ## `v6.cut` and `v6.report` -/

theorem cut_spec (run : Slice U8) (room : Usize) :
    v6.cut run room ⦃ s => s.val = run.val.take room.val ∧ s.length = min run.length room.val ⦄ := by
  unfold v6.cut
  by_cases hlt : Slice.len run < room
  · simp only [hlt, ↓reduceIte, WP.spec_ok]
    have hlv : run.length < room.val := by scalar_tac
    have hrl : run.val.length = run.length := rfl
    exact ⟨(List.take_of_length_le (by omega)).symm, by omega⟩
  · simp only [hlt, ↓reduceIte]
    have hge : room.val ≤ run.length := by scalar_tac
    refine WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := room } run hge) ?_
    intro s ⟨hsv, hsl⟩
    dsimp only at hsl
    exact ⟨hsv, by omega⟩

theorem take_append3 {α : Type} (a b c : List α) (n : Nat) :
    (a ++ b ++ c).take n = a.take n ++ b.take (n - a.length) ++ c.take (n - a.length - b.length) := by
  rw [List.take_append, List.take_append, List.length_append, Nat.sub_add_eq]

end IpLayerV6
