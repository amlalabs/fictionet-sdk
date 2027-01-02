import RfcAcceptance
import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Lemmas.Reassembles
import IpLayer.Effect.DatagramTraffic
import LayerIpAcceptance.HostFixture

/-! # RFC acceptance: IPv4 and IPv6 reassembly delivery

Positive IPv4 and IPv6 reassembly delivery checks (`reasm4_delivers_rfc`,
`reasm6_delivers_rfc`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

namespace IpLayerAcceptance

/-! ## Positive IPv4 and IPv6 reassembly delivery (`reasm4_delivers_rfc`, `reasm6_delivers_rfc`)

Each witness constructs a concrete 2-fragment UDP datagram (two 8-byte fragments,
16-byte total payload, `slots = 1`, `data_max = 16`, ECN = Not-ECT) in slot 0 on top of
the `Ip.build` host state `s₀`, proving positive delivery through `v4.reassembled` /
`v6.reassembled` + `Ip.held` satisfying `Ipv4Reassembly` / `Ipv6Reassembly`.
Each negative mutant replaces `v4.reassembled` / `v6.reassembled` with silent
`reasm.Reassembly.free` + `Arrival.Done` and is refuted immediately by `.Done ≠ .Held`. -/

private def reasmUdpFrag1Pay : List U8 :=
  [0x03#u8, 0xe8#u8, 0x07#u8, 0xd0#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8]

private def reasmUdpFrag2Pay : List U8 :=
  [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8]

private theorem usize16_ne_unknown : (16#usize : Usize) ≠ reasm.UNKNOWN := by
  intro h
  have hv := congrArg UScalar.val h
  have h16 : (16#usize).val = 16 := rfl
  have hmax : reasm.UNKNOWN.val = Usize.max := by
    unfold reasm.UNKNOWN core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
  rw [h16, hmax] at hv
  rcases Usize.bounds_eq with h32 | h64
  · simp [U32.max, U32.numBits] at h32; omega
  · simp [U64.max, U64.numBits] at h64; omega

private def reasmV4Frag1HdrU8 : List U8 :=
  [0x45#u8, 0x00#u8, 0x00#u8, 0x1c#u8, 0x00#u8, 0x01#u8, 0x20#u8, 0x00#u8,
   0x40#u8, 0x11#u8, 0xd6#u8, 0xcc#u8, 0xc0#u8, 0x00#u8, 0x02#u8, 0x02#u8,
   0xc0#u8, 0x00#u8, 0x02#u8, 0x01#u8]

private def reasmV4Frag2HdrU8 : List U8 :=
  [0x45#u8, 0x00#u8, 0x00#u8, 0x1c#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x01#u8,
   0x40#u8, 0x11#u8, 0xf6#u8, 0xcb#u8, 0xc0#u8, 0x00#u8, 0x02#u8, 0x02#u8,
   0xc0#u8, 0x00#u8, 0x02#u8, 0x01#u8]

private def reasmV4Frag1Bytes : FictionetSpec.Ip.Bytes :=
  RfcFormIpReading.ipWire (reasmV4Frag1HdrU8 ++ reasmUdpFrag1Pay)

private def reasmV4Frag2Bytes : FictionetSpec.Ip.Bytes :=
  RfcFormIpReading.ipWire (reasmV4Frag2HdrU8 ++ reasmUdpFrag2Pay)

private def reasmV4Frag1Dg : FictionetSpec.Ip.Ipv4Datagram :=
  { header :=
      { ihl := 5#4, tos := 0#8, totalLength := 28#16, identification := 1#16,
        reservedFlag := false, df := false, mf := true, fragmentOffset := 0#13,
        ttl := 64#8, protocol := 17#8, checksum := 0xd6cc#16,
        src := 0xc0000202#32, dst := 0xc0000201#32, options := [] }
    payload := RfcFormIpReading.ipWire reasmUdpFrag1Pay }

private def reasmV4Frag2Dg : FictionetSpec.Ip.Ipv4Datagram :=
  { header :=
      { ihl := 5#4, tos := 0#8, totalLength := 28#16, identification := 1#16,
        reservedFlag := false, df := false, mf := false, fragmentOffset := 1#13,
        ttl := 64#8, protocol := 17#8, checksum := 0xf6cb#16,
        src := 0xc0000202#32, dst := 0xc0000201#32, options := [] }
    payload := RfcFormIpReading.ipWire reasmUdpFrag2Pay }

private theorem reasmV4Frag1_meaning :
    FictionetSpec.Ip.ipv4Meaning reasmV4Frag1Bytes = some reasmV4Frag1Dg := by
  unfold FictionetSpec.Ip.ipv4Meaning
  have hhl : FictionetSpec.Ip.v4HeaderLen reasmV4Frag1Bytes = 20 := by decide
  have htl : FictionetSpec.Ip.v4TotalLength reasmV4Frag1Bytes = 28 := by decide
  have hsl : FictionetSpec.Ip.slice reasmV4Frag1Bytes 20 0 = [] := rfl
  simp only [hhl, htl, Nat.sub_self, hsl, FictionetSpec.Ip.frameIpv4Options,
    FictionetSpec.Ip.interpretAll]
  decide

private theorem reasmV4Frag2_meaning :
    FictionetSpec.Ip.ipv4Meaning reasmV4Frag2Bytes = some reasmV4Frag2Dg := by
  unfold FictionetSpec.Ip.ipv4Meaning
  have hhl : FictionetSpec.Ip.v4HeaderLen reasmV4Frag2Bytes = 20 := by decide
  have htl : FictionetSpec.Ip.v4TotalLength reasmV4Frag2Bytes = 28 := by decide
  have hsl : FictionetSpec.Ip.slice reasmV4Frag2Bytes 20 0 = [] := rfl
  simp only [hhl, htl, Nat.sub_self, hsl, FictionetSpec.Ip.frameIpv4Options,
    FictionetSpec.Ip.interpretAll]
  decide

private theorem reasmV4_no_reject (b : FictionetSpec.Ip.Bytes)
    (hlen : b.length = 28) (hver : FictionetSpec.Ip.v4Version b = 4)
    (hihl : FictionetSpec.Ip.v4Ihl b = 5) (htl : FictionetSpec.Ip.v4TotalLength b = 28)
    (hcs : FictionetSpec.Ip.ChecksumVerifies (b.take 20))
    (hres : FictionetSpec.Ip.v4ReservedFlag b = false) :
    ¬ FictionetSpec.Ip.Ipv4MustReject b := by
  rintro ⟨e, he, _⟩
  have hhl : FictionetSpec.Ip.v4HeaderLen b = 20 := by unfold FictionetSpec.Ip.v4HeaderLen; omega
  have hopt : FictionetSpec.Ip.slice b 20 (FictionetSpec.Ip.v4HeaderLen b - 20) = [] := by
    rw [hhl, Nat.sub_self]; rfl
  cases e with
  | truncated =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hhl, htl, hlen] at he
    rcases he with h | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  | badVersion => exact he.2 hver
  | badIhl => unfold FictionetSpec.Ip.Ipv4HasError at he; omega
  | badChecksum =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hhl] at he; exact he.2.2.2 hcs
  | badTotalLength =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hhl, htl] at he; omega
  | reservedFlag =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hres] at he; cases he.2
  | fragmentMisaligned =>
    unfold FictionetSpec.Ip.Ipv4HasError at he; rw [hhl, htl] at he; omega
  | _ =>
    unfold FictionetSpec.Ip.Ipv4HasError at he
    rw [hopt] at he
    have hno : ∀ err, ¬ FictionetSpec.Ip.Ipv4OptionsError [] err false true := by
      intro err; unfold FictionetSpec.Ip.Ipv4OptionsError FictionetSpec.Ip.frameIpv4Options; simp
    exact hno _ he.2

private def reasmV4Slot0 : reasm.Slot :=
  { phase := .Gathering
    key := { source := 3221225986#u128, destination := 3221225985#u128, id := 1#u32,
             version := .V4, protocol := 17#u8 }
    deadline := 60000#u64
    first := 0#u64
    timeout_ms := 60000#u64
    head := 20#usize
    zero := 8#usize
    total := 16#usize
    reach := 16#usize
    ecn := 1#u8
    cast := .Unicast
    next := 0#u8
    field := 0#usize
    turn := 0#usize
    zero_quote := Array.make 8#usize reasmUdpFrag1Pay (by decide) }

private def reasmV4Slots : Slice reasm.Slot := slOf [reasmV4Slot0] (by decide)

private def reasmV4Mem : Slice U8 :=
  slOf (List.replicate 108 0#u8 ++ reasmV4Frag1HdrU8 ++ reasmUdpFrag1Pay ++ reasmUdpFrag2Pay ++ [1#u8, 1#u8])
    (by simp [reasmV4Frag1HdrU8, reasmUdpFrag1Pay, reasmUdpFrag2Pay])

private theorem reasmV4Mem_head :
    reasmV4Mem.val.slice 108 128 = reasmV4Frag1HdrU8 := by
  have h1 : reasmV4Mem.val = List.replicate 108 0#u8 ++
      (reasmV4Frag1HdrU8 ++ (reasmUdpFrag1Pay ++ reasmUdpFrag2Pay ++ [1#u8, 1#u8])) := by
    simp [reasmV4Mem, slOf, Slice.from_val, List.append_assoc]
  have hlen : (List.replicate 108 (0#u8)).length = 108 := List.length_replicate
  rw [h1, List.slice, List.drop_left' hlen, show 128 - 108 = 20 from rfl,
      List.take_append_of_le_length (by simp [reasmV4Frag1HdrU8]),
      List.take_of_length_le (by simp [reasmV4Frag1HdrU8])]

private theorem reasmV4Mem_data :
    reasmV4Mem.val.slice 128 144 = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay := by
  have h1 : reasmV4Mem.val = (List.replicate 108 0#u8 ++ reasmV4Frag1HdrU8) ++
      ((reasmUdpFrag1Pay ++ reasmUdpFrag2Pay) ++ [1#u8, 1#u8]) := by
    simp [reasmV4Mem, slOf, Slice.from_val, List.append_assoc]
  have hlen : (List.replicate 108 (0#u8) ++ reasmV4Frag1HdrU8).length = 128 := by
    simp [reasmV4Frag1HdrU8]
  rw [h1, List.slice, List.drop_left' hlen, show 144 - 128 = 16 from rfl,
      List.take_append_of_le_length (by simp [reasmUdpFrag1Pay, reasmUdpFrag2Pay]),
      List.take_of_length_le (by simp [reasmUdpFrag1Pay, reasmUdpFrag2Pay])]

private def reasmV4Obj :
    reasm.Reassembly Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) :=
  { memory := reasmV4Mem, slots := reasmV4Slots, count := 1#usize,
    data_max := 16#usize, holding := 1#usize, earliest := 60000#u64 }

private theorem reasmV4_witness :
    ∃ (s₀ : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
        (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6)),
      Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 = ok (some s₀) ∧
      let s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
          (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) := { s₀ with reasm := reasmV4Obj }
      s.reasm.data_max.val ≤ U16.max + 1 ∧
      s.reasm.data_max.val % 8 = 0 ∧
      s.reasm.holding = s.reasm.count ∧
      (0#usize).val < s.reasm.count.val ∧
      testMem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok reasmV4Slots ∧
      testMem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok reasmV4Mem ∧
      s.reasm.count.val ≤ reasmV4Slots.length ∧
      s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ reasmV4Mem.length ∧
      ∃ (hvl : (0#usize).val < reasmV4Slots.val.length),
        (reasmV4Slots.val[(0#usize).val]'hvl).phase = .Gathering ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).key.version = .V4 ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).total ≠ reasm.UNKNOWN ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).total.val ≤ s.reasm.data_max.val ∧
        20 ≤ (reasmV4Slots.val[(0#usize).val]'hvl).head.val ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).head.val ≤ 60 ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).head.val + (reasmV4Slots.val[(0#usize).val]'hvl).total.val ≤ U16.max ∧
        (let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
         RfcFormIpReading.ipWire (reasmV4Mem.val.slice (off + 128 - (reasmV4Slots.val[(0#usize).val]'hvl).head.val) (off + 128)) =
           RfcFormIpReading.ipWire reasmV4Frag1HdrU8) ∧
        FictionetSpec.Ip.v4Ihl (RfcFormIpReading.ipWire reasmV4Frag1HdrU8) * 4 = (RfcFormIpReading.ipWire reasmV4Frag1HdrU8).length ∧
        (reasmV4Slots.val[(0#usize).val]'hvl).ecn.val =
          (([reasmV4Frag1Dg, reasmV4Frag2Dg]).map (fun f => f.header.tos.toNat % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0 ∧
        ¬ (0 ∈ ([reasmV4Frag1Dg, reasmV4Frag2Dg]).map (fun f => f.header.tos.toNat % 4) ∧
          3 ∈ ([reasmV4Frag1Dg, reasmV4Frag2Dg]).map (fun f => f.header.tos.toNat % 4)) ∧
        (∀ f ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg], ¬ FictionetSpec.Ip.Ipv4Whole f ∧
          ∃ b, ¬ FictionetSpec.Ip.Ipv4MustReject b ∧ FictionetSpec.Ip.ipv4Meaning b = some f) ∧
        (∀ a ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg], ∀ b ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg],
          FictionetSpec.Ip.SameIpv4Datagram a b) ∧
        reasmV4Frag1Dg ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg] ∧
        FictionetSpec.Ip.fragStart reasmV4Frag1Dg = 0 ∧
        FictionetSpec.Ip.ipv4Meaning (RfcFormIpReading.ipWire reasmV4Frag1HdrU8 ++ reasmV4Frag1Dg.payload) = some reasmV4Frag1Dg ∧
        reasmV4Frag2Dg ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg] ∧
        reasmV4Frag2Dg.header.mf = false ∧
        FictionetSpec.Ip.fragEnd reasmV4Frag2Dg = (reasmV4Slots.val[(0#usize).val]'hvl).total.val ∧
        (∀ k < (reasmV4Slots.val[(0#usize).val]'hvl).total.val, ∃ f ∈ [reasmV4Frag1Dg, reasmV4Frag2Dg],
          let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
          FictionetSpec.Ip.fragStart f ≤ k ∧ k < FictionetSpec.Ip.fragEnd f ∧
          (RfcFormIpReading.ipWire (reasmV4Mem.val.slice (off + 128)
            (off + 128 + (reasmV4Slots.val[(0#usize).val]'hvl).total.val)))[k]? = f.payload[k - FictionetSpec.Ip.fragStart f]?) ∧
        (∀ code < 4,
          let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
          let host := RfcFormIpReading.ipHostOf hostCfg.gateway4 hostCfg.gateway6 hostCfg.hop_limit hostCfg.mtu
            hostCfg.reassembly_timeout_ms hostCfg.loopback
            (hostAddrs4.val.map fun e => (e.address, e.«prefix»))
            (hostAddrs6.val.map fun e => (e.address, e.«prefix»))
            emptyG4.val emptyG6.val
          let full := FictionetSpec.Ip.Host.reassembledEcn4 (RfcFormIpReading.ipWire reasmV4Frag1HdrU8)
            (reasmV4Slots.val[(0#usize).val]'hvl).total.val code ++
            RfcFormIpReading.ipWire (reasmV4Mem.val.slice (off + 128)
              (off + 128 + (reasmV4Slots.val[(0#usize).val]'hvl).total.val))
          FictionetSpec.Ip.Host.Accepted4 host full (RfcFormIpReading.ipCastOf (reasmV4Slots.val[(0#usize).val]'hvl).cast) ∧
          FictionetSpec.Ip.v4Protocol full ≠ 1 ∧
          host.upper4 (FictionetSpec.Ip.v4Protocol full) = true) := by
  obtain ⟨s₀, hs₀⟩ := ip_starts_net_default
  refine ⟨s₀, hs₀, ?_⟩
  dsimp only
  refine ⟨by simp [U16.max, U16.numBits]; decide, by decide, rfl, by decide, rfl, rfl,
    by decide, by simp [reasmV4Obj, reasmV4Mem, slOf, Slice.length, Slice.from_val,
      reasmV4Frag1HdrU8, reasmUdpFrag1Pay, reasmUdpFrag2Pay],
    by decide, rfl, rfl, usize16_ne_unknown, by decide, by decide, by decide,
    by simp [U16.max, U16.numBits]; decide,
    ?_, by decide, by decide, by decide, ?_, ?_,
    by decide, by decide, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · change RfcFormIpReading.ipWire (reasmV4Mem.val.slice 108 128) = _
    rw [reasmV4Mem_head]
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · refine ⟨by unfold FictionetSpec.Ip.Ipv4Whole; decide, reasmV4Frag1Bytes,
        reasmV4_no_reject reasmV4Frag1Bytes (by decide) (by decide) (by decide) (by decide)
          (by unfold FictionetSpec.Ip.ChecksumVerifies Wire.onesSum; rw [Wire.foldCarries_eq]; decide) (by decide),
        reasmV4Frag1_meaning⟩
    · refine ⟨by unfold FictionetSpec.Ip.Ipv4Whole; decide, reasmV4Frag2Bytes,
        reasmV4_no_reject reasmV4Frag2Bytes (by decide) (by decide) (by decide) (by decide)
          (by unfold FictionetSpec.Ip.ChecksumVerifies Wire.onesSum; rw [Wire.foldCarries_eq]; decide) (by decide),
        reasmV4Frag2_meaning⟩
  · intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      (unfold FictionetSpec.Ip.SameIpv4Datagram; decide)
  · have hcat : RfcFormIpReading.ipWire reasmV4Frag1HdrU8 ++ reasmV4Frag1Dg.payload = reasmV4Frag1Bytes := by
      simp [reasmV4Frag1Dg, reasmV4Frag1Bytes, RfcFormIpReading.ipWire, List.map_append]
    rw [hcat]; exact reasmV4Frag1_meaning
  · intro k hk
    change k < 16 at hk
    have hdata : reasmV4Mem.val.slice ((0#usize).val * (128 + reasmV4Obj.data_max.val + reasmV4Obj.data_max.val / 8) + 128)
        ((0#usize).val * (128 + reasmV4Obj.data_max.val + reasmV4Obj.data_max.val / 8) + 128 +
          (reasmV4Slots.val[(0#usize).val]'(by decide)).total.val) = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay :=
      reasmV4Mem_data
    by_cases hlt8 : k < 8
    · refine ⟨reasmV4Frag1Dg, by decide, by change 0 ≤ k; omega, by change k < 8; omega, ?_⟩
      rw [hdata]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · refine ⟨reasmV4Frag2Dg, by decide, by change 8 ≤ k; omega, by change k < 16; omega, ?_⟩
      rw [hdata]
      have : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro code hcode
    have hdata : reasmV4Mem.val.slice ((0#usize).val * (128 + reasmV4Obj.data_max.val + reasmV4Obj.data_max.val / 8) + 128)
        ((0#usize).val * (128 + reasmV4Obj.data_max.val + reasmV4Obj.data_max.val / 8) + 128 +
          (reasmV4Slots.val[(0#usize).val]'(by decide)).total.val) = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay :=
      reasmV4Mem_data
    rw [hdata]
    have hhdr_len : ∀ c < 4, (FictionetSpec.Ip.Host.header4
        (FictionetSpec.Ip.Host.reassembledEcn4 (RfcFormIpReading.ipWire reasmV4Frag1HdrU8)
            (reasmV4Slots.val[(0#usize).val]'(by decide)).total.val c ++
          RfcFormIpReading.ipWire (reasmUdpFrag1Pay ++ reasmUdpFrag2Pay))).length = 20 := by
      intro c hc
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> (
        unfold FictionetSpec.Ip.Host.header4 FictionetSpec.Ip.Host.reassembledEcn4
          FictionetSpec.Ip.Host.reassembled4 FictionetSpec.Ip.withChecksum
          Wire.internetChecksum Wire.onesSum
        simp only [Wire.foldCarries_eq]; decide)
    have hhl20 := hhdr_len code hcode
    have hc : code = 0 ∨ code = 1 ∨ code = 2 ∨ code = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide,
          by unfold FictionetSpec.Ip.ChecksumVerifies FictionetSpec.Ip.Host.header4
              FictionetSpec.Ip.Host.reassembledEcn4 FictionetSpec.Ip.Host.reassembled4
              FictionetSpec.Ip.withChecksum Wire.internetChecksum Wire.onesSum
             simp only [Wire.foldCarries_eq]; decide⟩,
        ⟨by decide, by decide⟩,
        ⟨by decide, by decide, by intro h; cases h⟩,
        ⟨by unfold FictionetSpec.Ip.Host.optionsFault4
            rw [List.drop_of_length_le (by omega)]
            simp [FictionetSpec.Ip.Host.optionFault, FictionetSpec.Ip.frameIpv4Options,
              FictionetSpec.Ip.interpretAll],
         by unfold FictionetSpec.Ip.Host.routeOpen4
            rw [List.drop_of_length_le (by omega)]
            simp [FictionetSpec.Ip.frameIpv4Options, FictionetSpec.Ip.interpretAll]⟩⟩, by decide, by decide⟩

#rfc_acceptance IpLayerTop.reasm4_delivers_rfc
  (witness := by
    obtain ⟨s₀, hstart, hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      _, hv4, htot, htle, h20, h60, hfit, hhdr, hihl, hecn, hnmix, hval, hsame,
      hf1, hf0, hfm, hl1, hlmf, hlend, hcov, hdel⟩ := reasmV4_witness
    exact ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
      Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8, Slice PathMtu4, Slice Pmtu6,
      testMem,
      testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
      testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
      ⟨false, rfl, nofun⟩, testMem_slice_lawful, testMem_slice_lawful,
      hostCfg, hostLimits, hostArenas, hostAddrs4, hostAddrs6, emptyG4, emptyG6, s₀, hstart,
      { s₀ with reasm := reasmV4Obj }, rfl, 0#u64, 0#usize, reasmV4Slots, reasmV4Mem,
      [reasmV4Frag1Dg, reasmV4Frag2Dg], reasmV4Frag1Dg, reasmV4Frag2Dg,
      RfcFormIpReading.ipWire reasmV4Frag1HdrU8,
      hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      hv4, htot, htle, h20, h60, hfit, hhdr, hihl, hecn, hnmix, hval, hsame,
      hf1, hf0, hfm, hl1, hlmf, hlend, hcov, hdel, trivial⟩)
  (mutant v4.reassembled := fun _ s _ _ => ok (.Done, s))
  (refutes := fun claim => by
    obtain ⟨s₀, hstart, hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      _, hv4, htot, htle, h20, h60, hfit, hhdr, hihl, hecn, hnmix, hval, hsame,
      hf1, hf0, hfm, hl1, hlmf, hlend, hcov, hdel⟩ := reasmV4_witness
    let s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
        (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) := { s₀ with reasm := reasmV4Obj }
    obtain ⟨s', _, _, _, hrun, _, _, _⟩ :=
      claim testMem
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        ⟨false, rfl, nofun⟩ testMem_slice_lawful testMem_slice_lawful
        hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 s₀ hstart
        s rfl 0#u64 0#usize reasmV4Slots reasmV4Mem
        [reasmV4Frag1Dg, reasmV4Frag2Dg] reasmV4Frag1Dg reasmV4Frag2Dg (RfcFormIpReading.ipWire reasmV4Frag1HdrU8)
        hdm hmod hhold hat hss hbs hcnt hblen hvl
        hv4 htot htle h20 h60 hfit hhdr hihl hecn hnmix hval hsame
        hf1 hf0 hfm hl1 hlmf hlend hcov hdel
    dsimp only at hrun; rw [Result.ok.injEq, Prod.mk.injEq] at hrun; cases hrun.1)
  (pin := 11641844181164321823)

private def reasmV6PerFragU8 : List U8 :=
  [0x60#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x2c#u8, 0x40#u8,
   0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8,
   0x20#u8, 0x01#u8, 0x0d#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

private def reasmV6Frag1 : FictionetSpec.Ip.Ipv6Fragment :=
  { arrival := 0
    src := (42540766411282592856903984951653826562#u128).bv
    dst := (42540766411282592856903984951653826561#u128).bv
    ident := 1#32
    perFragment := RfcFormIpReading.ipWire reasmV6PerFragU8
    nhField := 6
    nextHeader := 17
    offset := 0
    more := true
    data := RfcFormIpReading.ipWire reasmUdpFrag1Pay }

private def reasmV6Frag2 : FictionetSpec.Ip.Ipv6Fragment :=
  { arrival := 0
    src := (42540766411282592856903984951653826562#u128).bv
    dst := (42540766411282592856903984951653826561#u128).bv
    ident := 1#32
    perFragment := RfcFormIpReading.ipWire reasmV6PerFragU8
    nhField := 6
    nextHeader := 17
    offset := 1
    more := false
    data := RfcFormIpReading.ipWire reasmUdpFrag2Pay }

private def reasmV6Slot0 : reasm.Slot :=
  { phase := .Gathering
    key := { source := 42540766411282592856903984951653826562#u128,
             destination := 42540766411282592856903984951653826561#u128,
             id := 1#u32, version := .V6, protocol := 0#u8 }
    deadline := 60000#u64
    first := 0#u64
    timeout_ms := 60000#u64
    head := 40#usize
    zero := 8#usize
    total := 16#usize
    reach := 16#usize
    ecn := 1#u8
    cast := .Unicast
    next := 17#u8
    field := 6#usize
    turn := 0#usize
    zero_quote := Array.make 8#usize reasmUdpFrag1Pay (by decide) }

private def reasmV6Slots : Slice reasm.Slot := slOf [reasmV6Slot0] (by decide)

private def reasmV6Mem : Slice U8 :=
  slOf (List.replicate 88 0#u8 ++ reasmV6PerFragU8 ++ reasmUdpFrag1Pay ++ reasmUdpFrag2Pay ++ [1#u8, 1#u8])
    (by simp [reasmV6PerFragU8, reasmUdpFrag1Pay, reasmUdpFrag2Pay])

private theorem reasmV6Mem_head :
    reasmV6Mem.val.slice 88 128 = reasmV6PerFragU8 := by
  have h1 : reasmV6Mem.val = List.replicate 88 0#u8 ++
      (reasmV6PerFragU8 ++ (reasmUdpFrag1Pay ++ reasmUdpFrag2Pay ++ [1#u8, 1#u8])) := by
    simp [reasmV6Mem, slOf, Slice.from_val, List.append_assoc]
  have hlen : (List.replicate 88 (0#u8)).length = 88 := List.length_replicate
  rw [h1, List.slice, List.drop_left' hlen, show 128 - 88 = 40 from rfl,
      List.take_append_of_le_length (by simp [reasmV6PerFragU8]),
      List.take_of_length_le (by simp [reasmV6PerFragU8])]

private theorem reasmV6Mem_data :
    reasmV6Mem.val.slice 128 144 = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay := by
  have h1 : reasmV6Mem.val = (List.replicate 88 0#u8 ++ reasmV6PerFragU8) ++
      ((reasmUdpFrag1Pay ++ reasmUdpFrag2Pay) ++ [1#u8, 1#u8]) := by
    simp [reasmV6Mem, slOf, Slice.from_val, List.append_assoc]
  have hlen : (List.replicate 88 (0#u8) ++ reasmV6PerFragU8).length = 128 := by
    simp [reasmV6PerFragU8]
  rw [h1, List.slice, List.drop_left' hlen, show 144 - 128 = 16 from rfl,
      List.take_append_of_le_length (by simp [reasmUdpFrag1Pay, reasmUdpFrag2Pay]),
      List.take_of_length_le (by simp [reasmUdpFrag1Pay, reasmUdpFrag2Pay])]

private def reasmV6Obj :
    reasm.Reassembly Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
      (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) :=
  { memory := reasmV6Mem, slots := reasmV6Slots, count := 1#usize,
    data_max := 16#usize, holding := 1#usize, earliest := 60000#u64 }

private theorem reasmV6_witness :
    ∃ (s₀ : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
        (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6)),
      Ip.build testMem hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 = ok (some s₀) ∧
      let s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
          (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) := { s₀ with reasm := reasmV6Obj }
      s.reasm.data_max.val ≤ U16.max + 1 ∧
      s.reasm.data_max.val % 8 = 0 ∧
      s.reasm.holding = s.reasm.count ∧
      (0#usize).val < s.reasm.count.val ∧
      testMem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok reasmV6Slots ∧
      testMem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok reasmV6Mem ∧
      s.reasm.count.val ≤ reasmV6Slots.length ∧
      s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ reasmV6Mem.length ∧
      ∃ (hvl : (0#usize).val < reasmV6Slots.val.length),
        (reasmV6Slots.val[(0#usize).val]'hvl).phase = .Gathering ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).key.version = .V6 ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).total ≠ reasm.UNKNOWN ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).head.val ≤ 128 ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).total.val ≤ s.reasm.data_max.val ∧
        40 ≤ reasmV6Frag1.perFragment.length ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).head.val = reasmV6Frag1.perFragment.length ∧
        (let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
         RfcFormIpReading.ipWire (reasmV6Mem.val.slice (off + 128 - (reasmV6Slots.val[(0#usize).val]'hvl).head.val) (off + 128)) =
           reasmV6Frag1.perFragment) ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).field.val = reasmV6Frag1.nhField ∧
        (reasmV6Frag1.nhField = 6 ∨ (40 ≤ reasmV6Frag1.nhField ∧ reasmV6Frag1.nhField < reasmV6Frag1.perFragment.length)) ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).next.val = reasmV6Frag1.nextHeader ∧
        reasmV6Frag1.perFragment.length - 40 + reasmV6Frag2.stop ≤ U16.max ∧
        (reasmV6Slots.val[(0#usize).val]'hvl).ecn.val =
          (([reasmV6Frag1, reasmV6Frag2]).map (fun f => FictionetSpec.Ip.v6TrafficClass f.perFragment % 4)).foldl
            (fun acc x => acc ||| 2 ^ x) 0 ∧
        ¬ (0 ∈ ([reasmV6Frag1, reasmV6Frag2]).map (fun f => FictionetSpec.Ip.v6TrafficClass f.perFragment % 4) ∧
          3 ∈ ([reasmV6Frag1, reasmV6Frag2]).map (fun f => FictionetSpec.Ip.v6TrafficClass f.perFragment % 4)) ∧
        reasmV6Frag1 ∈ [reasmV6Frag1, reasmV6Frag2] ∧ reasmV6Frag1.offset = 0 ∧
        reasmV6Frag2 ∈ [reasmV6Frag1, reasmV6Frag2] ∧ reasmV6Frag2.more = false ∧
        reasmV6Frag2.stop = (reasmV6Slots.val[(0#usize).val]'hvl).total.val ∧
        (∀ a ∈ [reasmV6Frag1, reasmV6Frag2], ∀ b ∈ [reasmV6Frag1, reasmV6Frag2],
          FictionetSpec.Ip.SameIpv6Packet a b) ∧
        (∀ (i j : Nat) (a b : FictionetSpec.Ip.Ipv6Fragment), i ≠ j →
          ([reasmV6Frag1, reasmV6Frag2])[i]? = some a → ([reasmV6Frag1, reasmV6Frag2])[j]? = some b →
          ¬ FictionetSpec.Ip.Ipv6Overlap false a b) ∧
        (∀ f ∈ [reasmV6Frag1, reasmV6Frag2], f.stop ≤ reasmV6Frag2.stop) ∧
        (∀ f ∈ [reasmV6Frag1, reasmV6Frag2], f.more = false → f.stop = reasmV6Frag2.stop) ∧
        (∀ k < reasmV6Frag2.stop, ∃ f ∈ [reasmV6Frag1, reasmV6Frag2], f.start ≤ k ∧ k < f.stop) ∧
        (∀ a ∈ [reasmV6Frag1, reasmV6Frag2], ∀ b ∈ [reasmV6Frag1, reasmV6Frag2], b.arrival ≤ a.arrival + 60) ∧
        (∀ f ∈ [reasmV6Frag1, reasmV6Frag2],
          let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
          FictionetSpec.Ip.slice (RfcFormIpReading.ipWire (reasmV6Mem.val.slice (off + 128)
            (off + 128 + (reasmV6Slots.val[(0#usize).val]'hvl).total.val))) f.start f.data.length = f.data) ∧
        (∀ code < 4,
          let off := (0#usize).val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
          let host := RfcFormIpReading.ipHostOf hostCfg.gateway4 hostCfg.gateway6 hostCfg.hop_limit hostCfg.mtu
            hostCfg.reassembly_timeout_ms hostCfg.loopback
            (hostAddrs4.val.map fun e => (e.address, e.«prefix»))
            (hostAddrs6.val.map fun e => (e.address, e.«prefix»))
            emptyG4.val emptyG6.val
          let plOrig := reasmV6Frag1.perFragment.length - 40 + reasmV6Frag2.stop
          let base := FictionetSpec.Ip.overwrite
            (FictionetSpec.Ip.overwrite reasmV6Frag1.perFragment reasmV6Frag1.nhField
              [UInt8.ofNat reasmV6Frag1.nextHeader]) 4 (FictionetSpec.Ip.natBytes 2 plOrig)
          let hdr := FictionetSpec.Ip.overwrite base 1
            [UInt8.ofNat (FictionetSpec.Ip.byteAt base 1 / 64 * 64 + code * 16 + FictionetSpec.Ip.byteAt base 1 % 16)]
          let full := hdr ++ RfcFormIpReading.ipWire (reasmV6Mem.val.slice (off + 128)
            (off + 128 + (reasmV6Slots.val[(0#usize).val]'hvl).total.val))
          ∃ pr pos, FictionetSpec.Ip.Host.Accepted6 host full pr pos ∧
            pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ host.upper6 pr = true) := by
  obtain ⟨s₀, hs₀⟩ := ip_starts_net_default
  refine ⟨s₀, hs₀, ?_⟩
  dsimp only
  refine ⟨by simp [U16.max, U16.numBits]; decide, by decide, rfl, by decide, rfl, rfl,
    by decide, by simp [reasmV6Obj, reasmV6Mem, slOf, Slice.length, Slice.from_val,
      reasmV6PerFragU8, reasmUdpFrag1Pay, reasmUdpFrag2Pay],
    by decide, rfl, rfl, usize16_ne_unknown, by decide, by decide, by decide, by decide, ?_,
    by decide, Or.inl rfl, by decide, by simp [U16.max, U16.numBits]; decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change RfcFormIpReading.ipWire (reasmV6Mem.val.slice 88 128) = _
    rw [reasmV6Mem_head]; rfl
  · intro a ha b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      (unfold FictionetSpec.Ip.SameIpv6Packet; decide)
  · intro i j a b hne hi hj
    match i, j with
    | 0, 1 => simp at hi hj; subst hi; subst hj; unfold FictionetSpec.Ip.Ipv6Overlap; decide
    | 1, 0 => simp at hi hj; subst hi; subst hj; unfold FictionetSpec.Ip.Ipv6Overlap; decide
    | 0, 0 | 1, 1 => exact absurd rfl hne
    | _ + 2, _ => simp at hi
    | _, _ + 2 => simp at hj
  · intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  · intro f hf hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> [cases hm; rfl]
  · intro k hk
    change k < 16 at hk
    by_cases hlt8 : k < 8
    · exact ⟨reasmV6Frag1, by decide, by change 0 ≤ k; omega, by change k < 8; omega⟩
    · exact ⟨reasmV6Frag2, by decide, by change 8 ≤ k; omega, by change k < 16; omega⟩
  · intro a ha b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · intro f hf
    have hdata : reasmV6Mem.val.slice ((0#usize).val * (128 + reasmV6Obj.data_max.val + reasmV6Obj.data_max.val / 8) + 128)
        ((0#usize).val * (128 + reasmV6Obj.data_max.val + reasmV6Obj.data_max.val / 8) + 128 +
          (reasmV6Slots.val[(0#usize).val]'(by decide)).total.val) = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay :=
      reasmV6Mem_data
    rw [hdata]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  · intro code hcode
    have hdata : reasmV6Mem.val.slice ((0#usize).val * (128 + reasmV6Obj.data_max.val + reasmV6Obj.data_max.val / 8) + 128)
        ((0#usize).val * (128 + reasmV6Obj.data_max.val + reasmV6Obj.data_max.val / 8) + 128 +
          (reasmV6Slots.val[(0#usize).val]'(by decide)).total.val) = reasmUdpFrag1Pay ++ reasmUdpFrag2Pay :=
      reasmV6Mem_data
    rw [hdata]
    have hc : code = 0 ∨ code = 1 ∨ code = 2 ∨ code = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;>
      exact ⟨17, 40, ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩,
        by decide, by decide, by decide, by decide⟩

#rfc_acceptance IpLayerTop.reasm6_delivers_rfc
  (witness := by
    obtain ⟨s₀, hstart, hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      _, hv6, htot, hhd, htle, h40, hhead, hhdr, hfld, hfpos, hnxt, hpl, hecn, hnmix,
      hf1, hf0, hl1, hlm, hls, hsame, hnoov, hle, hleq, hcov, hwin, hbm, hdel⟩ := reasmV6_witness
    exact ⟨Unit, Slice Cidr4, Slice Cidr6, Slice routes.Route4, Slice routes.Route6,
      Slice reasm.Slot, Slice U8, Slice icmp.Message, Slice U8, Slice PathMtu4, Slice Pmtu6,
      testMem,
      testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
      testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful, testMem_slice_lawful,
      ⟨false, rfl, nofun⟩, testMem_slice_lawful, testMem_slice_lawful,
      hostCfg, hostLimits, hostArenas, hostAddrs4, hostAddrs6, emptyG4, emptyG6, s₀, hstart,
      { s₀ with reasm := reasmV6Obj }, 0#u64, 0#usize, reasmV6Slots, reasmV6Mem,
      [reasmV6Frag1, reasmV6Frag2], reasmV6Frag1, reasmV6Frag2,
      hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl, hv6, htot, hhd, htle, h40, hhead, hhdr,
      hfld, hfpos, hnxt, hpl, hecn, hnmix, hf1, hf0, hl1, hlm, hls, hsame, hnoov, hle, hleq, hcov,
      hwin, hbm, hdel, trivial⟩)
  (mutant v6.reassembled := fun _ s _ _ => ok ((.Done, none), s))
  (refutes := fun claim => by
    obtain ⟨s₀, hstart, hdm, hmod, hhold, hat, hss, hbs, hcnt, hblen, hvl,
      _, hv6, htot, hhd, htle, h40, hhead, hhdr, hfld, hfpos, hnxt, hpl, hecn, hnmix,
      hf1, hf0, hl1, hlm, hls, hsame, hnoov, hle, hleq, hcov, hwin, hbm, hdel⟩ := reasmV6_witness
    let s : Ip Unit (Slice Cidr4) (Slice Cidr6) (Slice routes.Route4) (Slice routes.Route6)
        (Slice reasm.Slot) (Slice U8) (Slice icmp.Message) (Slice U8) (Slice PathMtu4) (Slice Pmtu6) := { s₀ with reasm := reasmV6Obj }
    obtain ⟨s', _, _, hrun, _, _⟩ :=
      claim testMem
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful testMem_slice_lawful
        ⟨false, rfl, nofun⟩ testMem_slice_lawful testMem_slice_lawful
        hostCfg hostLimits hostArenas hostAddrs4 hostAddrs6 emptyG4 emptyG6 s₀ hstart
        s 0#u64 0#usize reasmV6Slots reasmV6Mem
        [reasmV6Frag1, reasmV6Frag2] reasmV6Frag1 reasmV6Frag2
        hdm hmod hhold hat hss hbs hcnt hblen hvl hv6 htot hhd htle h40 hhead hhdr hfld hfpos hnxt hpl hecn hnmix
        hf1 hf0 hl1 hlm hls hsame hnoov hle hleq hcov hwin hbm hdel
    dsimp only at hrun; rw [Result.ok.injEq, Prod.mk.injEq] at hrun; cases hrun.1)
  (pin := 15667793829714277533)


end IpLayerAcceptance
