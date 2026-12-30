import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangePoll1
import IpLayer.Lemmas.V4.Base.Taken

/-! # Borrowed bare-IP loopback IPv4 ingress primitives

Proves `v4.taken_ingress`, `v4.Host.addressed4`, and `Ip.arrive` for the
20-byte-header unfragmented loopback UDP packet (`192.0.2.1 -> 192.0.2.1`)
emitted by Poll 1. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

/-- From `Ipv4Encodes` on a 20-byte-header unfragmented loopback UDP packet,
derive `WellFormed4`, `Clean4`, no source route, and `v4.taken_ingress = ok (some h)`. -/
theorem borrow_v4_taken_ingress_loopback (pkt : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val))
    (hIhl : d.header.ihl.toNat = 5)
    (hTot : d.header.totalLength.toNat = pkt.length)
    (hMf : d.header.mf = false)
    (hFrag : d.header.fragmentOffset.toNat = 0)
    (hProto : d.header.protocol.toNat = 17)
    (hSrc : d.header.src.toNat = bareIpLoopbackCidr.address.val)
    (hDst : d.header.dst.toNat = bareIpLoopbackCidr.address.val) :
    ∃ h : fictionet_proto_ip.ipv4.Header,
      fictionet_layer_ip.v4.taken_ingress pkt = ok (some h) ∧
      h.header_len = 20#usize ∧ h.total_len = pkt.len ∧
      h.more_fragments = false ∧ h.fragment_offset = 0#u16 ∧
      h.protocol = 17#u8 ∧ h.source = bareIpLoopbackCidr.address ∧
      h.destination = bareIpLoopbackCidr.address ∧
      FictionetSpec.Ip.byteAt (wire pkt.val) 0 / 16 = 4 := by
  have hf := hEnc.fields
  set b := wire pkt.val
  have hbLen : b.length = pkt.length := by simp [b, Slice.length]
  have hNotTrunc := hf.valid .truncated
  have hNotVer := hf.valid .badVersion
  have hNotIhl := hf.valid .badIhl
  have hNotCk := hf.valid .badChecksum
  have hNotTot := hf.valid .badTotalLength
  simp only [FictionetSpec.Ip.Ipv4HasError] at hNotTrunc hNotVer hNotIhl hNotCk hNotTot
  have hGe20 : 20 ≤ b.length := by
    by_contra hlt; exact hNotTrunc (Or.inl (by omega))
  have hVer4 : FictionetSpec.Ip.byteAt b 0 / 16 = 4 := by
    by_contra hne; exact hNotVer ⟨by omega, hne⟩
  have hIhlGe5 : 5 ≤ FictionetSpec.Ip.v4Ihl b := by
    by_contra hlt; exact hNotIhl ⟨by omega, by omega⟩
  have hIhlLt16 : FictionetSpec.Ip.v4Ihl b < 16 := by
    unfold FictionetSpec.Ip.v4Ihl; exact Nat.mod_lt _ (by decide)
  have hTotLe : FictionetSpec.Ip.v4TotalLength b ≤ b.length := by rw [hf.length_eq]
  have hHlLeB : FictionetSpec.Ip.v4HeaderLen b ≤ b.length := by
    by_contra hlt; exact hNotTrunc (Or.inr (Or.inl ⟨hIhlGe5, by omega⟩))
  have hCkOk : FictionetSpec.Ip.ChecksumVerifies (FictionetSpec.Ip.Host.header4 b) := by
    by_contra hbad; exact hNotCk ⟨hGe20, hIhlGe5, hHlLeB, hbad⟩
  have hTrusted : FictionetSpec.Ip.V4HeaderTrusted b :=
    ⟨hGe20, hVer4, hIhlGe5, hHlLeB, hCkOk⟩
  have hHlLeTot : FictionetSpec.Ip.v4HeaderLen b ≤ FictionetSpec.Ip.v4TotalLength b := by
    by_contra hlt; exact hNotTot ⟨hTrusted, by omega⟩
  have hWf : FictionetSpec.Ip.Host.WellFormed4 b :=
    ⟨hGe20, hVer4, hIhlGe5, hHlLeTot, hTotLe, hCkOk⟩
  have hMean := hf.meaning
  unfold FictionetSpec.Ip.ipv4Meaning at hMean
  simp only at hMean
  split at hMean
  · rename_i hCond
    split at hMean
    · rename_i opts hOpts
      have hdEq := Option.some.inj hMean
      subst hdEq
      have hV4Ihl5 : FictionetSpec.Ip.v4Ihl b = 5 := by
        simpa [Nat.mod_eq_of_lt hIhlLt16] using hIhl
      have hHl20 : FictionetSpec.Ip.v4HeaderLen b = 20 := by
        unfold FictionetSpec.Ip.v4HeaderLen; omega
      have hClean : FictionetSpec.Ip.Host.Clean4 b := by
        rw [IpLayerV4.options_fault_none_iff, hHl20]
        simp [FictionetSpec.Ip.slice, FictionetSpec.Ip.frameIpv4Options]
      have hNoSr : (FictionetSpec.Ip.Host.options4 b).any FictionetSpec.Ip.Host.sourceRoute = false := by
        unfold FictionetSpec.Ip.Host.options4 FictionetSpec.Ip.Host.header4
        rw [hV4Ihl5]
        have hDrop : (b.take (5 * 4)).drop 20 = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; omega
        rw [hDrop]; rfl
      obtain ⟨res, hRun, hSpec⟩ := Library.ok_of_spec (IpLayerV4.taken_ingress_spec pkt)
      cases res with
      | none => exact (hSpec ⟨hWf, hClean, hNoSr⟩).elim
      | some h =>
        obtain ⟨hPost, _⟩ := hSpec
        have hTotB : FictionetSpec.Ip.v4TotalLength b = pkt.length := by
          rw [← hf.length_eq, hbLen]
        have hFragLt : FictionetSpec.Ip.v4FragmentOffset b < 8192 := by
          unfold FictionetSpec.Ip.v4FragmentOffset; exact Nat.mod_lt _ (by decide)
        have hProtoLt : FictionetSpec.Ip.v4Protocol b < 256 := by
          unfold FictionetSpec.Ip.v4Protocol FictionetSpec.Ip.byteAt
          cases h9 : b[9]? with
          | none => decide
          | some x => exact x.toBitVec.isLt
        have hB (k : Nat) : FictionetSpec.Ip.byteAt b k < 256 := by
          unfold FictionetSpec.Ip.byteAt
          cases b[k]? with
          | none => decide
          | some x => exact x.toBitVec.isLt
        have hBe4 (i : Nat) : FictionetSpec.Ip.be32 b i < 4294967296 := by
          simp only [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat,
            List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have := hB (i + 0); have := hB (i + 1); have := hB (i + 2); have := hB (i + 3); omega
        have hSrcLt : FictionetSpec.Ip.v4Src b < 4294967296 := hBe4 12
        have hDstLt : FictionetSpec.Ip.v4Dst b < 4294967296 := hBe4 16
        have hbEq : IpLayerWire.wire pkt.val = b := rfl
        refine ⟨h, hRun,
          UScalar.eq_of_val_eq (by rw [hPost.header_len_eq, hbEq, hHl20]; rfl),
          UScalar.eq_of_val_eq (by rw [hPost.total_len_eq, hbEq, hTotB]; simp [Slice.len]),
          by rw [hPost.more_fragments_eq, hbEq]; exact hMf,
          UScalar.eq_of_val_eq (by
            rw [hPost.fragment_offset_eq, hbEq]
            simpa [Nat.mod_eq_of_lt hFragLt] using hFrag),
          UScalar.eq_of_val_eq (by
            rw [hPost.protocol_eq, hbEq]
            simpa [Nat.mod_eq_of_lt hProtoLt] using hProto),
          UScalar.eq_of_val_eq (by
            rw [hPost.source_eq, hbEq]
            simpa [Nat.mod_eq_of_lt hSrcLt] using hSrc),
          UScalar.eq_of_val_eq (by
            rw [hPost.destination_eq, hbEq]
            simpa [Nat.mod_eq_of_lt hDstLt] using hDst),
          hVer4⟩
    · cases hMean
  · cases hMean

/-- `v4.Host.addressed4` classifies `192.0.2.1 -> 192.0.2.1` on the loopback host as `.Ours`. -/
theorem borrow_v4_addressed4_loopback {im : IpMemory} (host : StackHost im)
    (hLoop : host.config.loopback = true)
    (hLen : host.v4_len = 1#usize) (hHead : host.v4.val[0]? = some bareIpLoopbackCidr) :
    fictionet_layer_ip.v4.Host.addressed4 (ipMem im) host
      bareIpLoopbackCidr.address bareIpLoopbackCidr.address .Unicast =
    ok .Ours := by
  have hSr28 : bareIpLoopbackCidr.address >>> 28#i32 = ok 12#u32 := by
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 28#i32) (by decide) (by decide))
    have hEq : v = 12#u32 := UScalar.eq_of_val_eq (by rw [hvv]; decide)
    rwa [hEq] at hv
  have hSr24 : bareIpLoopbackCidr.address >>> 24#i32 = ok 192#u32 := by
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 24#i32) (by decide) (by decide))
    have hEq : v = 192#u32 := UScalar.eq_of_val_eq (by rw [hvv]; decide)
    rwa [hEq] at hv
  have hIdx : Slice.index_usize host.v4.to_slice 0#usize = ok bareIpLoopbackCidr := by
    obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec
      (Slice.index_usize_spec host.v4.to_slice 0#usize (by simp [Slice.length, Array.val_to_slice]))
    have hEq : x = bareIpLoopbackCidr := by
      have h0 : host.v4.val[0]? = some host.v4.val[0] := List.getElem?_eq_getElem (by simp)
      rw [hHead] at h0
      exact hxv.trans (by simpa [Array.val_to_slice] using (Option.some.inj h0).symm)
    rwa [hEq] at hx
  have hAllow : fictionet_layer_ip.v4.source_allowed_by_prefix4 bareIpLoopbackCidr
      bareIpLoopbackCidr.address host.config.loopback = ok true := by
    obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec
      (IpLayerV4.source_allowed_by_prefix4_spec bareIpLoopbackCidr bareIpLoopbackCidr.address
        host.config.loopback)
    have hNotRej : ¬ IpLayerV4.PrefixRejects4 host.config.loopback bareIpLoopbackCidr.address
        bareIpLoopbackCidr := by
      unfold IpLayerV4.PrefixRejects4
      rw [hLoop]; rintro (⟨hlt, _⟩ | ⟨hF, _⟩)
      · exact (by decide : ¬ (32#u8 : U8).val < 31) hlt
      · cases hF
    rw [ite_eq_right hNotRej] at hbv
    rwa [hbv] at hb
  have hClass : fictionet_layer_ip.v4.classify4 .Not bareIpLoopbackCidr
      bareIpLoopbackCidr.address = ok .Ours := by
    obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec
      (IpLayerV4.classify4_spec .Not bareIpLoopbackCidr bareIpLoopbackCidr.address)
    have hEq : c = .Ours := by simpa [IpLayerV4.classify4F] using hcv
    rwa [hEq] at hc
  unfold fictionet_layer_ip.v4.Host.addressed4 fictionet_layer_ip.v4.Host.addressed4_from
  apply thenOk hSr28
  apply thenOk hSr24
  apply thenOk hSr24
  have hNotBad : ¬ (((decide ((12#u32 : U32) = 14#u32) ||
      decide (bareIpLoopbackCidr.address = core.num.U32.MAX)) || decide ((192#u32 : U32) = 127#u32)) ||
      decide ((192#u32 : U32) = 127#u32)) = true := by decide
  rw [ite_eq_right hNotBad]
  apply thenOk (a := fictionet_layer_ip.v4.Cast4.Not) (by
    rw [ite_eq_right (by decide : ¬ (decide (bareIpLoopbackCidr.address = core.num.U32.MAX) ||
        decide (bareIpLoopbackCidr.address = 0#u32)) = true),
      ite_eq_right (by decide : ¬ bareIpLoopbackCidr.address = 3758096385#u32)])
  apply thenOk (a := host.v4.to_slice) rfl
  rw [hLen, fictionet_layer_ip.v4.Host.addressed4_from_loop]
  rw [ite_eq_left (by decide : (0#usize : Usize) < 1#usize)]
  apply thenOk hIdx
  apply thenOk hAllow
  rw [ite_eq_left rfl]
  apply thenOk hClass
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  rw [fictionet_layer_ip.v4.Host.addressed4_from_loop]
  rw [ite_eq_right (by decide : ¬ (1#usize : Usize) < 1#usize)]
  rw [Std.bind_ok, ite_eq_left rfl, Std.bind_ok, ite_eq_right (by decide)]

/-- Exact `Ip.arrive` on the emitted loopback IPv4+UDP frame, producing an upward
`.Transport 17 dg` without changing `ip`. -/
theorem borrow_ip_arrive_loopback {im : IpMemory} (ip : StackEffect.StackIp im) (now : U64)
    (pkt : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram)
    (hLoop : ip.host.config.loopback = true)
    (hLen : ip.host.v4_len = 1#usize) (hHead : ip.host.v4.val[0]? = some bareIpLoopbackCidr)
    (hR4 : ip.host.routes4_len = 0#usize)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wire pkt.val))
    (hIhl : d.header.ihl.toNat = 5)
    (hTot : d.header.totalLength.toNat = pkt.length)
    (hMf : d.header.mf = false)
    (hFrag : d.header.fragmentOffset.toNat = 0)
    (hProto : d.header.protocol.toNat = 17)
    (hSrc : d.header.src.toNat = bareIpLoopbackCidr.address.val)
    (hDst : d.header.dst.toNat = bareIpLoopbackCidr.address.val) :
    ∃ dg : fictionet_interface_datagrams.Datagram (Slice U8),
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        (ipMem im) ip now (.Packet (.Ipv4 pkt .Unicast)) =
        ok (.Up (.Upward (.Transport PROTOCOL dg)), ip) ∧
      dg.packet = pkt ∧
      dg.endpoints = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address ∧
      dg.source_class = .Unicast ∧
      dg.start = 20#u32 ∧
      dg.end = UScalar.cast .U32 pkt.len ∧
      dg.specific = .Destination ∧
      dg.from_outside = true := by
  obtain ⟨h, hTaken, hHL, hTL, hMF, hFO, hPr, hS, hD, _⟩ :=
    borrow_v4_taken_ingress_loopback pkt d hEnc hIhl hTot hMf hFrag hProto hSrc hDst
  have hAddr : fictionet_layer_ip.v4.Host.addressed4 (ipMem im) ip.host
      h.source h.destination .Unicast = ok .Ours := by
    rw [hS, hD]; exact borrow_v4_addressed4_loopback ip.host hLoop hLen hHead
  have hNotFrag : fictionet_layer_ip.v4.is_fragment h = ok false := by
    unfold fictionet_layer_ip.v4.is_fragment; rw [hMF, hFO]; rfl
  obtain ⟨sPkt, hIdxTo, hSPktVal, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := pkt.len } : core.ops.range.RangeTo Usize) pkt
      (by simp [Slice.len]))
  have hSPktEq : sPkt = pkt := by
    apply Slice.ext
    rw [hSPktVal, List.slice, Nat.sub_zero, List.drop_zero]
    exact List.take_of_length_le (by simp [Slice.len])
  rw [hSPktEq] at hIdxTo
  have hSr24 : bareIpLoopbackCidr.address >>> 24#i32 = ok 192#u32 := by
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 24#i32) (by decide) (by decide))
    have hEq : v = 192#u32 := UScalar.eq_of_val_eq (by rw [hvv]; decide)
    rwa [hEq] at hv
  let dg : fictionet_interface_datagrams.Datagram (Slice U8) :=
    { packet := pkt,
      endpoints := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
      traffic_class := h.tos,
      delivery := .Unicast,
      source_class := .Unicast,
      start := 20#u32,
      «end» := UScalar.cast .U32 pkt.len,
      specific := .Destination,
      link := .Unicast,
      reply_allowed := true,
      directed_broadcast := false,
      source_directed_broadcast := false,
      from_outside := true,
      source_anycast := false }
  have hDatagram : fictionet_layer_ip.v4.datagram (ipMem im) ip.host h .Ours .Unicast pkt =
      ok dg := by
    unfold fictionet_layer_ip.v4.datagram fictionet_layer_ip.v4.specific
      fictionet_layer_ip.v4.may_report4
    rw [hS, hD, hHL, hTL]
    have hCast20 : (UScalar.cast .U32 (20#usize : Usize) : U32) = 20#u32 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    apply thenOk (a := true) rfl
    apply thenOk (a := false) rfl
    apply thenOk2 (a := fictionet_layer_ip.v4.Cast4.Ours)
      (b := fictionet_interface_datagrams.DatagramDelivery.Unicast) (by rw [Std.bind_ok])
    apply thenOk hSr24
    apply thenOk (a := fictionet_interface_datagrams.DatagramSource.Unicast) (by
      rw [ite_eq_right (by decide : ¬ (192#u32 : U32) = 0#u32)])
    apply thenOk (a := 20#u32) (by simp [lift, hCast20])
    apply thenOk (a := UScalar.cast .U32 pkt.len) rfl
    apply thenOk (a := false) rfl
    apply thenOk (a := fictionet_interface_datagrams.Specific.Destination) (by
      rw [ite_eq_right (by decide), ite_eq_left rfl])
    apply thenOk (a := true) (by
      apply thenOk (a := true) rfl
      apply thenOk (a := true) rfl
      apply thenOk hSr24
      apply thenOk bare_ip_loopback_addr4_top_nibble
      exact congrArg ok (by decide))
    rfl
  have hDeliver : fictionet_layer_ip.v4.deliver (ipMem im) ip.host (Machines.callNow now) h
      { cast := .Ours, link := .Unicast } pkt =
      ok (.Up (.Upward (.Transport PROTOCOL dg)), ip.host) := by
    unfold fictionet_layer_ip.v4.deliver
    rw [hPr, hTL]
    rw [ite_eq_right (by unfold fictionet_layer_ip.v4.ICMP; decide)]
    apply thenOk hIdxTo
    apply thenOk hDatagram
    unfold PROTOCOL; rfl
  refine ⟨dg, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
  apply thenOk (Machines.call_time_eq now)
  have hNoRoutes : (ip.host.routes4_len != 0#usize) = false := by rw [hR4]; decide
  simp only [hNoRoutes, Bool.false_eq_true, ↓reduceIte, bind_ok]
  unfold fictionet_layer_ip.v4.arrive
  apply thenOk hTaken
  apply thenOk hAddr
  apply thenOk (a := false) rfl
  rw [ite_eq_right (by decide)]
  apply thenOk hNotFrag
  rw [ite_eq_right (by decide)]
  apply thenOk hDeliver
  rfl

#print axioms borrow_v4_taken_ingress_loopback
#print axioms borrow_v4_addressed4_loopback
#print axioms borrow_ip_arrive_loopback

end StackGlue.Poll
