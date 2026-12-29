import IpLayer.Top.RouteEnds
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynEgress
import IpLayer.Lemmas.V4.Base.Taken
import TcpLayer.Effect.Tcp.ArriveReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackAnswersAtOnce
import StackProofs.Lemmas.StandardMessages

/-! # Bare-IP loopback IPv4+TCP frame ingress primitive

Proves the reusable bare-IP loopback ingress chain for any 20-byte-header
unfragmented IPv4+TCP packet from `192.0.2.1` to `192.0.2.1` (`tos = 0`,
`length ≤ 1500`):
1. `v4.taken_ingress` decodes the IPv4 header cleanly (`header_len = 20`,
   `protocol = 6`, `tos = 0`, `src = dst = 192.0.2.1`, unfragmented).
2. `v4.Host.addressed4` classifies `192.0.2.1 -> 192.0.2.1` as `.Ours` using
   the loopback host flag.
3. `Stack.deliver_frame_ip` hands the TCP payload bytes `pkt.val.drop 20`
   directly to `Tcp.take_with_mtu` without mutating `ifc.stack` (preserving
   `BareIpLoopbackStackQuiet` verbatim). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages
local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk3 {α β γ δ : Type} {run : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} {target : Result δ}
    (first : run = ok (a, b, c)) (rest : f a b c = target) :
    (do let (x, y, z) ← run; f x y z) = target := by
  rw [first, Std.bind_ok]; exact rest

/-- From `Ipv4Encodes` on a 20-byte-header unfragmented loopback TCP packet
(`192.0.2.1 -> 192.0.2.1`, `tos = 0`, `protocol = 6`), derive exact
`v4.taken_ingress` fields and version nibble `4`. -/
theorem tcp_loopback_v4_taken_ingress (pkt : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wireBytes pkt.val))
    (hIhl : d.header.ihl.toNat = 5)
    (hTot : d.header.totalLength.toNat = pkt.length)
    (hTos : d.header.tos.toNat = 0)
    (hMf : d.header.mf = false)
    (hFrag : d.header.fragmentOffset.toNat = 0)
    (hProto : d.header.protocol.toNat = 6)
    (hSrc : d.header.src.toNat = bareIpLoopbackCidr.address.val)
    (hDst : d.header.dst.toNat = bareIpLoopbackCidr.address.val) :
    ∃ h : fictionet_proto_ip.ipv4.Header,
      fictionet_layer_ip.v4.taken_ingress pkt = ok (some h) ∧
      h.header_len = 20#usize ∧ h.total_len = pkt.len ∧
      h.tos = 0#u8 ∧ h.more_fragments = false ∧ h.fragment_offset = 0#u16 ∧
      h.protocol = 6#u8 ∧ h.source = bareIpLoopbackCidr.address ∧
      h.destination = bareIpLoopbackCidr.address ∧
      FictionetSpec.Ip.byteAt (wireBytes pkt.val) 0 / 16 = 4 := by
  have hf := hEnc.fields
  set b := wireBytes pkt.val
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
        have hB (k : Nat) : FictionetSpec.Ip.byteAt b k < 256 := by
          unfold FictionetSpec.Ip.byteAt
          cases b[k]? with
          | none => decide
          | some x => exact x.toBitVec.isLt
        have hBe4 (i : Nat) : FictionetSpec.Ip.be32 b i < 4294967296 := by
          simp only [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat,
            List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have := hB (i + 0); have := hB (i + 1); have := hB (i + 2); have := hB (i + 3); omega
        have hFragLt : FictionetSpec.Ip.v4FragmentOffset b < 8192 := by
          unfold FictionetSpec.Ip.v4FragmentOffset; exact Nat.mod_lt _ (by decide)
        have hTosLt : FictionetSpec.Ip.v4Tos b < 256 := hB 1
        have hProtoLt : FictionetSpec.Ip.v4Protocol b < 256 := hB 9
        have hSrcLt : FictionetSpec.Ip.v4Src b < 4294967296 := hBe4 12
        have hDstLt : FictionetSpec.Ip.v4Dst b < 4294967296 := hBe4 16
        have hbEq : IpLayerWire.wire pkt.val = b := rfl
        refine ⟨h, hRun,
          UScalar.eq_of_val_eq (by rw [hPost.header_len_eq, hbEq, hHl20]; rfl),
          UScalar.eq_of_val_eq (by rw [hPost.total_len_eq, hbEq, hTotB]; simp [Slice.len]),
          UScalar.eq_of_val_eq (by rw [hPost.tos_eq, hbEq]; simpa [Nat.mod_eq_of_lt hTosLt] using hTos),
          by rw [hPost.more_fragments_eq, hbEq]; exact hMf,
          UScalar.eq_of_val_eq (by rw [hPost.fragment_offset_eq, hbEq]; simpa [Nat.mod_eq_of_lt hFragLt] using hFrag),
          UScalar.eq_of_val_eq (by rw [hPost.protocol_eq, hbEq]; simpa [Nat.mod_eq_of_lt hProtoLt] using hProto),
          UScalar.eq_of_val_eq (by rw [hPost.source_eq, hbEq]; simpa [Nat.mod_eq_of_lt hSrcLt] using hSrc),
          UScalar.eq_of_val_eq (by rw [hPost.destination_eq, hbEq]; simpa [Nat.mod_eq_of_lt hDstLt] using hDst),
          hVer4⟩
    · cases hMean
  · cases hMean

/-- `v4.Host.addressed4` classifies `192.0.2.1 -> 192.0.2.1` on the loopback
host as `.Ours`. -/
theorem tcp_loopback_v4_addressed4 (host : StackHost R0 MB0)
    (hLoop : host.config.loopback = true)
    (hLen : host.v4_len = 1#usize) (hHead : host.v4.val[0]? = some bareIpLoopbackCidr) :
    fictionet_layer_ip.v4.Host.addressed4 (ipMem R0 MB0) host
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
  unfold fictionet_layer_ip.v4.Host.addressed4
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
  rw [hLen, fictionet_layer_ip.v4.Host.addressed4_loop]
  rw [ite_eq_left (by decide : (0#usize : Usize) < 1#usize)]
  apply thenOk hIdx
  apply thenOk hAllow
  rw [ite_eq_left rfl]
  apply thenOk hClass
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  rw [fictionet_layer_ip.v4.Host.addressed4_loop]
  rw [ite_eq_right (by decide : ¬ (1#usize : Usize) < 1#usize)]
  rw [Std.bind_ok, ite_eq_left rfl, Std.bind_ok, ite_eq_right (by decide)]

/-- Reusable bare-IP loopback `Stack.deliver_frame_ip` for any unfragmented
20-byte-header IPv4+TCP frame (`192.0.2.1 -> 192.0.2.1`, `tos = 0`,
`20 ≤ pkt.length ≤ 1500`): leaves `st` unchanged and hands `segBytes`
(`pkt.val.drop 20`) to `Tcp.take_with_mtu`. -/
theorem bare_ip_loopback_deliver_frame_ip_tcp
    (st : Stack R0 MB0) (ss : AppVecSockets) (pkt : Slice U8)
    (d : FictionetSpec.Ip.Ipv4Datagram)
    (arr : Arrived) (t' : AppVecTcpHost)
    (hQuiet : BareIpLoopbackStackQuiet st)
    (hCountNz : ss.tcp.count ≠ 0#usize)
    (hLenGe20 : 20 ≤ pkt.length) (hLenLe1500 : pkt.length ≤ 1500)
    (hEnc : FictionetSpec.Ip.Ipv4Encodes d (wireBytes pkt.val))
    (hIhl : d.header.ihl.toNat = 5)
    (hTot : d.header.totalLength.toNat = pkt.length)
    (hTos : d.header.tos.toNat = 0)
    (hMf : d.header.mf = false)
    (hFrag : d.header.fragmentOffset.toNat = 0)
    (hProto : d.header.protocol.toNat = 6)
    (hSrc : d.header.src.toNat = bareIpLoopbackCidr.address.val)
    (hDst : d.header.dst.toNat = bareIpLoopbackCidr.address.val)
    (atOnce : ∀ segBytes : Slice U8, segBytes.val = pkt.val.drop 20 → AnswersAtOnce ss.tcp.host segBytes)
    (hTake : ∀ segBytes : Slice U8,
      segBytes.val = pkt.val.drop 20 →
      Tcp.take_with_mtu vecTcpMemory ss.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) segBytes
        .Taken false 0#u64 ss.tcp.host.device_mtu = ok (arr, t')) :
    Stack.deliver_frame_ip
        (sockets.SocketSet.Insts.Fictionet_stackUpper vecTcpSocketsMemory udpSockMem)
        st ss pkt =
      ok (st, { ss with
        tcp := { ss.tcp with host := t', due_at := 0#u64, input := true, touched := true },
        arrived_changed := true }) := by
  obtain ⟨h, hTaken, hHL, hTL, hHTos, hMF, hFO, hPr, hS, hD, hVer4⟩ :=
    tcp_loopback_v4_taken_ingress pkt d hEnc hIhl hTot hTos hMf hFrag hProto hSrc hDst
  have hAddr : fictionet_layer_ip.v4.Host.addressed4 (ipMem R0 MB0) st.ip.host
      h.source h.destination .Unicast = ok .Ours := by
    rw [hS, hD]; exact tcp_loopback_v4_addressed4 st.ip.host hQuiet.ipLoopback hQuiet.ipV4Len hQuiet.ipV4Head
  have hNotFrag : fictionet_layer_ip.v4.is_fragment h = ok false := by
    unfold fictionet_layer_ip.v4.is_fragment; rw [hMF, hFO]; rfl
  obtain ⟨sPkt, hIdxTo, hSPktVal, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := pkt.len } : core.ops.range.RangeTo Usize) pkt (by simp [Slice.len]))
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
  have hSr28 : bareIpLoopbackCidr.address >>> 28#i32 = ok 12#u32 := by
    obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 28#i32) (by decide) (by decide))
    have hEq : v = 12#u32 := UScalar.eq_of_val_eq (by rw [hvv]; decide)
    rwa [hEq] at hv
  have hMayRep : fictionet_layer_ip.v4.may_report4 bareIpLoopbackCidr.address .Ours .Unicast = ok true := by
    unfold fictionet_layer_ip.v4.may_report4
    apply thenOk (a := true) rfl
    apply thenOk (a := true) rfl
    apply thenOk hSr24
    apply thenOk hSr28
    rfl
  have hSpecDest : fictionet_layer_ip.v4.specific (ipMem R0 MB0) st.ip.host true = ok .Destination := rfl
  let dg : fictionet_interface_datagrams.Datagram (Slice U8) :=
    { packet := pkt
      endpoints := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      traffic_class := 0#u8
      delivery := .Unicast
      source_class := .Unicast
      start := UScalar.cast .U32 20#usize
      «end» := UScalar.cast .U32 pkt.len
      specific := .Destination
      link := .Unicast
      reply_allowed := true
      directed_broadcast := false
      source_directed_broadcast := false
      from_outside := true
      source_anycast := false }
  have hIpArr :
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
        (ipMem R0 MB0) st.ip 0#u64 (.Packet (.Ipv4 pkt .Unicast)) =
      ok (.Up (.Upward (.Transport 6#u8 dg)), st.ip) := by
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      fictionet_core.layer.call_time fictionet_layer_ip.v4.arrive
    rw [show core.num.U64.MAX = 18446744073709551615#u64 from
      UScalar.eq_of_val_eq (by unfold core.num.U64.MAX U64.rMax; decide)]
    apply thenOk (a := 0#u64) (by rw [ite_eq_left (by decide)])
    have hR4 : (st.ip.host.routes4_len != 0#usize) = false := by rw [hQuiet.ipRoutes4Len]; decide
    simp only [hR4, Bool.false_eq_true, ↓reduceIte, bind_ok]
    apply thenOk hTaken
    apply thenOk hAddr
    apply thenOk (a := false) rfl
    rw [ite_eq_right (by decide : ¬ false = true)]
    apply thenOk hNotFrag
    rw [ite_eq_right (by decide : ¬ false = true)]
    have hDg : fictionet_layer_ip.v4.datagram (ipMem R0 MB0) st.ip.host h .Ours .Unicast pkt = ok dg := by
      unfold fictionet_layer_ip.v4.datagram
      rw [hS, hD, hHL, hTL, hHTos]
      apply thenOk (a := true) rfl
      apply thenOk (a := false) rfl
      apply thenOk2 (a := fictionet_layer_ip.v4.Cast4.Ours) (b := fictionet_interface_datagrams.DatagramDelivery.Unicast) (by simp)
      apply thenOk hSr24
      rw [ite_eq_right (by decide : ¬ (192#u32 : U32) = 0#u32)]
      apply thenOk (a := fictionet_interface_datagrams.DatagramSource.Unicast) rfl
      apply thenOk (a := UScalar.cast .U32 20#usize) rfl
      apply thenOk (a := UScalar.cast .U32 pkt.len) rfl
      apply thenOk (a := false) rfl
      rw [ite_eq_right (by decide : ¬ false = true)]
      apply thenOk hSpecDest
      apply thenOk hMayRep
      rfl
    have hDeliver : fictionet_layer_ip.v4.deliver (ipMem R0 MB0) st.ip.host 0#u64 h
        { cast := .Ours, link := .Unicast } pkt =
        ok (.Up (.Upward (.Transport 6#u8 dg)), st.ip.host) := by
      unfold fictionet_layer_ip.v4.deliver
      rw [hPr, ite_eq_right (by unfold fictionet_layer_ip.v4.ICMP; decide)]
      rw [hTL]
      apply thenOk (a := pkt) hIdxTo
      apply thenOk hDg
      rfl
    apply thenOk2 hDeliver
    rfl
  have hSegSlice : ∃ segBytes : Slice U8,
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok segBytes ∧
      segBytes.val = pkt.val.drop 20 := by
    unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
      fictionet_interface_datagrams.within
    have hC20 : UScalar.cast .Usize (UScalar.cast .U32 (20#usize : Usize)) = 20#usize :=
      UScalar.eq_of_val_eq (by
        rw [UScalar.cast_val_eq, UScalar.cast_val_eq]
        rw [Nat.mod_eq_of_lt (show (20#usize : Usize).val < 2 ^ UScalarTy.U32.numBits by decide),
          Nat.mod_eq_of_lt (20#usize : Usize).hBounds])
    have hCTot : UScalar.cast .Usize (UScalar.cast .U32 pkt.len) = pkt.len :=
      UScalar.eq_of_val_eq (by
        rw [UScalar.cast_val_eq, UScalar.cast_val_eq]
        have hP : pkt.len.val = pkt.length := Slice.len_val pkt
        have hB32 : (2 : Nat) ^ UScalarTy.U32.numBits = 4294967296 := by decide
        have hLt32 : pkt.len.val < 2 ^ UScalarTy.U32.numBits := by rw [hB32]; omega
        rw [Nat.mod_eq_of_lt hLt32, Nat.mod_eq_of_lt pkt.len.hBounds])
    simp only [dg, lift, Std.bind_ok, hC20, hCTot]
    have hNotBad : ¬ ((decide ((20#usize : Usize) > pkt.len) || decide (pkt.len > pkt.len)) = true) := by
      have hP : pkt.len.val = pkt.length := Slice.len_val pkt
      have h20 : (20#usize : Usize).val = 20 := rfl
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rintro (h1 | h2)
      · change pkt.len.val < (20#usize : Usize).val at h1; omega
      · exact lt_irrefl _ h2
    rw [ite_eq_right hNotBad]
    obtain ⟨segBytes, hIdx, hSegVal, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := 20#usize, «end» := pkt.len } pkt
        (by have hP : pkt.len.val = pkt.length := Slice.len_val pkt
            have h20 : (20#usize : Usize).val = 20 := rfl
            show (20#usize : Usize).val ≤ pkt.len.val; omega)
        (by simp))
    refine ⟨segBytes, hIdx, ?_⟩
    rw [hSegVal]
    have h20 : (20#usize : Usize).val = 20 := rfl
    have hP : pkt.len.val = pkt.length := Slice.len_val pkt
    simp [List.slice, h20, hP, Slice.length]
  obtain ⟨segBytes, hDgBytes, hSegDrop⟩ := hSegSlice
  have hTcpArr :
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple vecTcpMemory).arrive
        ss.tcp.host 0#u64 (.Upward (.Transport 6#u8 dg)) =
      ok (.Done, t') := by
    refine ((atOnce segBytes hSegDrop).arrive hDgBytes rfl 6#u8).trans ?_
    rw [TcpEffect.Tcp.arrive_ready_transport_eq]
    dsimp only [dg]
    have hGrp : destination_group (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) = ok false := by
      unfold destination_group
      apply thenOk hSr28
      rfl
    apply thenOk hGrp
    rw [ite_eq_right (by decide : ¬ false = true)]
    apply thenOk (a := fictionet_proto_tcp.segment.Network.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) rfl
    apply thenOk (a := Syns.Taken) rfl
    apply thenOk (a := 0#u8) (by simp [lift])
    apply thenOk hDgBytes
    have hTakeEq : Tcp.take_with_mtu vecTcpMemory ss.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) segBytes
        .Taken (decide ((0#u8 : U8) = 3#u8)) 0#u64 ss.tcp.host.device_mtu = ok (arr, t') := by
      rw [show decide ((0#u8 : U8) = 3#u8) = false by decide]
      exact hTake segBytes hSegDrop
    apply thenOk2 hTakeEq
    rfl
  have hUpperArr :
      (sockets.SocketSet.Insts.Fictionet_stackUpper vecTcpSocketsMemory udpSockMem).arrive
        ss 0#u64 (.Upward (.Transport 6#u8 dg)) =
      ok (none, { ss with
        tcp := { ss.tcp with host := t', due_at := 0#u64, input := true, touched := true },
        arrived_changed := true }) := by
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive vecTcpSocketsMemory udpSockMem
      ss 0#u64 (.Upward (.Transport 6#u8 dg)) = _
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive
    apply thenOk (a := 6#u8) rfl
    rw [ite_eq_left (by unfold PROTOCOL; rfl)]
    unfold sockets.tcp.TcpSockets.mark_input
    rw [Std.bind_ok]
    apply thenOk (a := ss.tcp.pending) (by rw [ite_eq_right hCountNz])
    apply thenOk2 hTcpArr
    rfl
  have hDelIp : deliver_ip_packet
      (sockets.SocketSet.Insts.Fictionet_stackUpper vecTcpSocketsMemory udpSockMem)
      st.ip ss 0#u64 (.Packet (.Ipv4 pkt .Unicast)) =
      ok (none, st.ip, { ss with
        tcp := { ss.tcp with host := t', due_at := 0#u64, input := true, touched := true },
        arrived_changed := true }) := by
    unfold deliver_ip_packet
    apply thenOk (IpLayerTop.route_ends_none _ hQuiet.ipRoutes4Len hQuiet.ipRoutes6Len _)
    apply thenOk (a := ss) rfl
    apply thenOk2 hIpArr
    apply thenOk (a := false) rfl
    apply thenOk2 hUpperArr
    apply thenOk (a := st.ip) rfl
    rw [ite_eq_right (by decide : ¬ false = true)]
  have hNotEmpty : core.slice.Slice.is_empty pkt = ok false := by
    unfold core.slice.Slice.is_empty
    have hNeNil : pkt.val ≠ [] := by
      intro hNil; have : pkt.val.length = 0 := by rw [hNil]; rfl
      have : pkt.length = pkt.val.length := rfl; omega
    simp [hNeNil]
  have hByte0 : ∃ b0 : U8, Slice.index_usize pkt 0#usize = ok b0 ∧ (b0 >>> 4#i32) = ok 4#u8 := by
    have hPktV : pkt.val.length = pkt.length := rfl
    have h0 : (0#usize : Usize).val = 0 := rfl
    obtain ⟨b0, hb0, hb0v⟩ := Library.ok_of_spec
      (Slice.index_usize_spec pkt 0#usize (by show (0#usize : Usize).val < pkt.length; omega))
    obtain ⟨nib, hNib, hNibV, _⟩ := Library.ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    have hB0At : FictionetSpec.Ip.byteAt (wireBytes pkt.val) 0 = b0.val := by
      unfold FictionetSpec.Ip.byteAt
      have h0' : pkt.val[0]? = some b0 := by
        rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hb0v.symm
      rw [List.getElem?_map, h0']; simp
    have hNib4 : nib = 4#u8 := by
      apply UScalar.eq_of_val_eq
      rw [hNibV, show (4#i32 : I32).toNat = 4 by decide, show (4#u8 : U8).val = 4 from rfl,
        Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 4 = 16 by decide, ← hB0At]
      exact hVer4
    exact ⟨b0, hb0, hNib4 ▸ hNib⟩
  obtain ⟨b0, hIdx0, hShift4⟩ := hByte0
  have hRecvLim : fictionet_layer_link.Link.impl.receive_limit
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      st.link = ok core.num.Usize.MAX := by
    unfold fictionet_layer_link.Link.impl.receive_limit; rw [hQuiet.linkReceiveLimit]
  unfold Stack.deliver_frame_ip
  apply thenOk hNotEmpty
  rw [ite_eq_right (by decide : ¬ false = true)]
  apply thenOk hRecvLim
  have hLeMax : pkt.len ≤ core.num.Usize.MAX := by
    have hMax : core.num.Usize.MAX.val = Usize.max := by
      unfold core.num.Usize.MAX; simp only [UScalar.ofNatCore_val_eq]
    change pkt.len.val ≤ core.num.Usize.MAX.val
    rw [hMax, Usize.max_def, Usize.numBits_def]
    have bound := pkt.len.hBounds
    omega
  rw [ite_eq_left hLeMax]
  apply thenOk hIdx0
  apply thenOk hShift4
  rw [ite_eq_left rfl, hQuiet.lastNow]
  apply thenOk3 hDelIp
  have hStEta : ({ st with last_now := 0#u64, ip := st.ip } : Stack R0 MB0) = st := by
    have hLN := hQuiet.lastNow; cases st; cases hLN; rfl
  let ss' : AppVecSockets :=
    { ss with
      tcp := { ss.tcp with host := t', due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  apply thenOk2 (a := st) (b := ss')
    (by change ok ({ st with last_now := 0#u64, ip := st.ip }, ss') = ok (st, ss'); rw [hStEta])
  have hSync : Stack.sync_link_due st = ok st := by
    unfold Stack.sync_link_due
    rw [hQuiet.linkDueField, hQuiet.linkArpDue, ite_eq_right (lt_irrefl _)]
    congr 1; rw [← hQuiet.linkDue]
  exact thenOk hSync rfl

#print axioms tcp_loopback_v4_taken_ingress
#print axioms tcp_loopback_v4_addressed4
#print axioms bare_ip_loopback_deliver_frame_ip_tcp

end StackGlue.Poll
