import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangePoll1
import UdpLayer.Lemmas.Rfc.Checksum
import UdpLayer.Lemmas.Queue
import Udp.Facts.ProtoSpec
import Udp.Facts.WireProofs

/-! # Borrowed bare-IP loopback UDP receive-queue delivery

Proves `Udp.take` on the 2-row borrowed UDP state: skips row 0 (`portA ≠ portB`),
matches row 1 (`portB`), and queues the exact sent octets into row 1's receive
queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation:max "wire" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev borrowUdpMem := borrowUdpMemory .Off
private abbrev BorrowRow := Socket (Slice Meta) (Slice U8)
private abbrev bMetaRead := borrowUdpMem.coreconvertAsRefSelf_MetaSliceMetaInst
private abbrev bMetaWrite := borrowUdpMem.coreconvertAsMutSelf_MetaSliceMetaInst
private abbrev bPayRead := borrowUdpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
private abbrev bPayWrite := borrowUdpMem.coreconvertAsMutSelf_PayloadSliceU8Inst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem wire_inj : Function.Injective (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) := by
  intro a b h
  apply UScalar.eq_of_val_eq
  exact congrArg UInt8.toNat h

private theorem wire_list_inj {l₁ l₂ : List U8} (h : wire l₁ = wire l₂) : l₁ = l₂ :=
  List.map_injective_iff.mpr wire_inj h

private theorem borrow_slice_lawful {T : Type} :
    UdpLayerRfc.Lawful (Slice.Insts.CoreConvertAsRefSlice T) (Slice.Insts.CoreConvertAsMutSlice T) :=
  UdpLayerRfc.Lawful.of_chain (fun s => ⟨s, id, rfl, rfl, fun _ _ => rfl⟩)

private theorem borrow_empty_rx_view :
    UdpQueue.View bMetaRead bPayRead concreteEmptyQueue []
      concreteEmptyQueue.meta concreteEmptyQueue.payload := by
  refine ⟨rfl, rfl, rfl, Nat.zero_le _, fun some_ => some_, ?_, rfl, ?_, ?_⟩
  · intro k hk; simp at hk
  · have hP : concreteEmptyQueue.payload.length = 1452 := concretePayloadSlice_length 0#u8 0#u8
    rw [hP]; scalar_tac
  · have hL : (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length = 2 := by
      simp [Slice.length, concreteMetaSlice, mkSlice_val]
    change (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length +
      (concreteMetaSlice Meta.EMPTY Meta.EMPTY).length ≤ Usize.max
    rw [hL]; scalar_tac

/-- Exact `Udp.take` on the 2-row borrowed UDP state: matches row 1 (`portB`) and
queues the exact datagram octets into row 1's receive queue. -/
theorem borrow_udp_take_row1
    (u : AppBorrowUdpState) (rowA : BorrowRow) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (pkt udpOut data : Slice U8) (portA portB : U16)
    (hRows : u.rows = mkSlice [rowA, { concreteEmptySocket with port := portB, checked4 := .Held }] (by simp))
    (hRowAPort : rowA.port = portA)
    (hPortNe : portA ≠ portB) (hPortBNz : portB ≠ 0#u16)
    (hPktLen : pkt.length = 28 + data.length)
    (hUdpOutLen : udpOut.length = 8 + data.length)
    (hDrop20 : (wire pkt.val).drop 20 = wire udpOut.val)
    (hFit : data.length ≤ 1452)
    (hDgPkt : dg.packet = pkt)
    (hDgEp : dg.endpoints = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
    (hDgSrcCls : dg.source_class = .Unicast)
    (hDgStart : dg.start = 20#u32) (hDgEnd : dg.end = UScalar.cast .U32 pkt.len)
    (hDgSpec : dg.specific = .Destination) (hDgOut : dg.from_outside = true)
    (hUdpEnc : Udp.Encodes
      { addrs := .v4 (wire borrowedBareIpLoopbackOctets.val) (wire borrowedBareIpLoopbackOctets.val)
          (by decide) (by decide) }
      ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val)) :
    ∃ (qRx1 : Queue (Slice Meta) (Slice U8)) (mRx : Meta) (metRx : Slice Meta) (payRx : Slice U8),
      let rowB1 : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held, rx := qRx1 }
      let u1 : AppBorrowUdpState := { u with rows := mkSlice [rowA, rowB1] (by simp) }
      Udp.take borrowUdpMem u dg = ok (.Done, u1) ∧
      UdpQueue.View bMetaRead bPayRead qRx1 [mRx] metRx payRx ∧
      mRx.local = .V4 borrowedBareIpLoopbackOctets ∧
      mRx.remote = .V4 borrowedBareIpLoopbackOctets ∧
      mRx.port = portA ∧
      (∃ sp ck, mRx.entry = .Datagram sp ck 0#usize) ∧
      UdpQueue.octetsOf payRx.val mRx = data.val := by
  let udpAddrs : Udp.IpAddrs :=
    .v4 (wire borrowedBareIpLoopbackOctets.val) (wire borrowedBareIpLoopbackOctets.val)
      (by decide) (by decide)
  have hToBe : core.num.U32.to_be_bytes bareIpLoopbackCidr.address = borrowedBareIpLoopbackOctets := by
    apply Std.Array.ext; rw [CodecMeaning.u32_to_be_bytes]; rfl
  have hAddrs : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg =
      ok (.V4 borrowedBareIpLoopbackOctets, .V4 borrowedBareIpLoopbackOctets) := by
    unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
      fictionet_interface_datagrams.DatagramEndpoints.addresses addresses.Address.v4
    rw [hDgEp]; simp [lift, hToBe]
  have hCastStart : (UScalar.cast .Usize (20#u32 : U32) : Usize) = 20#usize :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]; rfl)
  have hCastEnd : (UScalar.cast .Usize (UScalar.cast .U32 pkt.len : U32) : Usize) = pkt.len := by
    apply UScalar.eq_of_val_eq
    have hP : pkt.len.val = 28 + data.length := by simpa [Slice.len] using hPktLen
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac),
      Nat.mod_eq_of_lt (by scalar_tac)]
  have hPktDropRaw : pkt.val.drop 20 = udpOut.val := by
    apply wire_list_inj; exact List.map_drop.trans hDrop20
  have hDatagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok udpOut := by
    unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
      fictionet_interface_datagrams.within
    rw [hDgPkt, hDgStart, hDgEnd]
    apply thenOk (a := 20#usize) (by simp [lift, hCastStart])
    apply thenOk (a := pkt.len) (by simp [lift, hCastEnd])
    have hIn : ¬ (decide ((20#usize : Usize) > pkt.len) || decide (pkt.len > pkt.len)) = true := by
      have hP : pkt.len.val = 28 + data.length := by simpa [Slice.len] using hPktLen
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
      constructor
      · change ¬ pkt.len.val < 20; omega
      · exact lt_irrefl _
    rw [ite_eq_right hIn]
    obtain ⟨s, hS, hSVal, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        ({ start := 20#usize, «end» := pkt.len } : core.ops.range.Range Usize) pkt
        (by have : pkt.len.val = 28 + data.length := by simpa [Slice.len] using hPktLen
            scalar_tac)
        (by simp [Slice.len]))
    have hSEq : s = udpOut := by
      apply Slice.ext
      rw [hSVal, List.slice]
      have hLen : pkt.len.val = pkt.val.length := by simp [Slice.len]
      rw [hLen, ← hPktDropRaw]
      exact List.take_of_length_le (by simp [List.length_drop])
    rwa [hSEq] at hS
  -- `datagram.read udpOut = ok (.Ok d1)` via `Udp.encodes_decodes` + `UdpDatagram.read_rfc`.
  obtain ⟨x, hOutLay, hDecHdr, hDgBytes, hDgData⟩ :=
    Udp.encodes_decodes { addrs := udpAddrs } ⟨portA.val, portB.val, wire data.val⟩ (wire udpOut.val) hUdpEnc
  have hParse : Udp.parseHeader (wire udpOut.val) =
      some ⟨portA.val, portB.val, Udp.headerLen + data.length, x⟩ := by
    have hD : Udp.decodeHeader (wire udpOut.val) =
        .ok ⟨portA.val, portB.val, Udp.headerLen + data.length, x⟩ := by
      simpa using hDecHdr
    unfold Udp.decodeHeader at hD
    cases hp : Udp.parseHeader (wire udpOut.val) with
    | none => rw [hp] at hD; cases hD
    | some hdr =>
      rw [hp] at hD
      dsimp only at hD
      by_cases hlt : hdr.length < Udp.headerLen
      · rw [ite_eq_left hlt] at hD; cases hD
      · rw [ite_eq_right hlt] at hD
        rw [Except.ok.inj hD]
  have hLenOk : Udp.LengthOk (wire udpOut.val) ⟨portA.val, portB.val, Udp.headerLen + data.length, x⟩ :=
    ⟨Nat.le_add_right _ _, by simp [hUdpOutLen, Udp.headerLen]⟩
  obtain ⟨rRead, hReadOk, hReadSpec⟩ := UdpDatagram.read_rfc udpOut
  cases rRead with
  | Err e => exact (hReadSpec.1 ⟨_, hParse, hLenOk⟩).elim
  | Ok d1 =>
    obtain ⟨hD1Parse, _, hD1Octs, hD1Data⟩ := hReadSpec
    have hHdrEq : Udp.Header.mk (core.num.U16.from_be_bytes d1.header.source).val
        (core.num.U16.from_be_bytes d1.header.destination).val
        (core.num.U16.from_be_bytes d1.header.length).val
        (core.num.U16.from_be_bytes d1.header.checksum).val =
        ⟨portA.val, portB.val, Udp.headerLen + data.length, x⟩ := by
      rw [hParse] at hD1Parse; exact (Option.some.inj hD1Parse).symm
    have hOctsEq : d1.octets = udpOut := by
      apply Slice.ext; apply wire_list_inj
      exact hD1Octs.trans (by simpa [hHdrEq] using hDgBytes)
    have hSrcPort : fictionet_pz.byteorder.U16.get d1.header.source = ok portA := by
      have h1 : (core.num.U16.from_be_bytes d1.header.source).val = portA.val :=
        congrArg Udp.Header.srcPort hHdrEq
      simp [fictionet_pz.byteorder.U16.get, UScalar.eq_of_val_eq h1]
    have hDstPort : fictionet_pz.byteorder.U16.get d1.header.destination = ok portB := by
      have h1 : (core.num.U16.from_be_bytes d1.header.destination).val = portB.val :=
        congrArg Udp.Header.dstPort hHdrEq
      simp [fictionet_pz.byteorder.U16.get, UScalar.eq_of_val_eq h1]
    have hIdxOcts : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) udpOut { «end» := d1.octets.len } =
        ok udpOut := by
      rw [hOctsEq]
      obtain ⟨s, hs, hsv, _⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          ({ «end» := udpOut.len } : core.ops.range.RangeTo Usize) udpOut (by simp [Slice.len]))
      have hSEq : s = udpOut := by
        apply Slice.ext
        rw [hsv, List.slice, Nat.sub_zero, List.drop_zero]
        exact List.take_of_length_le (by simp [Slice.len])
      rwa [hSEq] at hs
    -- `checksum_ok` returns `ok true`.
    have hCkOk : checksum_ok (.V4 borrowedBareIpLoopbackOctets) (.V4 borrowedBareIpLoopbackOctets)
        udpOut = ok true := by
      obtain ⟨c, hc, hiff⟩ := UdpLayerRfc.checksum_ok_spec
        (.V4 borrowedBareIpLoopbackOctets) (.V4 borrowedBareIpLoopbackOctets) udpAddrs ⟨rfl, rfl⟩
        udpOut (by unfold Udp.headerLen; omega) _ hParse
      have hTrue : c = true := hiff.mpr (by
        obtain ⟨hs, hd, _, x', hxEq, hxRule⟩ := hUdpEnc
        have hx'16 : x' < 65536 := by
          rcases hxRule with rfl | ⟨rfl, _⟩
          · unfold Udp.transmittedChecksum Udp.computedChecksum
            split
            · decide
            · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
          · decide
        have hP2 : Udp.parseHeader (wire udpOut.val) =
            some ⟨portA.val, portB.val, Udp.headerLen + data.length, x'⟩ := by
          have h := Udp.parseHeader_headerBytes
            ⟨portA.val, portB.val, Udp.headerLen + data.length, x'⟩
            ⟨hs, hd, Nat.le_add_right _ _, by dsimp only [Udp.headerLen]; omega, hx'16⟩ (wire data.val)
          have hLay : Udp.headerBytes ⟨portA.val, portB.val, Udp.headerLen + data.length, x'⟩ ++
              wire data.val = wire udpOut.val := by
            simpa [Udp.layout, Udp.headerBytes, List.append_assoc] using hxEq.symm
          rwa [hLay] at h
        have hXEq : x' = x := congrArg Udp.Header.checksum (Option.some.inj (hP2.symm.trans hParse))
        subst hXEq
        rcases hxRule with rfl | ⟨rfl, _⟩
        · left
          refine ⟨Udp.transmittedChecksum_ne_zero _, ?_⟩
          rw [hOutLay]
          rw [Udp.computedChecksum_layout udpAddrs]
          simp only [Udp.SendCtx.checksumAddrs, Udp.routingAddrs, List.length_nil]
          rw [ite_eq_right (by decide : ¬ (0 : Nat) < 0)]
        · right; exact ⟨rfl, rfl⟩)
      rwa [hTrue] at hc
    -- `source_invalid` returns `ok false`.
    have hSrcValid : source_invalid (.V4 borrowedBareIpLoopbackOctets) dg = ok false := by
      have hG4 : group4 bareIpLoopbackCidr.address = ok false := by
        rw [UdpEffect.group4_eq]; exact congrArg ok (by unfold UdpEffect.isGroup4; decide)
      have hSr24 : bareIpLoopbackCidr.address >>> 24#i32 = ok 192#u32 := by
        obtain ⟨v, hv, hvv, _⟩ := Library.ok_of_spec
          (U32.ShiftRight_IScalar_spec (x := bareIpLoopbackCidr.address) (y := 24#i32) (by decide) (by decide))
        have hEq : v = 192#u32 := UScalar.eq_of_val_eq (by rw [hvv]; decide)
        rwa [hEq] at hv
      unfold source_invalid
      rw [hDgSrcCls, hDgOut]
      apply thenOk (a := bareIpLoopbackCidr.address) (by simp [lift, borrowedBareIpLoopbackOctets_from_be_bytes])
      apply thenOk hG4
      apply thenOk (a := false) rfl
      apply thenOk hSr24
      exact congrArg ok (by decide)
    -- `specific` returns `ok (some (.V4 borrowedBareIpLoopbackOctets))`.
    have hSpec : specific (.V4 borrowedBareIpLoopbackOctets) dg =
        ok (some (.V4 borrowedBareIpLoopbackOctets)) := by
      unfold specific; rw [hDgSpec]
      apply thenOk2 (a := fictionet_interface_datagrams.Specific.Destination) (b := true) rfl
      rw [ite_eq_left rfl]
    -- `Udp.find` skips row 0 (`portA ≠ portB`) and matches row 1 (`portB`).
    let rowB0 : BorrowRow := { concreteEmptySocket with port := portB, checked4 := .Held }
    have hFind : Udp.find borrowUdpMem u portB (some (.V4 borrowedBareIpLoopbackOctets))
        (.V4 borrowedBareIpLoopbackOctets) portA = ok (some 1#usize) := by
      unfold Udp.find
      have hCnt : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok 2#usize := by
        rw [hRows]; exact borrow_rows_count2 rowA rowB0
      have hR0 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows 0#usize = ok (some rowA) := by
        rw [hRows]; exact borrow_rows_get0 rowA rowB0
      have hR1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows 1#usize = ok (some rowB0) := by
        rw [hRows]; exact borrow_rows_get1 rowA rowB0
      apply thenOk hCnt
      rw [Udp.find_loop, ite_eq_left (by decide : (0#usize : Usize) < 2#usize)]
      apply thenOk hR0
      obtain ⟨b0, hb0, _⟩ := UdpLayerRfc.takes_spec rowA.address (some (.V4 borrowedBareIpLoopbackOctets))
      obtain ⟨b1, hb1, _⟩ := UdpLayerRfc.from_remote_spec rowA.remote (.V4 borrowedBareIpLoopbackOctets) portA
      apply thenOk hb0
      apply thenOk hb1
      have hNotRow0 : ¬ ((((decide (rowA.port = portB) && (portB != 0#u16)) && b0) && b1) = true) := by
        rw [hRowAPort]; simp [hPortNe]
      rw [ite_eq_right hNotRow0]
      apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
      rw [Udp.find_loop, ite_eq_left (by decide : (1#usize : Usize) < 2#usize)]
      apply thenOk hR1
      apply thenOk (a := true) rfl
      apply thenOk (a := true) rfl
      have hRow1Match : ((((decide (rowB0.port = portB) && (portB != 0#u16)) && true) && true) = true) := by
        simp [rowB0, hPortBNz]
      rw [ite_eq_left hRow1Match]
    -- `Udp.queue_arrival` on row 1 pushes `data` into `concreteEmptyQueue`.
    obtain ⟨opts, hOptsRun, hOptsNil⟩ :
        ∃ opts : Slice U8,
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram_options dg = ok opts ∧
          opts.val = [] := by
      obtain ⟨s, hs, hsv, _⟩ := Library.ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          ({ start := 20#usize, «end» := 20#usize } : core.ops.range.Range Usize) pkt
          (by decide) (by change 20 ≤ pkt.length; omega))
      refine ⟨s, ?_, by rw [hsv, List.slice, Nat.sub_self, List.take_zero]⟩
      unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram_options
        fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header
      rw [hDgEp, hDgPkt, hDgStart, hDgEnd]
      apply thenOk (a := false) rfl
      apply thenOk (a := 20#usize) rfl
      apply thenOk (a := 20#usize) (by simp [lift, hCastStart])
      apply thenOk (a := pkt.len) (by simp [lift, hCastEnd])
      have hIn : ¬ ((decide ((20#usize : Usize) > 20#usize) || decide ((20#usize : Usize) > pkt.len)) ||
          decide (pkt.len > pkt.len)) = true := by
        have hP : pkt.len.val = 28 + data.length := by simpa [Slice.len] using hPktLen
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
        refine ⟨⟨lt_irrefl _, by change ¬ pkt.len.val < 20; omega⟩, lt_irrefl _⟩
      rw [ite_eq_right hIn]
      obtain ⟨dLen, hSub, hSubV⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := pkt.len) (y := 20#usize)
          (by have hP : pkt.len.val = 28 + data.length := by simpa [Slice.len] using hPktLen
              change 20 ≤ pkt.len.val; omega))
      apply thenOk hSub
      apply thenOk (a := UScalar.cast .Usize core.num.U16.MAX) rfl
      have hNotOver : ¬ dLen > UScalar.cast .Usize core.num.U16.MAX := by
        change ¬ (UScalar.cast UScalarTy.Usize core.num.U16.MAX : Usize).val < dLen.val
        have hP : pkt.len.val = 28 + data.length := by simpa [Slice.len] using hPktLen
        have hLt : core.num.U16.MAX.val < 2 ^ UScalarTy.Usize.numBits := by
          have hU := usize_max_ge_u32_max
          have h16 : core.num.U16.MAX.val = 65535 := rfl
          have h32 : core.num.U32.MAX.val = 4294967295 := rfl
          omega
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hLt]
        have : core.num.U16.MAX.val = 65535 := rfl; omega
      rw [ite_eq_right hNotOver]
      exact hs
    have hOptsLen0 : opts.len = 0#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, hOptsNil])
    obtain ⟨ck, hCkRun⟩ : ∃ ck, checksummed udpOut = ok ck := by
      unfold checksummed
      obtain ⟨b6, hb6, _⟩ := Library.ok_of_spec (Slice.index_usize_spec udpOut 6#usize (by change 6 < udpOut.length; omega))
      obtain ⟨b7, hb7, _⟩ := Library.ok_of_spec (Slice.index_usize_spec udpOut 7#usize (by change 7 < udpOut.length; omega))
      rw [hb6, Std.bind_ok, hb7, Std.bind_ok]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨paySlice, hPayRun, hPayVal, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        ({ start := HEADER } : core.ops.range.RangeFrom Usize) udpOut
        (by show HEADER.val ≤ udpOut.length; have : HEADER.val = 8 := by unfold HEADER; rfl
            omega))
    have hPaySliceEq : paySlice.val = data.val := by
      apply wire_list_inj
      have h8 : HEADER.val = 8 := by unfold HEADER; rfl
      rw [hPayVal, h8, List.map_drop]
      have hTake : (wire udpOut.val).take (8 + data.length) = wire udpOut.val :=
        List.take_of_length_le (by simp [hUdpOutLen])
      simpa [Udp.datagramData, Udp.datagramBytes, Udp.headerLen, hTake] using hDgData
    let mTemplate : Meta :=
      { «local» := .V4 borrowedBareIpLoopbackOctets,
        remote := .V4 borrowedBareIpLoopbackOctets,
        port := portA, offset := 0#usize, len := 0#usize,
        entry := .Datagram (some (.V4 borrowedBareIpLoopbackOctets)) ck 0#usize, wait_v6 := .None }
    obtain ⟨pushed, qRx1, hPushOut⟩ := UdpQueue.push_view bMetaRead bMetaWrite bPayRead bPayWrite
      borrow_slice_lawful borrow_slice_lawful borrow_empty_rx_view mTemplate opts paySlice
    have hPushedTrue : pushed = true := by
      cases pushed with
      | true => rfl
      | false =>
        obtain ⟨_, hFail⟩ := hPushOut.full rfl
        rcases hFail with hNe | none_ | hLt
        · exact (hNe rfl).elim
        · exact absurd (none_ _ borrow_empty_rx_view.hmeta) (by simp [concreteEmptyQueue, concreteMetaSlice, mkSlice_val])
        · have hCap : concreteEmptyQueue.payload.length = 1452 := concretePayloadSlice_length 0#u8 0#u8
          have hOL : opts.length = 0 := by simp [Slice.length, hOptsNil]
          have hPL : paySlice.length = data.length := congrArg List.length hPaySliceEq
          omega
    obtain ⟨place, hPQ⟩ := hPushOut.queued hPushedTrue
    let mRx : Meta := { mTemplate with offset := place.offset, len := place.len }
    have hMut1 : borrowUdpMem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut u.rows 1#usize =
        ok (some rowB0, fun o => u.rows.set_opt 1#usize o) := by
      rw [hRows]
      simp only [borrowUdpMem, borrowUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row_mut,
        core.convert.AsMutMut, core.convert.AsMutMut.as_mut,
        Slice.Insts.CoreConvertAsMutSlice, Slice.Insts.CoreConvertAsMutSlice.as_mut,
        core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair,
        slice_getElem?_eq_val, mkSlice_val, concrete_usize1_val, List.getElem?_cons_succ,
        List.getElem?_cons_zero]
      rfl
    have hSet1 : u.rows.set_opt 1#usize (some { rowB0 with rx := qRx1 }) =
        mkSlice [rowA, { rowB0 with rx := qRx1 }] (by simp) := by
      rw [hRows]; exact mkSlice2_set_opt_1 rowA rowB0 { rowB0 with rx := qRx1 }
    have hQueueArr : Udp.queue_arrival borrowUdpMem u 1#usize dg udpOut
        (.V4 borrowedBareIpLoopbackOctets, .V4 borrowedBareIpLoopbackOctets) portA
        (some (.V4 borrowedBareIpLoopbackOctets)) =
        ok { u with rows := mkSlice [rowA, { rowB0 with rx := qRx1 }] (by simp) } := by
      unfold Udp.queue_arrival
      apply thenOk hOptsRun
      apply thenOk hCkRun
      apply thenOk2 hMut1
      apply thenOk hPayRun
      have hPushCall : Queue.push_parts bMetaRead bMetaWrite bPayRead bPayWrite
          rowB0.rx { mTemplate with entry := .Datagram (some (.V4 borrowedBareIpLoopbackOctets)) ck opts.len }
          opts paySlice = ok (true, qRx1) := by
        rw [hOptsLen0]; exact hPushedTrue ▸ hPushOut.call
      apply thenOk2 hPushCall
      change ok { u with rows := u.rows.set_opt 1#usize (some { rowB0 with rx := qRx1 }) } = _
      rw [hSet1]
    have hTakeOk : Udp.take borrowUdpMem u dg =
        ok (.Done, { u with rows := mkSlice [rowA, { rowB0 with rx := qRx1 }] (by simp) }) := by
      unfold Udp.take acquiring
      rw [hDgSpec]
      apply thenOk (a := false) rfl
      rw [ite_eq_right (by decide)]
      apply thenOk hAddrs
      apply thenOk hDatagram
      apply thenOk hReadOk
      apply thenOk hIdxOcts
      apply thenOk hCkOk
      rw [ite_eq_left rfl]
      apply thenOk hSrcValid
      rw [ite_eq_right (by decide)]
      apply thenOk hSrcPort
      apply thenOk hDstPort
      apply thenOk hSpec
      apply thenOk hFind
      apply thenOk hQueueArr
      rfl
    refine ⟨qRx1, mRx, place.metas, place.octets, hTakeOk,
      by simpa [mRx] using hPQ.view, rfl, rfl, rfl,
      ⟨some (.V4 borrowedBareIpLoopbackOctets), ck, rfl⟩,
      by simpa [mRx, hOptsNil, hPaySliceEq] using hPQ.reads⟩

#print axioms borrow_udp_take_row1

end StackGlue.Poll
