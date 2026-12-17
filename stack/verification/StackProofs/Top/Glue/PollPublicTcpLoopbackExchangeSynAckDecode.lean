import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynIngress
import TcpLayer.Effect.Seq.LiftSeq
import RttProofs

/-! # Bare-IP loopback TCP SYN-ACK decode, sequence lift, and row lookup helpers

Provides reusable primitives for the third poll (client SYN-ACK reception) and the fourth poll:
1. `loopback_syn_ack_decode_and_seg`: decodes the 32-byte loopback SYN-ACK
   emitted by the second poll and extracts `arrive.Seg` plus byte-13 SYN flag.
2. `loopback_lift_seq_succ`: lifts `(base32 + 1) mod 2^32` relative to
   `base = CYCLE + base32` to `base + 1`.
3. `loopback_find_for_syn_ack`: `Tcp.find_for` on the two-row loopback table
   skips server `row 0` (`SynReceived`) and selects client `row 1` (`SynSent`).
4. `loopback_rtt_default_valid`: validity of `fictionet_core.rtt.TcpConfig.DEFAULT`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private def synAckOptionList : List TcpProtoSpec.TcpOption :=
  [TcpProtoSpec.TcpOption.mss (UInt16.ofNat 1460),
   TcpProtoSpec.TcpOption.windowScale (UInt8.ofNat 0),
   TcpProtoSpec.TcpOption.sackPermitted]

private theorem loopback_syn_ack_spec_options (serverPort clientPort : U16)
    (srvIss32 cliAck32 : U32) :
    (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32).options = synAckOptionList := by
  unfold loopbackSynAckSpec loopbackSynAckOutgoing TcpSegmentRfc.segOf TcpSegmentRfc.optsOf
    synAckOptionList
  simp

/-- Equality of `U8` flag bytes from equality of their `TcpProtoSpec.Flags.ofNat` views. -/
theorem loopback_u8_eq_of_flags_ofNat_eq {a b : U8}
    (h : TcpProtoSpec.Flags.ofNat a.val = TcpProtoSpec.Flags.ofNat b.val) : a = b := by
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro k
  have h0 : a.val.testBit 0 = b.val.testBit 0 := congrArg TcpProtoSpec.Flags.fin h
  have h1 : a.val.testBit 1 = b.val.testBit 1 := congrArg TcpProtoSpec.Flags.syn h
  have h2 : a.val.testBit 2 = b.val.testBit 2 := congrArg TcpProtoSpec.Flags.rst h
  have h3 : a.val.testBit 3 = b.val.testBit 3 := congrArg TcpProtoSpec.Flags.psh h
  have h4 : a.val.testBit 4 = b.val.testBit 4 := congrArg TcpProtoSpec.Flags.ack h
  have h5 : a.val.testBit 5 = b.val.testBit 5 := congrArg TcpProtoSpec.Flags.urg h
  have h6 : a.val.testBit 6 = b.val.testBit 6 := congrArg TcpProtoSpec.Flags.ece h
  have h7 : a.val.testBit 7 = b.val.testBit 7 := congrArg TcpProtoSpec.Flags.cwr h
  have ha : a.val < 2 ^ 8 := a.hBounds
  have hb : b.val < 2 ^ 8 := b.hBounds
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | n + 8 =>
    rw [Nat.testBit_lt_two_pow (by have : (2 : Nat) ^ 8 ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by omega) (by omega); omega),
      Nat.testBit_lt_two_pow (by have : (2 : Nat) ^ 8 ≤ 2 ^ (n + 8) := Nat.pow_le_pow_right (by omega) (by omega); omega)]

/-- Decoded SYN-ACK segment, `arrive.Seg`, and byte-13 SYN flag witness for the
32-byte loopback SYN-ACK emitted by the second poll. -/
theorem loopback_syn_ack_decode_and_seg (serverPort clientPort : U16) (srvIss32 cliAck32 : U32)
    (synAckBytes : Slice U8) (hLen32 : synAckBytes.length = 32)
    (hEnc : TcpSegmentRfc.tb synAckBytes.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32)) :
    ∃ (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (b13 : U8),
      fictionet_proto_tcp.segment.decode_received
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) synAckBytes =
          ok (.Ok decoded) ∧
      decoded.fields.source_port = serverPort ∧
      decoded.fields.destination_port = clientPort ∧
      decoded.fields.sequence = srvIss32 ∧
      decoded.fields.acknowledgment = cliAck32 ∧
      decoded.fields.data_offset = 8#u8 ∧
      decoded.fields.flags = (arrive.SYN ||| arrive.ACK) ∧
      decoded.fields.window = 8192#u16 ∧
      decoded.options.mss = some 1460#u16 ∧
      decoded.options.window_scale = some 0#u8 ∧
      decoded.options.timestamps = none ∧
      decoded.options.sack_permitted = .Yes ∧
      arrive.seg_of decoded (Slice.len synAckBytes) = ok seg ∧
      seg.seq = srvIss32 ∧
      seg.ack = cliAck32 ∧
      seg.flags = (arrive.SYN ||| arrive.ACK) ∧
      seg.window = 8192#u16 ∧
      seg.text = 0#usize ∧
      seg.stamps = none ∧
      Slice.index_usize synAckBytes 13#usize = ok b13 ∧
      (b13 &&& arrive.SYN) ≠ 0#u8 := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  let synAckSpec := loopbackSynAckSpec serverPort clientPort srvIss32 cliAck32
  have hOptsEq : synAckSpec.options = synAckOptionList :=
    loopback_syn_ack_spec_options serverPort clientPort srvIss32 cliAck32
  have hOptArea : (TcpProtoSpec.WireRoundTrip.optionAreaOf synAckSpec.options).length = 12 := by
    rw [hOptsEq]; decide
  have hOptEnc : TcpProtoSpec.WireRoundTrip.OptionsEncodable synAckSpec.options := by
    refine ⟨?_, by rw [hOptArea]; omega⟩
    have hMem := TcpSegmentRfc.optsOf_encodable
      (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32).options
      (by change (0#u8 : U8).val ≤ 4; decide)
    intro x hx
    unfold synAckSpec loopbackSynAckSpec TcpSegmentRfc.segOf at hx
    rw [List.append_nil] at hx
    exact hMem x hx
  have hSpecLen : 20 + (TcpProtoSpec.WireRoundTrip.optionAreaOf synAckSpec.options).length +
      synAckSpec.data.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    rw [hOptArea]
    have hData0 : synAckSpec.data.length = 0 := rfl
    rw [hData0]
    unfold net TcpSegmentRfc.netOf TcpProtoSpec.maxSegmentLen
    decide
  obtain ⟨decoded, hDec, hHdr, hRep⟩ :=
    loopback_decode_encoded_tcp_segment net synAckSpec synAckBytes hEnc hOptEnc hSpecLen
  have hSrc : decoded.fields.source_port = serverPort := by
    have h := congrArg (fun x => x.srcPort.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synAckSpec, loopbackSynAckSpec, loopbackSynAckOutgoing, TcpSegmentRfc.segOf,
      TcpSegmentRfc.hdr0] at h
    rw [UInt16.toNat_ofNat_of_lt' serverPort.hBounds,
      UInt16.toNat_ofNat_of_lt' decoded.fields.source_port.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hDst : decoded.fields.destination_port = clientPort := by
    have h := congrArg (fun x => x.dstPort.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synAckSpec, loopbackSynAckSpec, loopbackSynAckOutgoing, TcpSegmentRfc.segOf,
      TcpSegmentRfc.hdr0] at h
    rw [UInt16.toNat_ofNat_of_lt' clientPort.hBounds,
      UInt16.toNat_ofNat_of_lt' decoded.fields.destination_port.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hSeq : decoded.fields.sequence = srvIss32 := by
    have h := congrArg (fun x => x.seq.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synAckSpec, loopbackSynAckSpec, loopbackSynAckOutgoing, TcpSegmentRfc.segOf,
      TcpSegmentRfc.hdr0] at h
    rw [UInt32.toNat_ofNat_of_lt' srvIss32.hBounds,
      UInt32.toNat_ofNat_of_lt' decoded.fields.sequence.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hAck : decoded.fields.acknowledgment = cliAck32 := by
    have h := congrArg (fun x => x.ack.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synAckSpec, loopbackSynAckSpec, loopbackSynAckOutgoing, TcpSegmentRfc.segOf,
      TcpSegmentRfc.hdr0] at h
    rw [UInt32.toNat_ofNat_of_lt' cliAck32.hBounds,
      UInt32.toNat_ofNat_of_lt' decoded.fields.acknowledgment.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hOff : decoded.fields.data_offset = 8#u8 := by
    have h := congrArg TcpProtoSpec.Header.dataOffset hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame, hOptArea] at h
    exact UScalar.eq_of_val_eq (by change decoded.fields.data_offset.val = 8; omega)
  have hFlags : decoded.fields.flags = (arrive.SYN ||| arrive.ACK) := by
    have h := congrArg TcpProtoSpec.Header.flags hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synAckSpec, loopbackSynAckSpec, loopbackSynAckOutgoing, TcpSegmentRfc.segOf,
      TcpSegmentRfc.hdr0] at h
    exact loopback_u8_eq_of_flags_ofNat_eq h.symm
  have hWin : decoded.fields.window = 8192#u16 := by
    have h := congrArg (fun x => x.window.toNat) hHdr
    simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
      synAckSpec, loopbackSynAckSpec, loopbackSynAckOutgoing, TcpSegmentRfc.segOf,
      TcpSegmentRfc.hdr0] at h
    rw [UInt16.toNat_ofNat_of_lt' (8192#u16 : U16).hBounds,
      UInt16.toNat_ofNat_of_lt' decoded.fields.window.hBounds] at h
    exact UScalar.eq_of_val_eq h.symm
  have hSum := TcpSegmentRfc.summary_of_rep decoded.options synAckSpec hRep
  have hMssVals : synAckSpec.mssValues = [1460] := by
    unfold TcpProtoSpec.Segment.mssValues; rw [hOptsEq]; decide
  have hWsVals : synAckSpec.wsValues = [0] := by
    unfold TcpProtoSpec.Segment.wsValues; rw [hOptsEq]; decide
  have hTsVals : synAckSpec.tsValues = [] := by
    unfold TcpProtoSpec.Segment.tsValues; rw [hOptsEq]; decide
  have hSackPerm : synAckSpec.hasSackPermitted = true := by
    unfold TcpProtoSpec.Segment.hasSackPermitted; rw [hOptsEq]; decide
  have hMss : decoded.options.mss = some 1460#u16 := by
    have hm := hSum.1
    rw [hMssVals] at hm
    cases hdm : decoded.options.mss with
    | none => simp [hdm] at hm
    | some v =>
      simp [hdm] at hm
      exact congrArg some (UScalar.eq_of_val_eq hm)
  have hWs : decoded.options.window_scale = some 0#u8 := by
    have hw := hSum.2.2.1
    rw [hWsVals] at hw
    cases hdw : decoded.options.window_scale with
    | none => simp [hdw] at hw
    | some v =>
      simp [hdw] at hw
      exact congrArg some (UScalar.eq_of_val_eq hw)
  have hTs : decoded.options.timestamps = none := by
    have ht := hSum.2.2.2.2.1
    rw [hTsVals] at ht
    cases hdt : decoded.options.timestamps with
    | none => rfl
    | some _ => simp [hdt] at ht
  have hSack : decoded.options.sack_permitted = .Yes := by
    have hs := hSum.2.2.2.2.2.2.1
    rw [hSackPerm] at hs
    cases hds : decoded.options.sack_permitted with
    | Yes => rfl
    | No => simp [hds] at hs
  have hSlLen : Slice.len synAckBytes = 32#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hLen32)
  have hSegOf : ∃ seg : arrive.Seg,
      arrive.seg_of decoded (Slice.len synAckBytes) = ok seg ∧
      seg.seq = srvIss32 ∧ seg.ack = cliAck32 ∧ seg.flags = (arrive.SYN ||| arrive.ACK) ∧
      seg.window = 8192#u16 ∧ seg.text = 0#usize ∧ seg.stamps = none := by
    unfold arrive.seg_of
    rw [hOff, hTs, hSlLen, hSeq, hAck, hFlags, hWin]
    have hCast8 : UScalar.cast .Usize (8#u8 : U8) = 8#usize :=
      UScalar.eq_of_val_eq (by
        rw [UScalar.cast_val_eq,
          Nat.mod_eq_of_lt (by have := (8#usize : Usize).hBounds; simpa using this)]; rfl)
    have hMul32 : (4#usize * 8#usize : Result Usize) = ok 32#usize := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Usize.mul_spec (x := 4#usize) (y := 8#usize) (by
          have h32 := (32#usize : Usize).hBounds
          rw [Usize.max_def, Usize.numBits_def]
          change 4 * 8 ≤ 2 ^ UScalarTy.Usize.numBits - 1
          change 32 < 2 ^ UScalarTy.Usize.numBits at h32; omega))
      rwa [show v = 32#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hSub0 : (32#usize - 32#usize : Result Usize) = ok 0#usize := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := 32#usize) (y := 32#usize) (by change 32 ≤ 32; omega))
      rwa [show v = 0#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    simp only [lift, Std.bind_ok, hCast8, hMul32, hSub0]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨seg, hSegOk, hSegSeq, hSegAck, hSegFlags, hSegWin, hSegText, hSegStamps⟩ := hSegOf
  obtain ⟨b13, hb13, hb13v⟩ := Library.ok_of_spec
    (Slice.index_usize_spec synAckBytes 13#usize (by
      have h13 : (13#usize : Usize).val = 13 := rfl; omega))
  have hB13Flags : b13 = (arrive.SYN ||| arrive.ACK) := by
    have hByte13 : TcpProtoSpec.byteAt (TcpSegmentRfc.tb synAckBytes.val) 13 = b13.val := by
      unfold TcpProtoSpec.byteAt
      rw [List.getD_eq_getElem?_getD]
      have h13 : synAckBytes.val[13]? = some b13 := by
        rw [List.getElem?_eq_getElem (by show 13 < synAckBytes.length; omega)]
        exact congrArg some hb13v.symm
      rw [TcpSegmentRfc.tb, List.getElem?_map, h13]; simp
    have hParseFlags : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb synAckBytes.val)).flags =
        TcpProtoSpec.Flags.ofNat b13.val := by
      unfold TcpProtoSpec.parseHeader
      simp [hByte13]
    have hHdrFlags : (TcpProtoSpec.parseHeader (TcpSegmentRfc.tb synAckBytes.val)).flags =
        TcpProtoSpec.Flags.ofNat (arrive.SYN ||| arrive.ACK).val := by
      have hEncSpec := TcpProtoSpec.WireRoundTrip.decode_encode
        (TcpSegmentRfc.netOf net) synAckSpec hOptEnc hSpecLen
      rw [← hEnc] at hEncSpec
      obtain ⟨_, _, _, _, _, _, _, hSentEq⟩ := (TcpProtoSpec.Wire.decode_ok_iff _ _ _).1 hEncSpec
      have hPh := congrArg (fun s => s.header.flags) hSentEq
      simpa [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame,
        synAckSpec, loopbackSynAckSpec, loopbackSynAckOutgoing, TcpSegmentRfc.segOf,
        TcpSegmentRfc.hdr0] using hPh.symm
    exact loopback_u8_eq_of_flags_ofNat_eq (hParseFlags.symm.trans hHdrFlags)
  have hB13Syn : (b13 &&& arrive.SYN) ≠ 0#u8 := by
    rw [hB13Flags]; unfold arrive.SYN arrive.ACK; decide
  exact ⟨decoded, seg, b13, hDec, hSrc, hDst, hSeq, hAck, hOff, hFlags, hWin, hMss, hWs, hTs,
    hSack, hSegOk, hSegSeq, hSegAck, hSegFlags, hSegWin, hSegText, hSegStamps, hb13, hB13Syn⟩

/-- Reusable 32-bit sequence lift for `base + 1`: when `base = CYCLE + base32`
and `ack32 = (base32 + 1) mod 2^32`, `seq.lift_seq base ack32 = ok succ64`. -/
theorem loopback_lift_seq_succ (base succ64 : U64) (base32 ack32 : U32)
    (hBase : base.val = seq.CYCLE.val + base32.val)
    (hAck : ack32.val = (base32.val + 1) % 2 ^ 32)
    (hSucc : succ64.val = base.val + 1) :
    seq.lift_seq base ack32 = ok succ64 := by
  rw [TcpEffect.lift_seq_eq]
  congr 1
  unfold TcpEffect.liftSeq TcpEffect.liftDistance
  have hCyc : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
  have hHalf : seq.HALF.val = 2 ^ 31 := by unfold seq.HALF; decide
  have hB32 : base32.val < 2 ^ 32 := base32.hBounds
  have hSize32 : UScalar.size UScalarTy.U32 = 2 ^ 32 := by scalar_tac
  have hSize64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
  have hCastBase : UScalar.cast .U32 base = base32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hBase, hCyc]
    simp only [UScalarTy.numBits]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hB32]
  have hWrapSub : core.num.U32.wrapping_sub ack32 base32 = 1#u32 := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U32.wrapping_sub_val_eq, hSize32, hAck]
    have h1 : (1#u32 : U32).val = 1 := rfl
    rw [h1]
    by_cases hlt : base32.val + 1 < 2 ^ 32
    · rw [Nat.mod_eq_of_lt hlt]
      have hA : base32.val + 1 + (2 ^ 32 - base32.val) = 2 ^ 32 + 1 := by omega
      rw [hA]; decide
    · have hMax : base32.val = 2 ^ 32 - 1 := by omega
      rw [hMax]; decide
  have hDist1 : UScalar.cast .U64 (core.num.U32.wrapping_sub ack32 (UScalar.cast .U32 base)) =
      1#u64 := by
    rw [hCastBase, hWrapSub]
    exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  rw [hDist1, ite_eq_left (by change (1#u64 : U64).val < seq.HALF.val; rw [hHalf]; decide)]
  apply UScalar.eq_of_val_eq
  rw [core.num.U64.wrapping_add_val_eq, hSize64, hSucc]
  have h1 : (1#u64 : U64).val = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- On the two-row loopback table after the second poll (`row 0` in `SynReceived` on
`serverPort`, `row 1` in `SynSent` on `clientPort`), `Tcp.find_for` skips
`row 0` and hits `row 1` for an incoming segment from `serverPort` to `clientPort`. -/
theorem loopback_find_for_syn_ack_in_table (host : AppVecTcpHost) (r0 r1 : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) (serverPort clientPort : U16)
    (hRows : host.rows = loopbackSynTable r0 r1 extra)
    (hPortsNe : serverPort ≠ clientPort)
    (hR0State : r0.incarnation.state = .SynReceived)
    (hR0Ends : r0.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
        local_port := serverPort, remote_port := clientPort })
    (hR1State : r1.incarnation.state = .SynSent)
    (hR1Ends : r1.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
        local_port := clientPort, remote_port := serverPort }) :
    Tcp.find_for vecTcpMemory host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort =
      ok (some 1#usize) := by
  let net := fictionet_proto_tcp.segment.Network.V4
    bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) host net
    serverPort clientPort (some 1#usize)).mpr ?_
  let count := if extra.isSome then (3#usize : Usize) else 2#usize
  have nativeCount : vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows =
      ok count := by
    rw [hRows]
    exact loopback_syn_table_count r0 r1 extra
  refine ⟨count, nativeCount, ?_⟩
  have within : (1#usize : Usize).val < count.val := by
    cases extra with
    | none => change (1#usize : Usize).val < (2#usize : Usize).val; decide
    | some _ => change (1#usize : Usize).val < (3#usize : Usize).val; decide
  refine TcpLayerFindFor.Picks.connection (i := 1#usize) within ?_ ?_
  · refine Or.inr ⟨r1, by rw [hRows, loopback_vec_row]; cases extra <;> rfl, ?_⟩
    rw [TcpEffect.matches_peer_eq, hR1State, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_left rfl, TcpEffect.matches_peer_early_eq, Std.bind_ok,
      ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
      ite_eq_right (by decide : ¬ false = true), hR1Ends]
    simp [net]
  · intro j hj
    have h0 : (0#usize : Usize).val = 0 := rfl
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hj0 : j = 0#usize := UScalar.eq_of_val_eq (by omega)
    subst hj0
    refine Or.inr (Or.inr ⟨r0, by rw [hRows, loopback_vec_row]; cases extra <;> rfl, ?_⟩)
    rw [TcpEffect.matches_peer_eq, hR0State, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_right (by decide : ¬ false = true), hR0Ends]
    have hNe : (serverPort != clientPort) = true := by simp [bne_iff_ne, hPortsNe]
    simp [hNe]

theorem loopback_find_for_syn_ack (host : AppVecTcpHost) (r0 r1 : LoopbackTcpRow)
    (serverPort clientPort : U16)
    (hRows : host.rows = loopbackTwoTcpRows r0 r1)
    (hPortsNe : serverPort ≠ clientPort)
    (hR0State : r0.incarnation.state = .SynReceived)
    (hR0Ends : r0.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
        local_port := serverPort, remote_port := clientPort })
    (hR1State : r1.incarnation.state = .SynSent)
    (hR1Ends : r1.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
        local_port := clientPort, remote_port := serverPort }) :
    Tcp.find_for vecTcpMemory host
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort =
      ok (some 1#usize) :=
  loopback_find_for_syn_ack_in_table host r0 r1 none serverPort clientPort
    hRows hPortsNe hR0State hR0Ends hR1State hR1Ends

/-- `fictionet_core.rtt.TcpConfig.DEFAULT` satisfies `RttSpec.Tcp.Config.Valid`. -/
theorem loopback_rtt_default_valid :
    (RttProofs.config fictionet_core.rtt.TcpConfig.DEFAULT).Valid := by
  have hCfg : RttProofs.config fictionet_core.rtt.TcpConfig.DEFAULT =
      RttSpec.Tcp.Config.defaults.val := by
    unfold fictionet_core.rtt.TcpConfig.DEFAULT; rfl
  rw [hCfg]
  exact RttSpec.Tcp.Config.defaults.property

#print axioms loopback_u8_eq_of_flags_ofNat_eq
#print axioms loopback_syn_ack_decode_and_seg
#print axioms loopback_lift_seq_succ
#print axioms loopback_find_for_syn_ack
#print axioms loopback_find_for_syn_ack_in_table
#print axioms loopback_rtt_default_valid

end StackGlue.Poll
