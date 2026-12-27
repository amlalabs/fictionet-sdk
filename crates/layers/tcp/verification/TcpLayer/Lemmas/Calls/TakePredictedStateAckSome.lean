import Library
import FictionetLayerTcp
import TcpSegment
import CodecMeaning.Copy
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Lemmas.Calls.FindEstablishedEnds
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTail

/-! # What `Tcp::take_predicted_state_ack` read when it answered

`take_predicted_state_ack` (crates/layers/tcp/src/lib.rs) answers `some` only for a pure
ACK on a row in SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK.
`take_predicted_state_ack_some`: when it answers, the octets are exactly a header
of 5 or 8 words with control bits ACK alone and options `parseOptions`
reads, and the checksum it computed from the row's ends is the segment's own
checksum sum. A sum that does not check answers `Dropped` and leaves the host
as it was; one that checks answers `Row` at the row's place.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerCalls

open TcpLayerAcceptable (ok_of_spec)

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

variable {M Bf Rn Rw Ow : Type}

theorem take_predicted_state_ack_some (mem : memory.Memory M Bf Rn Rw Ow)
    (s s2 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64) (a : Arrived)
    (network : fictionet_proto_tcp.segment.Network) (ends : conn.Ends)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (w0 seq_wire ack_wire w3 w4 i2 i4 i5 : U32) (header_len : Usize)
    (h20 : 20 ≤ bytes.length)
    (hw0 : be32 bytes 0#usize = ok w0)
    (hi2 : w0 >>> 16#i32 = ok i2)
    (hseqw : be32 bytes 4#usize = ok seq_wire)
    (hackw : be32 bytes 8#usize = ok ack_wire)
    (hw3 : be32 bytes 12#usize = ok w3)
    (hi4 : w3 >>> 28#i32 = ok i4)
    (hi5 : w3 >>> 16#i32 = ok i5)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hhlen : UScalar.cast UScalarTy.Usize i4 * 4#usize = ok header_len)
    (hends : ends_of network (UScalar.cast UScalarTy.U16 i2) (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)) =
      ok ends)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hback : back (some row) = s.rows)
    (hends_row : row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen →
      row.incarnation.ends = ends)
    (h : Tcp.take_predicted_state_ack mem s at_ bytes now = ok (some a, s2)) :
    let hd := TcpProtoSpec.parseHeader ⟪bytes.val⟫
    bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ∧
    (header_len.val = 20 ∨ header_len.val = 32) ∧
    header_len.val ≤ bytes.length ∧
    hd.srcPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 i2).val ∧
    hd.dstPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val ∧
    hd.dataOffset = header_len.val / 4 ∧
    hd.flags.syn = false ∧
    (∃ os, TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea ⟪bytes.val⟫) = .ok os) ∧
    ∃ sum v, CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val) ∧
      fictionet_codec.checksum.Internet.value sum = ok v ∧
      ((v ≠ 0#u16 ∧ a = .Dropped ∧ s2 = s) ∨ (v = 0#u16 ∧ a = .Row at_)) := by
  intro hd
  have u64_ext : ∀ {x y : U64}, x.val = y.val → x = y := fun e => by scalar_tac
  -- what every arm that answers `some` read: the header, the row, the test, the options
  -- and the checksum
  have common : ∀ {seqWire ackWire w3' w4' rx : U32} {dataOffset headerLen : Usize} {flags : U8}
      {window : U16} {row' : conn.Conn Bf Rn} {back' : Option (conn.Conn Bf Rn) → Rw}
      {a' : conn.Agreed} {optSum pc total : U64} {stamps : Option (U32 × U32)}
      {sum : fictionet_codec.checksum.Internet},
      TcpEffect.PredictedHeader bytes seqWire ackWire w3' w4' dataOffset flags window headerLen →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
        ok (some row', back') →
      TcpEffect.PredictedTests row' bytes seqWire dataOffset flags window headerLen rx false →
      TcpEffect.PredictedOptions mem row' bytes dataOffset flags a' true optSum stamps →
      fictionet_proto_tcp.segment.pseudo_const row'.incarnation.ends.network = ok pc →
      total.val = pc.val + row'.incarnation.ends.local_port.val +
        row'.incarnation.ends.remote_port.val + bytes.length + seqWire.val + ackWire.val +
        w3'.val + w4'.val + optSum.val →
      fictionet_codec.checksum.Internet.of_total total = ok sum →
      row = row' ∧ back = back' ∧ row.incarnation.agreed = a' ∧
      bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ∧
      (header_len.val = 20 ∨ header_len.val = 32) ∧
      header_len.val ≤ bytes.length ∧
      hd.srcPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 i2).val ∧
      hd.dstPort = UInt16.ofNat (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val ∧
      hd.dataOffset = header_len.val / 4 ∧
      hd.flags.syn = false ∧
      (∃ os, TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea ⟪bytes.val⟫) = .ok os) ∧
      CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes network bytes.length ++ bytes.val) := by
    intro seqWire ackWire w3' w4' rx dataOffset headerLen flags window row' back' a' optSum pc
      total stamps sum header row_some test options pc_ok total_eq sum_ok
    obtain ⟨hseq', hack', hw3', ⟨j1, hj1, rfl⟩, ⟨j2, hj2, rfl⟩, rfl, hw4', hlen'⟩ := header
    obtain rfl := Library.ok_inj (hseqw.symm.trans hseq')
    obtain rfl := Library.ok_inj (hackw.symm.trans hack')
    obtain rfl := Library.ok_inj (hw3.symm.trans hw3')
    obtain rfl := Library.ok_inj (hw4.symm.trans hw4')
    obtain rfl := Library.ok_inj (hi4.symm.trans hj1)
    obtain rfl := Library.ok_inj (hi5.symm.trans hj2)
    obtain rfl := Library.ok_inj (hhlen.symm.trans hlen')
    have e := Library.ok_inj (hmut.symm.trans row_some)
    simp only [Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨hst, hdo, hlen, hfl, -⟩ := test
    have hcl : row.incarnation.state ≠ .Closed := by
      rcases hst with e | e | e | e | e <;> rw [e] <;> nofun
    have hli : row.incarnation.state ≠ .Listen := by
      rcases hst with e | e | e | e | e <;> rw [e] <;> nofun
    -- the header: the octets are the header, 5 or 8 words, control bits ACK alone
    have hhl_val : header_len.val = (UScalar.cast UScalarTy.Usize i4).val * 4 := by
      have := TcpLayerArrive.mul_ok _ _ _ hhlen; simpa using this
    have hlen_eqv : bytes.length = header_len.val := by
      have := congrArg UScalar.val hlen; rwa [Slice.len_val] at this
    have hhl_le_len : header_len.val ≤ bytes.length := by omega
    obtain ⟨hhl_cases, hsrc, hdst, hdo_eq, hsyn_false⟩ :=
      take_predicted_header_facts bytes w0 w3 i2 i4 i5 header_len h20 hw0 hi2 hw3 hi4 hi5 hhlen hdo
        hfl
    have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
      have : 32 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) := by
        cases network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
      rcases hhl_cases with e | e <;> omega
    have hmx65 : bytes.length ≤ 65535 := by
      have : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf network) ≤ 65535 := by
        cases network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
      omega
    -- the options
    obtain ⟨okv, optSum', stamps', options', hopt_lt, hopt_facts⟩ :=
      TcpLayerTopDataTakePredictedStateAckTail.options_exist mem bytes row i4
        (UScalar.cast .U8 (i5 &&& 255#u32)) header_len hdo hhl_val hhl_le_len
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      TcpLayerTopDataTakePredictedStateAckTail.options_unique mem options options'
    obtain ⟨hopt_mod, ⟨os, hos⟩, -⟩ := hopt_facts rfl
    have harea : TcpProtoSpec.optionArea ⟪bytes.val⟫ =
        ⟪(bytes.val.drop 20).take (header_len.val - 20)⟫ := by
      unfold TcpProtoSpec.optionArea TcpProtoSpec.headerLen TcpProtoSpec.fixedHeaderLen
      have hdo' : TcpProtoSpec.byteAt ⟪bytes.val⟫ 12 / 16 = header_len.val / 4 := hdo_eq
      rw [hdo']
      have h4d : 4 * (header_len.val / 4) = header_len.val := by rcases hhl_cases with e | e <;> omega
      rw [h4d, List.map_take, List.map_drop]
    -- the checksum, from the row's ends: the segment's own
    have hrow_ends := hends_row hcl hli
    have hports : ends.local_port = UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32) ∧
        ends.remote_port = UScalar.cast UScalarTy.U16 i2 := by
      cases network <;> unfold ends_of at hends <;> obtain rfl := Library.ok_inj hends <;> exact ⟨rfl, rfl⟩
    obtain ⟨hpc_flip, -, pc', hpc, hpc_lt⟩ :=
      TcpLayerTopHandshakeDiscardedHelpers.pseudo_const_flip_net network ends.network
        (by cases network <;> unfold ends_of at hends <;> obtain rfl := Library.ok_inj hends <;> exact ⟨rfl, rfl⟩)
    obtain rfl : pc = pc' := by
      rw [hrow_ends, hpc_flip, hpc] at pc_ok; exact (Library.ok_inj pc_ok).symm
    obtain ⟨-, hw0v, -⟩ := be32_facts bytes 0#usize 0 rfl w0 hw0
    obtain ⟨-, -, hsqm⟩ := be32_facts bytes 4#usize 4 rfl seq_wire hseqw
    obtain ⟨-, -, hakm⟩ := be32_facts bytes 8#usize 8 rfl ack_wire hackw
    obtain ⟨-, -, hw3m⟩ := be32_facts bytes 12#usize 12 rfl w3 hw3
    obtain ⟨-, -, hw4m⟩ := be32_facts bytes 16#usize 16 rfl w4 hw4
    simp only [Nat.reduceAdd] at hw0v hsqm hakm hw3m hw4m
    obtain ⟨i2', hi2', hi2v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    have hi2v' : i2.val = w0.val >>> (16#i32 : I32).toNat := by
      rw [Library.ok_inj (hi2.symm.trans hi2')]; exact hi2v
    obtain ⟨total', sum', htot', hsum', hholds⟩ :=
      TcpLayerTopDataTakePredictedStateAckTail.total_exist network bytes pc
        row.incarnation.ends.local_port row.incarnation.ends.remote_port w0 i2 seq_wire ack_wire w3 w4
        optSum header_len h20 hmx65 hpc hpc_lt (by rw [hrow_ends, hports.1])
        (by rw [hrow_ends, hports.2]) hw0v hi2v' hsqm hakm hw3m hw4m hopt_lt hopt_mod hhl_le_len
        hhl_cases
    obtain rfl := u64_ext (total_eq.trans htot'.symm)
    obtain rfl := Library.ok_inj (sum_ok.symm.trans hsum')
    have htake_all : bytes.val.take header_len.val = bytes.val :=
      List.take_of_length_le (by show bytes.length ≤ header_len.val; omega)
    refine ⟨rfl, rfl, rfl, hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false,
      ⟨os, by rw [harea]; exact hos⟩, ?_⟩
    rw [← htake_all]; exact hholds
  cases (TcpEffect.Tcp.take_predicted_state_ack_effect mem s at_ bytes now _).mp h with
  | bad_sum _ header row_some _ _ test options _ _ pc_ok total_eq sum_ok value_ok bad =>
    obtain ⟨rfl, rfl, rfl, hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, hos,
      hholds⟩ := common header row_some test options pc_ok total_eq sum_ok
    refine ⟨hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, hos, _, _, hholds,
      value_ok, Or.inl ⟨bad, rfl, ?_⟩⟩
    show ({ s with rows := back (some row) } : Tcp M Bf Rn Rw Ow) = s
    rw [hback]
  | taken_go _ header row_some _ _ test options _ _ pc_ok total_eq sum_ok value_ok =>
    obtain ⟨rfl, rfl, rfl, hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, hos,
      hholds⟩ := common header row_some test options pc_ok total_eq sum_ok
    exact ⟨hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, hos, _, _, hholds,
      value_ok, Or.inr ⟨rfl, rfl⟩⟩
  | taken_other _ header row_some _ _ test options _ _ pc_ok total_eq sum_ok value_ok =>
    obtain ⟨rfl, rfl, rfl, hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, hos,
      hholds⟩ := common header row_some test options pc_ok total_eq sum_ok
    exact ⟨hmax, hhl_cases, hhl_le_len, hsrc, hdst, hdo_eq, hsyn_false, hos, _, _, hholds,
      value_ok, Or.inr ⟨rfl, rfl⟩⟩

end TcpLayerCalls
