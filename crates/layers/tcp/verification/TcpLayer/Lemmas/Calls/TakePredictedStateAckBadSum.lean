import Library
import FictionetLayerTcp
import TcpSegment
import CodecMeaning.Copy
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Lemmas.Data.Take.Predicted.Row.AckStateTail
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpSegmentRfc.Constants

/-! # `Tcp::take_predicted_state_ack` on octets that do not decode

`take_predicted_state_ack` (crates/layers/tcp/src/lib.rs) takes the row at `at` out and
puts it back on every exit once the octets hold a fixed header. On octets the
decoder refuses (`decode` answers an error), it either declines (`none`) or
finds the checksum it computed from the row's ends wrong and answers
`Dropped`: a checksum that checks would make the octets decode, since every
other check the decoder makes (`predicted_value_ne0`) it has passed. Either
way the row it puts back is the row it took out.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerCalls

open TcpLayerAcceptable (ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

theorem take_predicted_state_ack_bad_sum (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (bytes : Slice U8) (now : U64)
    (net : fictionet_proto_tcp.segment.Network)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (w0 seq_wire ack_wire w3 w4 i1 i3 i4 : U32) (header_len : Usize)
    (hge : 20 ≤ bytes.length)
    (hseqw : be32 bytes 4#usize = ok seq_wire)
    (hackw : be32 bytes 8#usize = ok ack_wire) (hw3 : be32 bytes 12#usize = ok w3)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hi3 : w3 >>> 28#i32 = ok i3) (hi4 : w3 >>> 16#i32 = ok i4)
    (hhlen : UScalar.cast .Usize i3 * 4#usize = ok header_len)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back))
    (hmatch : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net (UScalar.cast UScalarTy.U16 i1)
      (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)))
    (huna : row.incarnation.send.una.val < 2 ^ 62)
    (hw0v : w0.val = bytes.val[0]!.val * 16777216 + bytes.val[1]!.val * 65536 +
      bytes.val[2]!.val * 256 + bytes.val[3]!.val)
    (hi1v : i1.val = w0.val >>> (16#i32 : I32).toNat)
    (hsqm : (Wire.words16 [bytes.val[4]!, bytes.val[5]!, bytes.val[6]!, bytes.val[7]!]).sum % 65535 =
      seq_wire.val % 65535)
    (hakm : (Wire.words16 [bytes.val[8]!, bytes.val[9]!, bytes.val[10]!, bytes.val[11]!]).sum % 65535 =
      ack_wire.val % 65535)
    (hw3v : w3.val = bytes.val[12]!.val * 16777216 + bytes.val[13]!.val * 65536 +
      bytes.val[14]!.val * 256 + bytes.val[15]!.val)
    (hw3m : (Wire.words16 [bytes.val[12]!, bytes.val[13]!, bytes.val[14]!, bytes.val[15]!]).sum % 65535 =
      w3.val % 65535)
    (hw4m : (Wire.words16 [bytes.val[16]!, bytes.val[17]!, bytes.val[18]!, bytes.val[19]!]).sum % 65535 =
      w4.val % 65535)
    (hi3v : i3.val = w3.val >>> (28#i32 : I32).toNat)
    (hhl_val : header_len.val = (UScalar.cast .Usize i3).val * 4)
    (hspec_err : ∃ e, TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .error e) :
    ∃ o, (o = none ∨ o = some Arrived.Dropped) ∧
      Tcp.take_predicted_state_ack mem s at_ bytes now = ok (o, { s with rows := back (some row) }) := by
  have hnl : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
    rewrite [fictionet_proto_tcp.segment.FIXED_LEN_eq]
    intro hlt
    have := (TcpLayerArrive.uscalar_lt_iff _ _).mp hlt
    rw [Slice.len_val] at this
    have h20u : (20#usize : Usize).val = 20 := by simp
    omega
  have header : TcpEffect.PredictedHeader bytes seq_wire ack_wire w3 w4 (UScalar.cast .Usize i3)
      (UScalar.cast .U8 (i4 &&& 255#u32)) (UScalar.cast .U16 (w3 &&& 65535#u32)) header_len :=
    ⟨hseqw, hackw, hw3, ⟨i3, hi3, rfl⟩, ⟨i4, hi4, rfl⟩, rfl, hw4, hhlen⟩
  obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.incarnation.recv.next = ok w := ⟨_, TcpEffect.wire_eq _⟩
  obtain ⟨b2, hb2⟩ := TcpLayerTier1.reached_ok row.incarnation.timers.wake now
  have run := TcpEffect.Tcp.take_predicted_state_ack_effect mem s at_ bytes now
  by_cases test : TcpEffect.PredictedTests row bytes seq_wire (UScalar.cast .Usize i3)
      (UScalar.cast .U8 (i4 &&& 255#u32)) (UScalar.cast .U16 (w3 &&& 65535#u32)) header_len w_rx b2
  swap
  · exact ⟨none, Or.inl rfl, (run _).mpr (.declined hnl header hmut hwire hb2 test)⟩
  obtain rfl : b2 = false := test.2.2.2.2.2.2.2.2.2.2.1
  have hdo := test.2.1
  have hlen_eqv : bytes.length = header_len.val := by
    have := congrArg UScalar.val test.2.2.1; rwa [Slice.len_val] at this
  have hhl_le_len : header_len.val ≤ bytes.length := by omega
  obtain ⟨okv, opt_sum, stamps, options, hopt_lt, hopt_facts⟩ :=
    TcpLayerTopDataTakePredictedStateAckTail.options_exist mem bytes row i3
      (UScalar.cast .U8 (i4 &&& 255#u32)) header_len hdo hhl_val hhl_le_len
  cases okv
  · exact ⟨none, Or.inl rfl, (run _).mpr (.options_bad hnl header hmut hwire hb2 test options)⟩
  obtain ⟨hopt_mod, hos, -⟩ := hopt_facts rfl
  obtain ⟨ack, hlift_ack, -⟩ := ok_of_spec (TcpLayerAcceptable.lift_seq_spec row.incarnation.send.una
    ack_wire huna)
  by_cases inside : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max
  swap
  · exact ⟨none, Or.inl rfl,
      (run _).mpr (.ack_outside hnl header hmut hwire hb2 test options hlift_ack inside)⟩
  -- the checksum, from the row's ends: the segment's own, and it does not check
  obtain ⟨hpc_flip, -, pc, hpc, hpc_lt⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.pseudo_const_flip_net net row.ends.network hmatch.2.2.2
  have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
    rcases hdo with h5 | h8
    · left; rw [hhl_val, h5]; simp
    · right; rw [hhl_val, h8]; simp
  have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    have : 32 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
      cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    omega
  have hmx65 : bytes.length ≤ 65535 := by omega
  obtain ⟨total, sum_hdr, total_eq, hsum_hdr, hhdr_holds⟩ :=
    TcpLayerTopDataTakePredictedStateAckTail.total_exist net bytes pc
      row.incarnation.ends.local_port row.incarnation.ends.remote_port w0 i1 seq_wire ack_wire w3 w4
      opt_sum header_len hge hmx65 hpc hpc_lt hmatch.2.1 hmatch.2.2.1 hw0v hi1v hsqm hakm hw3m hw4m
      hopt_lt hopt_mod hhl_le_len hhl_cases
  have htake_all : bytes.val.take header_len.val = bytes.val :=
    List.take_of_length_le (by show bytes.length ≤ header_len.val; omega)
  have hholds_all : CodecMeaning.Holds sum_hdr (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
    rw [← htake_all]; exact hhdr_holds
  obtain ⟨v, hv, -⟩ := ok_of_spec (CodecMeaning.value_spec sum_hdr)
  have hv_ne : v ≠ 0#u16 :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_value_ne0 net bytes w3 i3 header_len hspec_err hge hmax
      hw3v hi3v hhl_val hhl_le_len hhl_cases hos sum_hdr v hholds_all hv
  exact ⟨some .Dropped, Or.inr rfl, (run _).mpr (.bad_sum hnl header hmut hwire hb2 test options
    hlift_ack inside (hpc_flip.trans hpc) total_eq hsum_hdr hv hv_ne)⟩

end TcpLayerCalls

#print axioms TcpLayerCalls.take_predicted_state_ack_bad_sum
