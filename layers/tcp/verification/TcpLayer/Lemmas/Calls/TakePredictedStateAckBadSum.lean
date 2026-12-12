import Library
import FictionetLayerTcp
import TcpSegment
import CodecMeaning.Copy
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.DiscardedHelpers.PredictedOptionsSpec
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec

/-! # `Tcp::take_predicted_state_ack` on octets that do not decode

`take_predicted_state_ack` (layers/tcp/src/lib.rs) takes the row at `at` out and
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
set_option linter.unusedSimpArgs false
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
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  have hnl : ¬ (Slice.len bytes < fictionet_proto_tcp.segment.FIXED_LEN) := by
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    intro hlt
    have := (TcpLayerArrive.uscalar_lt_iff _ _).mp hlt
    rw [Slice.len_val] at this
    have h20u : (20#usize : Usize).val = 20 := by simp
    omega
  obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.incarnation.recv.next = ok w := ⟨_, TcpEffect.wire_eq _⟩
  obtain ⟨b2, hb2⟩ := TcpLayerTier1.reached_ok row.incarnation.timers.wake now
  obtain ⟨ack, hlift_ack, -⟩ := ok_of_spec (TcpLayerAcceptable.lift_seq_spec row.incarnation.send.una
    ack_wire huna)
  generalize hT : Tcp.take_predicted_state_ack mem s at_ bytes now = T
  have fin : ∀ (o : Option Arrived) (r : conn.Conn Bf Rn), (o = none ∨ o = some Arrived.Dropped) →
      r = row → ok (o, ({ s with rows := back (some r) } : Tcp M Bf Rn Rw Ow)) = T →
      ∃ o, (o = none ∨ o = some Arrived.Dropped) ∧ T = ok (o, { s with rows := back (some row) }) := by
    rintro o r ho rfl h; exact ⟨o, ho, h.symm⟩
  rw [TcpEffect.Tcp.take_predicted_state_ack_eq] at hT
  simp only [hnl, ↓reduceIte, hseqw, hackw, hw3, hi3, hi4, hw4, hhlen, hlift, bind_ok, hmut,
    uncurry_apply_pair, hwire, hb2] at hT
  cases hst : row.incarnation.state <;> simp only [hst, bind_ok, uncurry_apply_pair] at hT <;>
    cases hidl : row.incarnation.idle <;>
    simp only [hidl, bind_ok, uncurry_apply_pair, Bool.true_and, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hT
  all_goals try (exact fin _ _ (Or.inl rfl) (by rw [← hst, ← hidl]) hT)
  all_goals rw [← hst, ← hidl] at hT
  all_goals (
  split at hT
  swap
  · exact fin _ _ (Or.inl rfl) rfl hT
  rename_i hg
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdo, hlen_eq⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hg
  have hlen_eqv : bytes.length = header_len.val := by
    have := congrArg UScalar.val hlen_eq; rwa [Slice.len_val] at this
  have hhl_le_len : header_len.val ≤ bytes.length := by omega
  obtain ⟨opt_ok, opt_sum, stamps, hopt_raw, hopt_lt, hopt_facts⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_options_spec mem bytes
      ({ row with incarnation.state := row.incarnation.state, incarnation.idle := row.incarnation.idle } :
        conn.Conn Bf Rn)
      i3 (UScalar.cast .U8 (i4 &&& 255#u32)) header_len hdo hhl_val hhl_le_len
  have hopt := hopt_raw
  simp only [hlift, bind_ok, uncurry_apply_pair] at hopt
  erw [hopt] at hT
  simp only [bind_ok, uncurry_apply_pair] at hT
  cases opt_ok
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hT
    exact fin _ _ (Or.inl rfl) rfl hT
  simp only [↓reduceIte, hlift_ack, bind_ok] at hT
  split at hT
  swap
  · exact fin _ _ (Or.inl rfl) rfl hT
  -- the checksum, from the row's ends: the segment's own, and it does not check
  obtain ⟨hpc_flip, -, pc, hpc, hpc_lt⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.pseudo_const_flip_net net row.ends.network hmatch.2.2.2
  obtain ⟨i17, i19, hi17, hi19, hi19v⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.ends_sum_spec pc row.ends.local_port row.ends.remote_port hpc_lt
  have htxsum : i19.val = pc.val + (UScalar.cast UScalarTy.U16 (w0 &&& 65535#u32)).val +
      (UScalar.cast UScalarTy.U16 i1).val := by
    rw [hi19v, hmatch.2.1, hmatch.2.2.1]
  have hhl_cases : header_len.val = 20 ∨ header_len.val = 32 := by
    rcases hdo with h5 | h8
    · left; rw [hhl_val, h5]; simp
    · right; rw [hhl_val, h8]; simp
  have hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    have : 32 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
      cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
    omega
  have hmx65 : bytes.length ≤ 65535 := by omega
  obtain ⟨i20, i22, i24, i26, i28, hdr_total, sum_hdr,
    hi20, hi22, hi24, hi26, hi28, hhdr_tot, hsum_hdr, hhdr_holds⟩ :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_hdr_total_spec net bytes pc i19 w0 i1
      seq_wire ack_wire w3 w4 opt_sum header_len hge hmx65 hpc hpc_lt htxsum hw0v hi1v hsqm hakm hw3m hw4m
      hopt_lt (hopt_facts rfl).1 hhl_le_len hhl_cases
  simp only [hpc_flip, hpc, hlift, hi17, hi19, hi20, hi22, hi24, hi26, hi28, hhdr_tot, bind_ok] at hT
  have htake_all : bytes.val.take header_len.val = bytes.val :=
    List.take_of_length_le (by show bytes.length ≤ header_len.val; omega)
  have hholds_all : CodecMeaning.Holds sum_hdr (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val) := by
    rw [← htake_all]; exact hhdr_holds
  obtain ⟨v, hv, -⟩ := ok_of_spec (CodecMeaning.value_spec sum_hdr)
  have hv_ne : v ≠ 0#u16 :=
    TcpLayerTopHandshakeDiscardedHelpers.predicted_value_ne0 net bytes w3 i3 header_len hspec_err hge hmax
      hw3v hi3v hhl_val hhl_le_len hhl_cases (hopt_facts rfl).2 sum_hdr v hholds_all hv
  have hne : (v != 0#u16) = true := by simpa using hv_ne
  simp only [hsum_hdr, hv, hne, bind_ok, ↓reduceIte] at hT
  exact fin _ _ (Or.inr rfl) rfl hT)

end TcpLayerCalls

#print axioms TcpLayerCalls.take_predicted_state_ack_bad_sum
