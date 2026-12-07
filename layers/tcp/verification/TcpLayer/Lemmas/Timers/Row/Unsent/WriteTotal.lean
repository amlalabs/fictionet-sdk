import FictionetLayerTcp
import TcpLayer.Effect.Seq.Sub0
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.BeginSyn

/-! # TcpLayerTopTimersRowUnsent: write total from a built segment -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section3_WriteTotalAndReading

private theorem u64_add_val {a b c : U64} (h : a + b = ok c) : c.val = a.val + b.val :=
  add_ok a b c h

private theorem wire_total (x : U64) : ∃ w : U32, seq.wire x = ok w ∧ w.val = x.val % 4294967296 :=
  TcpEffect.wire_exists x

private theorem tx_tsval_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ ts : U32, conn.Conn.tx_tsval bR bM eR eM row = ok ts := by
  rewrite [conn.Conn.tx_tsval_eq]
  obtain ⟨w, hw, _⟩ := wire_total row.now
  rw [hw, bind_ok]
  exact ⟨_, rfl⟩

private theorem seal_total (header : Slice U8) (sum : fictionet_codec.checksum.Internet)
    (hlen : 18 ≤ header.length) :
    ∃ out : Slice U8, fictionet_proto_tcp.segment.seal header sum = ok out ∧ out.length = header.length := by
  unfold fictionet_proto_tcp.segment.seal
  obtain ⟨c, hc, -⟩ := ok_of_spec (CodecMeaning.value_spec sum)
  rw [hc, bind_ok]
  obtain ⟨out, hout, _⟩ := ok_of_spec (TcpSegmentRfc.put16_spec header 16#usize c (by simpa using hlen))
  refine ⟨out, hout, TcpLayerSegmentOut.seal_length header sum out hlen ?_⟩
  unfold fictionet_proto_tcp.segment.seal
  rw [hc, bind_ok, hout]

private theorem pseudo_const_bound (net : fictionet_proto_tcp.segment.Network) (pc : U64)
    (h : fictionet_proto_tcp.segment.pseudo_const net = ok pc) :
    pc.val < 68719476743 := by
  have hb : ∀ u : U32, (UScalar.cast UScalarTy.U64 u).val ≤ 4294967295 := by
    intro u
    have hbu := u.hBounds
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    · simp [U32.max] at hbu; omega
    · simp [U32.max, UScalarTy.numBits] at hbu ⊢; omega
  have hp : (UScalar.cast UScalarTy.U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    simp [fictionet_proto_tcp.segment.PROTOCOL]
  have hquads : ∀ (a : Std.U128) (q : U64),
      fictionet_proto_tcp.segment.quads a = ok q → q.val ≤ 4 * 4294967295 := by
    intro a q hq
    unfold fictionet_proto_tcp.segment.quads at hq
    obtain ⟨i, _, hq⟩ := bind_ok_inv hq
    simp only [lift, bind_ok] at hq
    obtain ⟨i3, _, hq⟩ := bind_ok_inv hq
    obtain ⟨i6, hi6, hq⟩ := bind_ok_inv hq
    obtain ⟨i7, _, hq⟩ := bind_ok_inv hq
    obtain ⟨i10, hi10, hq⟩ := bind_ok_inv hq
    have := add_ok _ _ _ hi6
    have := add_ok _ _ _ hi10
    have := add_ok _ _ _ hq
    have h1 := hb (UScalar.cast UScalarTy.U32 i)
    have h2 := hb (UScalar.cast UScalarTy.U32 i3)
    have h3 := hb (UScalar.cast UScalarTy.U32 i7)
    have h4 := hb (UScalar.cast UScalarTy.U32 a)
    omega
  cases net with
  | V4 s d =>
    unfold fictionet_proto_tcp.segment.pseudo_const at h
    simp only [lift, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    have := add_ok _ _ _ hi2
    have := add_ok _ _ _ h
    have := hb s
    have := hb d
    omega
  | V6 s d =>
    unfold fictionet_proto_tcp.segment.pseudo_const at h
    obtain ⟨q1, hq1, h⟩ := bind_ok_inv h
    obtain ⟨q2, hq2, h⟩ := bind_ok_inv h
    obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    have := hquads s q1 hq1
    have := hquads d q2 hq2
    have := add_ok _ _ _ hi2
    have := add_ok _ _ _ h
    omega

variable {M Bf Rn Rw Ow : Type}

/-- `output.Conn.write` succeeds with `true` on a fresh slice of length `hd.len`
whenever `row` satisfies `PreparedRowReady`, `HasFourTuple`, `RingWf`, and `send_max_le_buf`. -/
theorem write_total_of_built {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn} {b : output.Built} {len : Usize}
    (hready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b len)
    (_hft : HasFourTuple row.state)
    (hwf : RingWf (bufLaw laws) row.send_buffer)
    (hbuf_bound : b.plan.text.val = 0 ∨
      (row.send.una.val ≤ b.plan.seq.val ∧
        (b.plan.seq.val - row.send.una.val) + b.plan.text.val ≤ row.send_buffer.len.val)) :
    ∃ out' : Slice U8,
      let out0 : Slice U8 := Slice.from (List.replicate len.val 0#u8)
        (by rw [List.length_replicate]; scalar_tac)
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row b out0 = ok (true, out') ∧
      out'.length = len.val := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  let out0 : Slice U8 := Slice.from (List.replicate len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0_len : out0.length = len.val := by simp [out0, Slice.length]
  obtain ⟨_, htot_le, hml_hi, hhdr_fast, hhdr_full⟩ :=
    build_header_and_len bR bM eR eM row b.plan b hready.cold_tx_sound hready.tx_ok hready.built_ok
  have htext_v : (UScalar.cast UScalarTy.Usize b.plan.text).val = b.plan.text.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    rcases hbuf_bound with h0 | ⟨_, hspan⟩
    · rw [h0]; rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    · exact lt_of_le_of_lt (by omega : b.plan.text.val ≤ row.send_buffer.len.val) row.send_buffer.len.hBounds
  have hsum_add : b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ UScalar.max .Usize := by
    have h1 : b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ row.tx_max_len.val := htot_le
    have husize_ge : 65535 ≤ UScalar.max .Usize := by
      simp only [UScalar.max]
      rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := b.header)
    (y := UScalar.cast UScalarTy.Usize b.plan.text) hsum_add)
  have hlen_eq : Slice.len out0 = i1 := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, hout0_len, hready.len_eq, hi1v]
  have htail_step : ∀ (out_mid : Slice U8) (sum_in : fictionet_codec.checksum.Internet),
      out_mid.length = len.val → 20 ≤ b.header.val →
      ∃ out_fin : Slice U8,
        TcpEffect.OutputWriteTail bR bM eR eM row b out_mid sum_in out_fin ∧
        out_fin.length = len.val := by
    intro out_mid sum_in hmid_len hhdr20
    by_cases hgt : TcpEffect.writeText b > 0#usize
    · have hgt_v : 0 < b.plan.text.val := by
        have hcast : 0 < (UScalar.cast .Usize b.plan.text).val := hgt
        rw [UScalar.cast_val_eq] at hcast
        exact Nat.lt_of_lt_of_le hcast (Nat.mod_le _ _)
      rcases hbuf_bound with h0 | ⟨huna_le, hspan_le⟩
      · omega
      have hsub_ok : seq.sub0 b.plan.seq row.incarnation.send.una =
          ok (core.num.U64.saturating_sub b.plan.seq row.incarnation.send.una) := TcpEffect.sub0_eq _ _
      let off64 := core.num.U64.saturating_sub b.plan.seq row.incarnation.send.una
      have hoff64 : off64.val = b.plan.seq.val - row.incarnation.send.una.val := by
        simp [off64, RttProofs.saturating_sub_u64_val]
      let offset : Usize := UScalar.cast .Usize off64
      have hoff_v : offset.val = b.plan.seq.val - row.incarnation.send.una.val := by
        rw [UScalar.cast_val_eq, hoff64, Nat.mod_eq_of_lt]
        dsimp only [conn.Conn.send] at huna_le hspan_le
        exact lt_of_le_of_lt (by omega : b.plan.seq.val - row.incarnation.send.una.val ≤ row.send_buffer.len.val)
          row.send_buffer.len.hBounds
      obtain ⟨⟨s4, back4⟩, hs4, _, hs4_len, hback4⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          out_mid (by show b.header.val ≤ out_mid.length; rw [hmid_len, hready.len_eq]; omega))
      simp only at hs4_len hback4
      have hs4_len' : s4.length = b.plan.text.val := by
        rw [hs4_len, hmid_len, hready.len_eq, htext_v]; omega
      have hspan' : offset.val + s4.length ≤ row.send_buffer.len.val := by
        rw [hoff_v, hs4_len']; exact hspan_le
      have hbounded : s4.length + 8 ≤ Usize.max := by
        have : 65543 ≤ Usize.max := by
          rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
        omega
      obtain ⟨sum', out', hcopy, hout'_len, -⟩ :=
        TcpLayerTopDataRing.copy_text_total eR eM (bufLaw laws) row sum_in offset s4 hwf hspan' hbounded
      dsimp only [offset, off64] at hcopy
      have hmid'_len : (back4 out').length = len.val := by
        change (back4 out').val.length = len.val
        rw [hback4]
        have hmid_v : out_mid.val.length = len.val := hmid_len
        have hbh_le : b.header.val ≤ out_mid.val.length := by rw [hmid_v, hready.len_eq]; omega
        have hout'_v : out'.val.length = s4.val.length := hout'_len
        simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
        omega
      obtain ⟨⟨s5, back5⟩, hs5, _, hs5_len, hback5⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
          (back4 out') (by show b.header.val ≤ (back4 out').length; rw [hmid'_len, hready.len_eq]; omega))
      simp only at hs5_len hback5
      obtain ⟨s6, hs6, hs6_len⟩ := seal_total s5 sum' (by omega)
      refine ⟨back5 s6, .with_text hgt hsub_ok
        (by simpa only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] using hs4)
        hcopy
        (by simpa only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using hs5)
        hs6, ?_⟩
      change (back5 s6).val.length = len.val
      rw [hback5]
      have hmid'_v : (back4 out').val.length = len.val := hmid'_len
      have hs6_v : s6.val.length = b.header.val := hs6_len.trans hs5_len
      simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
      omega
    · have hzero : TcpEffect.writeText b = 0#usize :=
        UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos (fun hlt => hgt hlt))
      obtain ⟨⟨s4, back4⟩, hs4, _, hs4_len, hback4⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
          out_mid (by show b.header.val ≤ out_mid.length; rw [hmid_len, hready.len_eq]; omega))
      simp only at hs4_len hback4
      obtain ⟨s5, hs5, hs5_len⟩ := seal_total s4 sum_in (by omega)
      refine ⟨back4 s5, .empty_text hzero
        (by simpa only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using hs4)
        hs5, ?_⟩
      change (back4 s5).val.length = len.val
      rw [hback4]
      have hmid_v : out_mid.val.length = len.val := hmid_len
      have hs5_v : s5.val.length = b.header.val := hs5_len.trans hs4_len
      simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
      omega
  have hnf := TcpEffect.needs_full_header_val bR bM eR eM row b.plan
  by_cases hfull :
      ((b.plan.flags &&& arrive.SYN != 0#u8) || (row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) = true
  · rw [hfull] at hnf
    obtain ⟨outg, houtg, hhl⟩ := hhdr_full hnf
    have hhdr20 : 20 ≤ b.header.val := by have := hhl.2.2.1; omega
    obtain ⟨⟨s1, back1⟩, hs1, _, hs1_len, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
        out0 (by show b.header.val ≤ out0.length; rw [hout0_len, hready.len_eq]; omega))
    simp only at hs1_len hback1
    obtain ⟨r0, hr0, hp0⟩ := ok_of_spec
      (TcpSegmentRfc.begin_spec row.incarnation.ends.network outg
        (Array.to_slice (Std.Array.empty U8)) s1 (TcpEffect.writeText b))
    have hbeg : output.Conn.begin_syn bR bM eR eM row b s1 (TcpEffect.writeText b) = ok r0 :=
      (TcpEffect.begin_syn_effect bR bM eR eM row b s1 (TcpEffect.writeText b) r0).mpr
        (.mk houtg hr0)
    have hsum_some : ∃ sum s2, r0 = (some sum, s2) := by
      cases r0 with
      | mk osum s2 =>
        cases osum with
        | none =>
          exfalso
          have hemp : (Array.to_slice (Std.Array.empty U8)).length = 0 := by simp [Std.Array.empty]
          have hsl : Slice.len s1 = b.header := UScalar.eq_of_val_eq (by rw [Slice.len_val, hs1_len])
          rw [hemp, hsl] at hp0
          exact hp0.2 hhl
        | some sum => exact ⟨sum, s2, rfl⟩
    obtain ⟨sum, s2, rfl⟩ := hsum_some
    have hs2_len : s2.length = b.header.val := by
      rcases hp0 with ⟨_, hs2v, _⟩
      change s2.val.length = b.header.val
      have hopt : 20 + (TcpSegmentRfc.optBytesR outg.options).length +
          (Array.to_slice (Std.Array.empty U8)).val.length ≤ s1.length := by
        have hlen_opt := hhl.2.2.1
        have hdiv : (TcpSegmentRfc.optBytesR outg.options).length ≤
            ((TcpSegmentRfc.optBytesR outg.options).length + 0 + 3) / 4 * 4 := by omega
        have hemp : (Array.to_slice (Std.Array.empty U8)).val.length = 0 := by simp [Std.Array.empty]
        rw [hs1_len, hlen_opt, hemp]; omega
      rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ hopt]
      exact hs1_len
    have hback1_len : (back1 s2).length = len.val := by
      change (back1 s2).val.length = len.val
      rw [hback1]
      have hs2_v : s2.val.length = b.header.val := hs2_len
      change out0.val.length = len.val at hout0_len
      simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
      rw [hout0_len, hready.len_eq]
      omega
    have hh : TcpEffect.OutputWriteHeader bR bM eR eM row b out0 (some sum, back1 s2) :=
      .full hnf (by simpa only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using hs1) hbeg
    obtain ⟨out_fin, htail, hfin_len⟩ := htail_step (back1 s2) sum hback1_len hhdr20
    exact ⟨out_fin,
      (TcpEffect.output_write_effect bR bM eR eM row b out0 (true, out_fin)).mpr
        (.written hi1 hlen_eq hh htail), hfin_len⟩
  · have hfalse :
        ((b.plan.flags &&& arrive.SYN != 0#u8) || (row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hfull
    rw [hfalse] at hnf
    have hhdr_v := hhdr_fast hnf
    have hhdr20 : 20 ≤ b.header.val := by
      cases hs : row.incarnation.agreed.stamps <;> simp [hs] at hhdr_v <;> omega
    have hack : ∃ ack : U32, TcpEffect.OutputWriteAck row b.plan ack := by
      by_cases ha : (b.plan.flags &&& arrive.ACK != 0#u8) = true
      · obtain ⟨w, hw, _⟩ := wire_total row.incarnation.recv.next
        exact ⟨w, .ack ha hw⟩
      · exact ⟨0#u32, .no_ack (Bool.eq_false_iff.mpr ha)⟩
    obtain ⟨ack, hack⟩ := hack
    obtain ⟨sq32, hsq32, _⟩ := wire_total b.plan.seq
    obtain ⟨⟨s1, back1⟩, hs1, _, hs1_len, hback1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
        out0 (by show b.header.val ≤ out0.length; rw [hout0_len, hready.len_eq]; omega))
    simp only at hs1_len hback1
    have hbase_bound : row.incarnation.tx_base_sum.val < 137438953472 := by
      obtain ⟨pc, hpc, hsum⟩ := hready.tx_ok.1
      change fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc at hpc
      change row.incarnation.tx_base_sum.val = pc.val + row.incarnation.ends.local_port.val +
        row.incarnation.ends.remote_port.val at hsum
      have hpc_v : pc.val < 68719476743 := pseudo_const_bound row.incarnation.ends.network pc hpc
      have hp1 : row.incarnation.ends.local_port.val ≤ 65535 := by
        have := row.incarnation.ends.local_port.hBounds; simp [U16.max] at this; omega
      have hp2 : row.incarnation.ends.remote_port.val ≤ 65535 := by
        have := row.incarnation.ends.remote_port.hBounds; simp [U16.max] at this; omega
      omega
    have hts : ∃ ts : Option (U32 × U32),
        TcpEffect.OutputWriteTimestamps bR bM eR eM row ts ∧
        s1.length = if ts.isSome then 32 else 20 := by
      cases hs : row.incarnation.agreed.stamps
      · exact ⟨none, .off hs, by simp [hs, hs1_len, hhdr_v]⟩
      · obtain ⟨ts_v, hts_v⟩ := tx_tsval_total bR bM eR eM row
        exact ⟨some (ts_v, row.incarnation.ts_recent), .on hs hts_v, by simp [hs, hs1_len, hhdr_v]⟩
    obtain ⟨ts, hts, hhdr_sz⟩ := hts
    have hpkt_sz : s1.length + (TcpEffect.writeText b).val ≤ row.incarnation.tx_max_len.val := by
      rw [hs1_len]; exact htot_le
    obtain ⟨sum, s3, hbeg, hs3_len⟩ := TcpLayerSegmentOut.begin_established_total
      row.incarnation.tx_base_sum row.incarnation.tx_max_len
      row.incarnation.ends.local_port row.incarnation.ends.remote_port
      sq32 ack b.plan.flags b.window ts s1 (TcpEffect.writeText b)
      hbase_bound hml_hi hhdr_sz hpkt_sz
    have hback1_len : (back1 s3).length = len.val := by
      change (back1 s3).val.length = len.val
      rw [hback1]
      have hs3_v : s3.val.length = b.header.val := hs3_len.trans hs1_len
      change out0.val.length = len.val at hout0_len
      simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]
      rw [hout0_len, hready.len_eq]
      omega
    have hh : TcpEffect.OutputWriteHeader bR bM eR eM row b out0 (some sum, back1 s3) :=
      .established hnf hack hts hsq32
        (by simpa only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using hs1) hbeg
    obtain ⟨out_fin, htail, hfin_len⟩ := htail_step (back1 s3) sum hback1_len hhdr20
    exact ⟨out_fin,
      (TcpEffect.output_write_effect bR bM eR eM row b out0 (true, out_fin)).mpr
        (.written hi1 hlen_eq hh htail), hfin_len⟩

end Section3_WriteTotalAndReading

end TcpLayerTopTimersRowUnsent
