import FictionetLayerTcp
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedSpec
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.BeginSyn
import TcpLayer.Effect.Output.NeedsFullHeader

/-! # Row emit: the urgent field `write` puts on the wire

`outgoing_urgent`: `output.Conn.outgoing` (output.rs) writes the urgent field
`min(SND.UP - SEG.SEQ, 65535)` under the URG guard (urgent pending, no SYN,
`SND.UNA <= SEG.SEQ < SND.UP`) and 0 otherwise. `write_urgent` carries it to the segment `write`
encodes, on the full-header path and on the established fast path. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopEmitSendUrgWire

section Wire

open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-- `outgoing` writes the urgent field `min(SND.UP - SEG.SEQ, 65535)` under the URG guard, and 0
otherwise (output.rs). -/
theorem outgoing_urgent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.urgent.val = if (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
        decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) then
      min (c.incarnation.send_cold.urgent.val - pl.seq.val) 65535 else 0 := by
  have hrun := (TcpEffect.outgoing_effect iR iM eR eM c pl win o).mp h
  clear h
  match hrun with
  | .mk (urgent_run := hurg) .. =>
    have hsyn : (pl.flags &&& arrive.SYN != 0#u8) = pl.flags.val.testBit 1 := by
      have h2 : (arrive.SYN : U8).val = 2 ^ 1 := arrive.SYN_val
      cases hb : pl.flags.val.testBit 1
      · simp only [bne_eq_false_iff_eq]
        apply UScalar.val_eq_imp_iff.mpr
        rw [UScalar.val_and, h2, Nat.and_two_pow, hb]; rfl
      · simp only [bne_iff_ne, ne_eq]
        intro e
        have := congrArg UScalar.val e
        rw [UScalar.val_and, h2, Nat.and_two_pow, hb] at this
        simp at this
    have hcond : TcpEffect.outgoingUrgentCond c pl =
        (c.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
          decide (c.incarnation.send.una.val ≤ pl.seq.val) &&
          decide (pl.seq.val < c.incarnation.send_cold.urgent.val)) := by
      unfold TcpEffect.outgoingUrgentCond
      rw [hsyn]
      simp only [Bool.not_eq_true, TcpLayerTopTimersTickRow.uscalar_ge_iff,
        TcpLayerTopTimersTickRow.uscalar_gt_iff]
      cases pl.flags.val.testBit 1 <;> simp
    match hurg with
    | .off (cond_false := hfc) =>
      rw [hcond] at hfc
      simp only [hfc, Bool.false_eq_true, ↓reduceIte]
      rfl
    | .on (cond_true := htc) (sub_ok := hd) (min_ok := hm) =>
      rw [hcond] at htc
      have hdv := (sub_ok _ _ _ hd).2
      have hmv := TcpEffect.min64_val hm
      simp only [htc, ↓reduceIte]
      rw [UScalar.cast_val_eq, hmv, hdv]
      have h65 : min (c.incarnation.send_cold.urgent.val - pl.seq.val) (65535#u64 : U64).val ≤ 65535 :=
        min_le_right _ _
      simp only [UScalarTy.numBits] at h65 ⊢
      exact Nat.mod_eq_of_lt (by omega)

/-- Copy of the private `TcpLayerTopTimersRowEmitActive.finish_write_segOf_eq`: the octets `write`
finishes are the encoding of `segOf o`. -/
private theorem finish_write_segOf_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (o : fictionet_proto_tcp.segment.Outgoing)
    (out out' s1 s2 : Slice U8) (back : Slice U8 → Slice U8) (text : Usize)
    (sum : fictionet_codec.checksum.Internet)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hs1l : s1.length = b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hhl : TcpSegmentRfc.HlOut c.ends.network o 0 text.val (some (Slice.len s1)))
    (hs2v : s2.val = TcpSegmentRfc.hdrR o [] s1.length)
    (hsum : CodecMeaning.Holds sum
      (TcpSegmentRfc.pseudoBytes c.ends.network (s1.length + text.val) ++ s2.val))
    (h : (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out')) :
    ∃ (pay : List U8),
      Encodes (rowNet c.ends.network)
        (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay))
        (tcpOcts out'.val) := by
  have hs2l : s2.val.length = b.header.val := by
    rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl
      simp only [List.length_nil]; omega)]
    exact hs1l
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by
      simp only [Slice.length] at hol; omega, List.take_of_length_le (by omega)]
  obtain ⟨⟨out1, sum1⟩, hmid, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hmid_facts : ∃ (s4 : Slice U8),
      out1.val = s2.val ++ s4.val ∧ s4.val.length = text.val ∧
      sum1 = s4.val.foldl CodecMeaning.ibyte sum := by
    split at hmid
    · obtain ⟨i2, hi2, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3', back1'⟩, hs3', hs3v, _, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by show b.header.val ≤ (back s2).val.length; rw [hout1_base]; simp; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
      obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3); subst e3 e4
      obtain ⟨⟨sum1', s4⟩, hct, hmid⟩ := bind_ok_inv hmid
      obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hmid); subst e5 e6
      have hs3val : s3'.val = out.val.drop b.header.val := by
        have : s3'.val = (back s2).val.drop b.header.val := hs3v
        rw [this, hout1_base, List.drop_left' hs2l]
      have hs3len : s3'.length = text.val := by
        show s3'.val.length = _; rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
      obtain ⟨_, _, _, hs4l, hsum1⟩ :=
        TcpLayerSegmentOut.copy_text_facts iR iM eR eM _ _ _ _ _ _
          (by rw [hs3len, htv]; exact hsz) hct
      have hs4len : s4.val.length = text.val := by rw [hs4l, hs3len]
      have hback1' : ∀ s', (back1' s').val = (back s2).val.setSlice! b.header.val s'.val := hback1
      have hout2 : (back1' s4).val = s2.val ++ s4.val := by
        rw [hback1', hout1_base,
          CodecMeaning.setSlice_eq _ _ _ (by simp; simp only [Slice.length] at hol; omega),
          List.take_left' hs2l,
          List.drop_eq_nil_of_le (by simp; simp only [Slice.length] at hol; omega),
          List.append_nil]
      exact ⟨s4, hout2, hs4len, hsum1⟩
    · rename_i hle0
      have ht0 : text.val = 0 := by
        have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr hle0
        change ¬ 0 < text.val at this; omega
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hmid); subst e1 e2
      have hdrop0 : out.val.drop b.header.val = [] :=
        List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega)
      refine ⟨(Std.Array.empty U8).to_slice, ?_, ?_, ?_⟩
      · rw [hout1_base, hdrop0]; simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
      · simp [Std.Array.empty]
  obtain ⟨s4, hout2, hs4len, hsum1⟩ := hmid_facts
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, _, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5); subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = out1.val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]; simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_left' hs2l]
  obtain ⟨s6, hs6, h⟩ := bind_ok_inv h
  rw [hs52] at hs6
  have hs6l : s6.val.length = b.header.val := by
    have := TcpLayerSegmentOut.seal_length _ _ _ (by
      show 18 ≤ s2.val.length; rw [hs2l]
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega) hs6
    exact this.trans hs2l
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  have hback2' : ∀ s', (back2' s').val = out1.val.setSlice! 0 s'.val := hback2
  have hout3 : (back2' s6).val = s6.val ++ s4.val := by
    rw [hback2', hout2]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2l]
  have hh3 := CodecMeaning.holds_foldl s4.val _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have h16 : (16#usize : Usize).val = 16 := rfl
  have hbh20 : 20 ≤ b.header.val := by
    have hlen := hhl.2.2.1
    rw [Slice.len_val] at hlen
    have hs1v : s1.val.length = b.header.val := hs1l
    omega
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum (by
      show (16#usize : Usize).val + 2 ≤ s2.val.length
      rw [h16, hs2l]; omega))
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hs6] at hseal_eq; obtain rfl := ok_inj hseal_eq
  have hhl' := hhl
  simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
  obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
  have hnet_eq : TcpSegmentRfc.netOf c.ends.network = rowNet c.ends.network := by
    cases c.ends.network <;> rfl
  have henc : tcpOcts (s6.val ++ s4.val) =
      WireRoundTrip.encode (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) := by
    have hx0 : TcpSegmentRfc.tb ([] : List U8) = WireRoundTrip.optionBytes [] := rfl
    change TcpSegmentRfc.tb (s6.val ++ s4.val) = _
    rw [← hnet_eq, hseal_val, hcsum_val, hs2v, h16, ← hs4len]
    unfold TcpSegmentRfc.hdrR
    exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
      s1.length (by simpa using hlen_opt)
  refine ⟨s4.val, ?_⟩
  rw [hout3, henc]
  have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack
  simp only [List.append_nil, List.length_nil] at hal
  apply WireRoundTrip.encode_encodes
  · refine ⟨?_, ?_⟩
    · intro x hxm
      simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm
      exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm
    · simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega
  · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length]
    rw [hal, hs4len, ← hnet_eq]
    exact Nat.le_trans (by omega) hmax_opt

/-- The urgent field `write` puts on the wire: `outgoing`'s on the full-header path, and 0 on the
established fast path, where no urgent data is pending (`ColdTxSound`). -/
theorem write_urgent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    seg.header.urgent.toNat = if (c.incarnation.send_cold.urgent_active && !b.plan.flags.val.testBit 1 &&
        decide (c.incarnation.send.una.val ≤ b.plan.seq.val) &&
        decide (b.plan.seq.val < c.incarnation.send_cold.urgent.val)) then
      min (c.incarnation.send_cold.urgent.val - b.plan.seq.val) 65535 else 0 := by
  have htxt_le : b.plan.text.val ≤ 65535 := by
    obtain ⟨_, htot_le, _, _, _⟩ :=
      TcpLayerTopTimersBurstHost.build_header_and_len iR iM eR eM c b.plan b
        ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1; have h2 := (hspan hp).2.1
        have h3 : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      rw [htv] at htot_le; omega
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  generalize hres : (true, out') = res at hwr
  match (TcpEffect.output_write_effect iR iM eR eM c b out res).mp hwr with
  | .bad_length .. => cases hres
  | .header_none .. => cases hres
  | .written (totalLen := totalLen) (sum0 := sum) (out1 := outMid)
      (len_ok := hi1) (len_eq := hlen_eq) (header_run := hhdr) (tail_run := htail) =>
    obtain rfl := (Prod.mk.inj hres).2
    have hi1v := add_ok _ _ _ hi1
    have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val =
        b.plan.text.val % 2 ^ System.Platform.numBits := by rw [UScalar.cast_val_eq]; rfl
    have hol : out.length = b.header.val + (TcpEffect.writeText b).val := by
      have hlv : (Slice.len out).val = totalLen.val := congrArg UScalar.val hlen_eq
      rw [Slice.len_val] at hlv
      exact hlv.trans hi1v
    have finish_of_tail : ∀ (o : fictionet_proto_tcp.segment.Outgoing)
        (s1' s2 : Slice U8) (back' : Slice U8 → Slice U8),
        outMid = back' s2 →
        s1'.length = b.header.val →
        (∀ s', (back' s').val = out.val.setSlice! 0 s'.val) →
        TcpSegmentRfc.HlOut c.ends.network o 0 (TcpEffect.writeText b).val (some (Slice.len s1')) →
        s2.val = TcpSegmentRfc.hdrR o [] s1'.length →
        CodecMeaning.Holds sum
          (TcpSegmentRfc.pseudoBytes c.ends.network (s1'.length + (TcpEffect.writeText b).val) ++ s2.val) →
        ∃ (pay : List U8),
          Encodes (rowNet c.ends.network)
            (WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay))
            (tcpOcts out'.val) := by
      intro o s1' s2 back' houtMid hs1l hback hhl hs2v hsum
      refine finish_write_segOf_eq iR iM eR eM c b o out out' s1' s2 back' (TcpEffect.writeText b) sum
        hol htv hsz hs1l hback hhl hs2v hsum ?_
      rw [houtMid] at htail
      cases htail with
      | with_text hgt hsub hsbody hcopy hsseal hseal =>
        simp only [hgt, ↓reduceIte]
        rw [hsub, bind_ok, hsbody, bind_ok]
        simp only [uncurry_apply_pair]
        rw [hcopy, bind_ok]
        simp only [uncurry_apply_pair, bind_ok]
        simp only [hsseal, bind_ok, uncurry_apply_pair, hseal]
      | empty_text hz hsseal hseal =>
        have hngt : ¬ (TcpEffect.writeText b > 0#usize) := by
          rw [hz]; exact Nat.not_lt_zero 0
        simp only [hngt, ↓reduceIte, bind_ok, uncurry_apply_pair]
        simp only [hsseal, bind_ok, uncurry_apply_pair, hseal]
    match hhdr with
    | .full (hdr := s1) (hdr1 := s2) (back := back) (slice_hdr := hs1) (begin_syn_ok := hbeg) .. =>
      obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
      match (TcpEffect.begin_syn_effect iR iM eR eM c b s1' (TcpEffect.writeText b) (some sum, s2)).mp hbeg with
      | .mk (outgoing := o) (outgoing_ok := ho) (begin_ok := hbeg) =>
        have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
        obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
          (Std.Array.empty U8).to_slice s1' (TcpEffect.writeText b))
        rw [hbeg] at hr0; obtain rfl := ok_inj hr0
        simp only [hemp] at hp0; obtain ⟨hhl, hs2v, hhs⟩ := hp0
        obtain ⟨pay, hencs_s⟩ := finish_of_tail o s1' s2 back' rfl hs1l hback hhl hs2v hhs
        have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] pay) :=
          Except.ok.inj (hencs.1.symm.trans hencs_s.1)
        subst hseg_eq
        rw [← outgoing_urgent iR iM eR eM c b.plan b.window o ho]
        exact TcpSegmentRfc.u16_toNat o.urgent
    | .established (ack := ack) (seqWire := sq) (timestamps := timestamps)
        (hdr := s1) (hdr1 := s2) (back := back) (not_full := hnf)
        (slice_hdr := hs1) (begin_est_ok := hbeg) .. =>
      rw [TcpEffect.needs_full_header_val] at hnf
      have hor_f : ((b.plan.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) = false :=
        ok_inj hnf
      have hcm0 : (c.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
        have h2 := (Bool.or_eq_false_iff.mp hor_f).2
        have heq := bne_eq_false_iff_eq.mp h2
        have hv := congrArg UScalar.val heq
        rwa [UScalar.val_and] at hv
      have hcold_f : coldTx c = false := by
        by_contra hne_c
        exact ready.cold_tx_sound (Bool.eq_true_of_not_eq_false hne_c) hcm0
      have hurg_f : c.incarnation.send_cold.urgent_active = false := by
        unfold coldTx at hcold_f; simp only [Bool.or_eq_false_iff] at hcold_f; exact hcold_f.1.1.1.1.1.2
      obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
      obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
      obtain ⟨hhl, hs2v, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
        c.ends.network c.tx_base_sum pc c.tx_max_len
        c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1'
        (TcpEffect.writeText b) sum s2 hpc hbs ready.tx_ok.2 hbeg
      obtain ⟨pay, hencs_s⟩ := finish_of_tail _ s1' s2 back' rfl hs1l hback hhl hs2v hhs
      have hseg_eq : seg = WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf _ [] pay) :=
        Except.ok.inj (hencs.1.symm.trans hencs_s.1)
      subst hseg_eq
      rw [hurg_f]
      exact TcpSegmentRfc.u16_toNat 0#u16

end Wire

end TcpLayerTopEmitSendUrgWire
