import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.BeginSyn

/-! # TcpLayerTopTimersRowEmitResidual: the SYN,ACK Timestamps readback -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts emitCallsEvs)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

/-! ## Section 5: `<SYN,ACK>` Timestamps Readback & `IncReopens` (`SynAckTsAndReopens`) -/

section SynAckTsAndReopens

/-- On any `<SYN,ACK>` segment (`SYN ≠ 0 ∧ ACK ≠ 0`), `output.Conn.options` sets
`options.timestamps.isSome` to `(match c.incarnation.agreed.stamps with | .On => true | .Off => false)`. -/
theorem options_ts_of_syn_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (has_text : Bool)
    (opts : fictionet_proto_tcp.segment.Summary)
    (hsyn : (flags &&& arrive.SYN) ≠ 0#u8)
    (hack : (flags &&& arrive.ACK) ≠ 0#u8)
    (h : output.Conn.options bR bM eR eM c flags has_text = ok opts) :
    opts.timestamps.isSome = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
  have hsyn_ne : ((flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn
  have hack_ne : decide ((flags &&& arrive.ACK) = 0#u8) = false := decide_eq_false hack
  match (TcpEffect.options_effect bR bM eR eM c flags has_text opts).mp h with
  | .no_sack (not_syn := hns) ..
  | .sack_zero_cap (not_syn := hns) ..
  | .sack_filled (not_syn := hns) .. =>
    rw [hsyn_ne] at hns
    cases hns
  | .syn (base_run := hbase) .. =>
    match hbase with
    | .no_timestamps (no_ts := hno) .. =>
      simp only [TcpEffect.optionsStampsOn, TcpEffect.optionsSynOnly, hsyn_ne, hack_ne,
        Bool.true_and, Bool.false_and, Bool.or_false] at hno
      cases hst : c.incarnation.agreed.stamps <;> simp [hst] at hno ⊢
      rfl
    | .with_timestamps (has_ts := hhas) .. =>
      simp only [TcpEffect.optionsStampsOn, TcpEffect.optionsSynOnly, hsyn_ne, hack_ne,
        Bool.true_and, Bool.false_and, Bool.or_false] at hhas
      cases hst : c.incarnation.agreed.stamps <;> simp [hst] at hhas ⊢

/-- On any `<SYN,ACK>`, `output.Conn.outgoing` preserves `options.timestamps.isSome = stamps_on`. -/
theorem outgoing_ts_of_syn_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (hsyn : (pl.flags &&& arrive.SYN) ≠ 0#u8)
    (hack : (pl.flags &&& arrive.ACK) ≠ 0#u8)
    (h : output.Conn.outgoing bR bM eR eM c pl win = ok o) :
    o.options.timestamps.isSome = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
  match (TcpEffect.outgoing_effect bR bM eR eM c pl win o).mp h with
  | .mk (options_ok := hopts) .. =>
    exact options_ts_of_syn_ack bR bM eR eM c pl.flags (pl.text > 0#u64) _ hsyn hack hopts

private theorem tsValues_optsOf_isEmpty (s : fictionet_proto_tcp.segment.Summary) :
    (!((TcpSegmentRfc.optsOf s).filterMap (fun | TcpOption.timestamps v e => some (v, e) | _ => none)).isEmpty) =
      s.timestamps.isSome := by
  unfold TcpSegmentRfc.optsOf
  simp only [List.filterMap_append]
  cases s.mss <;> cases s.window_scale <;> cases s.sack_permitted <;> cases s.timestamps <;>
    (split <;> simp)

/-- **Unconditional `<SYN,ACK>` Timestamps option readback** from `output.Conn.write` and `Encodes`:
for any `<SYN,ACK>` segment written by `output.Conn.write`, `(!seg.tsValues.isEmpty)` equals
`(match c.incarnation.agreed.stamps with | .On => true | .Off => false)`. -/
theorem write_syn_ack_ts_iff {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : TcpProtoSpec.Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (_hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet c.ends.network) seg (tcpOcts out'.val))
    (hsyn_bit : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_iff : seg.header.flags.ack = true ↔ (b.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (hsa : seg.isSynAck = true) :
    (!seg.tsValues.isEmpty) = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
  have hsyn_t : seg.header.flags.syn = true := by
    unfold Segment.isSynAck at hsa; simp only [Bool.and_eq_true] at hsa; exact hsa.1
  have hack_t : seg.header.flags.ack = true := by
    unfold Segment.isSynAck at hsa; simp only [Bool.and_eq_true] at hsa; exact hsa.2
  have hb1 : b.plan.flags.val.testBit 1 = true := hsyn_bit.symm.trans hsyn_t
  have hsyn_ne : (b.plan.flags &&& arrive.SYN) ≠ 0#u8 := by
    intro h0
    have hv := congrArg UScalar.val h0; rw [UScalar.val_and] at hv
    have hs2 : arrive.SYN.val = 2 ^ 1 := arrive.SYN_val
    rw [hs2, Nat.and_two_pow, hb1] at hv; simp at hv
  have hack_ne : (b.plan.flags &&& arrive.ACK) ≠ 0#u8 := hack_iff.mp hack_t
  have htxt_le : b.plan.text.val ≤ 65535 := by
    obtain ⟨_, htot_le, _, _, _⟩ :=
      build_header_and_len iR iM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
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
  let text : Usize := TcpEffect.writeText b
  have htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq]; rfl
  have hsyn_cond : ((b.plan.flags &&& arrive.SYN) != 0#u8) = true := bne_iff_ne.mpr hsyn_ne
  generalize hres : (true, out') = res at hwr
  match (TcpEffect.output_write_effect iR iM eR eM c b out res).mp hwr with
  | .bad_length .. => cases (Prod.mk.inj hres).1
  | .header_none .. => cases (Prod.mk.inj hres).1
  | .written (totalLen := i1) (sum0 := sum) (out1 := outMid) (out2 := out2_res)
      (len_ok := hi1) (len_eq := hne) (header_run := hhdr) (tail_run := htail) =>
    have hout_eq : out' = out2_res := (Prod.mk.inj hres).2
    have hi1v := add_ok _ _ _ hi1
    have hol : out.length = b.header.val + text.val := by
      have : out.length = (Slice.len out).val := rfl
      rw [this, hne, hi1v]
    generalize hHeader : (some sum, outMid) = headerResult at hhdr
    match hhdr with
    | .established (not_full := hw) .. =>
      rw [TcpEffect.needs_full_header_val, hsyn_cond, Bool.true_or, Result.ok.injEq] at hw
      cases hw
    | .full (hdr := s1) (hdr1 := s2) (slice_hdr := hs1) (begin_syn_ok := hbeg) .. =>
      obtain ⟨sumEq, midEq⟩ := Prod.mk.inj hHeader
      rw [← sumEq] at hbeg
      rw [midEq] at htail
      match (TcpEffect.begin_syn_effect iR iM eR eM c b s1 (TcpEffect.writeText b) (some sum, s2)).mp hbeg with
      | .mk (outgoing := o) (outgoing_ok := ho) (begin_ok := hbeg') =>
        have hts_o := outgoing_ts_of_syn_ack iR iM eR eM c b.plan b.window o hsyn_ne hack_ne ho
        obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, hback⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
            (by show b.header.val ≤ out.length; omega))
        rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
        obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1); subst e1 e2
        have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
        obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
          (Std.Array.empty U8).to_slice s1' text)
        rw [hbeg'] at hr0; obtain rfl := ok_inj hr0; simp only [hemp] at hp0
        obtain ⟨hhl, hs2v, hhs⟩ := hp0
        -- Reconstruct `s4` and `seg = WireRoundTrip.sent _ (segOf o [] s4.val)`
        have hs2l : s2.val.length = b.header.val := by
          rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
            simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; simp only [List.length_nil]; omega)]
          exact hs1l
        have hout1_base : (back' s2).val = s2.val ++ out.val.drop b.header.val := by
          rw [hback]; unfold List.setSlice!
          simp only [List.take_zero, List.nil_append, Nat.zero_add]
          rw [show min s2.val.length (out.val.length - 0) = b.header.val by simp only [Slice.length] at hol; omega,
            List.take_of_length_le (by omega)]
        have seal_done : ∀ (out1 s4 : Slice U8) (sum1 : fictionet_codec.checksum.Internet)
            (s5 s6 : Slice U8) (back2 : Slice U8 → Slice U8),
            out1.val = s2.val ++ s4.val →
            s4.val.length = text.val →
            sum1 = s4.val.foldl CodecMeaning.ibyte sum →
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1 { «end» := b.header } = ok (s5, back2) →
            fictionet_proto_tcp.segment.seal s5 sum1 = ok s6 →
            out' = back2 s6 →
            (!seg.tsValues.isEmpty) = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
          intro out1 s4 sum1 s5 s6 back2 hout2 hs4len hsum1 hs5 hs6 hret
          rw [hret] at hencs
          obtain ⟨⟨s5', back2'⟩, hs5', hs5v, _, hback2⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out1
              (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
          rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
          obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs5); subst e1 e2
          have hs52 : s5' = s2 := by
            apply Slice.ext; have : s5'.val = out1.val.slice 0 b.header.val := hs5v
            rw [this, hout2, List.slice]; simp only [List.drop_zero, Nat.sub_zero]; rw [List.take_left' hs2l]
          rw [hs52] at hs6
          have hbh_ge : 20 ≤ b.header.val := by
            have hhl0 := hhl
            simp only [TcpSegmentRfc.HlOut, Slice.len_val, Slice.length] at hhl0
            have hs1l' : s1'.val.length = b.header.val := hs1l
            rw [hs1l'] at hhl0
            omega
          have hs6l : s6.val.length = b.header.val :=
            (TcpLayerSegmentOut.seal_length _ _ _ (by show 18 ≤ s2.val.length; rw [hs2l]; omega) hs6).trans hs2l
          have hout3 : (back2' s6).val = s6.val ++ s4.val := by
            rw [hback2, hout2]; unfold List.setSlice!
            simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
            rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
              List.take_of_length_le (by omega), List.drop_left' hs2l]
          have hh3 := CodecMeaning.holds_foldl s4.val _ _ hhs; rw [← hsum1] at hh3
          obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
          obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
            (TcpSegmentRfc.put16_spec s2 16#usize csum (by show 16 + 2 ≤ s2.val.length; rw [hs2l]; omega))
          have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
            unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
          rw [hs6] at hseal_eq; obtain rfl := ok_inj hseal_eq
          have hhl' := hhl; simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
          obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
          have hnet_eq : TcpSegmentRfc.netOf c.ends.network = rowNet c.ends.network := by cases c.ends.network <;> rfl
          have henc : tcpOcts (s6.val ++ s4.val) =
              TcpProtoSpec.WireRoundTrip.encode (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) := by
            have hx0 : TcpSegmentRfc.tb ([] : List U8) = TcpProtoSpec.WireRoundTrip.optionBytes [] := rfl
            change TcpSegmentRfc.tb (s6.val ++ s4.val) = _
            rw [← hnet_eq, hseal_val, hcsum_val, hs2v, show (16#usize : Usize).val = 16 from rfl, ← hs4len]
            unfold TcpSegmentRfc.hdrR
            exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
              s1'.length (by simpa using hlen_opt)
          have hencs_s : TcpProtoSpec.Encodes (rowNet c.ends.network)
              (TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val))
              (tcpOcts (back2' s6).val) := by
            rw [hout3, henc]
            have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack; simp only [List.append_nil, List.length_nil] at hal
            apply TcpProtoSpec.WireRoundTrip.encode_encodes
            · refine ⟨fun x hxm => by simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm; exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm,
                by simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega⟩
            · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length, TcpProtoSpec.fixedHeaderLen]
              rw [hal, hs4len, ← hnet_eq]; exact Nat.le_trans (by omega) hmax_opt
          have hseg_eq : seg = TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val) :=
            Except.ok.inj (hencs.1.symm.trans hencs_s.1)
          rw [hseg_eq]
          have hts_sent : (TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) (TcpSegmentRfc.segOf o [] s4.val)).tsValues =
              (TcpSegmentRfc.segOf o [] s4.val).tsValues := rfl
          rw [hts_sent]
          unfold Segment.tsValues TcpSegmentRfc.segOf
          simp only [List.append_nil]
          exact (tsValues_optsOf_isEmpty o.options).trans hts_o
        match htail with
        | .with_text (body := s3) (body1 := s6) (hdrSeal := s5) (hdrSealed := s6_seal)
            (backBody := back1) (backSeal := back2) (sum1 := sum1)
            (slice_body := hs3) (copy_ok := hcp) (slice_seal := hs5) (seal_ok := hs6) .. =>
          obtain ⟨⟨s3', back1'⟩, hs3', hs3v, _, hback1⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
              (back' s2) (by show b.header.val ≤ (back' s2).val.length; rw [hout1_base]; simp; omega))
          rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
          obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs3); subst e1 e2
          have hlen3 : s3'.val.length = text.val := by
            have : s3'.val = (back' s2).val.drop b.header.val := by simpa using hs3v
            rw [this, hout1_base, List.drop_left' hs2l]; simp only [List.length_drop, Slice.length] at hol ⊢; omega
          obtain ⟨_, _, _, hlen6, hfold6⟩ :=
            TcpLayerSegmentOut.copy_text_facts iR iM eR eM c sum _ s3' sum1 s6 (by show s3'.val.length + 8 ≤ Usize.max; omega) hcp
          have hlen6' : s6.val.length = text.val := hlen6.trans hlen3
          have hout2 : (back1' s6).val = s2.val ++ s6.val := by
            rw [hback1, hout1_base]; unfold List.setSlice!; dsimp only
            rw [List.take_left' hs2l, show min s6.val.length ((s2.val ++ out.val.drop b.header.val).length - b.header.val) = text.val by
              simp only [List.length_append, List.length_drop, Slice.length] at hol ⊢; omega,
              List.take_of_length_le (by omega),
              List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_drop, Slice.length] at hol ⊢; omega),
              List.append_nil]
          exact seal_done (back1' s6) s6 sum1 s5 s6_seal back2 hout2 hlen6' hfold6 hs5 hs6 hout_eq
        | .empty_text (hdrSeal := s5) (hdrSealed := s6_seal) (backSeal := back2)
            (zero_text := ht0') (slice_seal := hs5) (seal_ok := hs6) =>
          have ht0 : text.val = 0 := by show (TcpEffect.writeText b).val = 0; rw [ht0']; rfl
          have hout2 : (back' s2).val = s2.val ++ ((Std.Array.empty U8).to_slice).val := by
            rw [hemp, List.append_nil, hout1_base, List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega),
              List.append_nil]
          exact seal_done (back' s2) (Std.Array.empty U8).to_slice sum s5 s6_seal back2
            hout2 (by rw [hemp]; simp [ht0]) (by rw [hemp]; rfl) hs5 hs6 hout_eq

/-- **`RowEmitStepResidual.syn_ack_ts` discharge**: unconditionally proves retransmitted `<SYN,ACK>`
consistency from `write_syn_ack_ts_iff` + `RowMatchesInc.agreed_sync` + `AgreedOk`, reducing
only the first passive `<SYN,ACK>` (`none` branch) to `inc.agreed.tsOk = (passiveSynOffer ... && !syn.tsValues.isEmpty)`. -/
theorem syn_ack_ts_after_emit {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {b : output.Built} {len : Usize} {out out' : Slice U8} {seg : TcpProtoSpec.Segment}
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hsyn_bit : seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_iff : seg.header.flags.ack = true ↔ (b.plan.flags &&& arrive.ACK) ≠ 0#u8)
    (_hff : PlanFlagFacts row b.plan)
    (hprev_ts : ∀ first, (txs inc.proto).find? (fun u => u.seg.isSynAck) = some first →
      (!first.seg.tsValues.isEmpty) = inc.agreed.tsOk)
    (hfirst_ts : (txs inc.proto).find? (fun u => u.seg.isSynAck) = none →
      seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        inc.agreed.tsOk = (passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened && !syn.tsValues.isEmpty)) :
    seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
           | some first => !first.seg.tsValues.isEmpty
           | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
               !syn.tsValues.isEmpty) := by
  intro hsa noInitial syn hsyn_peer
  have hbuf : ∃ st, bR.as_ref row.send_buffer.storage = ok st := ⟨_, lwB.as_ref row.send_buffer.storage⟩
  have hts_row := write_syn_ack_ts_iff bR bM eR eM row b len out out' seg ready hspan hbuf
    hwr hencs hsyn_bit hack_iff hsa
  have hnss : row.state ≠ .SynSent := by
    intro hss
    have hno_ack : b.plan.flags.val.testBit 1 = true → False := by
      intro _
      have := hrm0.syn_sent_syns hss
      -- In `SynSent`, `plan` calls `plan_syn arrive.SYN` (which has ACK = false) or `plan_ack` (which has SYN = false)!
      have hps_none : peerSyn inc.proto = none := by
        have hp := hrm0.phase_eq; unfold rowPhase at hp; rw [hss] at hp
        unfold phase at hp
        cases hp0 : peerSyn inc.proto with
        | none => rfl
        | some ps =>
          rw [hp0] at hp
          simp only [Option.isSome_some, Bool.true_and, ↓reduceIte] at hp
          split at hp <;> split at hp <;> cases hp
      unfold peerInitialSyn at hsyn_peer
      unfold peerSyn at hps_none
      cases hf : (rxs inc.proto).find? (fun r => r.seg.isSyn && r.d.action == .process) with
      | none =>
        have hmem := List.mem_of_find?_eq_some (Option.map_eq_some_iff.mp hsyn_peer).choose_spec.1
        have hpred := List.find?_some (Option.map_eq_some_iff.mp hsyn_peer).choose_spec.1
        have hnone := List.find?_eq_none.mp hf _ hmem
        simp only [Bool.and_eq_true, beq_iff_eq, Segment.isInitialSyn] at hpred
        simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hnone
        exact hnone hpred.1.1 hpred.2
      | some _ => rw [hf] at hps_none; cases hps_none
    exact hno_ack (hsyn_bit.symm.trans (by unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true .. |>.mp hsa).1))
  have hag_ts : inc.agreed.tsOk = (match row.agreed.stamps with | .On => true | .Off => false) :=
    (hrm0.agreed_sync ready.live hnss).2.2.2.1
  rw [hts_row, ← hag_ts]
  cases hfind : (txs inc.proto).find? (fun u => u.seg.isSynAck) with
  | some first => exact (hprev_ts first hfind).symm
  | none => exact hfirst_ts hfind hsa noInitial syn hsyn_peer

end SynAckTsAndReopens

#print axioms options_ts_of_syn_ack

#print axioms outgoing_ts_of_syn_ack

#print axioms write_syn_ack_ts_iff

#print axioms syn_ack_ts_after_emit

end TcpLayerTopTimersRowEmitResidual
