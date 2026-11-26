import TcpLayerTopTimersBurstSent
import TcpLayerTopTimersReset
import TcpLayerTopTimersTickCalmMask
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopTimersSendEndpoint
import TcpLayerTopDataRing
import TcpLayerTopDataKept

/-!
# Phase 4 (`TcpLayerTopTimersBurstHost`): `write_ok_of_built`, `offer_burst_le`,
`choose_len_burst_le`, and Clauses 5–6 (`prepare_emit_burst_lt`, `prepare_unsent_burst_lt`)

Completes the `burst` termination measure for `Phase4Timers.progress_step`:
- `write_ok_of_built`: `output.Conn.write c b out` always returns `true` when `b`
  came from `output.Conn.build c pl` and `out.length = b.header + b.plan.text`.
- `built_len_le_65535`: any `b` returned by `output.Conn.build` has total segment
  length `≤ 65535`.
- `offer_burst_le`, `choose_rows_cold_burst_le`, `choose_len_burst_le`: host `burst`
  never increases across `Tcp.choose_len`, and whenever `s'.prepared = .Row at_`, the
  prepared row `c` is ready for `write_ok_of_built` and `sent_burst_lt`.
- `prepare_emit_burst_lt` (Clause 5) and `prepare_unsent_burst_lt` (Clause 6).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersBurst
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress
open TcpLayerTopTimersWake (far_val)
open TcpLayerTopDataKept (owedState_snoc_host pendingReports_snoc_host nonDecreasing_append_at latest_le_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

/-! ## 1. `write_ok_of_built` and `built_len_le_65535` -/

/-- One-way soundness of the `COLD_TX` summary bit. -/
def ColdTxSound {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  coldTx row = true → (row.cold_mask.val &&& conn.COLD_TX.val) ≠ 0

private theorem max_segment_len_val (net : fictionet_proto_tcp.segment.Network) (m : Usize)
    (h : fictionet_proto_tcp.segment.max_segment_len net = ok m) :
    m.val = TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ∧
    65515 ≤ m.val ∧ m.val ≤ 65535 := by
  cases net <;> unfold fictionet_proto_tcp.segment.max_segment_len at h <;>
    obtain rfl := ok_inj h <;>
    simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]

private theorem options_when_no_syn_no_early {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (has_text : Bool)
    (opts : fictionet_proto_tcp.segment.Summary)
    (hnosyn : (flags &&& arrive.SYN) = 0#u8)
    (hnoearly : c.recv.early.len = 0#usize)
    (h : output.Conn.options iR iM eR eM c flags has_text = ok opts) :
    (TcpSegmentRfc.optBytesR opts).length =
      (match c.agreed.stamps with | .On => 10 | .Off => 0) := by
  unfold output.Conn.options at h
  obtain ⟨opts0, hopts0, h⟩ := bind_ok_inv h
  have hopts0_eq : opts0 =
      { mss := none, window_scale := none, timestamps := none,
        sack_permitted := fictionet_proto_tcp.segment.Permitted.No,
        sack := Std.Array.repeat 4#usize { left := 0#u32, right := 0#u32 },
        sack_len := 0#u8 } := by
    unfold fictionet_proto_tcp.segment.Summary.absent at hopts0
    exact (ok_inj hopts0).symm
  obtain ⟨⟨s, st_on⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hst_eq : st_on = (match c.agreed.stamps with | .On => true | .Off => false) := by
    cases hs : c.agreed.stamps <;> rw [hs] at hst <;> exact (Prod.mk.inj (ok_inj hst)).2.symm
  simp only [lift, bind_ok, hnosyn, bne_self_eq_false, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨opts1, hopts1, h⟩ := bind_ok_inv h
  have hnoearly_f : (c.recv.early.len > 0#usize) = false := by rw [hnoearly]; decide
  simp only [lift, bind_ok, hnosyn, bne_self_eq_false, hnoearly_f, Bool.and_false,
    decide_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain rfl := ok_inj h
  cases hs : c.agreed.stamps
  · rw [hs] at hst_eq; subst hst_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hopts1
    obtain rfl := ok_inj hopts1
    rw [hopts0_eq]
    simp [TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR, TcpSegmentRfc.wsR,
      TcpSegmentRfc.tsR, TcpSegmentRfc.spR, TcpSegmentRfc.sackR]
  · rw [hs] at hst_eq; subst hst_eq
    simp only [↓reduceIte] at hopts1
    obtain ⟨v, _, hopts1⟩ := bind_ok_inv hopts1
    obtain rfl := ok_inj hopts1
    rw [hopts0_eq]
    simp [TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR, TcpSegmentRfc.wsR,
      TcpSegmentRfc.tsR, TcpSegmentRfc.spR, TcpSegmentRfc.sackR]

/-- Properties of a `Built` segment produced by `output.Conn.build`. -/
theorem build_header_and_len {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (hcm : ColdTxSound c)
    (htx : TxChecksumAndMtuOk c)
    (hb : output.Conn.build iR iM eR eM c pl = ok (some b)) :
    b.plan = pl ∧
    b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ c.tx_max_len.val ∧
    c.tx_max_len.val ≤ 65535 ∧
    (output.Conn.needs_full_header iR iM eR eM c pl = ok false →
      b.header.val = (match c.agreed.stamps with | .On => 32 | .Off => 20)) ∧
    (output.Conn.needs_full_header iR iM eR eM c pl = ok true →
      ∃ o, output.Conn.outgoing iR iM eR eM c pl b.window = ok o ∧
        TcpSegmentRfc.HlOut c.ends.network o 0 (UScalar.cast UScalarTy.Usize pl.text).val (some b.header)) := by
  have hplan := TcpLayerSegmentOut.build_facts iR iM eR eM c pl b hb
  obtain ⟨hml_val, hml_lo, hml_hi⟩ := max_segment_len_val c.ends.network c.tx_max_len htx.2
  unfold output.Conn.build at hb
  obtain ⟨win, _, hb⟩ := bind_ok_inv hb
  simp only [lift, bind_ok] at hb
  obtain ⟨nf, hnf, hb⟩ := bind_ok_inv hb
  cases nf with
  | true =>
    simp only [↓reduceIte] at hb
    obtain ⟨o_hl, ho_hl, hb⟩ := bind_ok_inv hb
    cases o_hl with
    | none => cases ok_inj hb
    | some hl =>
      obtain rfl := Option.some.inj (ok_inj hb)
      unfold output.Conn.full_header_len at ho_hl
      obtain ⟨outg, houtg, ho_hl⟩ := bind_ok_inv ho_hl
      obtain ⟨r_hl, hr_hl, hsp⟩ := ok_of_spec
        (TcpSegmentRfc.header_len_spec c.ends.network outg 0#usize (UScalar.cast UScalarTy.Usize pl.text))
      rw [hr_hl] at ho_hl
      obtain rfl := ok_inj ho_hl
      have hhl : TcpSegmentRfc.HlOut c.ends.network outg 0 (UScalar.cast UScalarTy.Usize pl.text).val (some hl) := hsp
      refine ⟨rfl, ?_, hml_hi, ?_, fun _ => ⟨outg, houtg, hhl⟩⟩
      · rw [hml_val]; exact hhl.2.2.2
      · intro hf; rw [hnf] at hf; cases ok_inj hf
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hnf_vals : (pl.flags &&& arrive.SYN) = 0#u8 ∧ (c.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
      unfold output.Conn.needs_full_header at hnf
      simp only [lift, bind_ok] at hnf
      have hf := ok_inj hnf
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
      exact ⟨hf.1, by have := congrArg UScalar.val hf.2; simpa [UScalar.val_and] using this⟩
    have hnoearly : c.recv.early.len = 0#usize := by
      by_contra hne
      have hpos : 0 < c.recv.early.len.val := by
        by_contra h0; apply hne; apply UScalar.eq_of_val_eq
        have h0v : (0#usize).val = 0 := rfl; omega
      have hct : coldTx c = true := by unfold coldTx; simp [hpos]
      exact hcm hct hnf_vals.2
    obtain ⟨⟨st_s, b1⟩, hst_s, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
    have hst_eq : st_s = c.agreed.stamps ∧
        b1 = (match c.agreed.stamps with | .On => true | .Off => false) := by
      cases hs : c.agreed.stamps <;> rw [hs] at hst_s <;>
        exact ⟨(Prod.mk.inj (ok_inj hst_s)).1.symm, (Prod.mk.inj (ok_inj hst_s)).2.symm⟩
    obtain ⟨rfl, rfl⟩ := hst_eq
    obtain ⟨hdr, hhdr, hb⟩ := bind_ok_inv hb
    have hhdr_v : hdr.val = (match c.agreed.stamps with | .On => 32 | .Off => 20) := by
      cases hs : c.agreed.stamps <;> rw [hs] at hhdr
      · simp only [Bool.false_eq_true, ↓reduceIte] at hhdr; obtain rfl := ok_inj hhdr; rfl
      · simp only [↓reduceIte] at hhdr; obtain rfl := ok_inj hhdr; rfl
    obtain ⟨rem, hrem, hb⟩ := bind_ok_inv hb
    obtain ⟨_, hrem_v⟩ := sub_ok 65515#usize hdr rem hrem
    have h65515 : (65515#usize).val = 65515 := rfl
    rw [h65515] at hrem_v
    split at hb
    · rename_i hle
      obtain rfl := Option.some.inj (ok_inj hb)
      have hlev : (UScalar.cast UScalarTy.Usize pl.text).val ≤ rem.val := hle
      refine ⟨rfl, ?_, hml_hi, fun _ => hhdr_v, fun ht => by rw [hnf] at ht; cases ok_inj ht⟩
      dsimp only; cases hs : c.agreed.stamps <;> rw [hs] at hhdr_v <;> omega
    · obtain ⟨o_hl, ho_hl, hb⟩ := bind_ok_inv hb
      cases o_hl with
      | none => cases ok_inj hb
      | some hl =>
        obtain rfl := Option.some.inj (ok_inj hb)
        unfold output.Conn.full_header_len at ho_hl
        obtain ⟨outg, houtg, ho_hl⟩ := bind_ok_inv ho_hl
        obtain ⟨r_hl, hr_hl, hsp⟩ := ok_of_spec
          (TcpSegmentRfc.header_len_spec c.ends.network outg 0#usize (UScalar.cast UScalarTy.Usize pl.text))
        rw [hr_hl] at ho_hl
        obtain rfl := ok_inj ho_hl
        have hhl : TcpSegmentRfc.HlOut c.ends.network outg 0 (UScalar.cast UScalarTy.Usize pl.text).val (some hl) := hsp
        have hopts_len : (TcpSegmentRfc.optBytesR outg.options).length =
            (match c.agreed.stamps with | .On => 10 | .Off => 0) := by
          unfold output.Conn.outgoing at houtg
          simp only [lift, bind_ok] at houtg
          obtain ⟨⟨s1, _⟩, hs1, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          have hs1_eq : s1 = c := by
            split at hs1
            · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1; exact (Prod.mk.inj (ok_inj hs1)).1.symm
            · exact (Prod.mk.inj (ok_inj hs1)).1.symm
          rw [hs1_eq] at houtg
          obtain ⟨⟨e_a, _⟩, hea, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          have hea_eq : e_a = c.agreed.ecn := by
            cases he : c.agreed.ecn <;> rw [he] at hea <;> exact (Prod.mk.inj (ok_inj hea)).1.symm
          obtain ⟨⟨e_e, _⟩, hee, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          have hee_eq : e_e = c.ecn.enabled := by
            cases he : c.ecn.enabled <;> rw [he] at hee <;> exact (Prod.mk.inj (ok_inj hee)).1.symm
          obtain ⟨⟨snd_s, _⟩, hsnd, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          have hsnd_eq : snd_s = c.send := by
            simp only [hnf_vals.1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hsnd
            split at hsnd
            · obtain ⟨_, _, hsnd⟩ := bind_ok_inv hsnd
              obtain ⟨_, _, hsnd⟩ := bind_ok_inv hsnd
              exact (Prod.mk.inj (ok_inj hsnd)).1.symm
            · exact (Prod.mk.inj (ok_inj hsnd)).1.symm
          obtain ⟨⟨_, _⟩, _, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          obtain ⟨_, _, houtg⟩ := bind_ok_inv houtg
          obtain ⟨opts, hopts, houtg⟩ := bind_ok_inv houtg
          obtain rfl := ok_inj houtg
          have hc_id : ({ c with agreed := { c.agreed with ecn := e_a }, send := snd_s, ecn := { c.ecn with enabled := e_e } } : conn.Conn B E) = c := by
            rw [hea_eq, hee_eq, hsnd_eq]
          rw [hc_id] at hopts
          exact options_when_no_syn_no_early iR iM eR eM c pl.flags _ opts hnf_vals.1 hnoearly hopts
        have hhl_v : hl.val = (match c.agreed.stamps with | .On => 32 | .Off => 20) := by
          have h1 := hhl.2.2.1
          rw [hopts_len] at h1
          cases hs : c.agreed.stamps <;> rw [hs] at h1 <;> omega
        refine ⟨rfl, ?_, hml_hi, fun _ => hhl_v, fun ht => by rw [hnf] at ht; cases ok_inj ht⟩
        rw [hml_val]; exact hhl.2.2.2

/-- Once the header has been written, the two native writer paths use
the same bounded ring read and checksum seal. -/
private theorem write_payload_and_seal_total {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM) (row : conn.Conn B E) (built : output.Built) (out headed : Slice U8)
    (sum : fictionet_codec.checksum.Internet)
    (sumHeld : ∃ octets, CodecMeaning.Holds sum octets)
    (headedLength : headed.length = out.length)
    (ring : RingWf lw row.send.buffer)
    (size : out.length = built.header.val + (UScalar.cast .Usize built.plan.text).val)
    (bounded : out.length ≤ 65535) (minHeader : 18 ≤ built.header.val)
    (span : (UScalar.cast .Usize built.plan.text).val > 0 →
      built.plan.seq.val - row.send.una.val + (UScalar.cast .Usize built.plan.text).val ≤
        row.send.buffer.len.val) :
    ∃ final, (do
      let (out1, sum1) ←
        if UScalar.cast .Usize built.plan.text > 0#usize then do
          let rawOffset ← seq.sub0 built.plan.seq row.send.una
          let (part, put) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) headed { start := built.header }
          let (checksum, payload) ← output.Conn.copy_text iR iM eR eM row sum (UScalar.cast .Usize rawOffset) part
          ok (put payload, checksum)
        else ok (headed, sum)
      let (part, put) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1 { «end» := built.header }
      let sealed ← fictionet_proto_tcp.segment.seal part sum1
      ok (true, put sealed)) = ok (true, final) ∧ final.length = out.length := by
  let text := UScalar.cast .Usize built.plan.text
  change out.length = built.header.val + text.val at size
  have headerInOut : built.header.val ≤ out.length := by omega
  have fitsSizeT : 65543 ≤ Usize.max := by scalar_tac
  obtain ⟨_, holds⟩ := sumHeld
  let finish (buf : Slice U8) (checksum : fictionet_codec.checksum.Internet) :
      Result (Bool × Slice U8) := do
    let (head, put) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) buf { «end» := built.header }
    let sealed ← fictionet_proto_tcp.segment.seal head checksum
    ok (true, put sealed)
  have finished (buf : Slice U8) (checksum : fictionet_codec.checksum.Internet)
      (same : buf.length = out.length)
      (correct : ∃ octets, CodecMeaning.Holds checksum octets) :
      ∃ final, finish buf checksum = ok (true, final) ∧ final.length = out.length := by
    obtain ⟨octets, hsum⟩ := correct
    obtain ⟨⟨head, put⟩, read, _, headSize, putValue⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
        { «end» := built.header } buf (by rw [same]; exact headerInOut))
    obtain ⟨value, valueRun, _⟩ := ok_of_spec (CodecMeaning.value_holds checksum octets hsum)
    obtain ⟨sealed, sealRun, _⟩ := ok_of_spec
      (TcpSegmentRfc.put16_spec head 16#usize value (by
        rw [headSize]
        change (16#usize).val + 2 ≤ built.header.val
        have sixteen : (16#usize).val = 16 := rfl
        omega))
    refine ⟨put sealed, ?_, ?_⟩
    · unfold finish fictionet_proto_tcp.segment.seal
      simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, read, bind_ok,
        uncurry_apply_pair, valueRun, sealRun]
    · change (put sealed).val.length = out.length
      rw [putValue, TcpLayerTopDataRing.setSlice_length]
      exact same
  by_cases textPositive : UScalar.cast .Usize built.plan.text > 0#usize
  · have textPositiveValue : 0 < text.val := textPositive
    obtain ⟨rawOffset, subOffset, rawValue⟩ := TcpLayerTopTimersTickRow.seq_sub0_spec
      built.plan.seq row.send.una
    let offset := UScalar.cast .Usize rawOffset
    have offs : offset.val ≤ rawOffset.val := by
      change (UScalar.cast .Usize rawOffset).val ≤ rawOffset.val
      rw [UScalar.cast_val_eq]
      exact Nat.mod_le _ _
    obtain ⟨⟨payload, putPayload⟩, readPayload, _, payloadLength, putPayloadValue⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := built.header } headed (by rw [headedLength]; exact headerInOut))
    have payloadSize : payload.length = text.val := by
      rw [payloadLength, headedLength, size]
      change built.header.val + text.val - built.header.val = text.val
      omega
    have fitsPayload : offset.val + payload.length ≤ row.send.buffer.len.val := by
      have good := span textPositiveValue
      change built.plan.seq.val - row.send.una.val + text.val ≤ row.send.buffer.len.val at good
      rw [payloadSize]
      omega
    obtain ⟨checksum, copied, copyRun, _, checksumRun⟩ :=
      TcpLayerTopDataRing.copy_text_total eR eM lw row sum offset payload ring fitsPayload (by rw [payloadSize]; omega)
    have completeLength : (putPayload copied).length = out.length := by
      change (putPayload copied).val.length = out.length
      rw [putPayloadValue, TcpLayerTopDataRing.setSlice_length]
      exact headedLength
    have completeChecksum : ∃ octets, CodecMeaning.Holds checksum octets := by
      rw [checksumRun]
      exact ⟨_, CodecMeaning.holds_foldl copied.val _ _ holds⟩
    dsimp only [offset] at copyRun
    simp only [textPositive, ↓reduceIte, subOffset, bind_ok, lift,
      Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, readPayload, uncurry_apply_pair, copyRun]
    exact finished (putPayload copied) checksum completeLength completeChecksum
  · simp only [textPositive, ↓reduceIte, bind_ok, uncurry_apply_pair]
    exact finished headed sum headedLength ⟨_, holds⟩

/-- A built full-header packet with a bounded send span writes and seals
the native output, including the payload from either side of a ring wrap. -/
theorem write_full_header_total {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM) (row : conn.Conn B E) (built : output.Built) (out : Slice U8)
    (cold : ColdTxSound row) (tx : TxChecksumAndMtuOk row)
    (made : output.Conn.build iR iM eR eM row built.plan = ok (some built))
    (full : output.Conn.needs_full_header iR iM eR eM row built.plan = ok true)
    (ring : RingWf lw row.send.buffer)
    (size : out.length = built.header.val + (UScalar.cast .Usize built.plan.text).val)
    (span : (UScalar.cast .Usize built.plan.text).val > 0 →
      built.plan.seq.val - row.send.una.val + (UScalar.cast .Usize built.plan.text).val ≤
        row.send.buffer.len.val) :
    ∃ final, output.Conn.write iR iM eR eM row built out = ok (true, final) ∧
      final.length = out.length := by
  let text := UScalar.cast .Usize built.plan.text
  obtain ⟨_, bounded, maximum, _, head⟩ :=
    build_header_and_len iR iM eR eM row built.plan built cold tx made
  obtain ⟨outgoing, outgoingRun, headerFits⟩ := head full
  have minHeader : 20 ≤ built.header.val := by
    change _ ∧ _ ∧ built.header.val = _ ∧ _ at headerFits
    omega
  change built.header.val + text.val ≤ row.tx_max_len.val at bounded
  change out.length = built.header.val + text.val at size
  have headerInOut : built.header.val ≤ out.length := by omega
  have fitsSizeT : 65543 ≤ Usize.max := by scalar_tac
  obtain ⟨len, add, lenValue⟩ := ok_of_spec
    (UScalar.add_spec (x := built.header) (y := text) (by
      rw [TcpLayerTopDataRing.usize_max_eq]
      omega))
  have addBuilt : built.header + UScalar.cast .Usize built.plan.text = ok len := add
  have outLen : Slice.len out = len := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, size, lenValue]
  obtain ⟨⟨header, putHeader⟩, readHeader, _, headLength, putHeaderValue⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := built.header } out headerInOut)
  have headLen : Slice.len header = built.header := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    exact headLength
  let extras := Array.to_slice (Std.Array.empty U8)
  have empty : extras.length = 0 := by simp [extras, Std.Array.empty]
  obtain ⟨⟨started, written⟩, beginRun, beginFacts⟩ :=
    ok_of_spec (TcpSegmentRfc.begin_spec row.ends.network outgoing extras header text)
  cases started with
  | none =>
    exact (beginFacts.2 (by rw [empty, headLen]; exact headerFits)).elim
  | some sum =>
    obtain ⟨_, _, holds⟩ := beginFacts
    have beginNative : output.Conn.begin_syn iR iM eR eM row built header
        (UScalar.cast .Usize built.plan.text) =
        ok (some sum, written) := by
      unfold output.Conn.begin_syn
      simp only [outgoingRun, bind_ok, lift]
      exact beginRun
    let headed := putHeader written
    have headedLength : headed.length = out.length := by
      change (putHeader written).val.length = out.val.length
      rw [putHeaderValue, TcpLayerTopDataRing.setSlice_length]
    unfold output.Conn.write
    simp only [lift, bind_ok, addBuilt, outLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      full, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, readHeader, uncurry_apply_pair, beginNative]
    exact write_payload_and_seal_total eR eM lw row built out headed sum ⟨_, holds⟩ headedLength
      ring size (by omega) (by omega) span

#print axioms write_full_header_total

/-- The cached compact header path constructs the native output for both
timestamp modes, reusing the same payload copy and seal as the full header. -/
theorem write_compact_header_total {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM) (row : conn.Conn B E) (built : output.Built) (out : Slice U8)
    (cold : ColdTxSound row) (tx : TxChecksumAndMtuOk row)
    (made : output.Conn.build iR iM eR eM row built.plan = ok (some built))
    (compact : output.Conn.needs_full_header iR iM eR eM row built.plan = ok false)
    (ring : RingWf lw row.send.buffer)
    (size : out.length = built.header.val + (UScalar.cast .Usize built.plan.text).val)
    (span : (UScalar.cast .Usize built.plan.text).val > 0 →
      built.plan.seq.val - row.send.una.val + (UScalar.cast .Usize built.plan.text).val ≤
        row.send.buffer.len.val) :
    ∃ final, output.Conn.write iR iM eR eM row built out = ok (true, final) ∧
      final.length = out.length := by
  let text := UScalar.cast .Usize built.plan.text
  obtain ⟨_, bounded, maximum, head, _⟩ :=
    build_header_and_len iR iM eR eM row built.plan built cold tx made
  have compactLength := head compact
  have minHeader : 20 ≤ built.header.val := by
    rw [compactLength]
    cases row.agreed.stamps <;> decide
  change built.header.val + text.val ≤ row.tx_max_len.val at bounded
  change out.length = built.header.val + text.val at size
  have headerInOut : built.header.val ≤ out.length := by omega
  have fitsSizeT : 65535 ≤ Usize.max := by scalar_tac
  obtain ⟨len, add, lenValue⟩ := ok_of_spec
    (UScalar.add_spec (x := built.header) (y := text) (by
      rw [TcpLayerTopDataRing.usize_max_eq]
      omega))
  have addBuilt : built.header + UScalar.cast .Usize built.plan.text = ok len := add
  have outLen : Slice.len out = len := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val, size, lenValue]
  obtain ⟨⟨header, putHeader⟩, readHeader, _, headLength, putHeaderValue⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := built.header } out headerInOut)
  obtain ⟨pseudo, pseudoRun, baseValue⟩ := tx.1
  have baseBound : row.tx_base_sum.val < 137438953472 := by
    obtain ⟨atZero, zeroRun, _, _, _, bound⟩ := ok_of_spec
      (TcpSegmentRfc.pseudo_sum_spec row.ends.network 0#usize (by decide))
    unfold fictionet_proto_tcp.segment.pseudo_sum at zeroRun
    rw [pseudoRun, bind_ok] at zeroRun
    simp only [lift, bind_ok] at zeroRun
    have value := add_ok _ _ _ zeroRun
    rw [TcpLayerArrive.cast_usize_u64] at value
    have zero : (0#usize).val = 0 := rfl
    have localPort := row.ends.local_port.hBounds
    have remotePort := row.ends.remote_port.hBounds
    change row.ends.local_port.val < 65536 at localPort
    change row.ends.remote_port.val < 65536 at remotePort
    omega
  obtain ⟨wirePosition, positionRun, _⟩ := TcpLayerArrive.wire_val built.plan.seq
  obtain ⟨wireAck, ackRun, _⟩ := TcpLayerArrive.wire_val row.recv.next
  obtain ⟨stamp, stampRun, _⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM row
  let acknowledgment : U32 := if (built.plan.flags &&& arrive.ACK) != 0#u8 then wireAck else 0#u32
  have ackField :
      (if (built.plan.flags &&& arrive.ACK) != 0#u8 then do
        let wire ← seq.wire row.recv.next
        ok (row, wire)
       else ok (row, 0#u32)) = ok (row, acknowledgment) := by
    rw [ackRun]
    simp only [bind_ok, acknowledgment]
    split <;> rfl
  let options : Option (U32 × U32) :=
    match row.agreed.stamps with
    | .Off => none
    | .On => some (stamp, row.ts_recent)
  have headerSize : header.length = if options.isSome then 32 else 20 := by
    rw [headLength, compactLength]
    cases status : row.agreed.stamps <;> simp [options, status]
  obtain ⟨sum, written, beginNative, _⟩ := TcpLayerSegmentOut.begin_established_total
    row.tx_base_sum row.tx_max_len row.ends.local_port row.ends.remote_port
    wirePosition acknowledgment built.plan.flags built.window options header text
    baseBound maximum headerSize (by rw [headLength]; exact bounded)
  obtain ⟨_, _, holds⟩ := TcpLayerSegmentOut.begin_established_spec row.ends.network
    row.tx_base_sum pseudo row.tx_max_len row.ends.local_port row.ends.remote_port
    wirePosition acknowledgment built.plan.flags built.window options header text sum written
      pseudoRun baseValue tx.2 beginNative
  let headed := putHeader written
  have headedLength : headed.length = out.length := by
    change (putHeader written).val.length = out.val.length
    rw [putHeaderValue, TcpLayerTopDataRing.setSlice_length]
  have finished := write_payload_and_seal_total eR eM lw row built out headed sum ⟨_, holds⟩ headedLength
    ring size (by omega) (by omega) span
  have beginRun : fictionet_proto_tcp.segment.begin_established row.tx_base_sum row.tx_max_len
      row.ends.local_port row.ends.remote_port wirePosition acknowledgment built.plan.flags built.window
      options header (UScalar.cast .Usize built.plan.text) = ok (some sum, written) := beginNative
  unfold output.Conn.write
  simp only [lift, bind_ok, addBuilt, outLen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    compact, ackField, uncurry_apply_pair]
  cases status : row.agreed.stamps
  · have restored : ({ row with agreed := { row.agreed with stamps := .Off } } : conn.Conn B E) = row := by
      rw [← status]
    simp only [status, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, restored,
      positionRun, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, readHeader]
    rw [show options = none from by simp [options, status]] at beginRun
    simp only [beginRun, bind_ok, uncurry_apply_pair]
    exact finished
  · have restored : ({ row with agreed := { row.agreed with stamps := .On } } : conn.Conn B E) = row := by
      rw [← status]
    simp only [status, ↓reduceIte, lift, bind_ok, uncurry_apply_pair, restored, stampRun,
      positionRun, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, readHeader]
    rw [show options = some (stamp, row.ts_recent) from by simp [options, status]] at beginRun
    simp only [beginRun, bind_ok, uncurry_apply_pair]
    exact finished

#print axioms write_compact_header_total

/-- Both native header paths finish a built packet with an in-bounds send span. -/
theorem write_of_built_total {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM) (row : conn.Conn B E) (built : output.Built) (out : Slice U8)
    (cold : ColdTxSound row) (tx : TxChecksumAndMtuOk row)
    (made : output.Conn.build iR iM eR eM row built.plan = ok (some built))
    (ring : RingWf lw row.send.buffer)
    (size : out.length = built.header.val + (UScalar.cast .Usize built.plan.text).val)
    (span : (UScalar.cast .Usize built.plan.text).val > 0 →
      built.plan.seq.val - row.send.una.val + (UScalar.cast .Usize built.plan.text).val ≤
        row.send.buffer.len.val) :
    ∃ final, output.Conn.write iR iM eR eM row built out = ok (true, final) ∧
      final.length = out.length := by
  let full : Bool :=
    ((built.plan.flags &&& arrive.SYN) != 0#u8) || ((row.cold_mask &&& conn.COLD_TX) != 0#u8)
  have choose : output.Conn.needs_full_header iR iM eR eM row built.plan = ok full := by
    unfold output.Conn.needs_full_header
    simp only [lift, bind_ok, full]
  cases verdict : full with
  | false =>
    exact write_compact_header_total eR eM lw row built out cold tx made
      (choose.trans (congrArg ok verdict)) ring size span
  | true =>
    exact write_full_header_total eR eM lw row built out cold tx made
      (choose.trans (congrArg ok verdict)) ring size span

#print axioms write_of_built_total

/-- A transmitted row packet extends the call log and the layer wire log together. -/
theorem kept_snoc_row_sent {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (kept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (now : U64) (nm : Nat) (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (out : Slice U8)
    (time : tx.t = (tcpHostForm receiveBytes key).clock l now)
    (host : (HostForm.form Msg (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig).Allowed
      (toHostLog l ++ [.conn nm ⟨some pair, none, .entry (.sent tx more)⟩]))
    (wire : tcpReading.down (.unit rq out.val)
      (.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more))) :
    let ev : CallsEv Msg := .host (.conn nm ⟨some pair, none, .entry (.sent tx more)⟩)
    Kept (tcpHostForm receiveBytes key) tcpReading (l ++ [ev]) (h ++ [.down (.unit rq out.val)]) ∧
    (tcpHostForm receiveBytes key).At ((tcpHostForm receiveBytes key).clock l now) [ev] := by
  intro ev
  have evTime : ev.time = some tx.t := rfl
  have atTime : (tcpHostForm receiveBytes key).At ((tcpHostForm receiveBytes key).clock l now) [ev] := by
    intro e he te ht
    have eq := List.mem_singleton.mp he
    subst e
    change ev.time = some te at ht
    exact (Option.some.inj (ht.symm.trans evTime)).trans time
  obtain ⟨ost, owed⟩ := kept.allowed.2.1
  obtain ⟨prs, reports⟩ := kept.allowed.2.2.1
  have allowed : (tcpHostForm receiveBytes key).Allowed (l ++ [ev]) := by
    refine ⟨?_, ⟨ost, ?_⟩, ⟨prs, ?_⟩, ?_⟩
    · change (HostForm.form Msg (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig).Allowed
        (toHostLog (l ++ [ev]))
      rw [toHostLog_append]
      exact host
    · exact owedState_snoc_host owed rfl
    · exact pendingReports_snoc_host reports
    · exact nonDecreasing_append_at kept.allowed.2.2.2 (latest_le_clock l now) atTime
  exact ⟨TcpLayerTopDataKept.kept_step kept allowed rfl rfl List.Forall₂.nil
    (List.Forall₂.cons wire List.Forall₂.nil), atTime⟩

/-- An IP refusal retains the logical sent entry and records the refusal at the boundary. -/
theorem kept_snoc_row_unsent {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (kept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (now : U64) (nm : Nat) (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (why : Nr)
    (time : tx.t = (tcpHostForm receiveBytes key).clock l now)
    (host : (HostForm.form Msg (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig).Allowed
      (toHostLog l ++ [.conn nm ⟨some pair, none, .entry (.sent tx more)⟩]))
    (wire : tcpReading.down (.request rq)
      (.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more))) :
    let ev : CallsEv Msg := .unsentSeg nm pair tx more (tcpIpRefusalOf why)
    Kept (tcpHostForm receiveBytes key) tcpReading (l ++ [ev]) (h ++ [.down (.request rq), .unsent why]) ∧
    (tcpHostForm receiveBytes key).At ((tcpHostForm receiveBytes key).clock l now) [ev] := by
  intro ev
  have evTime : ev.time = some tx.t := rfl
  have atTime : (tcpHostForm receiveBytes key).At ((tcpHostForm receiveBytes key).clock l now) [ev] := by
    intro e he te ht
    have eq := List.mem_singleton.mp he
    subst e
    change ev.time = some te at ht
    exact (Option.some.inj (ht.symm.trans evTime)).trans time
  obtain ⟨ost, owed⟩ := kept.allowed.2.1
  obtain ⟨prs, reports⟩ := kept.allowed.2.2.1
  have allowed : (tcpHostForm receiveBytes key).Allowed (l ++ [ev]) := by
    refine ⟨?_, ⟨ost, ?_⟩, ⟨prs, ?_⟩, ?_⟩
    · change (HostForm.form Msg (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig).Allowed
        (toHostLog (l ++ [ev]))
      rw [toHostLog_append]
      exact host
    · unfold owedState at owed ⊢
      rw [owedFrom_append, owed]
      rfl
    · unfold pendingReports at reports ⊢
      rw [pendingReportsFrom_append, reports]
      rfl
    · exact nonDecreasing_append_at kept.allowed.2.2.2 (latest_le_clock l now) atTime
  exact ⟨TcpLayerTopDataKept.kept_step kept allowed rfl rfl List.Forall₂.nil
    (List.Forall₂.cons wire List.Forall₂.nil), atTime⟩

#print axioms kept_snoc_row_sent
#print axioms kept_snoc_row_unsent

/-- An ACK-only selected row has actual emit and refusal continuations from
a built packet. The refusal installs the row but retains the resend frontier. -/
theorem prepared_ack_callbacks {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {row : conn.Conn Bf Rn}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (buffer : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (now : U64) (out : Slice U8)
    (prepared : s.prepared = .Row i) (present : SlotSome mem s i row)
    (cold : ColdTxSound row) (tx : TxChecksumAndMtuOk row)
    (built : output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built.plan = ok (some s.built))
    (ring : RingWf buffer row.send.buffer)
    (size : out.length = s.built.header.val)
    (noResend : row.resend = .No)
    (flags : s.built.plan.flags = arrive.ACK) (noText : s.built.plan.text = 0#u64)
    (seqMax : s.built.plan.seq ≤ row.send.max)
    (recvShift : row.agreed.receive_shift.val ≤ 14)
    (recvNext : row.recv.next.val < seq.LIMIT.val - 1)
    (sendOrder : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) :
    ∃ sent after bytes,
      (tcpTakes mem).LayerInst.emit s now out = ok (after, bytes) ∧
      bytes.length = out.length ∧
      after.clock = effNow s now ∧ after.prepared = .Nothing ∧ SlotSome mem after i sent ∧
      ∀ why : Nr, ∃ refused,
        (tcpTakes mem).LayerInst.unsent s now why = ok refused ∧
        refused.clock = effNow s now ∧ refused.prepared = .Nothing ∧
        SlotSome mem refused i
          { sent with send_cold := { sent.send_cold with timer_resent_end := row.send_cold.timer_resent_end } } := by
  have empty : (UScalar.cast .Usize s.built.plan.text).val = 0 := by
    rw [noText, UScalar.cast_val_eq]
    exact Nat.zero_mod _
  obtain ⟨bytes, written, length⟩ :=
    write_of_built_total mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst buffer row s.built out cold tx built ring
      (by rw [empty, Nat.add_zero]; exact size)
      (fun positive => by rw [empty] at positive; exact False.elim (Nat.lt_irrefl _ positive))
  obtain ⟨sent, sentRun⟩ := TcpLayerTopTimersEmitSent.sent_ack_total
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row s.built (effNow s now) noResend flags noText seqMax recvShift recvNext sendOrder
  obtain ⟨after, emitted, clocked, cleared, installed⟩ :=
    emit_row_of_write_and_sent mem rows now out bytes prepared present written sentRun
  exact ⟨sent, after, bytes, emitted, length, clocked, cleared, installed,
    fun why => unsent_row_of_sent mem rows now why prepared present sentRun⟩

#print axioms prepared_ack_callbacks

/-- `output.Conn.write` ALWAYS returns `true` when `b` came from `output.Conn.build`
and `out.length = b.header + b.plan.text`. -/
theorem write_ok_of_built {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built) (out out' : Slice U8) (bw : Bool)
    (hcm : ColdTxSound c)
    (htx : TxChecksumAndMtuOk c)
    (hb : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hlen : out.length = b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (bw, out')) :
    bw = true := by
  obtain ⟨hpl, htot_le, _, hhdr_fast, hhdr_full⟩ := build_header_and_len iR iM eR eM c pl b hcm htx hb
  subst hpl
  unfold output.Conn.write at hwr
  simp only [lift, bind_ok] at hwr
  obtain ⟨i1, hi1, hwr⟩ := bind_ok_inv hwr
  have hi1v : i1.val = b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val :=
    add_ok b.header _ i1 hi1
  have hlen_eq : (Slice.len out != i1) = false := by
    rw [bne_eq_false_iff_eq]
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val, hi1v] using hlen
  simp only [hlen_eq, Bool.false_eq_true, ↓reduceIte] at hwr
  obtain ⟨nf, hnf, hwr⟩ := bind_ok_inv hwr
  cases nf with
  | true =>
    simp only [↓reduceIte] at hwr
    obtain ⟨outg, houtg, hhl⟩ := hhdr_full hnf
    obtain ⟨⟨s1, back⟩, hs1, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    obtain ⟨⟨osum, s2⟩, hbeg, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
    cases osum with
    | none =>
      exfalso
      unfold output.Conn.begin_syn at hbeg
      rw [houtg, bind_ok] at hbeg
      simp only [lift, bind_ok] at hbeg
      obtain ⟨p_b, hp_b, hsp⟩ := ok_of_spec
        (TcpSegmentRfc.begin_spec c.ends.network outg
          (Array.to_slice (Std.Array.empty U8)) s1' (UScalar.cast UScalarTy.Usize b.plan.text))
      rw [hp_b] at hbeg
      obtain rfl := ok_inj hbeg
      have hneg := hsp.2
      have hemp : (Array.to_slice (Std.Array.empty U8)).length = 0 := by simp [Std.Array.empty]
      have hsl : Slice.len s1' = b.header := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hs1l)
      rw [hemp, hsl] at hneg
      exact hneg hhl
    | some sum =>
      obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
      obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
      obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
      exact (Prod.mk.inj (ok_inj hwr)).1.symm
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hwr
    have hhdr_v := hhdr_fast hnf
    obtain ⟨⟨self1, ack⟩, hself1, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
    have hself1_eq : self1 = c := by
      split at hself1
      · obtain ⟨_, _, hself1⟩ := bind_ok_inv hself1; exact (Prod.mk.inj (ok_inj hself1)).1.symm
      · exact (Prod.mk.inj (ok_inj hself1)).1.symm
    rw [hself1_eq] at hwr
    obtain ⟨⟨st_s, b1⟩, hst_s, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
    have hst_eq : st_s = c.agreed.stamps ∧
        b1 = (match c.agreed.stamps with | .On => true | .Off => false) := by
      cases hs : c.agreed.stamps <;> rw [hs] at hst_s <;>
        exact ⟨(Prod.mk.inj (ok_inj hst_s)).1.symm, (Prod.mk.inj (ok_inj hst_s)).2.symm⟩
    obtain ⟨rfl, rfl⟩ := hst_eq
    obtain ⟨ts, hts, hwr⟩ := bind_ok_inv hwr
    have hts_some : ts.isSome = (match c.agreed.stamps with | .On => true | .Off => false) := by
      cases hs : c.agreed.stamps <;> rw [hs] at hts
      · simp only [Bool.false_eq_true, ↓reduceIte] at hts; obtain rfl := ok_inj hts; rfl
      · simp only [↓reduceIte, lift, bind_ok] at hts
        obtain ⟨_, _, hts⟩ := bind_ok_inv hts; obtain rfl := ok_inj hts; rfl
    obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
    obtain ⟨⟨s1, back⟩, hs1, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
    obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
    obtain ⟨⟨osum, s2⟩, hbeg, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
    cases osum with
    | none =>
      exfalso
      unfold fictionet_proto_tcp.segment.begin_established at hbeg
      obtain ⟨exp, hexp, hbeg⟩ := bind_ok_inv hbeg
      have hexp_v : exp.val = b.header.val := by
        rw [hhdr_v]
        cases hts_c : ts <;> rw [hts_c] at hts_some <;>
          simp [hts_c, core.option.Option.is_some] at hexp hts_some
        · cases hs : c.agreed.stamps <;> rw [hs] at hts_some <;> try cases hts_some
          subst hexp; rfl
        · cases hs : c.agreed.stamps <;> rw [hs] at hts_some <;> try cases hts_some
          subst hexp; rfl
      have hlen_s1 : Slice.len s1' = exp := UScalar.eq_of_val_eq (by rw [Slice.len_val, hs1l, hexp_v])
      have hge_exp : ¬ (c.tx_max_len < exp) := by
        intro hlt; have : c.tx_max_len.val < exp.val := hlt; omega
      have hc1 : ((Slice.len s1' != exp) || decide (c.tx_max_len < exp)) = false := by
        simp [hlen_s1, hge_exp]
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hbeg
      obtain ⟨rem, hrem, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, hrem_v⟩ := sub_ok c.tx_max_len exp rem hrem
      have hnot_lt : ¬ (rem < UScalar.cast UScalarTy.Usize b.plan.text) := by
        intro hlt; have : rem.val < (UScalar.cast UScalarTy.Usize b.plan.text).val := hlt; omega
      simp only [hnot_lt, ↓reduceIte, lift, bind_ok] at hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨⟨_, _⟩, _, hbeg⟩ := bind_ok_inv hbeg; simp only [uncurry_apply_pair] at hbeg
      obtain ⟨_, _, hbeg⟩ := bind_ok_inv hbeg
      cases (Prod.mk.inj (ok_inj hbeg)).1
    | some sum =>
      obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
      obtain ⟨⟨_, _⟩, _, hwr⟩ := bind_ok_inv hwr; simp only [uncurry_apply_pair] at hwr
      obtain ⟨_, _, hwr⟩ := bind_ok_inv hwr
      exact (Prod.mk.inj (ok_inj hwr)).1.symm

/-! ## 2. Row well-formedness (`BurstRowWf`) and preservation across `offer` -/

/-- Exact per-row invariants needed for `offer_burst_le`, `write_ok_of_built`,
and `sent_burst_lt`. Every field comes from `TcpTopRel` except `rto_min_ge_1000`
and `idle_ok` (queued in Micro-Bundle 2C). -/
structure BurstRowWf {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (clk : U64) (row : conn.Conn Bf Rn) : Prop where
  ka_ms_ok : HasFourTuple row.state → row.state ≠ .TimeWait → row.keep_alive_ms = seq.FAR ∨ 1 ≤ row.keep_alive_ms.val
  ut_ms_ok : HasFourTuple row.state → row.state ≠ .TimeWait → row.user_timeout_ms = seq.FAR ∨ 1 ≤ row.user_timeout_ms.val
  idle_off_iff : row.idle = conn.Idle.Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)
  idle_off_ka : row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR
  closed_wake : row.state = .Closed → row.timers.wake = seq.FAR
  listen_wake : row.state = .Listen → row.timers.wake = seq.FAR
  reopen_tw : row.state = .SynReceived → row.reopen.from_tw = true → row.reopen.saved.active = true →
    row.reopen.saved.send_iss.val ≤ row.reopen.saved.send_max.val ∧
    row.reopen.saved.send_max.val < seq.LIMIT.val ∧
    (RttProofs.tcp row.reopen.saved.rtt).Bounded ∧
    1000 ≤ row.reopen.saved.rtt.rto.val
  idle_exact : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row)
  ft : HasFourTuple row.state →
    ColdTxSound row ∧
    row.send.iss.val ≤ row.send.una.val ∧
    row.send.iss.val ≤ row.send.next.val ∧
    (row.state ≠ .SynSent ∧ row.state ≠ .SynReceived → row.send.una.val ≤ row.send.next.val) ∧
    row.send.next.val ≤ row.send.max.val ∧
    row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val < seq.LIMIT.val ∧
    (RttProofs.config row.rtt_config).Valid ∧
    (RttProofs.tcp row.rtt).Bounded ∧
    1000 ≤ row.rtt.rto.val ∧
    1000 ≤ row.rtt_config.minimum.val ∧
    row.keep_alive_from.val ≤ clk.val ∧
    IdleDeadlineOk row ∧
    TxChecksumAndMtuOk row ∧
    (row.state ≠ .SynSent ∧ row.state ≠ .SynReceived ∧ row.state ≠ .TimeWait → row.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len, r.2 ≤ row.send.max.val)
  now_le : row.now.val ≤ clk.val

private theorem kaDeadline_eq_keepAliveDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    kaDeadline row = keepAliveDeadline row := by
  unfold kaDeadline keepAliveDeadline
  cases row.state <;> cases row.keep_alive_owed <;>
    by_cases hms : row.keep_alive_ms = seq.FAR <;>
    by_cases hmx : row.send.max = row.send.una <;>
    simp [hms, hmx]

private theorem utDeadline_eq_userTimeoutDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (hiss_una : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) :
    utDeadline row = userTimeoutDeadline row := by
  unfold utDeadline userTimeoutDeadline
  cases hs : row.state with
  | Closed | Listen | TimeWait => simp
  | _ =>
    have hle : row.send.iss.val ≤ row.send.una.val := hiss_una (by simp [HasFourTuple, hs])
    have hiff : (row.send.iss.val < row.send.una.val) ↔ (row.send.una == row.send.iss) = false := by
      simp only [beq_eq_false_iff_ne]
      constructor
      · intro hlt heq; rw [heq] at hlt; exact lt_irrefl _ hlt
      · intro hne
        have hnv : row.send.una.val ≠ row.send.iss.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        omega
    cases row.probe_answered <;>
      by_cases hms : row.user_timeout_ms = seq.FAR <;>
      by_cases hwin : row.send.window = 0#u64 <;>
      by_cases hlt : row.send.iss.val < row.send.una.val <;>
      simp [hms, hwin, hlt, hiff.mp, mt hiff.mpr]

theorem burstRowWf_of_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) :
    BurstRowWf (runsLaw laws) s.clock row := by
  obtain ⟨cs, _, hRows, hNb, _⟩ := hRel.witness
  have hwf := hRows.slot_wf i row hslot
  have hcm := hRows.cold_mask_sound i row hslot
  have hnow_le := hRel.clock_inv.row_now_le i row hslot
  have hmin := (hNb.rtt_min_floor i row hslot).1
  have hde := hNb.idle_deadlines_exact i row hslot
  have hidle_iff := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hft_all := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hiss_una : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val := fun hft =>
    (hft_all hft).2.1
  have hid : IdleDeadlineOk row := by
    refine ⟨hde.1, ?_, ?_, ?_⟩
    · cases hi : row.idle with
      | Off =>
        have hoff := hde.2.2.1 hi
        have hms := hidle_iff.1 hi
        rw [hoff.1, kaDeadline_eq_keepAliveDeadline]
        unfold keepAliveDeadline; simp [hms.1]
      | On =>
        rw [(hde.2.2.2 hi).1, kaDeadline_eq_keepAliveDeadline]
    · cases hi : row.idle with
      | Off =>
        have hoff := hde.2.2.1 hi
        have hms := hidle_iff.1 hi
        rw [hoff.2.1, utDeadline_eq_userTimeoutDeadline row hiss_una]
        unfold userTimeoutDeadline; simp [hms.2]
      | On =>
        rw [(hde.2.2.2 hi).2, utDeadline_eq_userTimeoutDeadline row hiss_una]
    · intro _ ho
      cases hi : row.idle with
      | On => rfl
      | Off => rw [(hde.2.2.1 hi).2.2] at ho; cases ho
  have hreopen_tw : row.state = .SynReceived → row.reopen.from_tw = true → row.reopen.saved.active = true →
      row.reopen.saved.send_iss.val ≤ row.reopen.saved.send_max.val ∧
      row.reopen.saved.send_max.val < seq.LIMIT.val ∧
      (RttProofs.tcp row.reopen.saved.rtt).Bounded ∧
      1000 ≤ row.reopen.saved.rtt.rto.val := by
    intro hsr hftw _
    have hft_sr : HasFourTuple row.state := by rw [hsr]; trivial
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, hlast, hmatch, _⟩ := hft_all hft_sr
    have hact_inc : ActiveRowInc mem laws s cs l i row inc :=
      ⟨hslot, (by rw [hsr]; intro hc; cases hc), hlast, hmatch⟩
    have hrs := hRows.reopen_saved_sync i row inc hact_inc hftw
    obtain ⟨_, _, _, pre, prev, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hiss_lt, hmax_lt,
      _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _,
      hbnd, hrto, _⟩ := hrs
    exact ⟨Nat.le_of_lt hiss_lt, hmax_lt, hbnd, hrto⟩
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, hidle_iff, fun hi => (hde.2.2.1 hi).1,
    fun hcl => (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcl).2.1,
    fun hli => (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hli).1,
    hreopen_tw, ⟨hde.1, fun hi => ⟨(hde.2.2.1 hi).1, (hde.2.2.1 hi).2.1⟩, hde.2.2.2⟩, fun hft => ?_, hnow_le⟩
  · rcases hwf.2.2.2.2.2.2.2.2.2.2.1 with h1 | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rcases hwf.2.2.2.2.2.2.2.2.2.2.2.1 with h1 | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rcases hft_all hft with ⟨_, h_iu, h_un, h_nm, h_ml, _, _, _, _, _, _, _, _, _, _, _,
      h_cfg, h_bnd, h_rto, _, h_ka, _, _, _, h_tx, _⟩
    have hsb := TcpLayerSackInv.hlost_of_sack_inv (runsLaw laws) hwf.2.2.2.2.2.2.1
    exact ⟨hcm.1, h_iu, le_trans h_iu h_un, fun _ => h_un, h_nm, le_trans h_un h_nm, h_ml,
      h_cfg, h_bnd, h_rto, hmin, le_trans h_ka hnow_le, hid, h_tx, fun _ hl => hsb hl⟩

/-- Monotonicity of `BurstRowWf` in the host clock `clk`. -/
private theorem burstRowWf_mono {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {c1 c2 : U64} {row : conn.Conn Bf Rn}
    (hwf : BurstRowWf lwE c1 row) (hle : c1.val ≤ c2.val) :
    BurstRowWf lwE c2 row :=
  ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
   hwf.reopen_tw, hwf.idle_exact, fun hft => by
     obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.ft hft
     exact ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, le_trans a10 hle, a11, a12, a13⟩,
   le_trans hwf.now_le hle⟩

/-- Post-`plan_row` readiness predicate for a prepared row `c` and `built`. -/
structure PreparedRowReady {Bf Rn : Type}
    (iR : core.convert.AsRef Bf (Slice U8)) (iM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (c : conn.Conn Bf Rn) (built : output.Built) (len : Usize) : Prop where
  len_eq : len.val = built.header.val + (UScalar.cast UScalarTy.Usize built.plan.text).val
  built_ok : output.Conn.build iR iM eR eM c built.plan = ok (some built)
  plan_facts : PlanFacts c built.plan
  cold_tx_sound : ColdTxSound c
  tx_ok : TxChecksumAndMtuOk c
  iss_una : c.send.iss.val ≤ c.send.una.val
  iss_next : c.send.iss.val ≤ c.send.next.val
  next_max : c.send.next.val ≤ c.send.max.val
  una_max : c.send.una.val ≤ c.send.max.val
  max_lt : c.send.max.val < seq.LIMIT.val
  rto_ge : 1000 ≤ c.rtt.rto.val
  ka_ms_ok : c.state ≠ .TimeWait → c.keep_alive_ms = seq.FAR ∨ 1 ≤ c.keep_alive_ms.val
  ut_ms_ok : c.state ≠ .TimeWait → c.user_timeout_ms = seq.FAR ∨ 1 ≤ c.user_timeout_ms.val
  idle_ok : IdleDeadlineOk c
  plan_origin : 0 < built.plan.text.val → ∃ source : conn.Conn Bf Rn,
    source.send = c.send ∧
    output.Conn.plan iR iM eR eM source = ok (.Segment built.plan)

private theorem refresh_cold_mask_coldTx {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    c' = { c with cold_mask := c'.cold_mask } ∧ ColdTxSound c' := by
  obtain ⟨hrow, sound⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM c c' h
  exact ⟨hrow, sound.1⟩

private theorem rtt_expire_bounded (cfg : RttSpec.Tcp.Config.Checked)
    (before : RttSpec.FiniteTcp.State) (syn : Bool) (hb : before.Bounded) :
    (RttSpec.FiniteTcp.expire cfg before syn).Bounded := by
  unfold RttSpec.FiniteTcp.State.Bounded RttSpec.FiniteTcp.expire
  exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, hb.2.2⟩

private theorem reached_true_of_ok (a b : U64) (h : seq.reached a b = ok true) :
    a.val ≤ b.val ∧ a.val < seq.FAR.val := by
  unfold seq.reached at h
  have := ok_inj h
  simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, UScalar.lt_equiv] at this
  exact this

private theorem and_eq_far_iff (a b : U64) : (a &&& b) = seq.FAR ↔ a = seq.FAR ∧ b = seq.FAR := by
  have hfar_bit : ∀ k : Nat, (hk : k < 64) → seq.FAR.bv[k] = true := by
    intro k hk
    have hbv : seq.FAR.bv = BitVec.allOnes 64 := by unfold seq.FAR; decide
    rw [hbv]; exact BitVec.getElem_allOnes k hk
  constructor
  · intro h
    have heq := congrArg UScalar.bv h
    constructor <;>
      apply UScalar.eq_of_val_eq <;>
      apply congrArg BitVec.toNat <;>
      apply BitVec.eq_of_getElem_eq <;>
      intro k hk
    · have := congrArg (fun v : BitVec 64 => v[k]) heq
      simp only [UScalar.bv_and, BitVec.getElem_and, hfar_bit k hk, Bool.and_eq_true] at this
      rw [hfar_bit k hk]; exact this.1
    · have := congrArg (fun v : BitVec 64 => v[k]) heq
      simp only [UScalar.bv_and, BitVec.getElem_and, hfar_bit k hk, Bool.and_eq_true] at this
      rw [hfar_bit k hk]; exact this.2
  · rintro ⟨rfl, rfl⟩
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getElem_eq; intro k hk
    simp [UScalar.bv_and, hfar_bit k hk]

private theorem idle_due_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (now : U64) (row self1 : conn.Conn B E) (b1 : Bool)
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.state)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (b1, self1)) :
    BurstRowWf lwE now self1 ∧ (b1 = false → HasFourTuple self1.state) := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  obtain ⟨cl, r', hid_eq, hcl_t, hcl_f⟩ := TcpLayerTopTimersTickRow.idle_due_spec iR iM eR eM row now
    (fun _ => hiss) hwf.idle_exact
  rw [hid_eq] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  cases cl with
  | true =>
    obtain ⟨_, rs, hrs_none, hr'_eq⟩ := hcl_t rfl
    obtain ⟨rs0, hrs0, _, hftw0⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
    have hrs_eq : rs = rs0 := ok_inj (hrs_none.symm.trans hrs0)
    subst hr'_eq
    refine ⟨⟨fun hc => by simp [HasFourTuple] at hc, fun hc => by simp [HasFourTuple] at hc, hwf.idle_off_iff,
      fun _ => rfl, fun _ => by unfold conn.Timers.NONE; rfl,
      (fun hc => by cases hc),
      (fun hsr _ _ => by cases hsr),
      ⟨by unfold conn.Timers.NONE; simp, fun _ => ⟨rfl, rfl⟩,
       fun _ => ⟨by unfold keepAliveDeadline; simp, by unfold userTimeoutDeadline; simp⟩⟩,
      (fun hc => by simp [HasFourTuple] at hc), hwf.now_le⟩,
      (fun hc => by cases hc)⟩
  | false =>
    obtain ⟨_, hbranch⟩ := hcl_f rfl
    rcases hbranch with ⟨_, rfl⟩ | ⟨hon, row1, ka, ut, idle_t, wake_t, hr1_disj, hr'_eq, hka_v, hut_v, hidle_v, _⟩
    · exact ⟨hwf, fun _ => hft⟩
    · subst hr'_eq
      have hrow1_eq : row1.state = row.state ∧ row1.send = row.send ∧ row1.rtt = row.rtt ∧
          row1.rtt_config = row.rtt_config ∧ row1.keep_alive_ms = row.keep_alive_ms ∧
          row1.user_timeout_ms = row.user_timeout_ms ∧ row1.idle = row.idle ∧
          row1.sacked = row.sacked ∧ row1.resend = row.resend ∧ row1.ends = row.ends ∧
          row1.tx_base_sum = row.tx_base_sum ∧ row1.tx_max_len = row.tx_max_len ∧
          row1.tos = row.tos ∧ row1.hop_limit = row.hop_limit ∧ row1.ecn = row.ecn ∧
          row1.agreed = row.agreed ∧ row1.send_cold = row.send_cold ∧ row1.recv = row.recv ∧
          row1.cc = row.cc ∧ row1.cold_mask = row.cold_mask ∧ row1.congestion = row.congestion ∧
          row1.reopen = row.reopen ∧ row1.keep_alive_from.val ≤ now.val := by
        rcases hr1_disj with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hka_le⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hka_le⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_refl _⟩
      have hrow1_now : row1.now = row.now := by
        rcases hr1_disj with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
      have hka_d : kaDeadline { row1 with timers := { row1.timers with idle := idle_t, wake := wake_t }, keep_alive_at := ka, user_timeout_at := ut } = keepAliveDeadline row1 := by
        rw [kaDeadline_eq_keepAliveDeadline]; rfl
      have hut_d : utDeadline { row1 with timers := { row1.timers with idle := idle_t, wake := wake_t }, keep_alive_at := ka, user_timeout_at := ut } = userTimeoutDeadline row1 := by
        rw [utDeadline_eq_userTimeoutDeadline _ (fun _ => by rw [hrow1_eq.2.1]; exact hiss)]; rfl
      have hcm' : ColdTxSound { row1 with timers := { row1.timers with idle := idle_t, wake := wake_t }, keep_alive_at := ka, user_timeout_at := ut } := by
        intro hct
        have hct0 : coldTx row = true := by
          unfold coldTx at hct ⊢
          rw [← hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ← hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ← hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ← hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            ← hrow1_eq.1, ← hrow1_eq.2.1]
          exact hct
        rw [hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcm hct0
      have htx' : TxChecksumAndMtuOk { row1 with timers := { row1.timers with idle := idle_t, wake := wake_t }, keep_alive_at := ka, user_timeout_at := ut } := by
        unfold TxChecksumAndMtuOk at htx ⊢
        rw [hrow1_eq.2.2.2.2.2.2.2.2.2.1, hrow1_eq.2.2.2.2.2.2.2.2.2.2.1, hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.1]; exact htx
      refine ⟨⟨fun hft1 hnt => by rw [hrow1_eq.2.2.2.2.1]; exact hwf.ka_ms_ok (hrow1_eq.1 ▸ hft1) (hrow1_eq.1 ▸ hnt),
        fun hft1 hnt => by rw [hrow1_eq.2.2.2.2.2.1]; exact hwf.ut_ms_ok (hrow1_eq.1 ▸ hft1) (hrow1_eq.1 ▸ hnt),
        by rw [hrow1_eq.2.2.2.2.2.2.1, hrow1_eq.2.2.2.2.1, hrow1_eq.2.2.2.2.2.1]; exact hwf.idle_off_iff,
        (fun hi => by rw [hrow1_eq.2.2.2.2.2.2.1, hon] at hi; cases hi),
        fun hcl => by rw [hrow1_eq.1] at hcl; simp [HasFourTuple, hcl] at hft,
        fun hli => by rw [hrow1_eq.1] at hli; simp [HasFourTuple, hli] at hft,
        fun hsr hftw hact => by
          rw [hrow1_eq.1] at hsr
          rw [hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hftw hact ⊢
          exact hwf.reopen_tw hsr hftw hact,
        ⟨hidle_v, (fun hi => by rw [hrow1_eq.2.2.2.2.2.2.1, hon] at hi; cases hi),
         fun _ => ⟨hka_v, hut_v⟩⟩,
        fun _ => ⟨hcm', by rw [hrow1_eq.2.1]; exact hiss, by rw [hrow1_eq.2.1]; exact hiss_nx,
          fun hns => by rw [hrow1_eq.2.1]; exact huna (hrow1_eq.1 ▸ hns),
          by rw [hrow1_eq.2.1]; exact hnext, by rw [hrow1_eq.2.1]; exact huna_mx,
          by rw [hrow1_eq.2.1]; exact hmax_lt, by rw [hrow1_eq.2.2.2.1]; exact hcfg,
          by rw [hrow1_eq.2.2.1]; exact hbnd, by rw [hrow1_eq.2.2.1]; exact hrto,
          by rw [hrow1_eq.2.2.2.1]; exact hmin, hrow1_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          ⟨hidle_v, by rw [hka_v, hka_d], by rw [hut_v, hut_d], fun _ _ => by rw [hrow1_eq.2.2.2.2.2.2.1]; exact hon⟩,
          htx', fun hns hl => by
            rw [hrow1_eq.2.2.2.2.2.2.2.1, hrow1_eq.2.1]
            exact hlost (hrow1_eq.1 ▸ hns) (hrow1_eq.2.2.2.2.2.2.2.2.1 ▸ hl)⟩,
        by change row1.now.val ≤ _; rw [hrow1_now]; exact hwf.now_le⟩,
        fun _ => by rw [hrow1_eq.1]; exact hft⟩

private theorem retransmit_timeout_idle_ok {B E : Type}
    (row c_res : conn.Conn B E)
    (hidle : IdleDeadlineOk row)
    (_hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hgt : row.send.una.val < row.send.max.val)
    (h1 : c_res.timers.idle = row.timers.idle)
    (h2 : c_res.keep_alive_at = row.keep_alive_at)
    (h3 : c_res.user_timeout_at = row.user_timeout_at)
    (h4 : c_res.keep_alive_owed = row.keep_alive_owed)
    (h5 : c_res.idle = row.idle)
    (h6 : c_res.state = row.state)
    (h7 : c_res.send.iss = row.send.iss)
    (h8 : c_res.send.una = row.send.una)
    (h9 : c_res.send.max = row.send.max)
    (h10 : c_res.send.window = row.send.window)
    (h11 : c_res.user_timeout_ms = row.user_timeout_ms)
    (h12 : c_res.probe_answered = row.probe_answered)
    (h13 : c_res.outstanding_since = row.outstanding_since) :
    IdleDeadlineOk c_res := by
  refine ⟨by rw [h1, h2, h3]; exact hidle.1, ?_, ?_, fun hnt ho => by rw [h5]; exact hidle.2.2.2 (h6 ▸ hnt) (h4 ▸ ho)⟩
  · have hne : row.send.max ≠ row.send.una := fun heq => by have := congrArg UScalar.val heq; omega
    have hka1 : kaDeadline row = seq.FAR.val := by unfold kaDeadline; simp [hne]
    have hka2 : kaDeadline c_res = seq.FAR.val := by unfold kaDeadline; rw [h8, h9]; simp [hne]
    rw [h2, hka2, ← hka1]; exact hidle.2.1
  · have hut_eq : utDeadline c_res = utDeadline row := by
      unfold utDeadline; rw [h11, h6, h10, h12, h7, h8, h9, h13]
      by_cases hms : row.user_timeout_ms = seq.FAR
      · simp [hms]
      · simp only [hms, ↓reduceIte]
        cases row.state with
        | Closed | Listen | TimeWait => rfl
        | _ =>
          by_cases hza : row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧ row.send.iss.val < row.send.una.val <;>
            simp [hza, hgt]
    rw [h3, hut_eq]; exact hidle.2.2.1

private theorem restore_time_wait_coldTx {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : arrive.Conn.restore_time_wait iR iM eR eM row = ok row') :
    ColdTxSound row' := by
  unfold arrive.Conn.restore_time_wait at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, href, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  exact (refresh_cold_mask_coldTx iR iM eR eM _ self1 href).2

private theorem retransmit_timeout_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.state)
    (hgt : row.send.una.val < row.send.max.val)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧
    ((row'.state = .Closed ∨ row'.state = .Listen) → row'.timers = conn.Timers.NONE) := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  unfold output.Conn.retransmit_timeout at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨⟨s, b3⟩, hsb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hs_eq : s = row.state ∧ (b3 = true ↔ row.state = .SynReceived) := by
      cases h1 : row.state <;> rw [h1] at hsb <;>
        exact ⟨(Prod.mk.inj (ok_inj hsb)).1.symm, by rw [← (Prod.mk.inj (ok_inj hsb)).2]; simp⟩
    split at h
    · rename_i htw_c
      have htw_and : row.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.active = true := by
        simp only [Bool.and_eq_true] at htw_c
        exact ⟨hs_eq.2.mp htw_c.1.1, htw_c.1.2, htw_c.2⟩
      obtain ⟨hiss_sv, hmax_sv, hbnd_sv, hrto_sv⟩ := hwf.reopen_tw htw_and.1 htw_and.2.1 htw_and.2.2
      obtain ⟨tws, mask, wake_t, r_tw, _, hrtw, _, _, hr_eq⟩ :=
        TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM
          { row with state := s, cold_mask := _, retrans := { row.retrans with r1_advised := _, negative_advice_owed := _ }, reports := _ }
      have hcm_tw := restore_time_wait_coldTx iR iM eR eM _ r_tw hrtw
      rw [hrtw, bind_ok] at h
      obtain ⟨b4, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨rs, hrs, _, _⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
        unfold arrive.Conn.close_row at h
        rw [hrs, bind_ok] at h
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain rfl := ok_inj h
        exact ⟨⟨fun hc => by simp [HasFourTuple] at hc, fun hc => by simp [HasFourTuple] at hc,
          (by
            subst hr_eq; dsimp only
            by_cases hfar : (row.reopen.saved.keep_alive_ms &&& row.reopen.saved.user_timeout_ms) = seq.FAR
            · simp only [hfar, ↓reduceIte, true_iff]; exact (and_eq_far_iff _ _).mp hfar
            · simp only [hfar, ↓reduceIte, reduceCtorEq, false_iff]
              intro hboth; exact hfar ((and_eq_far_iff _ _).mpr hboth)),
          fun _ => rfl,
          fun _ => by unfold conn.Timers.NONE; rfl, (fun hc => by cases hc),
          (fun hsr _ _ => by cases hsr),
          ⟨by simp [conn.Timers.NONE], fun _ => ⟨rfl, rfl⟩,
           fun _ => ⟨by unfold keepAliveDeadline; simp, by unfold userTimeoutDeadline; simp⟩⟩,
          fun hc => by simp [HasFourTuple] at hc, by subst hr_eq; exact hwf.now_le⟩,
          fun _ => rfl⟩
      · obtain rfl := ok_inj h; subst hr_eq
        refine ⟨⟨fun _ hc => absurd rfl hc, fun _ hc => absurd rfl hc, ?_, fun _ => rfl,
          (fun hc => by cases hc), (fun hc => by cases hc), (fun hsr _ _ => by cases hsr),
          ⟨by simp [conn.Timers.NONE], fun _ => ⟨rfl, rfl⟩,
           fun _ => ⟨by unfold keepAliveDeadline; simp, by unfold userTimeoutDeadline; simp⟩⟩,
          fun _ => ⟨hcm_tw, hiss_sv, hiss_sv, fun _ => le_refl _, le_refl _, le_refl _, hmax_sv,
            hcfg, hbnd_sv, hrto_sv, hmin, hwf.now_le,
            ⟨by simp [conn.Timers.NONE], by unfold kaDeadline; simp, by unfold utDeadline; simp,
             fun hc _ => absurd rfl hc⟩,
            htx, fun hns _ => absurd rfl hns.2.2⟩, hwf.now_le⟩,
          by rintro (hc | hc) <;> cases hc⟩
        · dsimp only
          by_cases hfar : (row.reopen.saved.keep_alive_ms &&& row.reopen.saved.user_timeout_ms) = seq.FAR
          · simp only [hfar, ↓reduceIte, true_iff]; exact (and_eq_far_iff _ _).mp hfar
          · simp only [hfar, ↓reduceIte, reduceCtorEq, false_iff]
            intro hboth; exact hfar ((and_eq_far_iff _ _).mpr hboth)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨rs, r_la, hrs_none, hla, hr_eq, _, hwake_la, hftw_la, _⟩ :=
          TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM
            { row with state := s, cold_mask := _, opened := o, retrans := { row.retrans with r1_advised := _, negative_advice_owed := _ }, reports := _ }
        rw [hla] at h; obtain rfl := ok_inj h; subst hr_eq
        refine ⟨⟨fun hc => by simp [HasFourTuple] at hc, fun hc => by simp [HasFourTuple] at hc, hwf.idle_off_iff,
          fun _ => rfl, (fun hc => by cases hc), fun _ => hwake_la,
          (fun hsr _ _ => by cases hsr),
          ⟨by simp [conn.Timers.NONE], fun _ => ⟨rfl, rfl⟩,
           fun _ => ⟨by unfold keepAliveDeadline; simp, by unfold userTimeoutDeadline; simp⟩⟩,
          fun hc => by simp [HasFourTuple] at hc, hwf.now_le⟩,
          fun _ => rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨rs, hrs, _, hftw_none⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
        unfold arrive.Conn.close_row at h
        rw [hrs, bind_ok] at h
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain rfl := ok_inj h
        exact ⟨⟨fun hc => by simp [HasFourTuple] at hc, fun hc => by simp [HasFourTuple] at hc, hwf.idle_off_iff, fun _ => rfl,
          fun _ => by unfold conn.Timers.NONE; rfl, (fun hc => by cases hc),
          (fun hsr _ _ => by cases hsr),
          ⟨by simp [conn.Timers.NONE], fun _ => ⟨rfl, rfl⟩,
           fun _ => ⟨by unfold keepAliveDeadline; simp, by unfold userTimeoutDeadline; simp⟩⟩,
          fun hc => by simp [HasFourTuple] at hc, hwf.now_le⟩,
          fun _ => rfl⟩
  · obtain ⟨r1, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨a_ag, c_cc, _, _, c1_cc⟩, hac, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨self1, href, h⟩ := bind_ok_inv h
    obtain ⟨hm_eq, hcm1⟩ := refresh_cold_mask_coldTx iR iM eR eM _ self1 href
    obtain ⟨t, ht, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨t1, ht1, h⟩ := bind_ok_inv h
    obtain ⟨i5_rto, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain rfl := ok_inj h
    let i6_ret := core.num.U64.saturating_add now i5_rto
    have ht1_id : t1.idle = row.timers.idle := by
      split at ht1 <;> (obtain rfl := ok_inj ht1; rw [hm_eq])
    have hi3_eq : i3 = if row.send.una = row.send.iss then self1.send.iss else self1.send.una := by
      split at hi3 <;> rename_i hs <;> simp [hs] <;> exact (ok_inj hi3).symm
    have hsp := RttProofs.tcp_expire_spec self1.rtt_config self1.rtt (decide (row.send.una = row.send.iss))
      (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd)
    rw [ht] at hsp
    have hsp' : RttProofs.tcp t = RttSpec.FiniteTcp.expire ⟨RttProofs.config self1.rtt_config, by rw [hm_eq]; exact hcfg⟩
        (RttProofs.tcp self1.rtt) (decide (row.send.una = row.send.iss)) := by simpa using hsp
    have ht_bnd : (RttProofs.tcp t).Bounded := by
      rw [hsp']; exact rtt_expire_bounded _ _ _ (by rw [hm_eq]; exact hbnd)
    have ht_ge : 1000 ≤ t.rto.val := by
      rw [RttFacts.expire_eq] at hsp'
      have hrto_eq : t.rto.val = (RttProofs.tcp t).rto := rfl
      rw [hrto_eq, hsp']; dsimp only
      have hmin_eq : (RttProofs.config self1.rtt_config).minimum = row.rtt_config.minimum.val := by rw [hm_eq]; rfl
      have hclk_lim : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
      have hvalid : (RttProofs.config self1.rtt_config).Valid := by rw [hm_eq]; exact hcfg
      cases hcap : (RttProofs.config self1.rtt_config).maximum with
      | none => simp only [hcap]; omega
      | some cap =>
        simp only [hcap]
        have hle_cap : (RttProofs.config self1.rtt_config).minimum ≤ cap := by
          have h2 := hvalid.2.2; simp [hcap] at h2; exact le_trans h2.1 h2.2.2
        omega
    have hst_out : self1.state = row.state := by rw [hm_eq]
    have hcm_out : ColdTxSound ({ self1 with
        resend := conn.Resend.No,
        timers := { t1 with retransmit := i6_ret },
        send := { self1.send with next := i3 },
        rtt := t } : conn.Conn B E) := by
      intro hct
      exact hcm1 (by simpa [coldTx] using hct)
    have hka_d_eq : keepAliveDeadline ({ self1 with resend := conn.Resend.No, timers := { t1 with retransmit := i6_ret }, send := { self1.send with next := i3 }, rtt := t } : conn.Conn B E) = keepAliveDeadline row := by
      have hne : row.send.max ≠ row.send.una := fun heq => by have := congrArg UScalar.val heq; omega
      unfold keepAliveDeadline; dsimp only; rw [hm_eq]; simp [hne]
    have hut_d_eq : userTimeoutDeadline ({ self1 with resend := conn.Resend.No, timers := { t1 with retransmit := i6_ret }, send := { self1.send with next := i3 }, rtt := t } : conn.Conn B E) = userTimeoutDeadline row := by
      unfold userTimeoutDeadline; dsimp only; rw [hm_eq]
      by_cases hms : row.user_timeout_ms = seq.FAR
      · simp [hms]
      · simp only [hms, ↓reduceIte]
        cases row.state with
        | Closed | Listen | TimeWait => rfl
        | _ =>
          by_cases hza : row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧ (row.send.una == row.send.iss) = false <;>
            simp [hza, hgt]
    refine ⟨⟨fun hft1 hnt => by rw [hm_eq]; exact hwf.ka_ms_ok (hst_out ▸ hft1) (hst_out ▸ hnt),
      fun hft1 hnt => by rw [hm_eq]; exact hwf.ut_ms_ok (hst_out ▸ hft1) (hst_out ▸ hnt),
      by rw [hm_eq]; exact hwf.idle_off_iff,
      fun hi => by rw [hm_eq]; exact hwf.idle_off_ka (by rw [hm_eq] at hi; exact hi),
      fun hcl => by rw [hst_out] at hcl; simp [HasFourTuple, hcl] at hft,
      fun hli => by rw [hst_out] at hli; simp [HasFourTuple, hli] at hft,
      fun hsr hftw hact => by rw [hm_eq] at hsr hftw hact ⊢; exact hwf.reopen_tw hsr hftw hact,
      ⟨by rw [ht1_id, hm_eq]; exact hwf.idle_exact.1,
       fun hi => by rw [hm_eq] at hi ⊢; exact hwf.idle_exact.2.1 hi,
       fun hi => by
         have h1 := hwf.idle_exact.2.2 (by rw [hm_eq] at hi; exact hi)
         rw [hka_d_eq, hut_d_eq, hm_eq]; exact h1⟩,
      (fun _ => by
        refine ⟨hcm_out, by rw [hm_eq]; exact hiss,
          by rw [hi3_eq]; split <;> [exact le_refl _; (rw [hm_eq]; exact hiss)],
          fun hns => by
            rw [hi3_eq]; split
            · rename_i heq; rw [hm_eq, heq]
            · exact le_refl _,
          by rw [hi3_eq]; split <;> (rw [hm_eq]; dsimp only; omega),
          by rw [hm_eq]; exact huna_mx,
          by rw [hm_eq]; exact hmax_lt,
          by rw [hm_eq]; exact hcfg, ht_bnd, ht_ge, by rw [hm_eq]; exact hmin,
          by rw [hm_eq]; exact hka_le,
          retransmit_timeout_idle_ok row _ hidle hiss hgt ht1_id (by rw [hm_eq]) (by rw [hm_eq])
            (by rw [hm_eq]) (by rw [hm_eq]) hst_out (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq])
            (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq]),
          by unfold TxChecksumAndMtuOk at htx ⊢; rw [hm_eq]; exact htx,
          fun _ hc => by cases hc⟩),
      by change self1.now.val ≤ _; rw [hm_eq]; exact hwf.now_le⟩,
      by rintro (hcl | hli) <;> [rw [hst_out] at hcl; rw [hst_out] at hli] <;> simp [HasFourTuple, *] at hft⟩

private theorem tick_preserves_ft_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE clk row)
    (hclk_le : clk.val ≤ now.val)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' := by
  have hwf_now := burstRowWf_mono hwf hclk_le
  by_cases hft : HasFourTuple row.state
  swap
  · have hcl_or_li : row.state = .Closed ∨ row.state = .Listen := by
      cases hs : row.state <;> simp [HasFourTuple, hs] at hft ⊢
    have hwake : row.timers.wake = seq.FAR := by
      rcases hcl_or_li with h1 | h1
      · exact hwf_now.closed_wake h1
      · exact hwf_now.listen_wake h1
    unfold output.Conn.tick at h
    obtain ⟨i0, hi0, h⟩ := bind_ok_inv h
    have hi0_le : i0.val ≤ now.val := by
      split at hi0 <;> obtain rfl := ok_inj hi0 <;> first | exact le_refl _ | exact hwf_now.now_le
    obtain ⟨tw_due, htw, h⟩ := bind_ok_inv h
    have htw_f : tw_due = false := by
      unfold conn.Conn.time_wait_due at htw
      rcases hcl_or_li with h1 | h1 <;> simp [h1] at htw <;> exact htw
    obtain ⟨bw, hbw, h⟩ := bind_ok_inv h
    have hbw_f : bw = false := by
      unfold seq.reached at hbw; rw [hwake] at hbw
      have := ok_inj hbw; simp at this; exact this
    subst htw_f; subst hbw_f
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
      hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi0_le⟩
  have hclose_wf : ∀ {c1 c2}, arrive.Conn.close_row iR iM eR eM c1 = ok c2 →
      c1.keep_alive_ms = row.keep_alive_ms → c1.user_timeout_ms = row.user_timeout_ms →
      c1.idle = row.idle → c1.keep_alive_at = row.keep_alive_at → c1.now.val ≤ now.val →
      BurstRowWf lwE now c2 := by
    intro c1 c2 hcl hka1 hut1 hid1 hkat1 hnow1
    obtain ⟨rs, hrs, _, hftw_none⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
    unfold arrive.Conn.close_row at hcl
    rw [hrs, bind_ok] at hcl
    simp only [lift, bind_ok] at hcl
    obtain ⟨⟨_, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
    obtain rfl := ok_inj hcl
    exact ⟨fun hc => by simp [HasFourTuple] at hc, fun hc => by simp [HasFourTuple] at hc,
      by rw [hid1, hka1, hut1]; exact hwf_now.idle_off_iff,
      fun _ => rfl,
      fun _ => by unfold conn.Timers.NONE; rfl, (fun hc => by cases hc),
      (fun hsr _ _ => by cases hsr),
      ⟨by simp [conn.Timers.NONE], fun _ => ⟨rfl, rfl⟩,
       fun _ => ⟨by unfold keepAliveDeadline; simp, by unfold userTimeoutDeadline; simp⟩⟩,
      (fun hc => by simp [HasFourTuple] at hc), hnow1⟩
  have hbody : ∀ i_now (tw_due : Bool), i_now.val ≤ now.val →
      (if tw_due = true then
        arrive.Conn.close_row iR iM eR eM
          { row with owes := true, now := i_now, reports := { row.reports with close := conn.CloseReport.Normal, pending := true } }
      else do
        let (b1, self1) ← alive.Conn.idle_due iR iM eR eM { row with owes := true, now := i_now } now
        if b1 then ok self1
        else do
          let b2 ← seq.reached self1.timers.retransmit now
          let self2 ← if b2 then
              if self1.send.max > self1.send.una then
                output.Conn.retransmit_timeout iR iM eR eM self1 now
              else
                conn.Conn.refresh_cold_mask iR iM eR eM
                  { self1 with timers := { self1.timers with retransmit := seq.FAR }, ecn := { self1.ecn with timer_hold := false } }
            else ok self1
          let b3 ← seq.reached self2.timers.ack now
          let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (self2.ack_owed, self2.timers.ack)
          let b5 ← seq.reached self2.timers.persist now
          let i2 ← conn.Conn.unsent iR iM eR eM { self2 with ack_owed := b4, timers := { self2.timers with ack := i1 } }
          let (s, b6) ← match self2.state with
            | conn.State.Closed => ok (conn.State.Closed, false)
            | conn.State.Listen => ok (conn.State.Listen, false)
            | conn.State.SynSent => ok (conn.State.SynSent, true)
            | conn.State.SynReceived => ok (conn.State.SynReceived, true)
            | conn.State.Established => ok (conn.State.Established, false)
            | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
            | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
            | conn.State.CloseWait => ok (conn.State.CloseWait, false)
            | conn.State.Closing => ok (conn.State.Closing, false)
            | conn.State.LastAck => ok (conn.State.LastAck, false)
            | conn.State.TimeWait => ok (conn.State.TimeWait, false)
          let i3 ← if b5 && (((i2 = 0#u64) || (self2.send.next != self2.send.una)) || b6)
            then ok seq.FAR else ok self2.timers.persist
          let t ← conn.Timers.settle { self2.timers with persist := i3, ack := i1 }
          ok { self2 with state := s, ack_owed := b4, timers := t }) = ok row' →
      BurstRowWf lwE now row' := by
    intro i_now tw_due hi hb
    cases tw_due with
    | true => simp only [↓reduceIte] at hb; exact hclose_wf hb rfl rfl rfl rfl hi
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨b1, self1⟩, hidle_due, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      have hwf_row0 : BurstRowWf lwE now { row with owes := true, now := i_now } :=
        ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
          hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi⟩
      obtain ⟨hwf1, hft1⟩ := idle_due_preserves_wf iR iM eR eM lwE now _ self1 b1 hwf_row0 hft hidle_due
      cases b1 with
      | true => simp only [↓reduceIte] at hb; obtain rfl := ok_inj hb; exact hwf1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        have hft1' := hft1 rfl
        obtain ⟨b2, _, hb⟩ := bind_ok_inv hb
        obtain ⟨self2, hself2, hb⟩ := bind_ok_inv hb
        have hwf2_all : BurstRowWf lwE now self2 ∧
            ((self2.state = .Closed ∨ self2.state = .Listen) → self2.timers = conn.Timers.NONE) := by
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself2; obtain rfl := ok_inj hself2
            exact ⟨hwf1, by rintro (hcl | hli) <;> simp [HasFourTuple, *] at hft1'⟩
          | true =>
            simp only [↓reduceIte] at hself2
            by_cases hgt : self1.send.max > self1.send.una
            · simp only [hgt, ↓reduceIte] at hself2
              exact retransmit_timeout_preserves_wf iR iM eR eM lwE now self1 self2 hwf1 hft1' hgt hself2
            · simp only [hgt, ↓reduceIte] at hself2
              obtain ⟨hm_eq, hcm2⟩ := refresh_cold_mask_coldTx iR iM eR eM _ self2 hself2
              obtain ⟨_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf1.ft hft1'
              refine ⟨⟨by rw [hm_eq]; exact hwf1.ka_ms_ok,
                by rw [hm_eq]; exact hwf1.ut_ms_ok,
                by rw [hm_eq]; exact hwf1.idle_off_iff,
                fun hi => by rw [hm_eq]; exact hwf1.idle_off_ka (by rw [hm_eq] at hi; exact hi),
                fun hcl => by rw [hm_eq] at hcl; dsimp only at hcl; simp [HasFourTuple, hcl] at hft1',
                fun hli => by rw [hm_eq] at hli; dsimp only at hli; simp [HasFourTuple, hli] at hft1',
                fun hsr hftw hact => by rw [hm_eq] at hsr hftw hact ⊢; exact hwf1.reopen_tw hsr hftw hact,
                ⟨by rw [hm_eq]; exact hwf1.idle_exact.1,
                 fun hi => by rw [hm_eq] at hi ⊢; exact hwf1.idle_exact.2.1 hi,
                 fun hi => by
                   have h1 := hwf1.idle_exact.2.2 (by rw [hm_eq] at hi; exact hi)
                   rw [hm_eq]; exact h1⟩,
                fun _ => ⟨hcm2, by rw [hm_eq]; exact a2, by rw [hm_eq]; exact a2',
                  by rw [hm_eq]; exact a3, by rw [hm_eq]; exact a4, by rw [hm_eq]; exact a4',
                  by rw [hm_eq]; exact a5, by rw [hm_eq]; exact a6, by rw [hm_eq]; exact a7,
                  by rw [hm_eq]; exact a8, by rw [hm_eq]; exact a9,
                  by rw [hm_eq]; exact a10, by rw [hm_eq]; exact a11,
                  by rw [hm_eq]; exact a12, by rw [hm_eq]; exact a13⟩,
                  by rw [hm_eq]; exact hwf1.now_le⟩,
                by rintro (hcl | hli) <;> [rw [hm_eq] at hcl; rw [hm_eq] at hli] <;> dsimp only at * <;> simp [HasFourTuple, *] at hft1'⟩
        obtain ⟨hwf2, hcl2_none⟩ := hwf2_all
        obtain ⟨b3, _, hb⟩ := bind_ok_inv hb
        obtain ⟨⟨b4, i1⟩, hi1_eq, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
        obtain ⟨b5, _, hb⟩ := bind_ok_inv hb
        obtain ⟨i2, _, hb⟩ := bind_ok_inv hb
        obtain ⟨⟨s, b6⟩, hss2, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
        have hs2_eq : s = self2.state := by
          cases hst : self2.state <;> rw [hst] at hss2 <;> exact (Prod.mk.inj (ok_inj hss2)).1.symm
        obtain ⟨i3, hi3_eq, hb⟩ := bind_ok_inv hb
        obtain ⟨t, ht, hb⟩ := bind_ok_inv hb
        obtain rfl := ok_inj hb
        have ht_id : t.idle = self2.timers.idle := by
          unfold conn.Timers.settle at ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht; rfl
        have hcl_wake : (self2.state = .Closed ∨ self2.state = .Listen) → t.wake = seq.FAR := by
          intro hcl
          have hnone := hcl2_none hcl
          have hi1_far : i1 = seq.FAR := by
            split at hi1_eq
            · exact (Prod.mk.inj (ok_inj hi1_eq)).2.symm
            · rw [(Prod.mk.inj (ok_inj hi1_eq)).2.symm, hnone]; unfold conn.Timers.NONE; rfl
          have hi3_far : i3 = seq.FAR := by
            split at hi3_eq
            · exact (ok_inj hi3_eq).symm
            · rw [(ok_inj hi3_eq).symm, hnone]; unfold conn.Timers.NONE; rfl
          unfold conn.Timers.settle at ht
          rw [hnone, hi1_far, hi3_far] at ht
          obtain ⟨_, h1, ht⟩ := bind_ok_inv ht
          obtain ⟨_, h2, ht⟩ := bind_ok_inv ht
          obtain ⟨_, h3, ht⟩ := bind_ok_inv ht
          obtain ⟨_, h4, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht
          have m1 := min64_val h1; have m2 := min64_val h2
          have m3 := min64_val h3; have m4 := min64_val h4
          apply UScalar.eq_of_val_eq; simp [conn.Timers.NONE] at m1 m2 m3 m4 ⊢; omega
        exact ⟨fun hft2 hnt => hwf2.ka_ms_ok (hs2_eq ▸ hft2) (hs2_eq ▸ hnt),
          fun hft2 hnt => hwf2.ut_ms_ok (hs2_eq ▸ hft2) (hs2_eq ▸ hnt),
          hwf2.idle_off_iff, hwf2.idle_off_ka,
          fun hcl => hcl_wake (Or.inl (hs2_eq ▸ hcl)),
          fun hli => hcl_wake (Or.inr (hs2_eq ▸ hli)),
          fun hsr hftw hact => hwf2.reopen_tw (hs2_eq ▸ hsr) hftw hact,
          ⟨by rw [ht_id]; exact hwf2.idle_exact.1, hwf2.idle_exact.2.1,
           fun hi => by
             have h1 := hwf2.idle_exact.2.2 hi
             exact ⟨by unfold keepAliveDeadline; dsimp only; rw [hs2_eq]; exact h1.1,
                    by unfold userTimeoutDeadline; dsimp only; rw [hs2_eq]; exact h1.2⟩⟩,
          fun hft2 => by
            have hft2' : HasFourTuple self2.state := hs2_eq ▸ hft2
            obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf2.ft hft2'
            exact ⟨by intro hct; exact a1 (by unfold coldTx at hct ⊢; dsimp only at hct; rw [hs2_eq] at hct; exact hct),
              a2, a2', fun hns => a3 (by rw [← hs2_eq]; exact hns), a4, a4', a5, a6, a7, a8, a9, a10,
              ⟨by rw [ht_id]; exact a11.1, by unfold kaDeadline; rw [hs2_eq]; exact a11.2.1,
               by unfold utDeadline; rw [hs2_eq]; exact a11.2.2.1, fun hnt ho => a11.2.2.2 (hs2_eq ▸ hnt) ho⟩,
              a12, fun hns hl => a13 (by rw [← hs2_eq]; exact hns) hl⟩,
          hwf2.now_le⟩
  unfold output.Conn.tick at h
  obtain ⟨i_now, hi_now, h⟩ := bind_ok_inv h
  have hi_le : i_now.val ≤ now.val := by
    split at hi_now <;> obtain rfl := ok_inj hi_now <;> first | exact le_refl _ | exact hwf_now.now_le
  obtain ⟨tw_due, _, h⟩ := bind_ok_inv h
  obtain ⟨bw, _, h⟩ := bind_ok_inv h
  cases bw with
  | true => simp only [↓reduceIte] at h; exact hbody i_now tw_due hi_le h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases tw_due with
    | true => simp only [↓reduceIte] at h; exact hbody i_now true hi_le h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := ok_inj h
      exact ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi_le⟩

private theorem check_retrans_r1_r2_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E) (b : Bool)
    (hwf : BurstRowWf lwE clk row)
    (h : arrive.Conn.check_retrans_r1_r2 iR iM eR eM row now = ok (b, row')) :
    BurstRowWf lwE clk row' := by
  unfold arrive.Conn.check_retrans_r1_r2 at h
  obtain ⟨⟨a, _⟩, hab, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have ha_eq : a = row.probe_answered := by
    cases ha : row.probe_answered <;> rw [ha] at hab <;> exact (Prod.mk.inj (ok_inj hab)).1.symm
  have hrow_id : { row with probe_answered := a } = row := by rw [ha_eq]
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rw [hrow_id]; exact hwf
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rw [hrow_id]; exact hwf
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        have hst : { row with resend := conn.Resend.No, probe_answered := a } =
            { row with resend := conn.Resend.No } := by rw [ha_eq]
        rw [hst]
        exact ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
          hwf.reopen_tw, hwf.idle_exact, fun hft => by
            obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, _⟩ := hwf.ft hft
            exact ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, fun _ hc => by cases hc⟩,
          hwf.now_le⟩
      · split at h
        · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨self1, href, h⟩ := bind_ok_inv h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨hm_eq, hcm1⟩ := refresh_cold_mask_coldTx iR iM eR eM _ self1 href
          refine ⟨by rw [hm_eq]; exact hwf.ka_ms_ok, by rw [hm_eq]; exact hwf.ut_ms_ok,
            by rw [hm_eq]; exact hwf.idle_off_iff,
            fun hi => by rw [hm_eq]; exact hwf.idle_off_ka (by rw [hm_eq] at hi; exact hi),
            fun hcl => by rw [hm_eq]; exact hwf.closed_wake (by rw [hm_eq] at hcl; exact hcl),
            fun hli => by rw [hm_eq]; exact hwf.listen_wake (by rw [hm_eq] at hli; exact hli),
            fun hsr hftw hact => by rw [hm_eq] at hsr hftw hact ⊢; exact hwf.reopen_tw hsr hftw hact,
            ⟨by rw [hm_eq]; exact hwf.idle_exact.1,
             fun hi => by rw [hm_eq] at hi ⊢; exact hwf.idle_exact.2.1 hi,
             fun hi => by
               have h1 := hwf.idle_exact.2.2 (by rw [hm_eq] at hi; exact hi)
               rw [hm_eq]; exact ⟨h1.1, by unfold userTimeoutDeadline; dsimp only; rw [ha_eq]; exact h1.2⟩⟩,
            fun hft => by
              obtain ⟨_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
                hwf.ft (by rw [hm_eq] at hft; exact hft)
              exact ⟨hcm1, by rw [hm_eq]; exact a2, by rw [hm_eq]; exact a2',
                by rw [hm_eq]; exact a3, by rw [hm_eq]; exact a4, by rw [hm_eq]; exact a4',
                by rw [hm_eq]; exact a5, by rw [hm_eq]; exact a6, by rw [hm_eq]; exact a7,
                by rw [hm_eq]; exact a8, by rw [hm_eq]; exact a9, by rw [hm_eq]; exact a10,
                ⟨by rw [hm_eq]; exact a11.1, by rw [hm_eq]; exact a11.2.1,
                 by rw [hm_eq]; unfold utDeadline; dsimp only; rw [ha_eq]; exact a11.2.2.1,
                 by rw [hm_eq]; exact a11.2.2.2⟩,
                by unfold TxChecksumAndMtuOk at a12 ⊢; rw [hm_eq]; exact a12,
                by rw [hm_eq]; exact a13⟩,
            by rw [hm_eq]; exact hwf.now_le⟩
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rw [hrow_id]; exact hwf

private theorem plan_row_ready {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (key : Std.Array U8 32#usize)
    (row row3 : conn.Conn B E) (built b5 : output.Built) (res : U8) (len : Usize)
    (hwf : BurstRowWf lwE clk row)
    (hres : (res &&& 1#u8) ≠ 0#u8)
    (hplan : plan_row iR iM eR eM row key built now = ok (res, row3, b5))
    (hlen : output.Built.length b5 = ok len) :
    PreparedRowReady iR iM eR eM row3 b5 len := by
  have hlen_eq : len.val = b5.header.val + (UScalar.cast UScalarTy.Usize b5.plan.text).val := by
    unfold output.Built.length at hlen
    simp only [lift, bind_ok] at hlen
    exact add_ok b5.header _ len hlen
  unfold plan_row at hplan
  obtain ⟨bsyn, hbsyn, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row1, hrow1, hplan⟩ := bind_ok_inv hplan
  have hwf1 : BurstRowWf lwE clk row1 := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1; exact hwf
    | true =>
      simp only [↓reduceIte] at hrow1
      have hsyn_st : (row.state = .SynSent ∨ row.state = .SynReceived) ∧ row.send.max = row.send.iss := by
        unfold user.Conn.syn_unsent at hbsyn
        obtain ⟨b0, hb0, hbsyn⟩ := bind_ok_inv hbsyn
        cases b0 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hbsyn; cases ok_inj hbsyn
        | true =>
          simp only [↓reduceIte] at hbsyn
          obtain ⟨b1, hb1, hbsyn⟩ := bind_ok_inv hbsyn
          cases hst : row.state <;> rw [hst] at hb1 <;> obtain rfl := ok_inj hb1 <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbsyn
          · cases ok_inj hbsyn
          · cases ok_inj hbsyn
          · exact ⟨Or.inl rfl, of_decide_eq_true (ok_inj hbsyn)⟩
          · exact ⟨Or.inr rfl, of_decide_eq_true (ok_inj hbsyn)⟩
          all_goals cases ok_inj hbsyn
      have hft : HasFourTuple row.state := by rcases hsyn_st.1 with h1 | h1 <;> rw [h1] <;> trivial
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, _⟩ := hwf.ft hft
      unfold seat_syn_iss at hrow1
      obtain ⟨_, _, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨iss1, _, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨r_seat, hr_seat, hrow1⟩ := bind_ok_inv hrow1
      obtain ⟨tso, _, hrow1⟩ := bind_ok_inv hrow1
      obtain rfl := ok_inj hrow1
      unfold user.Conn.seat_iss at hr_seat
      simp only [lift, bind_ok] at hr_seat
      obtain ⟨start, hstart, hr_seat⟩ := bind_ok_inv hr_seat
      have hstart_lt : start.val < seq.LIMIT.val := by
        have hv := add_ok seq.CYCLE _ start hstart
        have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
        have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
        have hi_lt : (core.convert.num.FromU64U32.from iss1).val < 4294967296 := by
          have hb := iss1.hBounds
          have hfv : (core.convert.num.FromU64U32.from iss1).val = iss1.val := by
            unfold core.convert.num.FromU64U32.from
            simp only [UScalar.val, BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (lt_of_lt_of_le hb (show 2 ^ UScalarTy.U32.numBits ≤ 2 ^ UScalarTy.U64.numBits by decide))
          simp [U32.numBits] at hb; omega
        omega
      have hr_seat_eq : ∃ urg : U64, r_seat = { row with
            send := { row.send with iss := start, una := start, next := start, max := start, wl2 := start },
            isn := conn.Isn.Seated,
            send_cold := { row.send_cold with urgent := urg } } := by
        split at hr_seat
        · obtain ⟨_, _, hr_seat⟩ := bind_ok_inv hr_seat
          obtain rfl := ok_inj hr_seat
          exact ⟨_, rfl⟩
        · obtain rfl := ok_inj hr_seat
          exact ⟨row.send_cold.urgent, rfl⟩
      obtain ⟨urg, rfl⟩ := hr_seat_eq
      have hnot_lt_old : ¬ row.send.una.val < row.send.max.val := by
        have hmx : row.send.max.val = row.send.iss.val := congrArg UScalar.val hsyn_st.2
        omega
      have hiss_eq : row.send.una = row.send.iss :=
        UScalar.eq_of_val_eq (by have hmx := congrArg UScalar.val hsyn_st.2; omega)
      have hnot_lt_iu : ¬ row.send.iss.val < row.send.una.val := by
        rw [hiss_eq]; exact lt_irrefl _
      have hnot_lt_im : ¬ row.send.iss.val < row.send.max.val := by
        rw [hsyn_st.2]; exact lt_irrefl _
      have hka_eq : kaDeadline ({ row with send := { row.send with iss := start, una := start, next := start, max := start, wl2 := start }, isn := conn.Isn.Seated, send_cold := { row.send_cold with urgent := urg, ts_offset := tso } } : conn.Conn B E) =
          kaDeadline row := by
        unfold kaDeadline; rcases hsyn_st.1 with h1 | h1 <;> simp [h1]
      have hut_eq : utDeadline ({ row with send := { row.send with iss := start, una := start, next := start, max := start, wl2 := start }, isn := conn.Isn.Seated, send_cold := { row.send_cold with urgent := urg, ts_offset := tso } } : conn.Conn B E) =
          utDeadline row := by
        unfold utDeadline
        by_cases hms : row.user_timeout_ms = seq.FAR
        · simp [hms]
        · simp only [hms, ↓reduceIte]
          rcases hsyn_st.1 with h1 | h1 <;> simp [h1, hnot_lt_old, hnot_lt_iu]
      have hka_ex : keepAliveDeadline ({ row with send := { row.send with iss := start, una := start, next := start, max := start, wl2 := start }, isn := conn.Isn.Seated, send_cold := { row.send_cold with urgent := urg, ts_offset := tso } } : conn.Conn B E) =
          keepAliveDeadline row := by
        unfold keepAliveDeadline; rcases hsyn_st.1 with h1 | h1 <;> simp [h1]
      have hut_ex : userTimeoutDeadline ({ row with send := { row.send with iss := start, una := start, next := start, max := start, wl2 := start }, isn := conn.Isn.Seated, send_cold := { row.send_cold with urgent := urg, ts_offset := tso } } : conn.Conn B E) =
          userTimeoutDeadline row := by
        unfold userTimeoutDeadline
        by_cases hms : row.user_timeout_ms = seq.FAR
        · simp [hms]
        · simp only [hms, ↓reduceIte]
          rcases hsyn_st.1 with h1 | h1 <;> simp [h1, hnot_lt_old, hiss_eq, hnot_lt_im]
      refine ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
        hwf.reopen_tw,
        ⟨hwf.idle_exact.1, hwf.idle_exact.2.1, fun hi => by rw [hka_ex, hut_ex]; exact hwf.idle_exact.2.2 hi⟩,
        fun _ => ⟨a1, le_refl _, le_refl _, fun _ => le_refl _, le_refl _, le_refl _, hstart_lt,
          a6, a7, a8, a9, a10, ⟨a11.1, by rw [hka_eq]; exact a11.2.1, by rw [hut_eq]; exact a11.2.2.1, a11.2.2.2⟩,
          a12, fun hns _ => by
            exfalso; rcases hsyn_st.1 with h1 | h1
            · exact hns.1 h1
            · exact hns.2.1 h1⟩, hwf.now_le⟩
  have hbuild_ready : ∀ (r_in : conn.Conn B E) (pl : output.Plan) (i_now : U64),
      BurstRowWf lwE clk r_in →
      PlanFacts r_in pl →
      (0 < pl.text.val → ∃ source : conn.Conn B E, source.send = r_in.send ∧
        output.Conn.plan iR iM eR eM source = ok (.Segment pl)) →
      HasFourTuple r_in.state →
      output.Conn.build iR iM eR eM { r_in with now := i_now } pl = ok (some b5) →
      PreparedRowReady iR iM eR eM { r_in with now := i_now } b5 len := by
    intro r_in pl i_now hwf_in hpf origin hft_in ho
    obtain ⟨a1, a2, a2', _, a4, a4', a5, _, _, a8, _, _, a11, a12, _⟩ := hwf_in.ft hft_in
    have hpl_eq : b5.plan = pl :=
      (build_header_and_len iR iM eR eM { r_in with now := i_now } pl b5 a1 a12 ho).1
    have hpf' : PlanFacts { r_in with now := i_now } b5.plan := by
      rw [hpl_eq]; exact ⟨hpf.seq_ge_una_or_ka, hpf.seq_le_max, hpf.progress⟩
    refine ⟨hlen_eq, by rwa [hpl_eq], hpf', a1, a12, a2, a2', a4, a4', a5, a8,
      hwf_in.ka_ms_ok hft_in, hwf_in.ut_ms_ok hft_in, a11, ?_⟩
    rw [hpl_eq]
    exact origin
  have hzero_absurd : (0#u8 &&& 1#u8) ≠ 0#u8 → False := by decide
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
    exact absurd hres hzero_absurd
  | Nothing =>
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
    exact absurd hres hzero_absurd
  | Segment pl =>
    dsimp only at hplan
    have hft1 : HasFourTuple row1.state := by
      by_contra hn
      have hcl_or_li : row1.state = .Closed ∨ row1.state = .Listen := by
        cases hs : row1.state <;> simp [HasFourTuple, hs] at hn ⊢
      unfold output.Conn.plan at hp
      rcases hcl_or_li with h1 | h1 <;> rw [h1] at hp
      · obtain ⟨o0, ho0, hp⟩ := bind_ok_inv hp
        unfold output.Conn.plan_ack at ho0; simp [h1] at ho0; subst ho0
        unfold output.segment_or_nothing at hp; cases ok_inj hp
      · obtain ⟨o0, ho0, hp⟩ := bind_ok_inv hp
        unfold output.Conn.plan_ack at ho0; simp [h1] at ho0; subst ho0
        unfold output.segment_or_nothing at hp; cases ok_inj hp
    obtain ⟨_, a2, a2', a3, a4, a4', _, _, _, _, _, _, _, _, a13⟩ := hwf1.ft hft1
    have hpf1 : PlanFacts row1 pl := by
      by_cases htw1 : row1.state = .TimeWait
      · unfold output.Conn.plan at hp
        rw [htw1] at hp
        obtain ⟨o0, ho0, hp⟩ := bind_ok_inv hp
        cases o0 with
        | none => unfold output.segment_or_nothing at hp; cases ok_inj hp
        | some pl0 =>
          unfold output.segment_or_nothing at hp
          obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          unfold output.Conn.plan_ack at ho0
          obtain ⟨_, _, ho0⟩ := bind_ok_inv ho0
          split at ho0
          · rename_i hc
            have hao : row1.ack_owed = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
            obtain rfl := Option.some.inj (ok_inj ho0)
            exact ⟨Or.inl (le_trans a2 a4'), le_refl _,
              Or.inr (Or.inr (Or.inr (Or.inr ⟨hao, by dsimp only; unfold arrive.ACK; decide, rfl⟩)))⟩
          · cases ok_inj ho0
      · exact plan_gives_facts iR iM eR eM row1 pl (fun _ => a2) (fun _ => a2') (fun _ hns => a3 hns)
          (fun _ => a4) (fun _ => a4') (fun _ hns hl => a13 ⟨hns.1, hns.2, htw1⟩ hl) hp
    split at hplan
    · simp only [lift, bind_ok] at hplan
      split at hplan
      · obtain ⟨⟨allow, row2⟩, hcr, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
        obtain ⟨fl0, hfl0, hplan⟩ := bind_ok_inv hplan
        obtain ⟨fl1, hfl1, hplan⟩ := bind_ok_inv hplan
        have hfl1_bit0 : (fl1 &&& 1#u8) = 0#u8 := by
          have hfl0_b : fl0 = 2#u8 ∨ fl0 = 0#u8 := by
            split at hfl0 <;> [exact Or.inl (ok_inj hfl0).symm; exact Or.inr (ok_inj hfl0).symm]
          split at hfl1 <;> obtain rfl := ok_inj hfl1 <;> rcases hfl0_b with rfl | rfl <;> decide
        cases allow with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hplan
          obtain ⟨reached, _, hplan⟩ := bind_ok_inv hplan
          obtain ⟨timers, settled, hplan⟩ := bind_ok_inv hplan
          obtain ⟨ack, hAck, hplan⟩ := bind_ok_inv hplan
          cases ack with
          | none =>
            obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
            exact absurd hfl1_bit0 hres
          | some ack =>
            obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
            cases o with
            | none =>
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
              exact absurd hfl1_bit0 hres
            | some b1 =>
              simp only [lift, bind_ok] at hplan
              obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
              have hwf2 := check_retrans_r1_r2_preserves_wf iR iM eR eM lwE clk now row1 row2 false hwf1 hcr
              obtain ⟨_, _, checked, denied, _⟩ :=
                TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec iR iM eR eM row1 now
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans checked))
              have state2 : row2.state = row1.state := by
                rw [(denied rfl).2.2.2.2]
              have hft2 : HasFourTuple row2.state := state2 ▸ hft1
              have cleaned : BurstRowWf lwE clk { row2 with timers := timers } := by
                rcases denied_persist_timers row2.timers timers reached settled with rfl | ⟨_, rfl⟩
                · exact hwf2
                · refine { hwf2 with closed_wake := ?_, listen_wake := ?_ }
                  · intro closed
                    change row2.state = .Closed at closed
                    rw [closed] at hft2
                    exact False.elim hft2
                  · intro listen
                    change row2.state = .Listen at listen
                    rw [listen] at hft2
                    exact False.elim hft2
              obtain ⟨_, lower, lowerNext, _, upperNext, upper, _⟩ := hwf2.ft hft2
              have ackFacts := plan_ack_facts iR iM eR eM { row2 with timers := timers } ack
                lower upper lowerNext upperNext hAck
              have quiet := (plan_ack_quiet iR iM eR eM { row2 with timers := timers } ack hAck).1
              exact hbuild_ready { row2 with timers := timers } ack i_now cleaned ackFacts.1
                (fun positive => by rw [quiet] at positive; exact False.elim (Nat.lt_irrefl 0 positive)) hft2 ho
        | true =>
          simp only [↓reduceIte] at hplan
          obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
          obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
          cases o with
          | none =>
            obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
            exact absurd hfl1_bit0 hres
          | some b1 =>
            simp only [lift, bind_ok] at hplan
            obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
            have hwf2 := check_retrans_r1_r2_preserves_wf iR iM eR eM lwE clk now row1 row2 true hwf1 hcr
            obtain ⟨al', r2', hcr', _, hcr_t⟩ := TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec iR iM eR eM row1 now
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
            have hr2_core : row2.state = row1.state ∧ row2.send = row1.send ∧
                row2.resend = row1.resend ∧ row2.keep_alive_owed = row1.keep_alive_owed ∧
                row2.ack_owed = row1.ack_owed ∧ row2.send_cold = row1.send_cold := by
              rcases hcr_t rfl with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hpf2 : PlanFacts row2 pl := by
              refine ⟨?_, ?_, ?_⟩
              · rw [hr2_core.2.1, hr2_core.2.2.2.1]; exact hpf1.seq_ge_una_or_ka
              · rw [hr2_core.2.1]; exact hpf1.seq_le_max
              · rw [hr2_core.1, hr2_core.2.1, hr2_core.2.2.1, hr2_core.2.2.2.1, hr2_core.2.2.2.2.1, hr2_core.2.2.2.2.2]
                exact hpf1.progress
            exact hbuild_ready row2 pl i_now hwf2 hpf2
              (fun _ => ⟨row1, hr2_core.2.1.symm, hp⟩) (hr2_core.1 ▸ hft1) ho
      · obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
        obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
        cases o with
        | none =>
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
          exact absurd hres hzero_absurd
        | some b1 =>
          simp only [lift, bind_ok] at hplan
          obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
          exact hbuild_ready row1 pl i_now hwf1 hpf1 (fun _ => ⟨row1, rfl, hp⟩) hft1 ho
    · obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
      cases o with
      | none =>
        obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
        exact absurd hres hzero_absurd
      | some b1 =>
        simp only [lift, bind_ok] at hplan
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
        exact hbuild_ready row1 pl i_now hwf1 hpf1 (fun _ => ⟨row1, rfl, hp⟩) hft1 ho

/-! ## 3. `offer_burst_le` and loop-level `choose_len_burst_le` -/

section HostBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `close_row` keeps `BurstRowWf`: the closed row has no four-tuple, no timers and no
deadlines, and its clock reading is the row's. -/
private theorem close_row_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk : U64) (c1 c2 : conn.Conn B E)
    (hwf : BurstRowWf lwE clk c1)
    (hcl : arrive.Conn.close_row iR iM eR eM c1 = ok c2) :
    BurstRowWf lwE clk c2 := by
  obtain ⟨rs, hrs, _, _⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
  unfold arrive.Conn.close_row at hcl
  rw [hrs, bind_ok] at hcl
  simp only [lift, bind_ok] at hcl
  obtain ⟨⟨_, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
  obtain rfl := ok_inj hcl
  exact ⟨fun hc => by simp [HasFourTuple] at hc, fun hc => by simp [HasFourTuple] at hc,
    hwf.idle_off_iff, fun _ => rfl,
    fun _ => by unfold conn.Timers.NONE; rfl, (fun hc => by cases hc),
    (fun hsr _ _ => by cases hsr),
    ⟨by simp [conn.Timers.NONE], fun _ => ⟨rfl, rfl⟩,
     fun _ => ⟨by unfold keepAliveDeadline; simp, by unfold userTimeoutDeadline; simp⟩⟩,
    (fun hc => by simp [HasFourTuple] at hc), hwf.now_le⟩

/-- `offerTail` (the plan step of `Tcp.offer` and `Tcp.offer_after_tick`) on a
well-formed row never raises `burst`. -/
private theorem offerTail_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (row : conn.Conn Bf Rn) (back0 : Option (conn.Conn Bf Rn) → Rw)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hmut0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back0))
    (hwf1 : BurstRowWf lwE s.clock row)
    (h : offerTail mem s at_ now row back0 = ok (o, s1)) :
    burst mem s1 ≤ burst mem s ∧
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len)) := by
  have hrow0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨o', back', hr', hm'⟩ := hRows.1 s.rows at_
    rw [hmut0] at hm'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hm')
    exact hr'
  unfold offerTail at h
  split at h
  · obtain ⟨⟨r_rst, b1_rst⟩, hrst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrst_eq : r_rst = row.reset := by
      cases hr : row.reset <;> rw [hr] at hrst <;> exact (Prod.mk.inj (ok_inj hrst)).1.symm
    cases b1_rst with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hr1_eq : { row with reset := r_rst } = row := by rw [hrst_eq]
      rw [hr1_eq] at h
      let s_mid : Tcp M Bf Rn Rw Ow := { s with rows := back0 (some row) }
      obtain ⟨hcnt_mid, hread_mid⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      have hcnt_m : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_mid.rows = ok n := hcnt_mid.trans hcnt
      have hb_rst := offer_reset_burst_le mem hRows s_mid s1 at_ now o n hcnt_m hat h
      obtain ⟨hc_rst, _, hcnt_rst, hprep_rst, hoth_rst⟩ := offer_reset_facts mem hRows s_mid s1 at_ now o h
      have hburst_mid : burst mem s_mid ≤ burst mem s :=
        burst_le_of_row_update mem (s := s) (s' := s_mid) rfl (le_refl _) (le_refl _) hcnt hcnt_m hat hrow0
          (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = _; rw [hread_mid at_]; simp)
          (fun j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _; rw [hread_mid j]; simp [hj])
          (rowBurstLe_refl s.clock row)
      refine ⟨le_trans hb_rst hburst_mid, hc_rst, hcnt_rst.trans hcnt_m,
        fun ho j hj => ((hoth_rst ho).2.2.2.2 j hj).trans (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 _) j = _; rw [hread_mid j]; simp [hj]),
        fun len ho => Or.inl (hprep_rst len ho)⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i_clk, eff2⟩, hieff, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hi_ge : s.clock.val ≤ i_clk.val := by
        split at hieff
        · rename_i hgt; obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hieff); have : s.clock.val < now.val := hgt; omega
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hieff); exact le_refl _
      have hr1_eq : { row with reset := r_rst } = row := by rw [hrst_eq]
      obtain ⟨⟨res, row3, b5_built⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      rw [hr1_eq] at hplan
      have hrb_plan := plan_row_burst_le _ _ _ _ s.clock eff2 s.key row row3 s.built b5_built res hplan
      obtain ⟨hcnt3, hread3⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row3
      have hburst_row3 : ∀ (s_out : Tcp M Bf Rn Rw Ow),
          s_out.clock = i_clk → s_out.rows = back0 (some row3) →
          s_out.owed_len = s.owed_len → s_out.deferred_mask = s.deferred_mask →
          s_out.deferred_at = s.deferred_at →
          burst mem s_out ≤ burst mem s := by
        intro s_out hco hro howo hdmo hdao
        by_cases hgt : s.clock.val < i_clk.val
        · exact Nat.le_of_lt (burst_lt_of_clock_gt mem (by rw [hco]; exact hgt))
        · have hce2 : s_out.clock = s.clock := by rw [hco]; exact UScalar.eq_of_val_eq (by omega)
          exact burst_le_of_row_update mem (s := s) (s' := s_out) hce2
            (by unfold L5; rw [hdmo, hdao, hce2]) (by rw [howo])
            hcnt (by rw [hro]; exact hcnt3.trans hcnt) hat hrow0
            (by rw [hro, hread3 at_]; simp)
            (fun j hj => by rw [hro, hread3 j]; simp [hj]) hrb_plan
      split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨hburst_row3 _ rfl rfl rfl rfl rfl, hi_ge, hcnt3.trans hcnt,
          fun _ j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row3)) j = _; rw [hread3 j]; simp [hj],
          fun _ hc => by cases hc⟩
      · rename_i hne0
        split at h
        · simp only [lift, bind_ok] at h
          split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact ⟨hburst_row3 _ rfl rfl rfl rfl rfl, hi_ge, hcnt3.trans hcnt,
              fun _ j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row3)) j = _; rw [hread3 j]; simp [hj],
              fun _ hc => by cases hc⟩
          · rename_i hbit0
            obtain ⟨len1, hlen1, h⟩ := bind_ok_inv h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            refine ⟨hburst_row3 _ rfl rfl rfl rfl rfl, hi_ge, hcnt3.trans hcnt,
              (fun hc _ _ => by cases hc), fun len hlo => ?_⟩
            obtain rfl := Option.some.inj hlo
            refine Or.inr ⟨rfl, row3, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row3)) at_ = _; rw [hread3 at_]; simp, ?_⟩
            exact plan_row_ready _ _ _ _ lwE s.clock eff2 s.key row row3 s.built b5_built res len1 hwf1 hbit0 hplan hlen1
        · rename_i hle1
          have hres1 : res = 1#u8 := by
            have hnv : res.val ≠ 0 := fun hv => hne0 (UScalar.eq_of_val_eq hv)
            have hle : ¬ 1 < res.val := hle1
            have h1u : (1#u8).val = 1 := rfl
            apply UScalar.eq_of_val_eq; omega
          obtain ⟨len1, hlen1, h⟩ := bind_ok_inv h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          refine ⟨hburst_row3 _ rfl rfl rfl rfl rfl, hi_ge, hcnt3.trans hcnt,
            (fun hc _ _ => by cases hc), fun len hlo => ?_⟩
          obtain rfl := Option.some.inj hlo
          refine Or.inr ⟨rfl, row3, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row3)) at_ = _; rw [hread3 at_]; simp, ?_⟩
          exact plan_row_ready _ _ _ _ lwE s.clock eff2 s.key row row3 s.built b5_built res len1 hwf1
            (by rw [hres1]; decide) hplan hlen1
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
    have hb_le : burst mem { s with rows := back0 (some row) } ≤ burst mem s :=
      burst_le_of_row_update mem (s := s) (s' := { s with rows := back0 (some row) }) rfl
        (le_refl _) (le_refl _) hcnt (hcnt1.trans hcnt) hat hrow0
        (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = _; rw [hread1 at_]; simp)
        (fun j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _; rw [hread1 j]; simp [hj])
        (rowBurstLe_refl s.clock row)
    exact ⟨hb_le, le_refl _, hcnt1.trans hcnt,
      fun _ j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _; rw [hread1 j]; simp [hj],
      fun _ hc => by cases hc⟩

/-- `Tcp.offer_after_tick` on a well-formed row that is due never raises `burst`: the tick
(and `settle_listen` when it closes the row) either moves the clock forward or never
raises the row's burst, and the plan step after it is `offerTail`. -/
private theorem offer_after_tick_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now eff : U64) (o : Option Usize)
    (row : conn.Conn Bf Rn)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows at_ = ok (some row))
    (hwf : BurstRowWf lwE s0.clock row)
    (heff : s0.clock.val ≤ eff.val)
    (hwake : row.timers.wake.val < seq.FAR.val)
    (h : Tcp.offer_after_tick mem s0 at_ now eff = ok (o, s1)) :
    burst mem s1 ≤ burst mem s0 ∧
    s0.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len)) := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s0.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  obtain ⟨⟨⟨reported, advised, relisten⟩, row1⟩, htk, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨t, b⟩, ht, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have htb : t = back0 (some row1) := by
    split at ht <;> exact (Prod.mk.inj (ok_inj ht)).1.symm
  subst htb
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
  have htick : BurstRowWf lwE eff row1 ∧ (eff = s0.clock → rowBurstLe s0.clock row row1) := by
    by_cases hnd : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
    · have hto := (tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hnd htk).1
      refine ⟨tick_preserves_ft_wf _ _ _ _ lwE s0.clock eff row row1 hwf heff hto, fun hce => ?_⟩
      by_cases hft : HasFourTuple row.state
      · obtain ⟨_, _, _, _, _, _, _, hcfg, hbnd, _, hmin, hka_le, hidle, _, _⟩ := hwf.ft hft
        rw [hce] at htk
        exact tick_if_not_deferred_burst_le _ _ _ _ s0.clock row row1 _ hka_le hidle hcfg hbnd hmin htk
      · exfalso
        have hwf_far : row.timers.wake = seq.FAR := by
          cases hs : row.state <;> simp [HasFourTuple, hs] at hft
          · exact hwf.closed_wake hs
          · exact hwf.listen_wake hs
        rw [hwf_far] at hwake
        exact lt_irrefl _ hwake
    · obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred _ _ _ _ eff row row1 _ hnd htk
      exact ⟨burstRowWf_mono hwf heff, fun _ => rowBurstLe_refl _ _⟩
  obtain ⟨hcnt_t, hread_t⟩ := hRows.2.1 s0.rows at_ row back0 hmut0 row1
  have hat_t : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) at_ = ok (some row1) := by
    rw [hread_t at_]; simp
  have hoth_t : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j := fun j hj => by
    rw [hread_t j]; simp [hj]
  have hself : self1.clock = eff ∧ self1.owed_len = s0.owed_len ∧
      self1.deferred_mask = s0.deferred_mask ∧ self1.deferred_at = s0.deferred_at ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count self1.rows = ok n ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j) ∧
      ∃ row2, mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows at_ = ok (some row2) ∧
        BurstRowWf lwE eff row2 ∧ (eff = s0.clock → rowBurstLe s0.clock row row2) := by
    split at hself1
    · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
      simp only [uncurry_apply_pair] at hself1
      obtain rfl := ok_inj hself1
      obtain ⟨hs2, hc2, hrest2, hat2⟩ := settle_listen_facts mem hRows _ _ at_ _ hset
      have e1 : self2.clock = eff := by rw [hs2]
      have e2 : self2.owed_len = s0.owed_len := by rw [hs2]
      have e3 : self2.deferred_mask = s0.deferred_mask := by rw [hs2]
      have e4 : self2.deferred_at = s0.deferred_at := by rw [hs2]
      refine ⟨e1, e2, e3, e4, hc2.trans (hcnt_t.trans hcnt),
        fun j hj => (hrest2 j hj).trans (hoth_t j hj), ?_⟩
      rcases hat2 with hsame | ⟨r0, r1, hr0, hcl, hr1⟩
      · exact ⟨row1, hsame.trans hat_t, htick.1, htick.2⟩
      · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) at_ = _ at hr0
        rw [hat_t] at hr0
        obtain rfl := Option.some.inj (ok_inj hr0)
        exact ⟨r1, hr1, close_row_preserves_wf _ _ _ _ lwE eff _ r1 htick.1 hcl,
          fun hce => rowBurstLe_trans (htick.2 hce) (close_row_burst_le _ _ _ _ s0.clock _ r1 hcl)⟩
    · obtain rfl := ok_inj hself1
      exact ⟨rfl, rfl, rfl, rfl, hcnt_t.trans hcnt, hoth_t, row1, hat_t, htick.1, htick.2⟩
  obtain ⟨hclk1, hown1, hdm1, hda1, hc1, hoth1, row2, hr2, hwf2, hrb2⟩ := hself
  obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
  rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr2] at hrow2; obtain rfl := ok_inj hrow2
  have hwf2' : BurstRowWf lwE self1.clock row2 := by rw [hclk1]; exact hwf2
  obtain ⟨hb, hcl, hcn, hoth, hsome⟩ :=
    offerTail_burst_le mem hRows lwE self1 s1 at_ n now o row2 back2 hc1 hat hmut2 hwf2' h
  have hb1 : burst mem self1 ≤ burst mem s0 := by
    by_cases hgt : s0.clock.val < eff.val
    · exact Nat.le_of_lt (burst_lt_of_clock_gt mem (by rw [hclk1]; exact hgt))
    · have hce : eff = s0.clock := UScalar.eq_of_val_eq (by omega)
      exact burst_le_of_row_update mem (s := s0) (s' := self1) (by rw [hclk1, hce])
        (by unfold L5; rw [hdm1, hda1, hclk1, hce]) (by rw [hown1]) hcnt hc1 hat hrow hr2 hoth1 (hrb2 hce)
  refine ⟨le_trans hb hb1, by rw [hclk1] at hcl; omega, hcn,
    fun ho j hj => (hoth ho j hj).trans (hoth1 j hj), hsome⟩

private theorem offer_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hwf_at : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) →
      BurstRowWf lwE s.clock row)
    (h : Tcp.offer mem s at_ now = ok (o, s1)) :
    burst mem s1 ≤ burst mem s ∧
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len)) := by
  unfold Tcp.offer at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    have hbn := hRows.2.2.2 s.rows at_ back0 hmut0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    have hseq : { s with rows := back0 none } = s := by rw [hbn]
    rw [hseq]
    exact ⟨le_refl _, le_refl _, hcnt, fun _ _ _ => rfl, fun _ hc => by cases hc⟩
  | some row =>
    have hwf := hwf_at row hrow0
    by_cases hwfar : row.timers.wake < seq.FAR
    · simp only [hwfar, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heff_ge : s.clock.val ≤ eff.val := by
        split at heff
        · obtain rfl := ok_inj heff; exact le_refl _
        · rename_i hge; obtain rfl := ok_inj heff; have : ¬ now.val < s.clock.val := hge; omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        let s0 : Tcp M Bf Rn Rw Ow := { s with rows := back0 (some row) }
        have hcnt0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows = ok n := hc0.trans hcnt
        have hrow_s0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows at_ = ok (some row) := by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = _
          rw [hread0 at_]; simp
        have hoth0 : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := fun j hj => by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _
          rw [hread0 j]; simp [hj]
        have hb0 : burst mem s0 ≤ burst mem s :=
          burst_le_of_row_update mem (s := s) (s' := s0) rfl (le_refl _) (le_refl _) hcnt hcnt0 hat
            hrow0 hrow_s0 hoth0 (rowBurstLe_refl s.clock row)
        obtain ⟨hA, hB, hC, hD, hE⟩ := offer_after_tick_burst_le mem hRows lwE s0 s1 at_ n now eff o row
          hcnt0 hat hrow_s0 hwf heff_ge hwfar h
        exact ⟨le_trans hA hb0, hB, hC, fun ho j hj => (hD ho j hj).trans (hoth0 j hj), hE⟩
      · simp only [hle, ↓reduceIte] at h
        exact offerTail_burst_le mem hRows lwE s s1 at_ n now o row back0 hcnt hat hmut0 hwf h
    · simp only [hwfar, ↓reduceIte] at h
      exact offerTail_burst_le mem hRows lwE s s1 at_ n now o row back0 hcnt hat hmut0 hwf h

/-- Unvisited-slot well-formedness loop invariant for `choose_rows_cold_loop`,
`choose_len_loop0`, and `choose_len_loop1`. -/
private def UnvisitedWf
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s : Tcp M Bf Rn Rw Ow) (count at_ seen : Usize) : Prop :=
  ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
    BurstRowWf lwE s.clock row

private theorem cycDist_step_host (count at_ at1 j0 : Nat)
    (hat : at_ < count) (hj0 : j0 < count) (hne : j0 ≠ at_)
    (hat1 : at1 = if at_ + 1 = count then 0 else at_ + 1) :
    at1 < count ∧ cycDist count at1 j0 + 1 = cycDist count at_ j0 := by
  unfold cycDist; split at hat1 <;> (subst hat1; split <;> split <;> omega)

private theorem unvisitedWf_step
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    {s s1 : Tcp M Bf Rn Rw Ow} {count at_ at1 seen seen1 : Usize}
    (hlt : seen.val < count.val) (hat : at_.val < count.val)
    (hseen1 : seen1.val = seen.val + 1) (hat1 : at1.val = at_.val + 1)
    (hclk : s.clock.val ≤ s1.clock.val)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (huv : UnvisitedWf mem lwE s count at_ seen) :
    let nextAt : Usize := if at1 = count then 0#usize else at1
    nextAt.val < count.val ∧ UnvisitedWf mem lwE s1 count nextAt seen1 := by
  intro nextAt
  have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
    dsimp [nextAt]; split
    · rename_i heq; have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
      simp [h1]
    · rename_i hne1; have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
      simp [h1, hat1]
  refine ⟨by rw [hnv]; split <;> omega, fun j row hj hdist hrow1 => ?_⟩
  have hne : j ≠ at_ := by
    intro heq; subst heq
    have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
      unfold cycDist; rw [hnv]; split <;> (split <;> omega)
    omega
  have hrow0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) := by
    rw [← hother j hne]; exact hrow1
  have hne_v : j.val ≠ at_.val := fun hv => hne (UScalar.eq_of_val_eq hv)
  have ⟨_, hds⟩ := cycDist_step_host count.val at_.val nextAt.val j.val hat hj hne_v hnv
  exact burstRowWf_mono (huv j row hj (by omega) hrow0) hclk

private theorem choose_rows_cold_loop_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      UnvisitedWf mem lwE s count at_ seen →
      Tcp.choose_rows_cold_loop mem s now count at_ seen = ok (o, s1) →
      burst mem s1 ≤ burst mem s ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok count ∧
      (∀ ridx len, o = some (ridx, len) →
        ridx.val < count.val ∧
        ∃ c, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o hfuel hcnt _ _ hloop
    rw [Tcp.choose_rows_cold_loop] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨le_refl _, hcnt, fun _ _ hc => by cases hc⟩
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hcnt hat huv hloop
    rw [Tcp.choose_rows_cold_loop] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      have hat' : at_.val < count.val := hat hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      have hwf_at : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) →
          BurstRowWf lwE s.clock row := fun row hr =>
        huv at_ row hat' (by unfold cycDist; simp; omega) hr
      obtain ⟨hb2, hclk2, hcnt2, hoth2, hsome2⟩ := offer_burst_le mem hRows lwE s s2 at_ count now o0 hcnt hat' hwf_at hoff
      cases o0 with
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext_lt, huv2⟩ := unvisitedWf_step mem lwE hlt hat' hseen1v hat1v hclk2 (hoth2 rfl) huv
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have hloop' : Tcp.choose_rows_cold_loop mem s2 now count nextAt seen1 = ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨hb3, hcnt3, hp3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt) huv2 hloop'
        exact ⟨le_trans hb3 hb2, hcnt3, hp3⟩
      | some len =>
        cases hp : s2.prepared with
        | Nothing | Reset =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          exact ⟨hb2, hcnt2, fun _ _ hc => by cases hc⟩
        | Row ridx =>
          simp only [hp] at hloop; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          refine ⟨hb2, hcnt2, fun r l hpeq => ?_⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
          rcases hsome2 len rfl with hres | ⟨hrow_eq, c, hc, hready⟩
          · rw [hp] at hres; cases hres
          · rw [hp] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
            exact ⟨hat', c, hc, hready⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨le_refl _, hcnt, fun _ _ hc => by cases hc⟩

private theorem choose_len_loop0_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      UnvisitedWf mem lwE s count at_ seen →
      Tcp.choose_len_loop0 mem s now count at_ seen = ok (o, s1) →
      burst mem s1 ≤ burst mem s ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok count ∧
      (∀ len, o = some len →
        s1.prepared = Prepared.Reset ∨
        ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < count.val ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o hfuel hcnt _ _ hloop
    rw [Tcp.choose_len_loop0] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨le_refl _, hcnt, fun _ hc => by cases hc⟩
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hcnt hat huv hloop
    rw [Tcp.choose_len_loop0] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      have hat' : at_.val < count.val := hat hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      have hwf_at : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) →
          BurstRowWf lwE s.clock row := fun row hr =>
        huv at_ row hat' (by unfold cycDist; simp; omega) hr
      obtain ⟨hb2, hclk2, hcnt2, hoth2, hsome2⟩ := offer_burst_le mem hRows lwE s s2 at_ count now o0 hcnt hat' hwf_at hoff
      cases o0 with
      | some len =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        refine ⟨hb2, hcnt2, fun l hlo => ?_⟩
        obtain rfl := Option.some.inj hlo
        rcases hsome2 len rfl with hres | ⟨hpr, c, hc, hready⟩
        · exact Or.inl hres
        · exact Or.inr ⟨at_, c, hpr, hat', hc, hready⟩
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext_lt, huv2⟩ := unvisitedWf_step mem lwE hlt hat' hseen1v hat1v hclk2 (hoth2 rfl) huv
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have hloop' : Tcp.choose_len_loop0 mem s2 now count nextAt seen1 = ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨hb3, hcnt3, hp3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt) huv2 hloop'
        exact ⟨le_trans hb3 hb2, hcnt3, hp3⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨le_refl _, hcnt, fun _ hc => by cases hc⟩

private theorem choose_len_loop1_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      UnvisitedWf mem lwE s count at_ seen →
      Tcp.choose_len_loop1 mem s now count at_ seen = ok (o, s1) →
      burst mem s1 ≤ burst mem s ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok count ∧
      (∀ len, o = some len →
        s1.prepared = Prepared.Reset ∨
        ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < count.val ∧
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen o hfuel hcnt _ _ hloop
    rw [Tcp.choose_len_loop1] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨le_refl _, hcnt, fun _ hc => by cases hc⟩
  | succ fuel ih =>
    intro s s1 now count at_ seen o hfuel hcnt hat huv hloop
    rw [Tcp.choose_len_loop1] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      have hat' : at_.val < count.val := hat hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      have hwf_at : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) →
          BurstRowWf lwE s.clock row := fun row hr =>
        huv at_ row hat' (by unfold cycDist; simp; omega) hr
      obtain ⟨hb2, hclk2, hcnt2, hoth2, hsome2⟩ := offer_burst_le mem hRows lwE s s2 at_ count now o0 hcnt hat' hwf_at hoff
      cases o0 with
      | some len =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        refine ⟨hb2, hcnt2, fun l hlo => ?_⟩
        obtain rfl := Option.some.inj hlo
        rcases hsome2 len rfl with hres | ⟨hpr, c, hc, hready⟩
        · exact Or.inl hres
        · exact Or.inr ⟨at_, c, hpr, hat', hc, hready⟩
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        obtain ⟨hnext_lt, huv2⟩ := unvisitedWf_step mem lwE hlt hat' hseen1v hat1v hclk2 (hoth2 rfl) huv
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have hloop' : Tcp.choose_len_loop1 mem s2 now count nextAt seen1 = ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨hb3, hcnt3, hp3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt) huv2 hloop'
        exact ⟨le_trans hb3 hb2, hcnt3, hp3⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨le_refl _, hcnt, fun _ hc => by cases hc⟩

private theorem walkRow_preserves_wf
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    (clk : U64) (b : Bool) (r : conn.Conn Bf Rn) (hwf : BurstRowWf lwE clk r) :
    BurstRowWf lwE clk (TcpLayerTopTimersDeferred.walkRow b r) := by
  unfold TcpLayerTopTimersDeferred.walkRow
  split
  · unfold TcpLayerTopTimersDeferred.clrRow
    split
    · refine ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
        hwf.reopen_tw, hwf.idle_exact, fun hft => ?_, hwf.now_le⟩
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.ft hft
      refine ⟨fun hct => ?_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
      change ((r.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
      have hbit : ((r.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
          (r.cold_mask &&& conn.COLD_TX).bv := by
        apply BitVec.eq_of_getElem_eq; intro k hk
        simp only [UScalar.bv_and, UScalar.bv_not, BitVec.getElem_and, BitVec.getElem_not]
        have htx : ∀ m : Fin 8, conn.COLD_TX.bv[m.val]'(m.isLt) = decide (m.val = 0) := by unfold conn.COLD_TX; decide
        have hdef : ∀ m : Fin 8, conn.COLD_DEFERRED.bv[m.val]'(m.isLt) = decide (m.val = 2) := by unfold conn.COLD_DEFERRED; decide
        rw [htx ⟨k, hk⟩, hdef ⟨k, hk⟩]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp [hk0]
      have hv : ((r.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX).val =
          (r.cold_mask &&& conn.COLD_TX).val := congrArg BitVec.toNat hbit
      rw [UScalar.val_and] at hv
      rw [UScalar.val_and (r.cold_mask) conn.COLD_TX] at hv
      rw [hv]; exact a1 hct
    · exact hwf
  · exact hwf

theorem choose_len_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (n : Usize) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hdef_clk : s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ s.clock.val)
    (hwf_all : ∀ i row, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      BurstRowWf lwE s.clock row)
    (h : Tcp.choose_len mem s now = ok (o, s1)) :
    burst mem s1 ≤ burst mem s ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < n.val ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows ridx = ok (some c) ∧
        PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  have huv_of_all : ∀ (sx : Tcp M Bf Rn Rw Ow) (at_ : Usize),
      (∀ i row, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsConnInst.row sx.rows i = ok (some row) →
        BurstRowWf lwE sx.clock row) →
      UnvisitedWf mem lwE sx n at_ 0#usize :=
    fun sx at_ hall j row hj _ hr => hall j row hj hr
  unfold Tcp.choose_len at h
  split at h
  · rw [step_clock_eq, bind_ok] at h; simp only [uncurry_apply_pair] at h
    let eff := effNow s now
    let s_st := stepped s now
    have hclk_st : s_st.clock = eff := stepped_clock s now
    have hclk_ge : s.clock.val ≤ eff.val := by rw [effNow_val]; omega
    have hb_st : burst mem s_st ≤ burst mem s := by
      by_cases hgt : s.clock.val < now.val
      · exact Nat.le_of_lt (burst_lt_of_clock_gt mem (by rw [hclk_st, effNow_val]; omega))
      · have : s_st = s := by unfold s_st stepped; have : ¬ (now > s.clock) := hgt; simp [this]
        rw [this]
    have hcnt_st : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_st.rows = ok n := by
      have : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
      rw [this]; exact hcnt
    have hwf_st : ∀ i row, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_st.rows i = ok (some row) →
        BurstRowWf lwE s_st.clock row := by
      intro i row hi hr
      have : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
      rw [this] at hr
      exact burstRowWf_mono (hwf_all i row hi hr) (by rw [hclk_st]; exact hclk_ge)
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have hs2_props : burst mem s2 ≤ burst mem s_st ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok n ∧
        (∀ i row, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some row) →
          BurstRowWf lwE s2.clock row) := by
      split at hs2
      · rename_i hdm
        unfold Tcp.maybe_clear_deferred at hs2
        split at hs2
        · rename_i hne_at
          have hdm_ne : s_st.deferred_mask ≠ 0#u8 := by simpa [bne_iff_ne] using hdm
          have hst_dm : s_st.deferred_mask = s.deferred_mask := by unfold s_st stepped; split <;> rfl
          have hst_da : s_st.deferred_at = s.deferred_at := by unfold s_st stepped; split <;> rfl
          have hne_v : s_st.deferred_at ≠ eff := by simpa [bne_iff_ne] using hne_at
          have hda_lt : s_st.deferred_at.val < s_st.clock.val := by
            have hle := hdef_clk (hst_dm ▸ hdm_ne)
            have hne_val : s_st.deferred_at.val ≠ s_st.clock.val := fun heq =>
              hne_v (UScalar.eq_of_val_eq (by rw [← hclk_st]; exact heq))
            rw [hst_da, hclk_st] at hne_val ⊢; omega
          have hb_cd := clear_deferred_burst_lt mem hRows s_st s2 n hcnt_st hdm_ne hda_lt hs2
          obtain ⟨t', ht', hc', hrows'⟩ := clear_deferred_spec mem hRows s_st (fun _ => ⟨n, hcnt_st⟩)
          rw [ht'] at hs2; obtain rfl := ok_inj hs2
          refine ⟨Nat.le_of_lt hb_cd, hc'.trans hcnt_st, fun i row hi hr => ?_⟩
          have hclk_eq : (TcpLayerTopTimersDeferred.cleared s_st t').clock = s_st.clock := rfl
          rw [hclk_eq]
          obtain ⟨row0, hrow0, heq_r⟩ := (hrows' i row).1 ⟨n, hc'.trans hcnt_st, hi, hr⟩
          obtain ⟨_, _, _, hrow0'⟩ := hrow0
          rw [heq_r]
          exact walkRow_preserves_wf mem s_st.clock _ row0 (hwf_st i row0 hi hrow0')
        · obtain rfl := ok_inj hs2; exact ⟨le_refl _, hcnt_st, hwf_st⟩
      · obtain rfl := ok_inj hs2; exact ⟨le_refl _, hcnt_st, hwf_st⟩
    obtain ⟨hb2, hcnt2, hwf2⟩ := hs2_props
    split at h
    · simp only [lift, bind_ok] at h
      split at h
      · obtain ⟨⟨o3, s3⟩, hc3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        unfold Tcp.choose_rows_cold at hc3
        obtain ⟨count, hcount, hc3⟩ := bind_ok_inv hc3
        rw [hcnt2] at hcount; obtain rfl := ok_inj hcount
        obtain ⟨at_, hat_, hc3⟩ := bind_ok_inv hc3
        have hat_lt : 0 < n.val → at_.val < n.val := by
          intro hpos
          split at hat_
          · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
          · obtain rfl := ok_inj hat_; exact hpos
        obtain ⟨hb3, hcnt3, hp3⟩ := choose_rows_cold_loop_burst_le mem hRows lwE n.val s2 s3 eff n at_ 0#usize o3
          (by omega) hcnt2 (fun hlt => hat_lt (by omega)) (huv_of_all s2 at_ hwf2) hc3
        cases o3 with
        | none =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact ⟨le_trans hb3 (le_trans hb2 hb_st), hcnt3, fun _ _ => Or.inl rfl⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
            exact ⟨le_trans hb3 (le_trans hb2 hb_st), hcnt3, fun _ _ => Or.inl rfl⟩
        | some p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨hr_lt, c, hc, hready⟩ := hp3 p.1 p.2 rfl
          exact ⟨le_trans hb3 (le_trans hb2 hb_st), hcnt3,
            fun len hlo => by obtain rfl := Option.some.inj hlo; exact Or.inr ⟨p.1, c, rfl, hr_lt, hc, hready⟩⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨le_trans hb2 hb_st, hcnt2, fun _ _ => Or.inl rfl⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨le_trans hb2 hb_st, hcnt2, fun _ _ => Or.inl rfl⟩
    · obtain ⟨count, hcount, h⟩ := bind_ok_inv h
      rw [hcnt2] at hcount; obtain rfl := ok_inj hcount
      obtain ⟨at_, hat_, h⟩ := bind_ok_inv h
      have hat_lt : 0 < n.val → at_.val < n.val := by
        intro hpos
        split at hat_
        · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
        · obtain rfl := ok_inj hat_; exact hpos
      obtain ⟨hb3, hcnt3, hp3⟩ := choose_len_loop0_burst_le mem hRows lwE n.val s2 s1 now n at_ 0#usize o
        (by omega) hcnt2 (fun hlt => hat_lt (by omega)) (huv_of_all s2 at_ hwf2) h
      exact ⟨le_trans hb3 (le_trans hb2 hb_st), hcnt3, hp3⟩
  · obtain ⟨count, hcount, h⟩ := bind_ok_inv h
    rw [hcnt] at hcount; obtain rfl := ok_inj hcount
    obtain ⟨at_, hat_, h⟩ := bind_ok_inv h
    have hat_lt : 0 < n.val → at_.val < n.val := by
      intro hpos
      split at hat_
      · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
      · obtain rfl := ok_inj hat_; exact hpos
    exact choose_len_loop1_burst_le mem hRows lwE n.val s s1 now n at_ 0#usize o
      (by omega) hcnt (fun hlt => hat_lt (by omega)) (huv_of_all s at_ hwf_all) h

end HostBurst

/-! ## 4. Clauses 5 & 6 of `Phase4Timers.progress_step` (`prepare_emit_burst_lt`, `prepare_unsent_burst_lt`) -/

theorem prepare_some_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) :
    burst mem s' ≤ burst mem s ∧
      (s'.prepared = .Reset ∨ ∃ at_ row, s'.prepared = .Row at_ ∧
        SlotSome mem s' at_ row ∧
        PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len) := by
  obtain ⟨cs, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨n, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, s') at hprep
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  obtain ⟨hb1, hcnt1, hsome1⟩ := choose_len_burst_le mem laws.rows (runsLaw laws) s s1 now n o
    hcnt hRel.clock_inv.deferred_clock (fun i row hi hr => burstRowWf_of_rel hRel ⟨n, hcnt, hi, hr⟩) hcl
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing => simp only [hp] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      exact ⟨hb1, Or.inl hp⟩
    | Row at_ =>
      simp only [hp] at hprep
      rcases hsome1 len rfl with hres | ⟨ridx, c, hpr, hr_lt, hrow_c, hready⟩
      · rw [hp] at hres; cases hres
      · rw [hp] at hpr; obtain rfl := Prepared.Row.inj hpr
        rw [hrow_c, bind_ok] at hprep
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, _, _⟩, hbo, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨hhd, rfl⟩ := Prod.mk.inj (ok_inj hprep)
        have hd_len : hd.len = len := (congrArg fictionet_core.layer.Header.len (Option.some.inj hhd)).symm
        have hs'_eq : ({ s1 with prepared := Prepared.Row at_, built := b_out } : Tcp M Bf Rn Rw Ow) = s1 := by
          rw [← hp, hb_eq]
        rw [hs'_eq]
        rw [hd_len]
        exact ⟨hb1, Or.inr ⟨at_, c, hp, ⟨n, hcnt1, hr_lt, hrow_c⟩, hready⟩⟩

theorem prepare_row_payload_bound {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {i : Usize}
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row i) :
    hd.len.val ≤ TcpProtoSpec.maxIpPayload := by
  obtain ⟨_, reset | ⟨_, row, _, _, ready⟩⟩ := prepare_some_spec now hd rel prep
  · cases reset.symm.trans selected
  · obtain ⟨_, size, limit, _, _⟩ := build_header_and_len _ _ _ _ row s'.built.plan s'.built
      ready.cold_tx_sound ready.tx_ok ready.built_ok
    rw [ready.len_eq]
    exact size.trans limit

theorem prepare_emit_burst_lt {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out out' : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hlen : out.length = hd.len.val)
    (hemit : (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out')) :
    burst mem s'' < burst mem s := by
  change Tcp.write_chosen mem s' now out = ok (s'', out') at hemit
  obtain ⟨hb, hp | ⟨at_, row, hp, ⟨n, hcnt, hbound, hrow⟩, hready⟩⟩ :=
    prepare_some_spec now hd hRel hprep
  · exact lt_of_lt_of_le (write_chosen_reset_burst_lt mem s' s'' now out out' hp hemit) hb
  · exact lt_of_lt_of_le (write_chosen_row_burst_lt mem laws.rows s' s'' now out out' at_ n row
      hp hcnt hbound hrow
      (fun bw out2 hwr => write_ok_of_built _ _ _ _ row s'.built.plan s'.built out out2 bw
        hready.cold_tx_sound hready.tx_ok hready.built_ok (by rw [hlen, hready.len_eq]) hwr)
      (fun row' hsent => sent_burst_lt _ _ _ _ (effNow s' now) row row' s'.built
        (lt_of_le_of_lt hready.next_max hready.max_lt) hready.max_lt hready.iss_una hready.iss_next
        hready.next_max hready.una_max hready.rto_ge hready.ka_ms_ok hready.ut_ms_ok hready.idle_ok
        hready.plan_facts hsent)
      hemit) hb

theorem prepare_unsent_burst_lt {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (f : fictionet_interface_datagrams.SendRefusal)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hunsent : (tcpTakes mem).LayerInst.unsent s' now f = ok s'') :
    burst mem s'' < burst mem s := by
  change Tcp.unsent_chosen mem s' now = ok s'' at hunsent
  obtain ⟨hb, hp | ⟨at_, row, hp, ⟨n, hcnt, hbound, hrow⟩, hready⟩⟩ :=
    prepare_some_spec now hd hRel hprep
  · exact lt_of_lt_of_le (unsent_chosen_reset_burst_lt mem s' s'' now hp hunsent) hb
  · exact lt_of_lt_of_le (unsent_chosen_row_burst_lt mem laws.rows s' s'' now at_ n row
      hp hcnt hbound hrow
      (fun row' hsent => sent_burst_lt _ _ _ _ (effNow s' now) row row' s'.built
        (lt_of_le_of_lt hready.next_max hready.max_lt) hready.max_lt hready.iss_una hready.iss_next
        hready.next_max hready.una_max hready.rto_ge hready.ka_ms_ok hready.ut_ms_ok hready.idle_ok
        hready.plan_facts hsent)
      hunsent) hb

/-- A selected ACK row supplies both native output continuations and their
burst decrease. The host admission and wire interpretation are shared with
the corresponding sent and refused log entries. -/
theorem prepare_ack_output_progress {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s prepared : Tcp M Bf Rn Rw Ow} {l preparedLog : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, prepared))
    (preparedRel : TcpTopRel mem laws config key prepared preparedLog h)
    (selected : prepared.prepared = .Row i) (present : SlotSome mem prepared i row)
    (tuple : HasFourTuple row.state) (noResend : row.resend = .No)
    (flags : prepared.built.plan.flags = arrive.ACK) (noText : prepared.built.plan.text = 0#u64)
    (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)
    (time : tx.t = (effNow prepared now).val)
    (host : (HostForm.form Msg (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig).Allowed
      (toHostLog preparedLog ++ [.conn (slotRecordId i row)
        ⟨some pair, none, .entry (.sent tx more)⟩]))
    (emitWire : ∀ (out : Slice U8) (after : Tcp M Bf Rn Rw Ow) (bytes : Slice U8),
      out.length = hd.len.val →
      (tcpTakes mem).LayerInst.emit prepared now out = ok (after, bytes) →
      tcpReading.down (.unit hd.requested bytes.val)
        (.conn pair.localSocket.address pair.remoteSocket.address
          (.segment tx.bytes tx.ect tx.dontFragment more)))
    (refusalWire : tcpReading.down (.request hd.requested)
      (.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more))) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let sent : CallsEv Msg := .host (.conn (slotRecordId i row) ⟨some pair, none, .entry (.sent tx more)⟩)
    let refused : Nr → CallsEv Msg := fun why => .unsentSeg (slotRecordId i row) pair tx more (tcpIpRefusalOf why)
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ after bytes, m.LayerInst.emit prepared now out = ok (after, bytes) ∧
        bytes.length = hd.len.val ∧ burst mem after < burst mem s ∧
        Kept r tcpReading (preparedLog ++ [sent]) (h ++ [.down (.unit hd.requested bytes.val)]) ∧
        r.At (r.clock preparedLog now) [sent]) ∧
    (∀ why : Nr, ∃ after, m.LayerInst.unsent prepared now why = ok after ∧
      burst mem after < burst mem s ∧
      Kept r tcpReading (preparedLog ++ [refused why]) (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock preparedLog now) [refused why]) := by
  intro m r sent refused
  obtain ⟨_, reset | ⟨j, chosen, hp, hs, ready⟩⟩ := prepare_some_spec now hd rel prep
  · rw [selected] at reset
    cases reset
  rw [selected] at hp
  have index : j = i := (Prepared.Row.inj hp).symm
  subst j
  obtain ⟨_, _, _, chosenAt⟩ := hs
  have rowAt : mem.fictionet_corelayerRowsSelf_RowsConnInst.row prepared.rows i = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := present
    exact read
  have same : chosen = row := Option.some.inj (ok_inj (chosenAt.symm.trans rowAt))
  subst chosen
  obtain ⟨_, _, rows, _, _⟩ := preparedRel.witness
  obtain ⟨_, ring, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := rows.slot_wf i row present
  obtain ⟨_, _, _, _, _, _, _, _, _, shift, _, _, recvEdge, _, _, edgeLimit, _⟩ := bounds tuple
  have empty : (UScalar.cast .Usize prepared.built.plan.text).val = 0 := by
    rw [noText, UScalar.cast_val_eq]
    exact Nat.zero_mod _
  have atTime : tx.t = r.clock preparedLog now :=
    time.trans (TcpLayerTopTimersReset.effNow_eq_clock now preparedRel.clock_inv)
  obtain ⟨finalRow, sentRun⟩ := TcpLayerTopTimersEmitSent.sent_ack_total
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row prepared.built (effNow prepared now) noResend flags noText ready.plan_facts.seq_le_max
    shift (lt_of_le_of_lt recvEdge edgeLimit) (fun _ => ready.iss_una)
  constructor
  · intro out hout
    obtain ⟨bytes, write, length⟩ :=
      write_of_built_total mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row prepared.built out
        ready.cold_tx_sound ready.tx_ok ready.built_ok ring (hout.trans ready.len_eq)
        (fun positive => by rw [empty] at positive; exact False.elim (Nat.lt_irrefl _ positive))
    obtain ⟨after, emit, _, _, _⟩ :=
      emit_row_of_write_and_sent mem laws.rows now out bytes selected present write sentRun
    obtain ⟨kept, atSent⟩ := kept_snoc_row_sent preparedRel.kept now (slotRecordId i row)
      pair tx more hd.requested bytes atTime host (emitWire out after bytes hout emit)
    exact ⟨after, bytes, emit, length.trans hout,
      prepare_emit_burst_lt now hd out bytes rel prep hout emit, kept, atSent⟩
  · intro why
    obtain ⟨after, failed, _, _, _⟩ :=
      unsent_row_of_sent mem laws.rows now why selected present sentRun
    obtain ⟨kept, atRefused⟩ := kept_snoc_row_unsent preparedRel.kept now (slotRecordId i row)
      pair tx more hd.requested why atTime host refusalWire
    exact ⟨after, failed, prepare_unsent_burst_lt now hd why rel prep failed, kept, atRefused⟩

#print axioms prepare_ack_output_progress

theorem prepare_emit_retransmit_armed {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {i : Usize}
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row i)
    (len : out.length = hd.len.val)
    (occupied : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (emit : (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out')) :
    ∃ old row endSeq, SlotSome mem s' i old ∧ SlotSome mem s'' i row ∧
      SentCursor old s'.built.plan row endSeq ∧ row.rtt = old.rtt ∧
      (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s''.clock.val + max 1000 row.rtt.rto.val) := by
  obtain ⟨_, hp | ⟨j, old, hp, present, ready⟩⟩ := prepare_some_spec now hd rel prep
  · rw [selected] at hp
    contradiction
  · obtain rfl := Prepared.Row.inj (hp.symm.trans selected)
    obtain ⟨row, endSeq, present', cursor, rtt, timer⟩ :=
      write_chosen_row_retransmit_armed mem laws.rows present hp ready.rto_ge occupied
        (fun bw result write => write_ok_of_built _ _ _ _ old s'.built.plan s'.built out result bw
          ready.cold_tx_sound ready.tx_ok ready.built_ok (by rw [len, ready.len_eq]) write)
        emit
    exact ⟨old, row, endSeq, present, present', cursor, rtt, timer⟩

theorem prepare_unsent_retransmit_armed {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {i : Usize} {why : fictionet_interface_datagrams.SendRefusal}
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row i)
    (occupied : 0 < s'.built.plan.text.val ∨
      (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (unsent : (tcpTakes mem).LayerInst.unsent s' now why = ok s'') :
    ∃ old row, SlotSome mem s' i old ∧ SlotSome mem s'' i row ∧ row.rtt = old.rtt ∧
      row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧
      (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ s''.clock.val + max 1000 row.rtt.rto.val) := by
  obtain ⟨_, hp | ⟨j, old, hp, present, ready⟩⟩ := prepare_some_spec now hd rel prep
  · cases hp.symm.trans selected
  · obtain rfl := Prepared.Row.inj (hp.symm.trans selected)
    obtain ⟨row, present', rtt, frontier, timer⟩ :=
      unsent_chosen_row_retransmit_armed mem laws.rows present hp ready.rto_ge occupied unsent
    exact ⟨old, row, present, present', rtt, frontier, timer⟩

#print axioms prepare_some_spec
#print axioms prepare_row_payload_bound
#print axioms prepare_emit_retransmit_armed
#print axioms prepare_unsent_retransmit_armed
#print axioms write_ok_of_built
#print axioms prepare_emit_burst_lt
#print axioms prepare_unsent_burst_lt

/-- The existing canonical established guard forces the matched native
sender past ISS, including rows whose concrete close phase differs. -/
theorem established_row_una_gt_iss
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (live : established inc.agreed inc.proto = true)
    (iss_una : row.send.iss.val ≤ row.send.una.val)
    (una_max : row.send.una.val ≤ row.send.max.val) :
    row.send.iss.val < row.send.una.val := by
  have acknowledged : (sndState inc.agreed inc.proto).synAcked = true :=
    ((Bool.and_eq_true _ _).mp live).2
  have emitted : row.send.iss.val < row.send.max.val := by
    by_contra absent
    have same : row.send.max.val = row.send.iss.val := by omega
    have empty := matching.unsent_syn_no_syns four same
    have notAcknowledged := sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto empty
    rw [notAcknowledged] at acknowledged
    cases acknowledged
  have synced := (matching.snd_sync four emitted).2.2.2.1
  exact of_decide_eq_true (synced.symm.trans acknowledged)

/-- Lift the actual planner's UNA-based payload span to the existing live
buffer reading, without a new sender/history assumption. -/
theorem established_plan_live_span
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (live : established inc.agreed inc.proto = true)
    (iss_una : row.send.iss.val ≤ row.send.una.val)
    (una_max : row.send.una.val ≤ row.send.max.val)
    (plan : output.Plan) (start : row.send.una.val ≤ plan.seq.val)
    (finish : plan.seq.val + plan.text.val ≤ row.send.una.val + row.send.buffer.len.val) :
    textStart row = row.send.una.val ∧ row.send.iss.val + 1 ≤ plan.seq.val ∧
      textStart row ≤ plan.seq.val ∧
      plan.seq.val + plan.text.val ≤ textStart row + row.send.buffer.len.val := by
  have acknowledged := established_row_una_gt_iss matching four live iss_una una_max
  have base : textStart row = row.send.una.val := by
    unfold textStart
    exact Nat.max_eq_left (by omega)
  exact ⟨base, by omega, by rwa [base], by rwa [base]⟩

#print axioms established_row_una_gt_iss
#print axioms established_plan_live_span

/-- Actual built and written payload that the canonical history counts as
new extends the native send maximum and takes the counter's exact source arm.
The live-buffer span is an explicit planner certificate, not a write-capacity fact. -/
theorem written_new_octets_initial_count
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (old row : conn.Conn Bf Rn) (built : output.Built) (out out' : Slice U8)
    (now : U64) (x : Tx) (more : SendMore)
    (matching : RowMatchesInc lwB lwE l nm old inc) (four : HasFourTuple old.state)
    (live : established inc.agreed inc.proto = true)
    (iss_una : old.send.iss.val ≤ old.send.una.val)
    (next_order : old.send.una.val ≤ old.send.next.val)
    (next_max : old.send.next.val ≤ old.send.max.val)
    (sender_span : old.send.max.val - old.send.una.val ≤ 1073741826)
    (window_bound : old.send.window.val ≤ 1073741824)
    (span : 0 < built.plan.text.val → old.send.una.val ≤ built.plan.seq.val ∧
      built.plan.seq.val + built.plan.text.val ≤ old.send.una.val + old.send.buffer.len.val ∧
      built.plan.flags.val.testBit 1 = false)
    (sack : TcpLayerSackInv.SackBoardInv lwE old)
    (plan : output.Conn.plan bR bM eR eM old = ok (.Segment built.plan))
    (pseudo : ∃ pc, fictionet_proto_tcp.segment.pseudo_const old.ends.network = ok pc ∧
      old.tx_base_sum.val = pc.val + old.ends.local_port.val + old.ends.remote_port.val)
    (maximum : fictionet_proto_tcp.segment.max_segment_len old.ends.network = ok old.tx_max_len)
    (buffer : ∃ st, bR.as_ref old.send.buffer.storage = ok st)
    (build : output.Conn.build bR bM eR eM old built.plan = ok (some built))
    (write : output.Conn.write bR bM eR eM old built out = ok (true, out'))
    (decoded : decode (TcpSegmentRfc.netOf old.ends.network) (tcpOcts out'.val) = .ok x.seg)
    (rto_lower : 1000 ≤ old.rtt.rto.val)
    (sent : output.Conn.sent bR bM eR eM old built now = ok row)
    (fresh : 0 < newOctets inc.agreed inc.proto x.seg) :
    ∃ endSeq, SentCursor old built.plan row endSeq ∧
      0 < built.plan.text.val ∧ old.send.max.val < endSeq.val ∧
      (let count := fun p : List Event =>
        ((withPrefix p).filter fun q => match q.2 with
          | .sent t => established inc.agreed q.1 && streamSend inc.agreed q.1 t.seg &&
            0 < newOctets inc.agreed q.1 t.seg
          | _ => false).length
       count (proj (entries inc.log ++ [Entry.sent x more])) = count inc.proto + 1) ∧
      row.send_cold.iw_sent =
        if (old.cold_mask &&& (conn.COLD_TX ||| conn.COLD_IW)) != 0#u8 then
          if (old.cold_mask &&& conn.COLD_IW) != 0#u8
          then core.num.U64.saturating_add old.send_cold.iw_sent 1#u64
          else old.send_cold.iw_sent
        else old.send_cold.iw_sent := by
  have planned := TcpLayerSegmentOut.plan_ok bR bM eR eM old built.plan plan
    (TcpLayerSackInv.hlost_of_sack_inv lwE sack)
  obtain ⟨start_max, text_bound, endpoint⟩ := TcpLayerSegmentOut.PlanOk.native_bounds old built.plan
    planned next_order next_max sender_span window_bound
  have una_max : old.send.una.val ≤ old.send.max.val := le_trans next_order next_max
  have end_half : built.plan.seq.val + built.plan.text.val ≤ old.send.una.val + 2147483648 := by
    omega
  obtain ⟨packet, read, seq, _, _, length, syn, _⟩ :=
    TcpLayerSegmentOut.segment_written_rfc_with_flags bR bM eR eM old built.plan built out out'
      start_max text_bound sender_span pseudo maximum buffer build write
  have same : packet = x.seg := by
    have equality := read.symm.trans decoded
    exact Except.ok.inj equality
  subst packet
  have stream : streamSend inc.agreed inc.proto x.seg = true := by
    cases h : streamSend inc.agreed inc.proto x.seg
    · simp only [newOctets, h, Bool.false_eq_true, ↓reduceIte] at fresh
      omega
    · rfl
  have positive : 0 < built.plan.text.val := by
    by_contra absent
    have empty : built.plan.text.val = 0 := by omega
    simp only [newOctets, stream, ↓reduceIte, length, empty, List.range_zero,
      List.filter_nil, List.length_nil] at fresh
    omega
  obtain ⟨start_una, end_una, no_syn⟩ := span positive
  have first : x.seg.firstDataSeq = UInt32.ofNat built.plan.seq.val := by
    unfold Segment.firstDataSeq
    rw [syn, no_syn]
    exact seq
  obtain ⟨base, _, start_live, end_live_buffer⟩ := established_plan_live_span matching four live
    iss_una una_max built.plan start_una end_una
  have end_live : built.plan.seq.val + built.plan.text.val ≤
      min (textStart old + old.send.buffer.len.val) (old.send.una.val + 2147483648) := by
    omega
  have newCount := TcpLayerSegmentFin.new_octets_from_span inc.agreed inc.proto x.seg
    built.plan.seq.val old.send.max.val (textStart old)
    (min (textStart old + old.send.buffer.len.val) (old.send.una.val + 2147483648))
    built.plan.text.val stream first length start_max start_live end_live (matching.sent_before four)
  have extended : old.send.max.val < built.plan.seq.val + built.plan.text.val := by omega
  obtain ⟨endSeq, cursor, count⟩ := sent_initial_count bR bM eR eM now old row built rto_lower sent
  have grows : old.send.max.val < endSeq.val := by
    have endPosition := cursor.end_val
    omega
  have textPositive : built.plan.text > 0#u64 := positive
  have endGreater : endSeq > old.send.max := grows
  have counted : (TcpLayerTopTimersEmitSent.scIW old built.plan old.send.max endSeq).iw_sent =
      core.num.U64.saturating_add old.send_cold.iw_sent 1#u64 := by
    simp [TcpLayerTopTimersEmitSent.scIW, textPositive, endGreater]
  have appended := TcpLayerTopTimersSendEndpoint.initial_count_snoc_new_text inc.agreed
    (entries inc.log) x more live stream fresh
  exact ⟨endSeq, cursor, positive, grows, appended,
    by simpa only [ite_eq_left textPositive, counted] using count⟩

#print axioms written_new_octets_initial_count

/-- Actual Fast recovery is backed by the existing causal loss episode;
its initial-count exemption survives every later history suffix. -/
theorem fast_recovery_initial_count_ended
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (matching : RowMatchesInc lwB lwE l nm row inc)
    (four : HasFourTuple row.state)
    (live : established inc.agreed inc.proto = true)
    (native : row.congestion.recovery = .Fast)
    (tail : List (Entry Msg)) :
    recoveryEntered inc.agreed (entries inc.log ++ tail) = true := by
  obtain ⟨_, _, _, _, _, fast, causal, _⟩ := matching.cong_sync four live
  have episode : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fast.mp native with active | detected
    · exact causal active
    · exact detected
  exact recoveryEntered_append _ _ tail
    (recoveryEntered_of_lossEpisode _ _ live episode)

#print axioms fast_recovery_initial_count_ended

end TcpLayerTopTimersBurstHost
