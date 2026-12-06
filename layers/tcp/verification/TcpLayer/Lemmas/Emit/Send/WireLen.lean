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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Emit.Plan.Text
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.SackEcn.FillSackRfc
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants

/-! # Row emit: the octets of a segment

A row's segment with text, written by `output.Conn.write`, is at most the fixed header, the
Timestamps option octets the row uses (`rowOptions`: 12 when Timestamps are agreed) and
SendMSS (`agreed.send_mss`) long (RFC 9293 section 3.7.1, MUST-16):

* the fast header (no `COLD_TX` work) is 20 or 32 octets, and the text is at most SendMSS
  (`data_mss` is SendMSS there);
* the full header carries no SYN options on a segment with text, the Timestamps option when
  agreed, and SACK blocks only up to `sack_blocks_cap`; the text is at most `data_mss_cold`,
  which is SendMSS less those blocks' octets (`data_mss_cold_extra`).

`emit_len_le` reads this for the prepared row's segment. Segments without text: a SYN or
SYN,ACK carries at most the four SYN options and is at most 40 octets (`syn_len_le`); any other
segment without text is at most the fixed header, the Timestamps octets and SendMSS, and without
out-of-order runs (no SACK blocks) at most the fixed header and the Timestamps octets
(`bare_len_le`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec.HostCalls (tcpOcts)
open TcpLayerTopRowPath (rowOptions)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersRowEmitActive (stampsIsOn options_wire_facts fill_sack_preserves_header_opts)
open TcpLayerTopEmitPlanText (TextFits data_mss_hot data_mss_cold_eq data_mss_cold_le)

set_option autoImplicit false

namespace TcpLayerTopEmitSendWireLen

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok mul_ok sub_ok)

/-- Copy of the file-private lemma of `TcpLayerTopTimersRowEmitActive`. -/
private theorem testBit_and_mask_ne_zero (f mask : U8) (k : Nat)
    (hm : mask.val = 2 ^ k) :
    ((f &&& mask) != 0#u8) = f.val.testBit k := by
  have hval : (f &&& mask).val = if f.val.testBit k then 2 ^ k else 0 := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
    cases f.val.testBit k <;> simp
  cases hb : f.val.testBit k with
  | true =>
    rw [hb] at hval
    simp only [↓reduceIte] at hval
    apply bne_iff_ne.mpr
    intro heq
    have hv := congrArg UScalar.val heq
    rw [hval] at hv
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    change 2 ^ k = 0 at hv
    omega
  | false =>
    rw [hb] at hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hval
    apply bne_eq_false_iff_eq.mpr
    exact UScalar.eq_of_val_eq hval

/-- The option octets of a segment without SYN options: the Timestamps option's 10 and, with
SACK blocks, their 2 + 8 per block. -/
theorem optBytesR_length_le (s : fictionet_proto_tcp.segment.Summary)
    (hm : s.mss = none) (hw : s.window_scale = none)
    (hp : s.sack_permitted = fictionet_proto_tcp.segment.Permitted.No) :
    (TcpSegmentRfc.optBytesR s).length ≤
      (if s.timestamps.isSome then 10 else 0) +
        (if 0 < s.sack_len.val then 2 + 8 * s.sack_len.val else 0) := by
  unfold TcpSegmentRfc.optBytesR TcpSegmentRfc.mssR TcpSegmentRfc.wsR TcpSegmentRfc.spR
    TcpSegmentRfc.tsR TcpSegmentRfc.sackR
  rw [hm, hw, hp]
  have hb : (TcpSegmentRfc.blocksR (s.sack.val.take s.sack_len.val)).length ≤ 8 * s.sack_len.val := by
    rw [TcpSegmentRfc.blocksR_length, List.length_take]
    omega
  cases ht : s.timestamps <;> by_cases hn : 0 < s.sack_len.val <;>
    simp [hn, Wire.beBytes] <;> omega

/-- Copy of `TcpLayerTopEmitSendHTsFill.outgoing_options`: `output.Conn.outgoing` takes its options from `output.Conn.options` of the plan's flags. -/
private theorem outgoing_options {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    output.Conn.options iR iM eR eM c pl.flags (pl.text > 0#u64) = ok o.options := by
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨c1, ack⟩, hc1, h⟩ := bind_ok_inv h
  have hc1_eq : c1 = c := by
    split at hc1
    · obtain ⟨_, _, hc1⟩ := bind_ok_inv hc1; exact (Prod.mk.inj (ok_inj hc1)).1.symm
    · exact (Prod.mk.inj (ok_inj hc1)).1.symm
  rw [hc1_eq] at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨e0, ecn_on⟩, he0, h⟩ := bind_ok_inv h
  have he0_eq : e0 = c.incarnation.agreed.ecn := by
    cases he : c.incarnation.agreed.ecn <;> rw [he] at he0 <;>
      exact (Prod.mk.inj (ok_inj he0)).1.symm
  obtain ⟨⟨e1, ecn_en⟩, he1, h⟩ := bind_ok_inv h
  have he1_eq : e1 = c.incarnation.ecn.enabled := by
    cases he : c.incarnation.ecn.enabled <;> rw [he] at he1 <;>
      exact (Prod.mk.inj (ok_inj he1)).1.symm
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨s0, fl0⟩, hfl0, h⟩ := bind_ok_inv h
  have hs0 : s0 = c.incarnation.send := by
    split at hfl0
    · obtain ⟨_, _, hfl0⟩ := bind_ok_inv hfl0
      exact (Prod.mk.inj (ok_inj hfl0)).1.symm
    · split at hfl0
      · obtain ⟨_, _, hfl0⟩ := bind_ok_inv hfl0
        obtain ⟨_, _, hfl0⟩ := bind_ok_inv hfl0
        exact (Prod.mk.inj (ok_inj hfl0)).1.symm
      · exact (Prod.mk.inj (ok_inj hfl0)).1.symm
  subst hs0
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨opts, hopts, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  have hc_rest : { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with ecn := e0 },
      send := c.incarnation.send,
      ecn := { c.incarnation.ecn with enabled := e1 } } } = c := by
    rw [he0_eq, he1_eq]
  rw [hc_rest] at hopts
  exact hopts

section wire
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `write` succeeds only into a buffer of exactly the header and the text. -/
theorem write_out_len (c : conn.Conn B E) (b : output.Built) (out out' : Slice U8)
    (h : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    out.length = b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val := by
  unfold output.Conn.write at h
  simp only [lift, bind_ok] at h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  have hi1v := add_ok _ _ _ hi1
  split at h
  · simp at h
  rename_i hne
  have hlen : (↑out : List U8).length = i1.val := by simpa using hne
  show out.val.length = _
  rw [hlen, hi1v]

/-- `needs_full_header` is the SYN bit or the `COLD_TX` bit. -/
theorem needs_full_header_val (c : conn.Conn B E) (pl : output.Plan) :
    output.Conn.needs_full_header iR iM eR eM c pl =
      ok ((pl.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) := by
  unfold output.Conn.needs_full_header
  simp only [lift, bind_ok]

/-- `sack_blocks_cap` is at most four blocks. -/
theorem sack_blocks_cap_le4 (c : conn.Conn B E) (ht : Bool) (k : Usize)
    (h : output.Conn.sack_blocks_cap iR iM eR eM c ht = ok k) : k.val ≤ 4 := by
  unfold output.Conn.sack_blocks_cap at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := ok_inj h; simp
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨maxb, hmaxb, h⟩ := bind_ok_inv h
  have hm4 : maxb.val ≤ 4 := by
    split at hmaxb <;> (obtain rfl := ok_inj hmaxb; simp)
  obtain ⟨raw, hraw, h⟩ := bind_ok_inv h
  have hr4 : raw.val ≤ 4 := by
    split at hraw
    · rename_i hlt; obtain rfl := ok_inj hraw; scalar_tac
    · obtain rfl := ok_inj hraw; exact hm4
  split at h
  · obtain rfl := ok_inj h; simp
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨fit, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact hr4
  · rename_i hge
    obtain rfl := ok_inj h
    have hcr : (UScalar.cast UScalarTy.U64 raw).val = raw.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hfr : fit.val ≤ raw.val := by
      have : ¬ (UScalar.cast UScalarTy.U64 raw).val < fit.val := hge
      omega
    rw [UScalar.cast_val_eq]
    have h8 : 8 ≤ 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
    have : fit.val % 2 ^ UScalarTy.Usize.numBits = fit.val := Nat.mod_eq_of_lt (by omega)
    show fit.val % 2 ^ UScalarTy.Usize.numBits ≤ 4
    omega


/-- The SACK blocks `options` puts on a segment: none on a SYN, and otherwise none, or on an ACK
those `fill_sack` writes, at most `sack_blocks_cap` (which is then positive and at most 4). -/
theorem options_sack (lw : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (flags : U8)
    (ht : Bool) (s : fictionet_proto_tcp.segment.Summary)
    (h : output.Conn.options iR iM eR eM c flags ht = ok s) :
    (flags.val.testBit 1 = true → s.sack_len.val = 0) ∧
    (s.sack_len.val = 0 ∨
      ∃ k, output.Conn.sack_blocks_cap iR iM eR eM c ht = ok k ∧ 0 < k.val ∧ k.val ≤ 4 ∧
        s.sack_len.val ≤ k.val ∧ flags.val.testBit 4 = true ∧
        ∃ s0, output.Conn.fill_sack iR iM eR eM c s0 k = ok s) := by
  have hsyn_ne : ((flags &&& arrive.SYN) != 0#u8) = flags.val.testBit 1 :=
    testBit_and_mask_ne_zero flags arrive.SYN 1 (by simp [arrive.SYN_eq])
  unfold output.Conn.options at h
  obtain ⟨opts0, hopts0, h⟩ := bind_ok_inv h
  have h0 : opts0.sack_len.val = 0 := by
    unfold fictionet_proto_tcp.segment.Summary.absent at hopts0
    obtain rfl := ok_inj hopts0; rfl
  obtain ⟨⟨st0, stamps_on⟩, hst0, h⟩ := bind_ok_inv h
  have hst0_eq : st0 = c.incarnation.agreed.stamps := by
    cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst0 <;>
      exact (Prod.mk.inj (ok_inj hst0)).1.symm
  have hc_st : { c with incarnation := { c.incarnation with
      agreed := { c.incarnation.agreed with stamps := st0 } } } = c := by
    rw [hst0_eq]
  simp only [uncurry_apply_pair, lift, bind_ok, hc_st] at h
  obtain ⟨b_offer, -, h⟩ := bind_ok_inv h
  obtain ⟨opts1, hopts1, h⟩ := bind_ok_inv h
  have h1 : opts1.sack_len.val = 0 := by
    split at hopts1
    · obtain ⟨_, -, hopts1⟩ := bind_ok_inv hopts1
      obtain ⟨_, -, hopts1⟩ := bind_ok_inv hopts1
      obtain rfl := ok_inj hopts1; exact h0
    · obtain rfl := ok_inj hopts1; exact h0
  rw [hsyn_ne] at h
  cases hsyn : flags.val.testBit 1 with
  | true =>
    simp only [hsyn, ↓reduceIte] at h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain rfl := ok_inj h; exact ⟨fun _ => h1, Or.inl h1⟩
    · obtain rfl := ok_inj h; exact ⟨fun _ => h1, Or.inl h1⟩
  | false =>
    simp only [hsyn, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨fun hs => absurd hs (by decide), ?_⟩
    split at h
    · rename_i hcond
      have hack : flags.val.testBit 4 = true := by
        cases hb : flags.val.testBit 4 with
        | true => rfl
        | false =>
          have h0 := testBit_and_mask_ne_zero flags arrive.ACK 4 (by simp [arrive.ACK_eq])
          rw [hb] at h0
          simp [h0] at hcond
      obtain ⟨cap, hcap, h⟩ := bind_ok_inv h
      split at h
      · rename_i hpos
        have hpos' : 0 < cap.val := by scalar_tac
        have hle4 : cap.val ≤ 4 := sack_blocks_cap_le4 iR iM eR eM c ht cap hcap
        have hfs := (TcpLayerSackEcn.fill_sack_rfc iR iM eR eM lw c opts1 s cap hpos' hle4 h).1
        exact Or.inr ⟨cap, hcap, hpos', hle4, hfs, hack, opts1, h⟩
      · obtain rfl := ok_inj h; exact Or.inl h1
    · obtain rfl := ok_inj h; exact Or.inl h1

/-- With SACK blocks on a segment with text, `data_mss_cold` is SendMSS less their octets
(8 per block with Timestamps, 4 more without), as long as it is positive. -/
theorem data_mss_cold_extra (c : conn.Conn B E) (m : U64) (k : Usize)
    (hm : output.Conn.data_mss_cold iR iM eR eM c = ok m)
    (hk : output.Conn.sack_blocks_cap iR iM eR eM c true = ok k)
    (hk4 : k.val ≤ 4) (hpos : 0 < k.val) (hm0 : 0 < m.val) :
    m.val + (match c.incarnation.agreed.stamps with
      | .On => 8 * k.val | .Off => 4 + 8 * k.val) = c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss_cold at hm
  obtain ⟨i, hi, hm⟩ := bind_ok_inv hm
  rw [hk] at hi; obtain rfl := ok_inj hi
  simp only [lift, bind_ok] at hm
  have hcast : (UScalar.cast UScalarTy.U64 k).val = k.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  split at hm
  · rename_i h0
    have := congrArg UScalar.val h0
    rw [hcast] at this
    simp at this; omega
  obtain ⟨bst, hbst, hm⟩ := bind_ok_inv hm
  obtain ⟨extra, hextra, hm⟩ := bind_ok_inv hm
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (sub0_spec c.incarnation.agreed.send_mss extra)
  rw [hm] at hz; obtain rfl := ok_inj hz
  cases hs : c.incarnation.agreed.stamps
  · rw [hs] at hbst; obtain rfl := ok_inj hbst
    simp only [Bool.false_eq_true, ↓reduceIte] at hextra
    obtain ⟨i1, hi1, hextra⟩ := bind_ok_inv hextra
    have hi1v := mul_ok _ _ _ hi1
    have hev := add_ok _ _ _ hextra
    rw [hcast] at hi1v
    have h8 : (8#u64 : U64).val = 8 := rfl
    have h4 : (4#u64 : U64).val = 4 := rfl
    rw [h8] at hi1v; rw [h4] at hev
    show _ + (4 + 8 * k.val) = _
    omega
  · rw [hs] at hbst; obtain rfl := ok_inj hbst
    simp only [↓reduceIte] at hextra
    have hev := mul_ok _ _ _ hextra
    rw [hcast] at hev
    have h8 : (8#u64 : U64).val = 8 := rfl
    rw [h8] at hev
    show _ + 8 * k.val = _
    omega

/-- The octets `write` puts out for a prepared row's segment: its header, then its text. -/
theorem emit_len_eq (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hwf : RingWf lwB c.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    (tcpOcts out'.val).length = b.header.val + b.plan.text.val := by
  have htv : (UScalar.cast UScalarTy.Usize b.plan.text).val = b.plan.text.val := by
    rw [UScalar.cast_val_eq]
    by_cases hpos : 0 < b.plan.text.val
    · have h1 := (hspan hpos).1
      have h2 := (hspan hpos).2.1
      have h3 : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
      exact Nat.mod_eq_of_lt (by omega)
    · rw [show b.plan.text.val = 0 by omega]
      rfl
  have hout : out.length = len.val := by
    rw [write_out_len iR iM eR eM c b out out' hwr, ready.len_eq]
  obtain ⟨out'', hwr'', hlen''⟩ := TcpLayerTopTimersRowEmit.write_total_of_ready iR iM eR eM lwB
    c b len out ready hwf hspan hout
  rw [hwr] at hwr''
  have hoo : out' = out'' := (Prod.mk.inj (ok_inj hwr'')).2
  subst hoo
  unfold tcpOcts
  rw [List.length_map]
  show out'.length = _
  rw [hlen'', ready.len_eq, htv]

/-- **The octets of a row's segment with text** are at most the fixed header, the row's
Timestamps option octets and SendMSS, when its text fits `data_mss`. -/
theorem emit_len_le (lwB : PoolProofs.Lawful iR iM) (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hwf : RingWf lwB c.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hpos : 0 < b.plan.text.val)
    (hfits : TextFits iR iM eR eM c b.plan) :
    (tcpOcts out'.val).length ≤ 20 + rowOptions c + c.incarnation.agreed.send_mss.val := by
  have hsyn : b.plan.flags.val.testBit 1 = false := (hspan hpos).2.2
  rw [emit_len_eq iR iM eR eM lwB c b len out out' ready hwf hspan hwr]
  obtain ⟨dm, hdm, hle⟩ := hfits hpos
  obtain ⟨_, _, _, hfast, hfull⟩ := TcpLayerTopTimersBurstHost.build_header_and_len iR iM eR eM
    c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have hsynb : (b.plan.flags &&& arrive.SYN != 0#u8) = false := by
    rw [testBit_and_mask_ne_zero b.plan.flags arrive.SYN 1 (by simp [arrive.SYN_eq]), hsyn]
  have hro : rowOptions c = (match c.incarnation.agreed.stamps with | .On => 12 | .Off => 0) := rfl
  rw [hro]
  by_cases h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · -- The fast header: 20 or 32 octets, and `data_mss` is SendMSS.
    have hnf : output.Conn.needs_full_header iR iM eR eM c b.plan = ok false := by
      rw [needs_full_header_val, hsynb, h0]
      rfl
    have hh := hfast hnf
    rw [data_mss_hot iR iM eR eM c h0] at hdm
    obtain rfl := ok_inj hdm
    rw [hh]
    cases c.incarnation.agreed.stamps <;> simp only <;> omega
  · -- The full header: Timestamps when agreed, and SACK blocks within `sack_blocks_cap`.
    have hnf : output.Conn.needs_full_header iR iM eR eM c b.plan = ok true := by
      rw [needs_full_header_val, hsynb]
      have : (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true := bne_iff_ne.mpr h0
      rw [this]
      rfl
    obtain ⟨o, ho, hhl⟩ := hfull hnf
    have hopts := outgoing_options iR iM eR eM c b.plan b.window o ho
    obtain ⟨hmss, hws, hsp, htsome, -⟩ :=
      options_wire_facts iR iM eR eM c b.plan.flags _ o.options hopts
    rw [hsyn] at hmss hws hsp htsome
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at hmss hws hsp htsome
    have hob := optBytesR_length_le o.options hmss hws hsp
    obtain ⟨-, -, hhdr, -⟩ := hhl
    rw [data_mss_cold_eq iR iM eR eM c h0] at hdm
    have hdms := data_mss_cold_le iR iM eR eM c dm hdm
    have hgt : b.plan.text > 0#u64 := by scalar_tac
    rcases (options_sack iR iM eR eM lw c b.plan.flags _ o.options hopts).2 with
      hn0 | ⟨k, hk, hk0, hk4, hnk, -⟩
    · rw [hn0] at hob
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at hob
      cases hst : c.incarnation.agreed.stamps <;> rw [hst] at htsome <;>
        simp only [stampsIsOn] at htsome <;> rw [htsome] at hob <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hob <;> simp only <;> omega
    · rw [decide_eq_true hgt] at hk
      have hdm0 : 0 < dm.val := by omega
      have hex := data_mss_cold_extra iR iM eR eM c dm k hdm hk hk4 hk0 hdm0
      have hn : (if 0 < o.options.sack_len.val then 2 + 8 * o.options.sack_len.val else 0) ≤
          2 + 8 * k.val := by
        split <;> omega
      cases hst : c.incarnation.agreed.stamps <;> rw [hst] at htsome hex <;>
        simp only [stampsIsOn] at htsome <;> rw [htsome] at hob <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hob hex <;> simp only <;> omega

/-- With no out-of-order runs, `sack_blocks_cap` allows no SACK block. -/
theorem sack_blocks_cap_no_runs (c : conn.Conn B E) (ht : Bool) (h0 : c.early.len = 0#usize) :
    output.Conn.sack_blocks_cap iR iM eR eM c ht = ok 0#usize := by
  unfold output.Conn.sack_blocks_cap
  cases hs : c.incarnation.agreed.sack <;> simp [h0]

/-- The SACK blocks `sack_blocks_cap` allows a segment without text fit SendMSS: 8 octets each,
and 4 more without Timestamps. -/
theorem sack_blocks_cap_bare (c : conn.Conn B E) (k : Usize)
    (h : output.Conn.sack_blocks_cap iR iM eR eM c false = ok k) (hpos : 0 < k.val) :
    (match c.incarnation.agreed.stamps with | .On => 8 * k.val | .Off => 4 + 8 * k.val) ≤
      c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.sack_blocks_cap at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := ok_inj h; simp at hpos
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  have hst_eq : st = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
    cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst <;> exact (ok_inj hst).symm
  obtain ⟨maxb, hmaxb, h⟩ := bind_ok_inv h
  have hm4 : maxb.val ≤ 4 := by
    split at hmaxb <;> (obtain rfl := ok_inj hmaxb; simp)
  obtain ⟨raw, hraw, h⟩ := bind_ok_inv h
  have hr4 : raw.val ≤ 4 := by
    split at hraw
    · obtain rfl := ok_inj hraw; scalar_tac
    · obtain rfl := ok_inj hraw; exact hm4
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
  obtain ⟨fit, hfit, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  have hk : k.val ≤ fit.val := by
    split at h
    · rename_i hlt
      obtain rfl := ok_inj h
      have hcr : (UScalar.cast UScalarTy.U64 raw).val = raw.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      have : (UScalar.cast UScalarTy.U64 raw).val < fit.val := hlt
      omega
    · obtain rfl := ok_inj h
      rw [UScalar.cast_val_eq]
      exact Nat.mod_le _ _
  cases hs : c.incarnation.agreed.stamps
  · rw [hs] at hst_eq
    subst hst_eq
    simp only [Bool.false_eq_true, ↓reduceIte] at hfit
    split at hfit
    · rename_i hge
      obtain ⟨i, hi, hfit⟩ := bind_ok_inv hfit
      have hiv := sub_ok _ _ _ hi
      obtain ⟨-, hfv⟩ := TcpLayerCongestion.div_ok_val hfit
      have h4 : (4#u64 : U64).val = 4 := rfl
      have h8 : (8#u64 : U64).val = 8 := rfl
      have h12 : (12#u64 : U64).val = 12 := rfl
      have hge' : 12 ≤ c.incarnation.agreed.send_mss.val := by
        have : (12#u64 : U64) ≤ c.incarnation.agreed.send_mss := hge
        exact this
      rw [h4] at hiv
      rw [h8] at hfv
      show 4 + 8 * k.val ≤ _
      have := Nat.div_mul_le_self i.val 8
      omega
    · obtain rfl := ok_inj hfit
      have : (0#u64 : U64).val = 0 := rfl
      omega
  · rw [hs] at hst_eq
    subst hst_eq
    simp only [↓reduceIte] at hfit
    obtain ⟨-, hfv⟩ := TcpLayerCongestion.div_ok_val hfit
    have h8 : (8#u64 : U64).val = 8 := rfl
    rw [h8] at hfv
    show 8 * k.val ≤ _
    have := Nat.div_mul_le_self c.incarnation.agreed.send_mss.val 8
    omega

/-- The option octets of a segment whose options carry no SACK blocks: at most MSS (4), Window
Scale (3), Timestamps (10) and SACK-permitted (2). -/
theorem optBytesR_length_le_sackless (s : fictionet_proto_tcp.segment.Summary)
    (h : s.sack_len.val = 0) : (TcpSegmentRfc.optBytesR s).length ≤ 19 := by
  unfold TcpSegmentRfc.optBytesR TcpSegmentRfc.mssR TcpSegmentRfc.wsR TcpSegmentRfc.spR
    TcpSegmentRfc.tsR TcpSegmentRfc.sackR
  rw [h]
  cases s.mss <;> cases s.window_scale <;> cases s.timestamps <;> cases s.sack_permitted <;>
    simp [Wire.beBytes]

/-- **The octets of a row's SYN** (or SYN,ACK): no text, and no option but MSS, Window Scale,
Timestamps and SACK-permitted, so at most 40 octets. -/
theorem syn_len_le (lwB : PoolProofs.Lawful iR iM) (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hwf : RingWf lwB c.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hsyn : b.plan.flags.val.testBit 1 = true) :
    (tcpOcts out'.val).length ≤ 40 := by
  rw [emit_len_eq iR iM eR eM lwB c b len out out' ready hwf hspan hwr]
  have h0 : b.plan.text.val = 0 := by
    by_cases hp : 0 < b.plan.text.val
    · have := (hspan hp).2.2
      rw [hsyn] at this
      cases this
    · omega
  obtain ⟨_, _, _, _, hfull⟩ := TcpLayerTopTimersBurstHost.build_header_and_len iR iM eR eM
    c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have hsynb : (b.plan.flags &&& arrive.SYN != 0#u8) = true := by
    rw [testBit_and_mask_ne_zero b.plan.flags arrive.SYN 1 (by simp [arrive.SYN_eq]), hsyn]
  have hnf : output.Conn.needs_full_header iR iM eR eM c b.plan = ok true := by
    rw [needs_full_header_val, hsynb]
    rfl
  obtain ⟨o, ho, hhl⟩ := hfull hnf
  have hopts := outgoing_options iR iM eR eM c b.plan b.window o ho
  have hsack := (options_sack iR iM eR eM lw c b.plan.flags _ o.options hopts).1 hsyn
  have hob := optBytesR_length_le_sackless o.options hsack
  obtain ⟨-, -, hhdr, -⟩ := hhl
  omega

/-- **The octets of a row's segment without text and without SYN** are at most the fixed header,
the row's Timestamps octets and SendMSS: SACK blocks go only as far as `sack_blocks_cap` lets
them (`sack_blocks_cap_bare`); with no out-of-order runs there are none, and the segment is at
most the fixed header and the Timestamps octets. -/
theorem bare_len_le (lwB : PoolProofs.Lawful iR iM) (lw : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hwf : RingWf lwB c.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hsyn : b.plan.flags.val.testBit 1 = false) (h0 : b.plan.text.val = 0) :
    (tcpOcts out'.val).length ≤ 20 + rowOptions c + c.incarnation.agreed.send_mss.val ∧
      (c.early.len = 0#usize → (tcpOcts out'.val).length ≤ 20 + rowOptions c) := by
  rw [emit_len_eq iR iM eR eM lwB c b len out out' ready hwf hspan hwr, h0]
  obtain ⟨_, _, _, hfast, hfull⟩ := TcpLayerTopTimersBurstHost.build_header_and_len iR iM eR eM
    c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have hsynb : (b.plan.flags &&& arrive.SYN != 0#u8) = false := by
    rw [testBit_and_mask_ne_zero b.plan.flags arrive.SYN 1 (by simp [arrive.SYN_eq]), hsyn]
  have hro : rowOptions c = (match c.incarnation.agreed.stamps with | .On => 12 | .Off => 0) := rfl
  rw [hro]
  by_cases hc : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · -- The fast header: 20 or 32 octets.
    have hnf : output.Conn.needs_full_header iR iM eR eM c b.plan = ok false := by
      rw [needs_full_header_val, hsynb, hc]
      rfl
    rw [hfast hnf]
    cases c.incarnation.agreed.stamps <;> simp only <;> omega
  · -- The full header: Timestamps when agreed, and SACK blocks within `sack_blocks_cap`.
    have hnf : output.Conn.needs_full_header iR iM eR eM c b.plan = ok true := by
      rw [needs_full_header_val, hsynb]
      have : (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true := bne_iff_ne.mpr hc
      rw [this]
      rfl
    obtain ⟨o, ho, hhl⟩ := hfull hnf
    have hopts := outgoing_options iR iM eR eM c b.plan b.window o ho
    obtain ⟨hmss, hws, hsp, htsome, -⟩ :=
      options_wire_facts iR iM eR eM c b.plan.flags _ o.options hopts
    rw [hsyn] at hmss hws hsp htsome
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false] at hmss hws hsp htsome
    have hob := optBytesR_length_le o.options hmss hws hsp
    obtain ⟨-, -, hhdr, -⟩ := hhl
    have hht : decide (b.plan.text > 0#u64) = false :=
      decide_eq_false (fun hg => by have : 0 < b.plan.text.val := hg; omega)
    have hsl := (options_sack iR iM eR eM lw c b.plan.flags _ o.options hopts).2
    rw [hht] at hsl
    rcases hsl with hn0 | ⟨k, hk, hk0, hk4, hnk, -⟩
    · rw [hn0] at hob
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at hob
      refine ⟨?_, fun _ => ?_⟩ <;>
        cases hst : c.incarnation.agreed.stamps <;> rw [hst] at htsome <;>
        simp only [stampsIsOn] at htsome <;> rw [htsome] at hob <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hob <;> simp only <;> omega
    · refine ⟨?_, fun he => ?_⟩
      · have hb := sack_blocks_cap_bare iR iM eR eM c k hk hk0
        have hn : (if 0 < o.options.sack_len.val then 2 + 8 * o.options.sack_len.val else 0) ≤
            2 + 8 * k.val := by
          split <;> omega
        cases hst : c.incarnation.agreed.stamps <;> rw [hst] at htsome hb <;>
          simp only [stampsIsOn] at htsome <;> rw [htsome] at hob <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hob hb <;> simp only <;> omega
      · rw [sack_blocks_cap_no_runs iR iM eR eM c false he] at hk
        obtain rfl := ok_inj hk
        exact absurd hk0 (by decide)

end wire

end TcpLayerTopEmitSendWireLen
