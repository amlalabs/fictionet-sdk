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
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Effect.Output.DataMssCold
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.Options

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
  match (TcpEffect.outgoing_effect iR iM eR eM c pl win o).mp h with
  | .mk (options_ok := hopts) .. => exact hopts

section wire
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `write` succeeds only into a buffer of exactly the header and the text. -/
theorem write_out_len (c : conn.Conn B E) (b : output.Built) (out out' : Slice U8)
    (h : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    out.length = b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val := by
  match (TcpEffect.output_write_effect iR iM eR eM c b out (true, out')).mp h with
  | .written (totalLen := i1) (len_ok := hi1) (len_eq := hlen) .. =>
    have hi1v := add_ok _ _ _ hi1
    have hlen' : out.val.length = i1.val := by
      have hv := congrArg UScalar.val hlen
      rw [Slice.len_val] at hv
      exact hv
    show out.val.length = _
    rw [hlen', hi1v]

export TcpEffect (needs_full_header_val)

/-- `sack_blocks_cap` is at most four blocks. -/
theorem sack_blocks_cap_le4 (c : conn.Conn B E) (ht : Bool) (k : Usize)
    (h : output.Conn.sack_blocks_cap iR iM eR eM c ht = ok k) : k.val ≤ 4 := by
  rw [TcpEffect.sack_blocks_cap_eq] at h
  obtain rfl := ok_inj h
  exact TcpEffect.sackBlocksCapValue_le4 c ht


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
  match (TcpEffect.options_effect iR iM eR eM c flags ht s).mp h with
  | .syn (base := base) (base_run := hbase) .. =>
    have hs0 : base.sack_len.val = 0 := by cases hbase <;> rfl
    exact ⟨fun _ => hs0, Or.inl hs0⟩
  | .no_sack (not_syn := hnsyn) (base_run := hbase) ..
  | .sack_zero_cap (not_syn := hnsyn) (base_run := hbase) .. =>
    have hs0 : s.sack_len.val = 0 := by cases hbase <;> rfl
    have hsyn_false : flags.val.testBit 1 = false := by rw [← hsyn_ne, hnsyn]
    exact ⟨fun hs => absurd hs (by rw [hsyn_false]; decide), Or.inl hs0⟩
  | .sack_filled (base := base) (cap := cap) (not_syn := hnsyn) (base_run := _)
      (try_sack := htry) (cap_ok := hcap) (pos_cap := hpos) (fill_ok := hfill) =>
    have hsyn_false : flags.val.testBit 1 = false := by rw [← hsyn_ne, hnsyn]
    have hack_ne : ((flags &&& arrive.ACK) != 0#u8) = flags.val.testBit 4 :=
      testBit_and_mask_ne_zero flags arrive.ACK 4 (by simp [arrive.ACK_eq])
    have hack : flags.val.testBit 4 = true := by
      unfold TcpEffect.optionsTrySack at htry
      rw [← hack_ne]
      exact Bool.and_elim_left htry
    have hpos' : 0 < cap.val := by scalar_tac
    have hle4 : cap.val ≤ 4 := sack_blocks_cap_le4 iR iM eR eM c ht cap hcap
    have hfs := (TcpLayerSackEcn.fill_sack_rfc iR iM eR eM lw c base s cap hpos' hle4 hfill).1
    exact ⟨fun hs => absurd hs (by rw [hsyn_false]; decide),
      Or.inr ⟨cap, hcap, hpos', hle4, hfs, hack, base, hfill⟩⟩

/-- With SACK blocks on a segment with text, `data_mss_cold` is SendMSS less their octets
(8 per block with Timestamps, 4 more without), as long as it is positive. -/
theorem data_mss_cold_extra (c : conn.Conn B E) (m : U64) (k : Usize)
    (hm : output.Conn.data_mss_cold iR iM eR eM c = ok m)
    (hk : output.Conn.sack_blocks_cap iR iM eR eM c true = ok k)
    (hk4 : k.val ≤ 4) (hpos : 0 < k.val) (hm0 : 0 < m.val) :
    m.val + (match c.incarnation.agreed.stamps with
      | .On => 8 * k.val | .Off => 4 + 8 * k.val) = c.incarnation.agreed.send_mss.val := by
  rw [TcpEffect.sack_blocks_cap_eq] at hk
  obtain rfl := ok_inj hk
  have hkv : (TcpEffect.sackBlocksCapValue c true).val = TcpEffect.sackBlocksCapNat c true :=
    TcpEffect.sackBlocksCapValue_val c true
  match (TcpEffect.data_mss_cold_effect iR iM eR eM c m).mp hm with
  | .no_blocks (zero := hz) => omega
  | .with_blocks (extra := extra) (extra_eq := hex) (sub_ok := hsub) .. =>
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (sub0_spec c.incarnation.agreed.send_mss extra)
    rw [hsub] at hz; obtain rfl := ok_inj hz
    rw [hkv]
    cases hs : c.incarnation.agreed.stamps <;> simp only [hs] at hex ⊢ <;> omega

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
  rw [TcpEffect.sack_blocks_cap_eq]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [TcpEffect.sackBlocksCapValue_val]
  unfold TcpEffect.sackBlocksCapNat
  cases c.incarnation.agreed.sack <;> simp [h0]

/-- The SACK blocks `sack_blocks_cap` allows a segment without text fit SendMSS: 8 octets each,
and 4 more without Timestamps. -/
theorem sack_blocks_cap_bare (c : conn.Conn B E) (k : Usize)
    (h : output.Conn.sack_blocks_cap iR iM eR eM c false = ok k) (hpos : 0 < k.val) :
    (match c.incarnation.agreed.stamps with | .On => 8 * k.val | .Off => 4 + 8 * k.val) ≤
      c.incarnation.agreed.send_mss.val := by
  rw [TcpEffect.sack_blocks_cap_eq] at h
  obtain rfl := ok_inj h
  rw [TcpEffect.sackBlocksCapValue_val] at hpos ⊢
  unfold TcpEffect.sackBlocksCapNat at hpos ⊢
  cases hsack : c.incarnation.agreed.sack with
  | Off => simp [hsack] at hpos
  | On =>
    by_cases empty : c.early.len = 0#usize
    · simp [hsack, empty] at hpos
    cases hst : c.incarnation.agreed.stamps with
    | On =>
      simp [hsack, empty, hst] at hpos ⊢
      have := Nat.div_mul_le_self c.incarnation.agreed.send_mss.val 8
      omega
    | Off =>
      by_cases fits : 12 ≤ c.incarnation.agreed.send_mss.val
      · simp [hsack, empty, hst, fits] at hpos ⊢
        have := Nat.div_mul_le_self (c.incarnation.agreed.send_mss.val - 4) 8
        omega
      · simp [hsack, empty, hst, fits] at hpos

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
