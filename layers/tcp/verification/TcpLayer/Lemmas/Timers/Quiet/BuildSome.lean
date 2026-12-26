import FictionetLayerTcp
import TcpSegment
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.FullHeaderLen
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Lemmas.Emit.Plan.Text
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Scoreboard

/-! # `output.Conn.build` builds every planned segment

`build_some_of_text_le`: a plan of at most 1460 octets of text always gets a header (no
header is over 60 octets). `build_some_of_fits`: on a row whose send MSS, Timestamps octets
and fixed header fit the largest IPv4 TCP segment (65515 octets; `device_mss_sync` gives it
at every device MTU), a plan whose text fits `data_mss` and that carries no SYN with text
always gets a header: the full header holds the SACK octets `data_mss_cold` took off the text
(RFC 9293 section 3.7.1, RFC 6691 section 2).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerAcceptable (sub0_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet
/-! ## 1. `build_some_of_plan`: `output.Conn.build` never returns `ok none` for a planned segment -/

private theorem optBytesR_len_bound (s : fictionet_proto_tcp.segment.Summary) :
    (TcpSegmentRfc.optBytesR s).length ≤
      (match s.mss with | some _ => 4 | none => 0) +
      (match s.window_scale with | some _ => 3 | none => 0) +
      (match s.timestamps with | some _ => 10 | none => 0) +
      (match s.sack_permitted with | .Yes => 2 | .No => 0) +
      (if 0 < s.sack_len.val then 2 + 8 * s.sack_len.val else 0) := by
  unfold TcpSegmentRfc.optBytesR
  simp only [List.length_append]
  have h1 : (TcpSegmentRfc.mssR s).length =
      (match s.mss with | some _ => 4 | none => 0) := by
    unfold TcpSegmentRfc.mssR; cases s.mss <;> simp [Wire.beBytes]
  have h2 : (TcpSegmentRfc.wsR s).length =
      (match s.window_scale with | some _ => 3 | none => 0) := by
    unfold TcpSegmentRfc.wsR; cases s.window_scale <;> simp
  have h3 : (TcpSegmentRfc.tsR s).length =
      (match s.timestamps with | some _ => 10 | none => 0) := by
    unfold TcpSegmentRfc.tsR; cases s.timestamps <;> simp [Wire.beBytes]
  have h4 : (TcpSegmentRfc.spR s).length =
      (match s.sack_permitted with | .Yes => 2 | .No => 0) := by
    unfold TcpSegmentRfc.spR; cases s.sack_permitted <;> simp
  have h5 : (TcpSegmentRfc.sackR s).length ≤
      (if 0 < s.sack_len.val then 2 + 8 * s.sack_len.val else 0) := by
    unfold TcpSegmentRfc.sackR
    split
    · simp only [List.length_append, List.length_cons, List.length_nil, TcpSegmentRfc.blocksR_length,
        List.length_take]
      have hmin : min s.sack_len.val s.sack.val.length ≤ s.sack_len.val := Nat.min_le_left _ _
      omega
    · simp
  rw [h1, h2, h3, h4]
  omega

private theorem sack_blocks_cap_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (has_text : Bool) (cap : Usize)
    (h : output.Conn.sack_blocks_cap iR iM eR eM c has_text = ok cap) :
    cap.val ≤ (match c.incarnation.agreed.stamps with | .On => 3 | .Off => 4) := by
  rw [TcpEffect.sack_blocks_cap_eq] at h
  obtain rfl := ok_inj h
  rw [TcpEffect.sackBlocksCapValue_val]
  unfold TcpEffect.sackBlocksCapNat
  cases c.incarnation.agreed.sack with
  | Off => cases c.incarnation.agreed.stamps <;> simp
  | On =>
    dsimp only
    split
    · cases c.incarnation.agreed.stamps <;> simp
    · split
      · cases c.incarnation.agreed.stamps <;> simp
      · cases c.incarnation.agreed.stamps <;> dsimp only <;> omega

private theorem options_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (has_text : Bool)
    (opts : fictionet_proto_tcp.segment.Summary)
    (h : output.Conn.options iR iM eR eM c flags has_text = ok opts) :
    opts.sack_len.val ≤ 4 ∧ (TcpSegmentRfc.optBytesR opts).length ≤ 40 := by
  have hbase_props : ∀ {base}, TcpEffect.OptionsBase iR iM eR eM c flags base →
      base.mss = none ∧ base.window_scale = none ∧
      base.sack_permitted = fictionet_proto_tcp.segment.Permitted.No ∧
      base.sack_len = 0#u8 := by
    intro base hb
    cases hb <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hob := optBytesR_len_bound opts
  have h0u8 : (0#u8).val = 0 := rfl
  have base_bound {base} (run : TcpEffect.OptionsBase iR iM eR eM c flags base) :
      base.sack_len.val ≤ 4 ∧ (TcpSegmentRfc.optBytesR base).length ≤ 40 := by
    have bound := optBytesR_len_bound base
    have ⟨hmss, hws, hsp, hsack0⟩ := hbase_props run
    rw [hmss, hws, hsp, hsack0, h0u8] at bound
    refine ⟨by rw [hsack0]; decide, ?_⟩
    cases ht : base.timestamps <;> simp only [ht, lt_irrefl, ↓reduceIte] at bound <;> omega
  cases (TcpEffect.options_effect iR iM eR eM c flags has_text opts).mp h with
  | @syn base _ hbase =>
    have ⟨_, _, _, hsack0⟩ := hbase_props hbase
    dsimp only at hob
    rw [hsack0, h0u8] at hob
    refine ⟨by rw [hsack0]; decide, ?_⟩
    let synOpts (blocks : U8) : fictionet_proto_tcp.segment.Summary :=
      { base with
        mss := some (UScalar.cast .U16 c.incarnation.agreed.receive_mss)
        window_scale := TcpEffect.optionsSynWindowScale c flags
        sack_permitted := TcpEffect.optionsSynSackPermitted c flags
        sack_len := blocks }
    change (TcpSegmentRfc.optBytesR (synOpts base.sack_len)).length ≤ 40
    rw [hsack0]
    dsimp only [synOpts]
    cases hws : TcpEffect.optionsSynWindowScale c flags <;>
      cases hts : base.timestamps <;>
      cases hsp : TcpEffect.optionsSynSackPermitted c flags <;>
      simp only [hws, hts, hsp, lt_irrefl, ↓reduceIte] at hob <;> omega
  | no_sack _ hbase _ => exact base_bound hbase
  | sack_zero_cap _ hbase _ _ _ => exact base_bound hbase
  | @sack_filled base _ cap hnot_syn hbase _ hcap_ok _ hfill_ok =>
    have ⟨hmss, hws, hsp, hsack0⟩ := hbase_props hbase
    have hcap_b := sack_blocks_cap_bound iR iM eR eM c has_text cap hcap_ok
    have hcap_4 : cap.val ≤ 4 := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hcap_b <;> dsimp only at hcap_b <;> omega
    obtain ⟨a, b, d, e, hsl⟩ := fill_sack_bound iR iM eR eM c base opts cap hcap_4 hsack0 hfill_ok
    rw [a, hmss, b, hws, e, hsp, d] at hob
    refine ⟨le_trans hsl hcap_4, ?_⟩
    cases hs : c.incarnation.agreed.stamps with
    | On =>
      rw [hs] at hcap_b; dsimp only at hcap_b
      cases ht : base.timestamps <;> simp only [ht] at hob <;> split at hob <;> omega
    | Off =>
      rw [hs] at hcap_b; dsimp only at hcap_b
      have hts_none : base.timestamps = none := by
        cases hbase with
        | no_timestamps => rfl
        | with_timestamps _ hhas _ =>
          unfold TcpEffect.optionsStampsOn TcpEffect.optionsSynOnly at hhas
          rw [hs, hnot_syn] at hhas
          simp at hhas
      simp only [hts_none] at hob
      split at hob <;> omega

private theorem outgoing_options_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16) (outg : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok outg) :
    outg.options.sack_len.val ≤ 4 ∧ (TcpSegmentRfc.optBytesR outg.options).length ≤ 40 := by
  match (TcpEffect.outgoing_effect iR iM eR eM c pl win outg).mp h with
  | .mk (options_ok := hopts) .. =>
    exact options_bound iR iM eR eM c pl.flags (pl.text > 0#u64) _ hopts

/-- `output.Conn.build` NEVER returns `ok none` for any plan with `pl.text.val ≤ 1460`. -/
theorem build_some_of_text_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c_now : conn.Conn B E) (pl : output.Plan)
    (htxt : pl.text.val ≤ 1460) :
    output.Conn.build iR iM eR eM c_now pl ≠ ok none := by
  have htxt_u : (UScalar.cast UScalarTy.Usize pl.text).val = pl.text.val := by
    rw [UScalar.cast_val_eq]
    have h1460 : 1460 < 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;>
        (simp only [UScalarTy.numBits, h]; decide)
    exact Nat.mod_eq_of_lt (by omega)
  have hml_ge : 65515 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf c_now.incarnation.ends.network) := by
    cases c_now.incarnation.ends.network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hfull : ∀ {c1 : conn.Conn B E} (win : U16),
      output.Conn.full_header_len iR iM eR eM c1 pl win (UScalar.cast UScalarTy.Usize pl.text) = ok none →
      c1.incarnation.ends.network = c_now.incarnation.ends.network → False := by
    intro c1 win hf hnet
    match (TcpEffect.full_header_len_effect iR iM eR eM c1 pl win
        (UScalar.cast UScalarTy.Usize pl.text) none).mp hf with
    | .mk (outgoing_ok := houtg) (header_ok := hf) =>
      obtain ⟨hsl, hob⟩ := outgoing_options_bound iR iM eR eM c1 pl win _ houtg
      obtain ⟨r_hl, hr_hl, hsp⟩ := ok_of_spec
        (TcpSegmentRfc.header_len_spec c1.incarnation.ends.network _ 0#usize (UScalar.cast UScalarTy.Usize pl.text))
      rw [hr_hl] at hf
      obtain rfl := ok_inj hf
      unfold TcpSegmentRfc.HlOut at hsp
      have h0u : (0#usize).val = 0 := rfl
      rw [hnet, htxt_u, h0u] at hsp
      rcases hsp with h1 | h2 | h3 <;> omega
  intro hb
  match (TcpEffect.build_effect iR iM eR eM c_now pl none).mp hb with
  | .full_none (header_ok := ho) .. => exact hfull _ ho rfl
  | .fallback_none (header_ok := ho) .. => exact hfull _ ho rfl

/-- The option octets of a segment without SYN: the Timestamps option's 10 when agreed and the
SACK option's 2 + 8 per block, the blocks within `sack_blocks_cap`. -/
private theorem options_nosyn_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (ht : Bool) (opts : fictionet_proto_tcp.segment.Summary)
    (h : output.Conn.options iR iM eR eM c flags ht = ok opts)
    (hns : ((flags &&& arrive.SYN) != 0#u8) = false) :
    (TcpSegmentRfc.optBytesR opts).length ≤
      (match c.incarnation.agreed.stamps with | .On => 10 | .Off => 0) +
      (if 0 < opts.sack_len.val then 2 + 8 * opts.sack_len.val else 0) ∧
    (opts.sack_len.val = 0 ∨ ∃ cap, output.Conn.sack_blocks_cap iR iM eR eM c ht = ok cap ∧
      0 < cap.val ∧ cap.val ≤ (match c.incarnation.agreed.stamps with | .On => 3 | .Off => 4) ∧
      opts.sack_len.val ≤ cap.val) := by
  have hbase_props : ∀ {base}, TcpEffect.OptionsBase iR iM eR eM c flags base →
      base.mss = none ∧ base.window_scale = none ∧
      base.sack_permitted = fictionet_proto_tcp.segment.Permitted.No ∧
      base.sack_len = 0#u8 := by
    intro base hb
    cases hb <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have base_ts : ∀ {base}, TcpEffect.OptionsBase iR iM eR eM c flags base →
      (match base.timestamps with | some _ => 10 | none => 0) ≤
        (match c.incarnation.agreed.stamps with | .On => 10 | .Off => 0) := by
    intro base hb
    cases hb with
    | no_timestamps => simp [TcpEffect.optionsAbsent]
    | with_timestamps _ hhas _ =>
      unfold TcpEffect.optionsStampsOn TcpEffect.optionsSynOnly at hhas
      rw [hns] at hhas
      cases hs : c.incarnation.agreed.stamps with
      | On => simp
      | Off => rw [hs] at hhas; simp at hhas
  have hob := optBytesR_len_bound opts
  have h0u8 : (0#u8).val = 0 := rfl
  have bare : ∀ {base}, TcpEffect.OptionsBase iR iM eR eM c flags base → opts = base →
      (TcpSegmentRfc.optBytesR opts).length ≤
        (match c.incarnation.agreed.stamps with | .On => 10 | .Off => 0) +
        (if 0 < opts.sack_len.val then 2 + 8 * opts.sack_len.val else 0) ∧
      (opts.sack_len.val = 0 ∨ ∃ cap, output.Conn.sack_blocks_cap iR iM eR eM c ht = ok cap ∧
        0 < cap.val ∧ cap.val ≤ (match c.incarnation.agreed.stamps with | .On => 3 | .Off => 4) ∧
        opts.sack_len.val ≤ cap.val) := by
    intro base hbase heq
    subst heq
    have ⟨hmss, hws, hsp, hsack0⟩ := hbase_props hbase
    have hts := base_ts hbase
    rw [hmss, hws, hsp, hsack0, h0u8] at hob
    rw [hsack0, h0u8]
    simp only [Nat.lt_irrefl, ↓reduceIte] at hob ⊢
    refine ⟨by omega, ?_⟩
    simp
  cases (TcpEffect.options_effect iR iM eR eM c flags ht opts).mp h with
  | syn hs _ => rw [hns] at hs; cases hs
  | no_sack _ hbase _ => exact bare hbase rfl
  | sack_zero_cap _ hbase _ _ _ => exact bare hbase rfl
  | @sack_filled base _ cap _ hbase _ hcap_ok hpos hfill_ok =>
    have ⟨hmss, hws, hsp, hsack0⟩ := hbase_props hbase
    have hts := base_ts hbase
    have hcap_b := sack_blocks_cap_bound iR iM eR eM c ht cap hcap_ok
    have hcap_4 : cap.val ≤ 4 := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hcap_b <;> dsimp only at hcap_b <;> omega
    obtain ⟨a, b, d, e, hsl⟩ := fill_sack_bound iR iM eR eM c base opts cap hcap_4 hsack0 hfill_ok
    rw [a, hmss, b, hws, e, hsp, d] at hob
    dsimp only at hob
    exact ⟨by omega, Or.inr ⟨cap, hcap_ok, by scalar_tac, hcap_b, hsl⟩⟩

/-- With SACK blocks on a segment with text, `data_mss_cold` is SendMSS less their octets
(8 per block with Timestamps, 4 more without), as long as it is positive. -/
private theorem data_mss_cold_blocks {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U64) (k : Usize)
    (hm : output.Conn.data_mss_cold iR iM eR eM c = ok m)
    (hk : output.Conn.sack_blocks_cap iR iM eR eM c true = ok k)
    (hpos : 0 < k.val) (hm0 : 0 < m.val) :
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

private theorem syn_bit_clear (f : U8) (h : f.val.testBit 1 = false) :
    ((f &&& arrive.SYN) != 0#u8) = false := by
  have hval : (f &&& arrive.SYN).val = 0 := by
    rw [UScalar.val_and, show arrive.SYN.val = 2 ^ 1 by simp [arrive.SYN_eq], Nat.and_two_pow, h]
    rfl
  exact bne_eq_false_iff_eq.mpr (UScalar.eq_of_val_eq (by simpa using hval))

/-- `output.Conn.build` NEVER returns `ok none` for a plan whose text fits `data_mss` and that
carries no SYN with text, on a row whose send MSS, Timestamps octets and fixed header fit the
largest IPv4 TCP segment (65515 octets). -/
theorem build_some_of_fits {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (room : c.incarnation.agreed.send_mss.val + TcpLayerTopRowPath.rowOptions c + 20 ≤ 65515)
    (fits : TcpLayerTopEmitPlanText.TextFits iR iM eR eM c pl)
    (noSyn : 0 < pl.text.val → pl.flags.val.testBit 1 = false) :
    output.Conn.build iR iM eR eM c pl ≠ ok none := by
  by_cases h0t : pl.text.val = 0
  · exact build_some_of_text_le iR iM eR eM c pl (by omega)
  have hpos : 0 < pl.text.val := by omega
  have hsynb := syn_bit_clear pl.flags (noSyn hpos)
  obtain ⟨dm, hdm, hle⟩ := fits hpos
  have hdms := TcpLayerSegmentOut.data_mss_le iR iM eR eM c dm hdm
  have hro : TcpLayerTopRowPath.rowOptions c =
      (match c.incarnation.agreed.stamps with | .On => 12 | .Off => 0) := rfl
  rw [hro] at room
  have hroom' : c.incarnation.agreed.send_mss.val ≤ 65495 := by
    cases hs : c.incarnation.agreed.stamps <;> simp only [hs] at room <;> omega
  have htxt_u : (UScalar.cast UScalarTy.Usize pl.text).val = pl.text.val := by
    rw [UScalar.cast_val_eq]
    have hbits : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;>
        (simp only [UScalarTy.numBits, h]; decide)
    exact Nat.mod_eq_of_lt (by omega)
  have hml_ge : 65515 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf c.incarnation.ends.network) := by
    cases c.incarnation.ends.network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  intro hb
  by_cases h0 : (c.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
  · -- The fast header: `data_mss` is SendMSS, within the fast cap.
    have hnf : output.Conn.needs_full_header iR iM eR eM c pl = ok false := by
      rw [TcpEffect.needs_full_header_val, hsynb, h0]
      rfl
    rw [TcpEffect.data_mss_hot iR iM eR eM c h0] at hdm
    obtain rfl := ok_inj hdm
    match (TcpEffect.build_effect iR iM eR eM c pl none).mp hb with
    | .full_none (needs_full := hn) .. => rw [hnf] at hn; cases ok_inj hn
    | .fallback_none (exceeds := hex) .. =>
      apply hex
      have hcap : ∀ st : conn.Stamps, st = c.incarnation.agreed.stamps →
          (UScalar.cast UScalarTy.Usize pl.text).val ≤ (TcpEffect.buildFastCap st).val := by
        intro st hst
        rw [htxt_u]
        cases st <;> rw [← hst] at room <;> simp only at room <;>
          simp [TcpEffect.buildFastCap] <;> omega
      exact hcap _ rfl
  · -- The full header: Timestamps when agreed and SACK blocks within `sack_blocks_cap`,
    -- whose octets `data_mss_cold` took off the text.
    have hnf : output.Conn.needs_full_header iR iM eR eM c pl = ok true := by
      rw [TcpEffect.needs_full_header_val, hsynb]
      have : (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true := bne_iff_ne.mpr h0
      rw [this]
      rfl
    rw [TcpEffect.data_mss_cold_eq iR iM eR eM c h0] at hdm
    have hfull : ∀ (win : U16), output.Conn.full_header_len iR iM eR eM c pl win
        (UScalar.cast UScalarTy.Usize pl.text) = ok none → False := by
      intro win hf
      match (TcpEffect.full_header_len_effect iR iM eR eM c pl win
          (UScalar.cast UScalarTy.Usize pl.text) none).mp hf with
      | .mk (outgoing := o) (outgoing_ok := houtg) (header_ok := hh) =>
        have hopts : output.Conn.options iR iM eR eM c pl.flags (pl.text > 0#u64) = ok o.options := by
          match (TcpEffect.outgoing_effect iR iM eR eM c pl win o).mp houtg with
          | .mk (options_ok := h) .. => exact h
        obtain ⟨hob, hsack⟩ := options_nosyn_bound iR iM eR eM c pl.flags _ o.options hopts hsynb
        obtain ⟨r_hl, hr_hl, hsp'⟩ := ok_of_spec
          (TcpSegmentRfc.header_len_spec c.incarnation.ends.network o 0#usize
            (UScalar.cast UScalarTy.Usize pl.text))
        rw [hr_hl] at hh
        obtain rfl := ok_inj hh
        unfold TcpSegmentRfc.HlOut at hsp'
        have h0u : (0#usize).val = 0 := rfl
        rw [htxt_u, h0u] at hsp'
        have hgt : pl.text > 0#u64 := by scalar_tac
        rcases hsack with hn0 | ⟨k, hk, hk0, hk4, hnk⟩
        · rw [hn0] at hob hsp'
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at hob
          cases hst : c.incarnation.agreed.stamps <;> rw [hst] at hob room <;>
            dsimp only at hob room <;> omega
        · rw [decide_eq_true hgt] at hk
          have hdm0 : 0 < dm.val := by omega
          have hex := data_mss_cold_blocks iR iM eR eM c dm k hdm hk hk0 hdm0
          have hn : (if 0 < o.options.sack_len.val then 2 + 8 * o.options.sack_len.val else 0) ≤
              2 + 8 * k.val := by
            split <;> omega
          cases hst : c.incarnation.agreed.stamps <;> rw [hst] at hob hex room hk4 <;>
            dsimp only at hob hex room hk4 <;> omega
    match (TcpEffect.build_effect iR iM eR eM c pl none).mp hb with
    | .full_none (header_ok := ho) .. => exact hfull _ ho
    | .fallback_none (not_full := hn) .. => rw [hnf] at hn; cases ok_inj hn

/-- The header of a SYN has 20 octets of options at most: the MSS, the window scale, timestamps and SACK-Permitted. -/
theorem syn_header_le {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {built : output.Built}
    (built_ok : output.Conn.build iR iM eR eM c built.plan = ok (some built))
    (syn : built.plan.flags.val.testBit 1 = true) : built.header.val ≤ 40 := by
  obtain ⟨plan, header, window⟩ := built
  have flag : plan.flags &&& arrive.SYN ≠ 0#u8 := fun clear => by
    have := congrArg UScalar.val clear
    rw [UScalar.val_and, show arrive.SYN.val = 2 ^ 1 by simp [arrive.SYN_eq], Nat.and_two_pow, syn] at this
    cases this
  match (TcpEffect.build_effect iR iM eR eM c plan _).mp built_ok with
  | .fast (not_full := quick) .. | .fallback_some (not_full := quick) .. =>
    rw [TcpEffect.needs_full_header_val] at quick
    simp [flag] at quick
  | .full_some (header_ok := len) .. =>
    cases (TcpEffect.full_header_len_effect iR iM eR eM c plan window _ _).mp len with
    | mk made len =>
      cases (TcpEffect.outgoing_effect iR iM eR eM c plan window _).mp made with
      | @mk _ _ _ _ opts _ _ _ options =>
        obtain ⟨_, is, sized⟩ := ok_of_spec
          (TcpSegmentRfc.header_len_spec c.incarnation.ends.network _ 0#usize (UScalar.cast .Usize plan.text))
        obtain rfl := ok_inj (is.symm.trans len)
        have short : (TcpSegmentRfc.optBytesR opts).length ≤ 19 := by
          have bound := optBytesR_len_bound opts
          cases (TcpEffect.options_effect iR iM eR eM c _ _ _).mp options with
          | syn _ base => cases base <;> simp only [TcpEffect.optionsAbsent] at bound ⊢ <;> split at bound <;> grind
          | no_sack plain | sack_zero_cap plain | sack_filled plain => simp_all
        have := sized.2.2.1
        have zero : (0#usize).val = 0 := rfl
        dsimp only at this ⊢
        omega

#print axioms syn_header_le

end TcpLayerTopTimersQuiet
