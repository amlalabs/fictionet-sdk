import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.Build
import TcpLayer.Effect.Output.FullHeaderLen
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.BeginSyn

/-! # A built segment's header and length, and its write

`build_header_and_len`: properties of a `Built` segment produced by
`output.Conn.build`; `write_ok_of_built`: `output.Conn.write` returns `true` for such a
segment when `out.length = b.header + b.plan.text`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private theorem options_when_no_syn_no_early {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (has_text : Bool)
    (opts : fictionet_proto_tcp.segment.Summary)
    (hnosyn : (flags &&& arrive.SYN) = 0#u8)
    (hnoearly : c.early.len = 0#usize)
    (h : output.Conn.options iR iM eR eM c flags has_text = ok opts) :
    (TcpSegmentRfc.optBytesR opts).length =
      (match c.incarnation.agreed.stamps with | .On => 10 | .Off => 0) := by
  match (TcpEffect.options_effect iR iM eR eM c flags has_text opts).mp h with
  | .syn (is_syn := hsyn) .. =>
    simp only [hnosyn, bne_self_eq_false] at hsyn
    cases hsyn
  | .sack_filled (try_sack := htry) .. =>
    exfalso
    unfold TcpEffect.optionsTrySack at htry
    simp [hnoearly] at htry
  | .no_sack (base_run := hbase) ..
  | .sack_zero_cap (base_run := hbase) .. =>
    cases hbase with
    | no_timestamps _ hno =>
      have hts_off : c.incarnation.agreed.stamps = .Off := by
        cases hs : c.incarnation.agreed.stamps
        · rfl
        · unfold TcpEffect.optionsStampsOn at hno
          rw [hs] at hno
          simp at hno
      rw [hts_off]
      simp [TcpEffect.optionsAbsent, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
        TcpSegmentRfc.wsR, TcpSegmentRfc.tsR, TcpSegmentRfc.spR, TcpSegmentRfc.sackR]
    | with_timestamps _ hts _ =>
      have hts_on : c.incarnation.agreed.stamps = .On := by
        cases hs : c.incarnation.agreed.stamps
        · unfold TcpEffect.optionsStampsOn TcpEffect.optionsSynOnly at hts
          rw [hs, hnosyn] at hts
          simp at hts
        · rfl
      rw [hts_on]
      simp [TcpEffect.optionsAbsent, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
        TcpSegmentRfc.wsR, TcpSegmentRfc.tsR, TcpSegmentRfc.spR, TcpSegmentRfc.sackR]

/-- Properties of a `Built` segment produced by `output.Conn.build`. -/
theorem build_header_and_len {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (hcm : ColdTxSound c)
    (htx : TxChecksumAndMtuOk c)
    (hb : output.Conn.build iR iM eR eM c pl = ok (some b)) :
    b.plan = pl ∧
    b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ c.incarnation.tx_max_len.val ∧
    c.incarnation.tx_max_len.val ≤ 65535 ∧
    (output.Conn.needs_full_header iR iM eR eM c pl = ok false →
      b.header.val = (match c.incarnation.agreed.stamps with | .On => 32 | .Off => 20)) ∧
    (output.Conn.needs_full_header iR iM eR eM c pl = ok true →
      ∃ o, output.Conn.outgoing iR iM eR eM c pl b.window = ok o ∧
        TcpSegmentRfc.HlOut c.incarnation.ends.network o 0 (UScalar.cast UScalarTy.Usize pl.text).val (some b.header)) := by
  obtain ⟨hml_val, _, hml_hi⟩ := max_segment_len_val c.incarnation.ends.network c.incarnation.tx_max_len htx.2
  match (TcpEffect.build_effect iR iM eR eM c pl (some b)).mp hb with
  | .full_some (header := hl) (needs_full := hnf) (header_ok := ho_hl) .. =>
    match (TcpEffect.full_header_len_effect iR iM eR eM c pl _ (UScalar.cast .Usize pl.text) (some hl)).mp ho_hl with
    | .mk (outgoing := outg) (outgoing_ok := houtg) (header_ok := ho_hl) =>
      obtain ⟨r_hl, hr_hl, hsp⟩ := ok_of_spec
        (TcpSegmentRfc.header_len_spec c.incarnation.ends.network outg 0#usize (UScalar.cast UScalarTy.Usize pl.text))
      rw [hr_hl] at ho_hl
      obtain rfl := ok_inj ho_hl
      have hhl : TcpSegmentRfc.HlOut c.incarnation.ends.network outg 0 (UScalar.cast UScalarTy.Usize pl.text).val (some hl) := hsp
      refine ⟨rfl, ?_, hml_hi, ?_, fun _ => ⟨outg, houtg, hhl⟩⟩
      · rw [hml_val]; exact hhl.2.2.2
      · intro hf; rw [hnf] at hf; cases ok_inj hf
  | .fast (not_full := hnf) (fits := hfit) .. =>
    refine ⟨rfl, ?_, hml_hi, ?_, fun ht => by rw [hnf] at ht; cases ok_inj ht⟩
    · cases hs : c.incarnation.agreed.stamps <;>
        simp only [hs, TcpEffect.buildFastHeader, TcpEffect.buildFastCap] at hfit ⊢
      · have hfit' : (UScalar.cast UScalarTy.Usize pl.text).val ≤ 65495 := hfit
        rw [show (20#usize : Usize).val = 20 from rfl]
        omega
      · have hfit' : (UScalar.cast UScalarTy.Usize pl.text).val ≤ 65483 := hfit
        rw [show (32#usize : Usize).val = 32 from rfl]
        omega
    · intro _
      cases hs : c.incarnation.agreed.stamps <;>
        simp [hs, TcpEffect.buildFastHeader]
  | .fallback_some (header := hl) (not_full := hnf) (header_ok := ho_hl) .. =>
    have hnf_vals : (pl.flags &&& arrive.SYN) = 0#u8 ∧ (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
      rw [TcpEffect.needs_full_header_val] at hnf
      have hf := ok_inj hnf
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
      exact ⟨hf.1, by have := congrArg UScalar.val hf.2; simpa [UScalar.val_and] using this⟩
    have hnoearly : c.early.len = 0#usize := by
      by_contra hne
      have hpos : 0 < c.early.len.val := by
        by_contra h0; apply hne; apply UScalar.eq_of_val_eq
        have h0v : (0#usize).val = 0 := rfl; omega
      have hct : coldTx c = true := by unfold coldTx; simp [hpos]
      exact hcm hct hnf_vals.2
    match (TcpEffect.full_header_len_effect iR iM eR eM c pl _ (UScalar.cast .Usize pl.text) (some hl)).mp ho_hl with
    | .mk (outgoing := outg) (outgoing_ok := houtg) (header_ok := ho_hl) =>
      obtain ⟨r_hl, hr_hl, hsp⟩ := ok_of_spec
        (TcpSegmentRfc.header_len_spec c.incarnation.ends.network outg 0#usize (UScalar.cast UScalarTy.Usize pl.text))
      rw [hr_hl] at ho_hl
      obtain rfl := ok_inj ho_hl
      have hhl : TcpSegmentRfc.HlOut c.incarnation.ends.network outg 0 (UScalar.cast UScalarTy.Usize pl.text).val (some hl) := hsp
      have hopts_len : (TcpSegmentRfc.optBytesR outg.options).length =
          (match c.incarnation.agreed.stamps with | .On => 10 | .Off => 0) := by
        match (TcpEffect.outgoing_effect iR iM eR eM c pl _ outg).mp houtg with
        | .mk (options_ok := hopts) .. =>
          exact options_when_no_syn_no_early iR iM eR eM c pl.flags _ _ hnf_vals.1 hnoearly hopts
      have hhl_v : hl.val = (match c.incarnation.agreed.stamps with | .On => 32 | .Off => 20) := by
        have h1 := hhl.2.2.1
        rw [hopts_len] at h1
        cases hs : c.incarnation.agreed.stamps <;> rw [hs] at h1 <;> omega
      refine ⟨rfl, ?_, hml_hi, fun _ => hhl_v, fun ht => by rw [hnf] at ht; cases ok_inj ht⟩
      rw [hml_val]; exact hhl.2.2.2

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
  match (TcpEffect.output_write_effect iR iM eR eM c b out (bw, out')).mp hwr with
  | .bad_length (len_ok := hi1) (len_ne := hne) =>
    have hi1v : _ := add_ok b.header _ _ hi1
    exfalso
    apply hne
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val, hi1v] using hlen
  | .written .. => rfl
  | .header_none (header_run := hh) .. =>
    cases hh with
    | full hnf hs1 hbeg =>
      exfalso
      obtain ⟨outg, houtg, hhl⟩ := hhdr_full hnf
      obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, _⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
      match (TcpEffect.begin_syn_effect iR iM eR eM c b s1' (TcpEffect.writeText b) (none, _)).mp hbeg with
      | .mk (outgoing_ok := houtg2) (begin_ok := hbeg2) =>
        rw [houtg] at houtg2
        obtain rfl := ok_inj houtg2
        obtain ⟨p_b, hp_b, hsp⟩ := ok_of_spec
          (TcpSegmentRfc.begin_spec c.incarnation.ends.network outg
            (Array.to_slice (Std.Array.empty U8)) s1' (TcpEffect.writeText b))
        rw [hp_b] at hbeg2
        obtain rfl := ok_inj hbeg2
        have hneg := hsp.2
        have hemp : (Array.to_slice (Std.Array.empty U8)).length = 0 := by simp [Std.Array.empty]
        have hsl : Slice.len s1' = b.header := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hs1l)
        rw [hemp, hsl] at hneg
        exact hneg hhl
    | @established _ _ ts _ _ _ _ hnf _ hts_run _ hs1 hbeg =>
      exfalso
      have hhdr_v := hhdr_fast hnf
      have hts_some : ts.isSome = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
        cases hts_run with
        | off stamps_off => simp [stamps_off]
        | on stamps_on _ => simp [stamps_on]
      obtain ⟨⟨s1', back'⟩, hs1', _, hs1l, _⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hs1)
      unfold fictionet_proto_tcp.segment.begin_established at hbeg
      obtain ⟨exp, hexp, hbeg⟩ := bind_ok_inv hbeg
      have hexp_v : exp.val = b.header.val := by
        rw [hhdr_v]
        cases hts_c : ts <;> rw [hts_c] at hts_some <;>
          simp [hts_c, core.option.Option.is_some] at hexp hts_some
        · cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hts_some <;> try cases hts_some
          subst hexp; rfl
        · cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hts_some <;> try cases hts_some
          subst hexp; rfl
      have hlen_s1 : Slice.len s1' = exp := UScalar.eq_of_val_eq (by rw [Slice.len_val, hs1l, hexp_v])
      have hge_exp : ¬ (c.incarnation.tx_max_len < exp) := by
        intro hlt; have : c.incarnation.tx_max_len.val < exp.val := hlt; omega
      have hc1 : ((Slice.len s1' != exp) || decide (c.incarnation.tx_max_len < exp)) = false := by
        simp [hlen_s1, hge_exp]
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hbeg
      obtain ⟨rem, hrem, hbeg⟩ := bind_ok_inv hbeg
      obtain ⟨_, hrem_v⟩ := sub_ok c.incarnation.tx_max_len exp rem hrem
      have hnot_lt : ¬ (rem < TcpEffect.writeText b) := by
        intro hlt
        have : rem.val < (UScalar.cast .Usize b.plan.text).val := hlt
        omega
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

#print axioms write_ok_of_built

end TcpLayerTopTimersBurstHost
