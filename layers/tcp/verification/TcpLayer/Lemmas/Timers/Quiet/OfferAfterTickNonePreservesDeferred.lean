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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.OfferReset

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

/-!
# Phase 4 (`TcpLayerTopTimersQuiet`): post-`none` quietness, Clause 4 advance, and `o = none` `OnTime`

Proves:
1. **`build_some_of_plan`**: whenever `output.Conn.plan c = ok (.Segment pl)` on a
   well-formed row (`TxChecksumAndMtuOk c` and `c.incarnation.state ≠ .SynSent → c.incarnation.agreed.send_mss.val ≤ 1460`),
   `output.Conn.build c pl ≠ ok none`.
2. **`tick_quiet_timers`** + **`plan_segment_of_persist_due`** + **`offer_none_quiet`**:
   whenever `Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)` on a non-deferred well-formed row
   with `s.owed_len = 0#usize` and `0 < cap`, the updated row `row'` satisfies:
   - `row'.owes = false` (hence `¬ Hot row' p` for every `p`),
   - `max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row'.timers.wake.val`,
   - `row'.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row'.timers.ack.val`.
3. **`choose_len_none_quiet`**: lifts `offer_none_quiet` across all three `choose_len` loops
   (`choose_rows_cold_loop`, `choose_len_loop0`, `choose_len_loop1`).
4. **`progress_clause4_quiet`**: discharges `hquiet` of `progress_clause4_advance`.
5. **`prepare_none_onTime`** & **`prepare_none_not_due`**: proves `OnTime r l es (clock + 1) clock`
   and `¬ r.Due (l ++ es) clock` for the `o = none` branch of `Phase4Timers.prepare_step`.
-/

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
  unfold output.Conn.sack_blocks_cap at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := ok_inj h; cases c.incarnation.agreed.stamps <;> simp
  · obtain ⟨st, hst, h⟩ := bind_ok_inv h
    have hst_e : st = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst <;> exact (ok_inj hst).symm
    obtain ⟨mb, hmb, h⟩ := bind_ok_inv h
    have hmb_v : mb.val = (match c.incarnation.agreed.stamps with | .On => 3 | .Off => 4) := by
      rw [hst_e] at hmb
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hmb <;> simp at hmb <;> subst hmb <;> rfl
    obtain ⟨raw, hraw, h⟩ := bind_ok_inv h
    have hraw_le : raw.val ≤ mb.val := by
      split at hraw
      · rename_i hlt; obtain rfl := ok_inj hraw; exact Nat.le_of_lt hlt
      · obtain rfl := ok_inj hraw; exact le_refl _
    split at h
    · obtain rfl := ok_inj h; cases c.incarnation.agreed.stamps <;> simp
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨fit, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · obtain rfl := ok_inj h; omega
      · rename_i hge
        obtain rfl := ok_inj h
        have hraw64 : (UScalar.cast UScalarTy.U64 raw).val = raw.val := by
          rw [UScalar.cast_val_eq]
          have h64 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by decide
          rw [h64]; exact Nat.mod_eq_of_lt (by cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hmb_v <;> dsimp only at hmb_v <;> omega)
        have hfle : fit.val ≤ raw.val := by
          have : ¬ (UScalar.cast UScalarTy.U64 raw).val < fit.val := hge
          rw [hraw64] at this; omega
        have hfv : (UScalar.cast UScalarTy.Usize fit).val = fit.val := by
          rw [UScalar.cast_val_eq]
          have hmin : 4 < 2 ^ UScalarTy.Usize.numBits := by
            rcases System.Platform.numBits_eq with h | h <;>
              (simp only [UScalarTy.numBits, h]; decide)
          exact Nat.mod_eq_of_lt (by cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hmb_v <;> dsimp only at hmb_v <;> omega)
        rw [hfv]; omega

private theorem options_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (has_text : Bool)
    (opts : fictionet_proto_tcp.segment.Summary)
    (h : output.Conn.options iR iM eR eM c flags has_text = ok opts) :
    opts.sack_len.val ≤ 4 ∧ (TcpSegmentRfc.optBytesR opts).length ≤ 40 := by
  unfold output.Conn.options at h
  obtain ⟨opts0, hopts0, h⟩ := bind_ok_inv h
  have hopts0_p : opts0.mss = none ∧ opts0.window_scale = none ∧ opts0.timestamps = none ∧
      opts0.sack_permitted = fictionet_proto_tcp.segment.Permitted.No ∧ opts0.sack_len = 0#u8 := by
    unfold fictionet_proto_tcp.segment.Summary.absent at hopts0
    obtain rfl := ok_inj hopts0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨s, st_on⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs_eq : s = c.incarnation.agreed.stamps ∧
      st_on = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
    cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst <;>
      exact ⟨(Prod.mk.inj (ok_inj hst)).1.symm, (Prod.mk.inj (ok_inj hst)).2.symm⟩
  obtain ⟨rfl, hst_on⟩ := hs_eq
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨opts1, hopts1, h⟩ := bind_ok_inv h
  have hopts1_p : opts1.mss = none ∧ opts1.window_scale = none ∧
      opts1.sack_permitted = fictionet_proto_tcp.segment.Permitted.No ∧
      opts1.sack_len = 0#u8 ∧
      (flags &&& arrive.SYN = 0#u8 → opts1.timestamps.isSome = (match c.incarnation.agreed.stamps with | .On => true | .Off => false)) := by
    split at hopts1
    · rename_i hcond
      obtain ⟨_, _, hopts1⟩ := bind_ok_inv hopts1
      obtain ⟨_, _, hopts1⟩ := bind_ok_inv hopts1
      obtain rfl := ok_inj hopts1
      refine ⟨hopts0_p.1, hopts0_p.2.1, hopts0_p.2.2.2.1, hopts0_p.2.2.2.2, fun hns => ?_⟩
      rw [hst_on] at hcond
      simp only [hns, bne_self_eq_false, Bool.false_and, Bool.or_false] at hcond
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hcond <;> simp at hcond ⊢
    · rename_i hcond
      obtain rfl := ok_inj hopts1
      refine ⟨hopts0_p.1, hopts0_p.2.1, hopts0_p.2.2.2.1, hopts0_p.2.2.2.2, fun hns => ?_⟩
      rw [hopts0_p.2.2.1]
      rw [hst_on] at hcond
      simp only [hns, bne_self_eq_false, Bool.false_and, Bool.or_false] at hcond
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hcond <;> simp at hcond ⊢
  split at h
  · -- SYN branch: `sack_len = 0`, at most MSS(4) + WS(3) + TS(10) + SP(2) = 19 ≤ 40
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    have hbd : opts.sack_len = 0#u8 := by
      split at h <;> (obtain rfl := ok_inj h; exact hopts1_p.2.2.2.1)
    have hob := optBytesR_len_bound opts
    have h0u8 : (0#u8).val = 0 := rfl
    rw [hbd, h0u8] at hob
    refine ⟨by rw [hbd]; decide, ?_⟩
    cases h1 : opts.mss <;> cases h2 : opts.window_scale <;> cases h3 : opts.timestamps <;>
      cases h4 : opts.sack_permitted <;> simp only [h1, h2, h3, h4, lt_irrefl, ↓reduceIte] at hob <;> omega
  · -- Non-SYN branch
    rename_i hns_b
    have hns : flags &&& arrive.SYN = 0#u8 := by
      by_contra hne; exact hns_b (bne_iff_ne.mpr hne)
    have hts_e := hopts1_p.2.2.2.2 hns
    split at h
    · obtain ⟨cap, hcap, h⟩ := bind_ok_inv h
      have hcap_b := sack_blocks_cap_bound iR iM eR eM _ has_text cap hcap
      dsimp only at hcap_b
      have hcap_4 : cap.val ≤ 4 := by cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hcap_b <;> dsimp only at hcap_b <;> omega
      split at h
      · obtain ⟨a, b, d, e, hsl⟩ := fill_sack_bound iR iM eR eM _ opts1 opts cap hcap_4 hopts1_p.2.2.2.1 h
        have hob := optBytesR_len_bound opts
        rw [a, hopts1_p.1, b, hopts1_p.2.1, e, hopts1_p.2.2.1, d] at hob
        refine ⟨le_trans hsl hcap_4, ?_⟩
        cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hcap_b hts_e <;> dsimp only at hcap_b hts_e <;>
          cases ht : opts1.timestamps <;> rw [ht] at hts_e hob <;> simp at hts_e hob <;> split at hob <;> omega
      · obtain rfl := ok_inj h
        have hob := optBytesR_len_bound opts1
        have h0u8 : (0#u8).val = 0 := rfl
        rw [hopts1_p.1, hopts1_p.2.1, hopts1_p.2.2.1, hopts1_p.2.2.2.1, h0u8] at hob
        refine ⟨by rw [hopts1_p.2.2.2.1]; decide, ?_⟩
        cases ht : opts1.timestamps <;> simp only [ht, lt_irrefl, ↓reduceIte] at hob <;> omega
    · obtain rfl := ok_inj h
      have hob := optBytesR_len_bound opts1
      have h0u8 : (0#u8).val = 0 := rfl
      rw [hopts1_p.1, hopts1_p.2.1, hopts1_p.2.2.1, hopts1_p.2.2.2.1, h0u8] at hob
      refine ⟨by rw [hopts1_p.2.2.2.1]; decide, ?_⟩
      cases ht : opts1.timestamps <;> simp only [ht, lt_irrefl, ↓reduceIte] at hob <;> omega

private theorem outgoing_options_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16) (outg : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok outg) :
    outg.options.sack_len.val ≤ 4 ∧ (TcpSegmentRfc.optBytesR outg.options).length ≤ 40 := by
  unfold output.Conn.outgoing at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨opts, hopts, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  exact options_bound iR iM eR eM _ _ _ opts hopts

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
    unfold output.Conn.full_header_len at hf
    obtain ⟨outg, houtg, hf⟩ := bind_ok_inv hf
    obtain ⟨hsl, hob⟩ := outgoing_options_bound iR iM eR eM c1 pl win outg houtg
    obtain ⟨r_hl, hr_hl, hsp⟩ := ok_of_spec
      (TcpSegmentRfc.header_len_spec c1.incarnation.ends.network outg 0#usize (UScalar.cast UScalarTy.Usize pl.text))
    rw [hr_hl] at hf
    obtain rfl := ok_inj hf
    unfold TcpSegmentRfc.HlOut at hsp
    have h0u : (0#usize).val = 0 := rfl
    rw [hnet, htxt_u, h0u] at hsp
    rcases hsp with h1 | h2 | h3 <;> omega
  intro hb
  unfold output.Conn.build at hb
  obtain ⟨win, _, hb⟩ := bind_ok_inv hb
  simp only [lift, bind_ok] at hb
  obtain ⟨nf, _, hb⟩ := bind_ok_inv hb
  cases nf with
  | true =>
    simp only [↓reduceIte] at hb
    obtain ⟨o, ho, hb⟩ := bind_ok_inv hb
    cases o with
    | none => exact hfull win ho rfl
    | some _ => cases ok_inj hb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨⟨_, _⟩, _, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
    obtain ⟨_, _, hb⟩ := bind_ok_inv hb
    obtain ⟨_, _, hb⟩ := bind_ok_inv hb
    split at hb
    · cases ok_inj hb
    · obtain ⟨o, ho, hb⟩ := bind_ok_inv hb
      cases o with
      | none => exact hfull win ho rfl
      | some _ => cases ok_inj hb

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem plan_row_retry_source (row after : conn.Conn Bf Rn) (key : Array U8 32#usize)
    (built result : output.Built) (now : U64)
    (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (PLAN_AGAIN, after, result)) :
    ∃ selected,
      ((selected = row ∧ user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false) ∨ ∃ start sendCold,
        (row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) ∧
        selected = { row with
          incarnation.send := { row.incarnation.send with
            iss := start, una := start, next := start, max := start, wl2 := start },
          incarnation.congestion := { row.incarnation.congestion with recover := start },
          incarnation.isn := .Seated, incarnation.send_cold := sendCold,
          incarnation.isn_chosen_at := now }) ∧
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst selected now = ok (true, after) ∧
      ∃ plan : output.Plan, ∃ idle rto : U64,
        output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst selected = ok (.Segment plan) ∧
        plan.text > 0#u64 ∧ seq.sub0 now selected.incarnation.last_send = ok idle ∧
        conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst selected = ok rto ∧ rto < idle := by
  have zero : (0#u8 : U8) ≠ PLAN_AGAIN := by rewrite [PLAN_AGAIN_eq]; decide
  have one : (1#u8 : U8) ≠ PLAN_AGAIN := by rewrite [PLAN_AGAIN_eq]; decide
  simp only [TcpEffect.plan_row_eq] at run
  obtain ⟨seat, unsent, run⟩ := bind_ok_inv run
  obtain ⟨selected, selection, run⟩ := bind_ok_inv run
  have selectedFrame : (selected = row ∧ user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false) ∨
      ∃ start sendCold,
      (row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived) ∧
      selected = { row with
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := .Seated, incarnation.send_cold := sendCold,
          incarnation.isn_chosen_at := now } := by
    cases seat with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at selection
      exact Or.inl ⟨(ok_inj selection).symm, unsent⟩
    | true =>
      simp only [↓reduceIte] at selection
      rw [TcpLayerTopTimersEmitRow.syn_unsent_spec] at unsent
      have state : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived := by
        classical
        exact (of_decide_eq_true (ok_inj unsent)).2.1
      obtain ⟨_, start, seated, seatedRun, _, _, _, _, _, seatedEq⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec _ _ _ _ row key now
      obtain rfl := ok_inj (seatedRun.symm.trans selection)
      exact Or.inr ⟨start, _, state, seatedEq⟩
  obtain ⟨plan, planned, run⟩ := bind_ok_inv run
  cases plan with
  | Nothing => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
  | Held =>
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    exact (zero (Prod.mk.inj (ok_inj run)).1).elim
  | Segment plan =>
    dsimp only at run
    by_cases hasText : plan.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at run
    case' pos =>
      rw [ite_eq_left hasText] at run
      obtain ⟨idle, idleRun, run⟩ := bind_ok_inv run
      obtain ⟨rto, rtoRun, run⟩ := bind_ok_inv run
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at run
      case' pos =>
        rw [ite_eq_left idleDue] at run
        obtain ⟨⟨again, restarted⟩, restart, run⟩ := bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at run
        case' pos =>
          rw [ite_eq_left retry] at run
          have same := (Prod.mk.inj (Prod.mk.inj (ok_inj run)).2).1
          exact ⟨selected, selectedFrame, by rwa [retry, same] at restart,
            plan, idle, rto, planned, hasText, idleRun, rtoRun, idleDue⟩
    all_goals
      split at run
      · simp only [lift, bind_ok] at run
        split at run
        · obtain ⟨⟨allow, _⟩, _, run⟩ := bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          cases allow with
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨_, _, run⟩ := bind_ok_inv run
            obtain ⟨out, _, run⟩ := bind_ok_inv run
            cases out with
            | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
            | some _ => exact (one (Prod.mk.inj (ok_inj run)).1).elim
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨_, _, run⟩ := bind_ok_inv run
            obtain ⟨_, _, run⟩ := bind_ok_inv run
            obtain ⟨ack, _, run⟩ := bind_ok_inv run
            cases ack with
            | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
            | some _ =>
              obtain ⟨_, _, run⟩ := bind_ok_inv run
              obtain ⟨out, _, run⟩ := bind_ok_inv run
              cases out with
              | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
              | some _ => exact (one (Prod.mk.inj (ok_inj run)).1).elim
        · obtain ⟨_, _, run⟩ := bind_ok_inv run
          obtain ⟨out, _, run⟩ := bind_ok_inv run
          cases out with
          | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
          | some _ => exact (one (Prod.mk.inj (ok_inj run)).1).elim
      · obtain ⟨_, _, run⟩ := bind_ok_inv run
        obtain ⟨out, _, run⟩ := bind_ok_inv run
        cases out with
        | none => exact (zero (Prod.mk.inj (ok_inj run)).1).elim
        | some _ => exact (one (Prod.mk.inj (ok_inj run)).1).elim

theorem plan_row_retry_facts (eff now : U64) (row after : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built result : output.Built)
    (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (PLAN_AGAIN, after, result)) :
    ∃ limit, congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
      after.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      after.incarnation.congestion.ssthresh = row.incarnation.congestion.ssthresh ∧
      after.incarnation.congestion.cwnd.val = limit.val ∧
      after.incarnation.congestion.cwnd.val < row.incarnation.congestion.cwnd.val ∧
      (TickedQuiet mem eff row → TickedQuiet mem eff after) := by
  obtain ⟨selected, seated, retry, _⟩ := plan_row_retry_source mem row after key built result now run
  obtain ⟨cwnd, cc, limit, frame, window, cap, reduced⟩ := idle_retry_frame mem selected after now retry
  rcases seated with ⟨rfl, -⟩ | ⟨start, sendCold, synState, rfl⟩
  · rw [frame]
    exact ⟨limit, window, rfl, rfl, cap, reduced, fun quiet => quiet⟩
  · rw [frame]
    refine ⟨limit, window, rfl, rfl, cap, reduced, ?_⟩
    intro quiet
    obtain ⟨ack, wake, rto, mss, reset, wakeEq⟩ := quiet
    refine ⟨ack, ?_, rto, mss, reset, wakeEq⟩
    intro beforeFar
    obtain ⟨retrans, ack', tw, idle, persist | due⟩ := wake beforeFar
    · exact ⟨retrans, ack', tw, idle, Or.inl persist⟩
    · exfalso
      have live := due.2.2.1
      rcases synState with ss | sr
      · rw [ss] at live
        rcases live with state | state | state | state | state | state <;> cases state
      · rw [sr] at live
        rcases live with state | state | state | state | state | state <;> cases state

theorem plan_row_readback (row row3 : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built built' : output.Built) (now : U64) (res : U8)
    (hplan : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (res, row3, built')) :
    PlanRowRetains mem row3 row res := by
  simp only [TcpEffect.plan_row_eq] at hplan
  obtain ⟨bsyn, hbsyn, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row_p, hrow_p, hplan⟩ := bind_ok_inv hplan
  have hcmp : PlanRowRetains mem row_p row res := by
    split at hrow_p
    · obtain ⟨_, _, seated, seatedRun, _, _, _, _, _, seatedEq⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec _ _ _ _ row key now
      obtain rfl := ok_inj (seatedRun.symm.trans hrow_p)
      rw [seatedEq]
      refine ⟨rfl, rfl, fun _ unsent => ?_⟩
      cases ok_inj (hbsyn.symm.trans unsent)
      contradiction
    · obtain rfl := ok_inj hrow_p
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨p, _, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Segment plan =>
    dsimp only at hplan
    by_cases hasText : plan.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hplan
      let planned := row_p
      have unchanged : planned = row_p := rfl
      rw [← unchanged] at hplan
      have hcmpPlanned : PlanRowRetains mem planned row res := hcmp
    case' pos =>
      rw [ite_eq_left hasText] at hplan
      obtain ⟨idle, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨rto, _, hplan⟩ := bind_ok_inv hplan
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at hplan
        let planned := row_p
        have unchanged : planned = row_p := rfl
        rw [← unchanged] at hplan
        have hcmpPlanned : PlanRowRetains mem planned row res := hcmp
      case' pos =>
        rw [ite_eq_left idleDue] at hplan
        obtain ⟨⟨again, planned⟩, restart, hplan⟩ := bind_ok_inv hplan
        simp only [uncurry_apply_pair] at hplan
        obtain ⟨cwnd, cc, frame, bounded, lowered, _⟩ :=
          idle_plan_frame mem row_p planned now again restart
        have hcmpPlanned : PlanRowRetains mem planned row res := by
          rw [frame]
          refine ⟨hcmp.1, hcmp.2.1, fun noRepeat unsent => ?_⟩
          by_cases retry : again = true
          · rw [ite_eq_left retry] at hplan
            exact (noRepeat (Prod.mk.inj (ok_inj hplan)).1.symm).elim
          · have noDecrease : ¬ cwnd.val < row_p.incarnation.congestion.cwnd.val := by
              intro decreased
              exact retry (lowered.trans (decide_eq_true decreased))
            have retained : cwnd = row_p.incarnation.congestion.cwnd :=
              UScalar.eq_of_val_eq (by omega)
            rw [retained]
            exact hcmp.2.2 noRepeat unsent
        by_cases retry : again = true
        case' neg => rw [ite_eq_right retry] at hplan
        case' pos =>
          rw [ite_eq_left retry] at hplan
          obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
          exact hcmpPlanned
    all_goals
      split at hplan
      · simp only [lift, bind_ok] at hplan
        split at hplan
        · obtain ⟨⟨allow, row2⟩, hcr, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
          have checked : PlanRowRetains mem row2 row res := by
            obtain ⟨check, actual, call, refused, allowed⟩ :=
              TcpLayerRetransAllowed.retransmission_allowed_spec _ _ _ _ planned plan.flags now
            have ⟨sameAllow, sameRow⟩ := Prod.mk.inj (ok_inj (call.symm.trans hcr))
            rw [sameAllow, sameRow] at refused allowed
            cases allow with
            | false =>
              rw [(refused rfl).2]
              exact hcmpPlanned
            | true => rwa [(allowed rfl).1]
          cases allow with
          | true =>
            simp only [↓reduceIte] at hplan
            obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
            cases o with
            | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact checked
            | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact checked
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hplan
            obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨ack, _, hplan⟩ := bind_ok_inv hplan
            cases ack with
            | none =>
              obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact checked
            | some ack =>
              obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
              obtain ⟨out, _, hplan⟩ := bind_ok_inv hplan
              cases out with
              | none =>
                obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact checked
              | some built =>
                simp only [lift, bind_ok] at hplan
                obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
                exact checked
        · obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
          obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
          cases o with
          | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
          | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
      · obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
        obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
        cases o with
        | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
        | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmpPlanned
  | Held =>
    obtain ⟨row_h, hhold, hplan⟩ := bind_ok_inv hplan
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
    unfold output.Conn.hold at hhold
    obtain ⟨s_ap, hap, hhold⟩ := bind_ok_inv hhold
    obtain ⟨⟨_, _⟩, _, hhold⟩ := bind_ok_inv hhold; simp only [uncurry_apply_pair] at hhold
    obtain ⟨_, _, hhold⟩ := bind_ok_inv hhold
    obtain ⟨_, _, hhold⟩ := bind_ok_inv hhold
    obtain ⟨_, _, hhold⟩ := bind_ok_inv hhold
    obtain rfl := ok_inj hhold
    have held : PlanRowRetains mem s_ap row res := by
      unfold output.Conn.arm_persist at hap
      split at hap
      · obtain rfl := ok_inj hap; exact hcmp
      · obtain ⟨_, _, hap⟩ := bind_ok_inv hap
        split at hap
        · obtain rfl := ok_inj hap; exact hcmp
        · obtain ⟨_, _, hap⟩ := bind_ok_inv hap
          split at hap
          · obtain rfl := ok_inj hap; exact hcmp
          · split at hap
            · obtain ⟨_, _, hap⟩ := bind_ok_inv hap; simp only [lift, bind_ok] at hap
              obtain rfl := ok_inj hap; exact hcmp
            · obtain rfl := ok_inj hap; exact hcmp
    exact held
  | Nothing => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); exact hcmp

private theorem plan_row_deferred_eq (row row3 : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built built' : output.Built) (now : U64) (res : U8)
    (hplan : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (res, row3, built')) :
    row3.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val =
      row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val :=
  congrArg (fun mask : U8 => mask.val &&& conn.COLD_DEFERRED.val)
    (plan_row_readback mem row row3 key built built' now res hplan).2.1

/-- `offerTail` returning `none` (nothing owed on the host, room for it) keeps
`COLD_DEFERRED` on the row it planned. -/
theorem offerTail_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row' : conn.Conn Bf Rn)
    (back0 : Option (conn.Conn Bf Rn) → Rw)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back0))
    (hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row'))
    (hdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back0 = ok (none, s1)) :
    (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  unfold offerTail at h
  split at h
  · obtain ⟨⟨r_rst, b1_rst⟩, hrst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrst_eq : r_rst = row.reset ∧ b1_rst = (match row.reset with | .None => true | .Owed .. => false) := by
      cases hr : row.reset <;> rw [hr] at hrst <;>
        exact ⟨(Prod.mk.inj (ok_inj hrst)).1.symm, (Prod.mk.inj (ok_inj hrst)).2.symm⟩
    cases b1_rst with
    | false =>
      exfalso
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [TcpEffect.Tcp.offer_reset_eq] at h
      obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
      have hpos : 0 < sl.length := hcap sl hsl
      have hnot_ge : ¬ (s.owed_len >= Slice.len sl) := by
        rw [howed]; intro hge
        have : (Slice.len sl).val ≤ (0#usize).val := hge
        rw [Slice.len_val] at this; have : (0#usize).val = 0 := rfl; omega
      simp only [hnot_ge, ↓reduceIte] at h
      obtain ⟨⟨_, s_st⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hst_rows : s_st.rows = back0 (some { row with reset := r_rst }) := by
        rw [TcpLayerStepClock.step_clock_clockAt] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst)
        unfold stepped; split <;> rfl
      obtain ⟨o_r, _, hrow_r, hmut_r⟩ := hRows.1 s_st.rows at_
      rw [hmut_r, bind_ok] at h; simp only [uncurry_apply_pair] at h
      have hor_eq : o_r = some { row with reset := r_rst } := by
        obtain ⟨_, hread_r⟩ := hRows.2.1 s.rows at_ row back0 hmut { row with reset := r_rst }
        rw [hst_rows, hread_r at_] at hrow_r; simp at hrow_r; exact hrow_r.symm
      rw [hor_eq] at h
      cases hr : row.reset with
      | None => rw [hr] at hrst_eq; cases hrst_eq.2
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        have hr_r : r_rst = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e := hrst_eq.1.trans hr
        simp only [hr_r] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o1, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases (Prod.mk.inj (ok_inj h)).1
        · cases (Prod.mk.inj (ok_inj h)).1
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, eff⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨res, row3, b5⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have source : ({ row with reset := r_rst } : conn.Conn Bf Rn) = row := by rw [hrst_eq.1]
      rw [source] at hplan
      have firstMask := plan_row_deferred_eq mem row row3 s.key s.built b5 eff res hplan
      obtain ⟨⟨finalBuilt, row4, flags⟩, replanned, h⟩ := bind_ok_inv h
      change (if res = PLAN_AGAIN then do
        let (code, next, built) ←
          plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s.key b5 eff
        ok (built, next, code)
      else ok (b5, row3, res)) = ok (finalBuilt, row4, flags) at replanned
      simp only [uncurry_apply_pair] at h
      have finalMask : row4.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val =
          row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val := by
        split at replanned
        · obtain ⟨⟨_, _, _⟩, second, replanned⟩ := bind_ok_inv replanned
          simp only [uncurry_apply_pair] at replanned
          have ⟨builtEq, pairEq⟩ := Prod.mk.inj (ok_inj replanned)
          have ⟨rowEq, flagsEq⟩ := Prod.mk.inj pairEq
          rw [builtEq, rowEq, flagsEq] at second
          exact (plan_row_deferred_eq mem row3 row4 s.key b5 finalBuilt eff flags second).trans firstMask
        · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj replanned)
          exact firstMask
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨_, hread4⟩ := hRows.2.1 s.rows at_ row back0 hmut row4
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row4)) at_ = _ at hrow'
        rw [hread4 at_] at hrow'; simp at hrow'; subst hrow'
        rw [finalMask]; exact hdef
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨_, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut row
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = ok (some row') at hrow'
    rw [hread1 at_] at hrow'; simp at hrow'; subst hrow'; exact hdef

/-- `Tcp.offer_after_tick` on a deferred row leaves the row as it was, so its plan step is
`offerTail` on that row and keeps `COLD_DEFERRED`. -/
theorem offer_after_tick_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row row' : conn.Conn Bf Rn)
    (howed : s0.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s0.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row))
    (hrow' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row'))
    (hdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  obtain ⟨o, back, read, opened⟩ := hRows.1 s0.rows at_
  rw [hrow] at read
  obtain rfl := ok_inj read
  obtain ⟨_, rowRead⟩ := hRows.2.1 s0.rows at_ row back opened row
  obtain ⟨o', back', read', opened'⟩ := hRows.1 (back (some row)) at_
  rw [rowRead at_] at read'
  simp at read'
  subst o'
  rw [TcpLayerTopTimersProgress.offer_after_tick_of_deferred_row mem opened hdef opened'] at h
  exact offerTail_none_preserves_deferred mem hRows
    { s0 with rows := back (some row), clock := eff } s1 at_ now row row' back'
    howed hcap opened' hrow' hdef h

end QuietHost
end TcpLayerTopTimersQuiet
