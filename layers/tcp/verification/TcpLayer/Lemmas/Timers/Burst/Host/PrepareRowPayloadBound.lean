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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.RefusedPreparedRow
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanTextAtMax
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress
open TcpLayerTopTimersWake (far_val)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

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
  have hst_eq : st_on = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
    cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst <;> exact (Prod.mk.inj (ok_inj hst)).2.symm
  simp only [lift, bind_ok, hnosyn, bne_self_eq_false, Bool.false_and, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨opts1, hopts1, h⟩ := bind_ok_inv h
  have hnoearly_f : (c.early.len > 0#usize) = false := by rw [hnoearly]; decide
  simp only [lift, bind_ok, hnosyn, bne_self_eq_false, hnoearly_f, Bool.and_false,
    decide_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain rfl := ok_inj h
  cases hs : c.incarnation.agreed.stamps
  · rw [hs] at hst_eq; subst st_on
    simp only [Bool.false_eq_true, ↓reduceIte] at hopts1
    obtain rfl := ok_inj hopts1
    rw [hopts0_eq]
    simp [TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR, TcpSegmentRfc.wsR,
      TcpSegmentRfc.tsR, TcpSegmentRfc.spR, TcpSegmentRfc.sackR]
  · rw [hs] at hst_eq; subst st_on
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
    b.header.val + (UScalar.cast UScalarTy.Usize b.plan.text).val ≤ c.incarnation.tx_max_len.val ∧
    c.incarnation.tx_max_len.val ≤ 65535 ∧
    (output.Conn.needs_full_header iR iM eR eM c pl = ok false →
      b.header.val = (match c.incarnation.agreed.stamps with | .On => 32 | .Off => 20)) ∧
    (output.Conn.needs_full_header iR iM eR eM c pl = ok true →
      ∃ o, output.Conn.outgoing iR iM eR eM c pl b.window = ok o ∧
        TcpSegmentRfc.HlOut c.incarnation.ends.network o 0 (UScalar.cast UScalarTy.Usize pl.text).val (some b.header)) := by
  have hplan := TcpLayerSegmentOut.build_facts iR iM eR eM c pl b hb
  obtain ⟨hml_val, hml_lo, hml_hi⟩ := max_segment_len_val c.incarnation.ends.network c.incarnation.tx_max_len htx.2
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
        (TcpSegmentRfc.header_len_spec c.incarnation.ends.network outg 0#usize (UScalar.cast UScalarTy.Usize pl.text))
      rw [hr_hl] at ho_hl
      obtain rfl := ok_inj ho_hl
      have hhl : TcpSegmentRfc.HlOut c.incarnation.ends.network outg 0 (UScalar.cast UScalarTy.Usize pl.text).val (some hl) := hsp
      refine ⟨rfl, ?_, hml_hi, ?_, fun _ => ⟨outg, houtg, hhl⟩⟩
      · rw [hml_val]; exact hhl.2.2.2
      · intro hf; rw [hnf] at hf; cases ok_inj hf
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    have hnf_vals : (pl.flags &&& arrive.SYN) = 0#u8 ∧ (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
      unfold output.Conn.needs_full_header at hnf
      simp only [lift, bind_ok] at hnf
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
    obtain ⟨⟨st_s, b1⟩, hst_s, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
    have hst_eq : st_s = c.incarnation.agreed.stamps ∧
        b1 = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst_s <;>
        exact ⟨(Prod.mk.inj (ok_inj hst_s)).1.symm, (Prod.mk.inj (ok_inj hst_s)).2.symm⟩
    obtain ⟨rfl, rfl⟩ := hst_eq
    obtain ⟨hdr, hhdr, hb⟩ := bind_ok_inv hb
    have hhdr_v : hdr.val = (match c.incarnation.agreed.stamps with | .On => 32 | .Off => 20) := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hhdr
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
      dsimp only; cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hhdr_v <;> omega
    · obtain ⟨o_hl, ho_hl, hb⟩ := bind_ok_inv hb
      cases o_hl with
      | none => cases ok_inj hb
      | some hl =>
        obtain rfl := Option.some.inj (ok_inj hb)
        unfold output.Conn.full_header_len at ho_hl
        obtain ⟨outg, houtg, ho_hl⟩ := bind_ok_inv ho_hl
        obtain ⟨r_hl, hr_hl, hsp⟩ := ok_of_spec
          (TcpSegmentRfc.header_len_spec c.incarnation.ends.network outg 0#usize (UScalar.cast UScalarTy.Usize pl.text))
        rw [hr_hl] at ho_hl
        obtain rfl := ok_inj ho_hl
        have hhl : TcpSegmentRfc.HlOut c.incarnation.ends.network outg 0 (UScalar.cast UScalarTy.Usize pl.text).val (some hl) := hsp
        have hopts_len : (TcpSegmentRfc.optBytesR outg.options).length =
            (match c.incarnation.agreed.stamps with | .On => 10 | .Off => 0) := by
          unfold output.Conn.outgoing at houtg
          simp only [lift, bind_ok] at houtg
          obtain ⟨⟨s1, _⟩, hs1, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          have hs1_eq : s1 = c := by
            split at hs1
            · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1; exact (Prod.mk.inj (ok_inj hs1)).1.symm
            · exact (Prod.mk.inj (ok_inj hs1)).1.symm
          rw [hs1_eq] at houtg
          obtain ⟨⟨e_a, _⟩, hea, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          have hea_eq : e_a = c.incarnation.agreed.ecn := by
            cases he : c.incarnation.agreed.ecn <;> rw [he] at hea <;> exact (Prod.mk.inj (ok_inj hea)).1.symm
          obtain ⟨⟨e_e, _⟩, hee, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          have hee_eq : e_e = c.ecn.enabled := by
            cases he : c.ecn.enabled <;> rw [he] at hee <;> exact (Prod.mk.inj (ok_inj hee)).1.symm
          obtain ⟨⟨snd_s, _⟩, hsnd, houtg⟩ := bind_ok_inv houtg; simp only [uncurry_apply_pair] at houtg
          have hsnd_eq : snd_s = c.incarnation.send := by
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
          have hc_id : ({ c with incarnation.agreed.ecn := e_a, incarnation.send := snd_s, incarnation.ecn.enabled := e_e } : conn.Conn B E) = c := by
            rw [hea_eq, hee_eq, hsnd_eq]
          rw [hc_id] at hopts
          exact options_when_no_syn_no_early iR iM eR eM c pl.flags _ opts hnf_vals.1 hnoearly hopts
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
        (TcpSegmentRfc.begin_spec c.incarnation.ends.network outg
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
    have hst_eq : st_s = c.incarnation.agreed.stamps ∧
        b1 = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hst_s <;>
        exact ⟨(Prod.mk.inj (ok_inj hst_s)).1.symm, (Prod.mk.inj (ok_inj hst_s)).2.symm⟩
    obtain ⟨rfl, rfl⟩ := hst_eq
    obtain ⟨ts, hts, hwr⟩ := bind_ok_inv hwr
    have hts_some : ts.isSome = (match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
      cases hs : c.incarnation.agreed.stamps <;> rw [hs] at hts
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

private theorem plan_row_ready_or_retry {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (key : Std.Array U8 32#usize)
    (row row3 : conn.Conn B E) (built b5 : output.Built) (res : U8)
    (hwf : BurstRowWf lwE clk row)
    (hplan : plan_row iR iM eR eM row key built now = ok (res, row3, b5)) :
    (res = PLAN_AGAIN → BurstRowWf lwE clk row3) ∧
      (res = 1#u8 → ∀ len, output.Built.length b5 = ok len →
        PreparedRowReady iR iM eR eM row3 b5 len) := by
  have zeroNotAgain : (0#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  have oneNotAgain : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  have no_output (code : res = 0#u8) :
      (res = PLAN_AGAIN → BurstRowWf lwE clk row3) ∧
        (res = 1#u8 → ∀ len, output.Built.length b5 = ok len →
          PreparedRowReady iR iM eR eM row3 b5 len) :=
    ⟨fun again => (zeroNotAgain (code.symm.trans again)).elim,
      fun one => ((by decide : (0#u8 : U8) ≠ 1#u8) (code.symm.trans one)).elim⟩
  have built_output (code : res = 1#u8)
      (ready : ∀ len, output.Built.length b5 = ok len → PreparedRowReady iR iM eR eM row3 b5 len) :
      (res = PLAN_AGAIN → BurstRowWf lwE clk row3) ∧
        (res = 1#u8 → ∀ len, output.Built.length b5 = ok len →
          PreparedRowReady iR iM eR eM row3 b5 len) :=
    ⟨fun again => (oneNotAgain (code.symm.trans again)).elim, fun _ => ready⟩
  unfold plan_row at hplan
  obtain ⟨bsyn, hbsyn, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row1, hrow1, hplan⟩ := bind_ok_inv hplan
  have hseat1 : SynSeated row1 := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1
      intro hd
      rw [TcpLayerTopTimersEmitRow.syn_unsent_spec] at hbsyn
      have hno := ok_inj hbsyn
      simp only [decide_eq_false_iff_not] at hno
      exact hno hd
    | true =>
      simp only [↓reduceIte] at hrow1
      obtain ⟨_, _, seated, seat, _, _, _, _, _, fields⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec iR iM eR eM row key now
      rw [seat] at hrow1
      have hseated : row1.incarnation.isn = conn.Isn.Seated := by
        rw [← ok_inj hrow1, fields]
      intro hd
      rw [hseated] at hd
      cases hd.1
  have hwf1 : BurstRowWf lwE clk row1 := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow1
      obtain rfl := ok_inj hrow1; exact hwf
    | true =>
      simp only [↓reduceIte] at hrow1
      have hsyn_st : (row.state = .SynSent ∨ row.state = .SynReceived) ∧ row.send.max = row.send.iss := by
        unfold user.Conn.syn_unsent at hbsyn
        cases seated : row.incarnation.isn with
        | Seated => simp [seated] at hbsyn
        | Due =>
          simp only [seated, bind_ok, ↓reduceIte] at hbsyn
          cases state : row.incarnation.state <;>
            simp only [state, bind_ok, Bool.false_eq_true, ↓reduceIte] at hbsyn ⊢
          · exact absurd (ok_inj hbsyn) (by decide)
          · exact absurd (ok_inj hbsyn) (by decide)
          · exact ⟨Or.inl trivial, by simpa using ok_inj hbsyn⟩
          · exact ⟨Or.inr trivial, by simpa using ok_inj hbsyn⟩
          all_goals exact absurd (ok_inj hbsyn) (by decide)
      have hft : HasFourTuple row.state := by rcases hsyn_st.1 with h1 | h1 <;> rw [h1] <;> trivial
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, _⟩ := hwf.ft hft
      obtain ⟨_, start, seated, seat, _, _, hlim, _, _, fields⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec iR iM eR eM row key now
      rw [seat] at hrow1
      have hstart_lt : start.val < seq.LIMIT.val := by omega
      have hr_seat_eq : ∃ urg : U64, row1 = { row with
            incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start },
            incarnation.congestion := { row.incarnation.congestion with recover := start },
            incarnation.isn := conn.Isn.Seated,
            incarnation.send_cold.urgent := urg,
            incarnation.isn_chosen_at := now } := by
        rw [← ok_inj hrow1, fields]
        split <;> exact ⟨_, rfl⟩
      obtain ⟨urg, rfl⟩ := hr_seat_eq
      have hnot_lt_old : ¬ row.send.una.val < row.send.max.val := by
        have hmx : row.send.max.val = row.send.iss.val := congrArg UScalar.val hsyn_st.2
        omega
      have hiss_eq : row.send.una = row.send.iss :=
        UScalar.eq_of_val_eq (by have hmx := congrArg UScalar.val hsyn_st.2; omega)
      have hnot_lt_iu : ¬ row.send.iss.val < row.send.una.val := by
        rw [hiss_eq]; exact lt_irrefl _
      have hka_eq : kaDeadline ({ row with incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start }, incarnation.congestion := { row.incarnation.congestion with recover := start }, incarnation.isn := conn.Isn.Seated, incarnation.send_cold.urgent := urg, incarnation.isn_chosen_at := now } : conn.Conn B E) =
          kaDeadline row := by
        unfold kaDeadline; rcases hsyn_st.1 with h1 | h1 <;> simp [h1]
      have hut_eq : utDeadline ({ row with incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start }, incarnation.congestion := { row.incarnation.congestion with recover := start }, incarnation.isn := conn.Isn.Seated, incarnation.send_cold.urgent := urg, incarnation.isn_chosen_at := now } : conn.Conn B E) =
          utDeadline row := by
        unfold utDeadline
        by_cases hms : row.user_timeout_ms = seq.FAR
        · simp [hms]
        · simp only [hms, ↓reduceIte]
          rcases hsyn_st.1 with h1 | h1 <;> simp [h1, hnot_lt_old, hnot_lt_iu]
      have hka_ex : keepAliveDeadline ({ row with incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start }, incarnation.congestion := { row.incarnation.congestion with recover := start }, incarnation.isn := conn.Isn.Seated, incarnation.send_cold.urgent := urg, incarnation.isn_chosen_at := now } : conn.Conn B E) =
          keepAliveDeadline row := by
        unfold keepAliveDeadline; rcases hsyn_st.1 with h1 | h1 <;> simp [h1]
      have hut_ex : userTimeoutDeadline ({ row with incarnation.send := { row.incarnation.send with iss := start, una := start, next := start, max := start, wl2 := start }, incarnation.congestion := { row.incarnation.congestion with recover := start }, incarnation.isn := conn.Isn.Seated, incarnation.send_cold.urgent := urg, incarnation.isn_chosen_at := now } : conn.Conn B E) =
          userTimeoutDeadline row := by
        unfold userTimeoutDeadline
        simp only [conn.Conn.user_timeout_ms, conn.Conn.send, conn.Conn.state, conn.Conn.keep_alive_ms,
          conn.Conn.probe_answered, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt,
          conn.Conn.probes_unanswered, conn.Conn.outstanding_since]
        by_cases hms : row.settings.user_timeout_ms = seq.FAR
        · simp [hms]
        · simp only [hms, ↓reduceIte]
          change ¬ row.incarnation.send.una.val < row.incarnation.send.max.val at hnot_lt_old
          change row.incarnation.send.una = row.incarnation.send.iss at hiss_eq
          rw [hiss_eq] at hnot_lt_old
          rcases hsyn_st.1 with h1 | h1 <;>
            change row.incarnation.state = _ at h1 <;> simp [h1, hnot_lt_old, hiss_eq]
      refine ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
        hwf.reopen_tw,
        ⟨hwf.idle_exact.1, hwf.idle_exact.2.1, fun hi => by rw [hka_ex, hut_ex]; exact hwf.idle_exact.2.2 hi⟩,
        fun _ => ⟨a1, le_refl _, le_refl _, fun _ => le_refl _, le_refl _, le_refl _, hstart_lt,
          a6, a7, a8, a9, a10, ⟨a11.1, by rw [hka_eq]; exact a11.2.1, by rw [hut_eq]; exact a11.2.2.1, a11.2.2.2⟩,
          a12, fun hns _ => by
            exfalso; rcases hsyn_st.1 with h1 | h1
            · exact hns.1 h1
            · exact hns.2.1 h1⟩, hwf.now_le, hwf.rto_cap⟩
  have restartWf (cwnd : U64) (cc : conn.Cc) :
      BurstRowWf lwE clk
        { row1 with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } :=
    ⟨hwf1.ka_ms_ok, hwf1.ut_ms_ok, hwf1.idle_off_iff, hwf1.idle_off_ka,
      hwf1.closed_wake, hwf1.listen_wake, hwf1.reopen_tw, hwf1.idle_exact, hwf1.ft,
      hwf1.now_le, hwf1.rto_cap⟩
  have hbuild_ready : ∀ (r_in : conn.Conn B E) (pl : output.Plan) (i_now : U64),
      BurstRowWf lwE clk r_in →
      PlanFacts r_in pl →
      (0 < pl.text.val → ∃ source : conn.Conn B E, source.send = r_in.send ∧
        source.sacked = r_in.sacked ∧ output.Conn.plan iR iM eR eM source = ok (.Segment pl)) →
      ((∃ source : conn.Conn B E,
        ({ source with incarnation.congestion.cwnd := r_in.incarnation.congestion.cwnd, incarnation.cc := r_in.incarnation.cc } : conn.Conn B E) = r_in ∧
        source.incarnation.congestion.cwnd.val = r_in.incarnation.congestion.cwnd.val ∧
        output.Conn.plan iR iM eR eM source = ok (.Segment pl)) ∨
        (pl.text = 0#u64 ∧ pl.flags = arrive.ACK ∧
          pl.seq = r_in.incarnation.send.max ∧ r_in.incarnation.ack_owed = true)) →
      HasFourTuple r_in.state →
      (r_in.state = .TimeWait → pl.text = 0#u64 ∧
        (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8) →
      SynSeated r_in →
      (r_in.incarnation.send.next = r_in.incarnation.send.iss →
        r_in.incarnation.send.max = r_in.incarnation.send.iss → r_in.incarnation.state ≠ .TimeWait →
        pl.flags.val.testBit 1 = true) →
      (r_in.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed →
        r_in.incarnation.send.next = r_in.incarnation.send.iss → r_in.incarnation.state ≠ .TimeWait →
        pl.flags.val.testBit 1 = true) →
      TcpLayerTopTimersBurstSent.PlanStart r_in pl →
      output.Conn.build iR iM eR eM { r_in with now := i_now } pl = ok (some b5) →
      ∀ len, output.Built.length b5 = ok len →
        PreparedRowReady iR iM eR eM { r_in with now := i_now } b5 len := by
    intro r_in pl i_now hwf_in hpf origin source hft_in twQuiet seat_in unsent_in owed_in start_in ho
      len hlen
    have hlen_eq : len.val = b5.header.val + (UScalar.cast UScalarTy.Usize b5.plan.text).val := by
      unfold output.Built.length at hlen
      simp only [lift, bind_ok] at hlen
      exact add_ok b5.header _ len hlen
    obtain ⟨a1, a2, a2', _, a4, a4', a5, _, _, a8, _, _, a11, a12, _⟩ := hwf_in.ft hft_in
    have hpl_eq : b5.plan = pl :=
      (build_header_and_len iR iM eR eM { r_in with now := i_now } pl b5 a1 a12 ho).1
    have hpf' : PlanFacts { r_in with now := i_now } b5.plan := by
      rw [hpl_eq]; exact ⟨hpf.seq_ge_una_or_ka, hpf.seq_le_max, hpf.progress, hpf.ka_exact⟩
    refine ⟨hlen_eq, by rwa [hpl_eq], hpf', a1, a12, a2, a2', a4, a4', a5, a8,
      hwf_in.ka_ms_ok hft_in, hwf_in.ut_ms_ok hft_in, a11, ?_, hft_in, ?_, seat_in,
      by rw [hpl_eq]; exact unsent_in, by rw [hpl_eq]; exact start_in, ?_,
      by rw [hpl_eq]; exact owed_in⟩
    · rw [hpl_eq]
      exact origin
    · rw [hpl_eq]
      intro occupied tw
      obtain ⟨text, control⟩ := twQuiet tw
      rcases occupied with positive | flags
      · rw [text] at positive
        exact Nat.lt_irrefl 0 positive
      · exact flags control
    · rw [hpl_eq]
      rcases source with ⟨src, srcEq, srcCwnd, srcPlan⟩ | ack
      · refine Or.inl ⟨src, ?_, srcCwnd, srcPlan⟩
        exact congrArg (fun r : conn.Conn B E => ({ r with now := i_now } : conn.Conn B E)) srcEq
      · exact Or.inr ack
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
    exact no_output rfl
  | Nothing =>
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
    exact no_output rfl
  | Segment pl =>
    dsimp only at hplan
    have hft1 : HasFourTuple row1.state := by
      by_contra hn
      have hcl_or_li : row1.state = .Closed ∨ row1.state = .Listen := by
        cases hs : row1.state <;> simp [HasFourTuple, hs] at hn ⊢
      unfold output.Conn.plan at hp
      rcases hcl_or_li with h1 | h1 <;>
        change row1.incarnation.state = _ at h1 <;> simp only [h1] at hp <;>
        obtain ⟨o0, ho0, hp⟩ := bind_ok_inv hp <;>
        unfold output.Conn.plan_ack at ho0 <;> simp [h1] at ho0 <;> subst ho0 <;>
        unfold output.segment_or_nothing at hp <;> cases ok_inj hp
    obtain ⟨_, a2, a2', a3, a4, a4', _, _, _, _, _, _, _, _, a13⟩ := hwf1.ft hft1
    have twAck (tw : row1.state = .TimeWait) :
        output.Conn.plan_ack iR iM eR eM row1 = ok (some pl) := by
      have ack := hp
      unfold output.Conn.plan at ack
      change row1.incarnation.state = .TimeWait at tw
      simp only [tw] at ack
      obtain ⟨o0, observed, result⟩ := bind_ok_inv ack
      unfold output.segment_or_nothing at result
      cases o0 with
      | none => cases ok_inj result
      | some planned =>
        obtain rfl := output.Planned.Segment.inj (ok_inj result)
        exact observed
    have twQuiet (tw : row1.state = .TimeWait) : pl.text = 0#u64 ∧
        (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 :=
      plan_ack_quiet iR iM eR eM row1 pl (twAck tw)
    have hpf1 : PlanFacts row1 pl := by
      by_cases timeWait : row1.incarnation.state = .TimeWait
      · exact (plan_ack_facts iR iM eR eM row1 pl a2 a4' a2' a4 (twAck timeWait)).1
      · exact plan_gives_facts iR iM eR eM row1 pl (fun _ => a2) (fun _ => a2') (fun _ hns => a3 hns)
          (fun _ => a4) (fun _ => a4') (fun _ hns hl => a13 ⟨hns.1, hns.2, timeWait⟩ hl) hp
    have hstart1 : TcpLayerTopTimersBurstSent.PlanStart row1 pl := by
      by_cases timeWait : row1.incarnation.state = .TimeWait
      · exact TcpLayerTopTimersBurstSent.planStart_of_quiet (twQuiet timeWait).1 (twQuiet timeWait).2
      · exact TcpLayerTopTimersBurstSent.planStart_of_cursor
          (plan_gives_cursor iR iM eR eM row1 pl (fun _ => a2) (fun _ => a2') (fun _ hns => a3 hns)
            (fun _ => a4) (fun _ => a4') (fun _ hns hl => a13 ⟨hns.1, hns.2, timeWait⟩ hl) hp)
    by_cases hasText : pl.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hplan
      let planned := row1
      have eq : planned = row1 := rfl
      rw [← eq] at hplan
      have plannedFrame : ∃ cwnd cc, planned =
          { row1 with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
          cwnd.val ≤ row1.incarnation.congestion.cwnd.val :=
        ⟨row1.congestion.cwnd, row1.incarnation.cc, rfl, Nat.le_refl _⟩
      have cwndEq : row1.incarnation.congestion.cwnd.val = planned.incarnation.congestion.cwnd.val :=
        rfl
    case' pos =>
      rw [ite_eq_left hasText] at hplan
      obtain ⟨idle, -, hplan⟩ := bind_ok_inv hplan
      obtain ⟨rto, -, hplan⟩ := bind_ok_inv hplan
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at hplan
        let planned := row1
        have eq : planned = row1 := rfl
        rw [← eq] at hplan
        have plannedFrame : ∃ cwnd cc, planned =
            { row1 with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
            cwnd.val ≤ row1.incarnation.congestion.cwnd.val :=
          ⟨row1.congestion.cwnd, row1.incarnation.cc, rfl, Nat.le_refl _⟩
        have cwndEq : row1.incarnation.congestion.cwnd.val = planned.incarnation.congestion.cwnd.val :=
          rfl
      case' pos =>
        rw [ite_eq_left idleDue] at hplan
        obtain ⟨⟨again, planned⟩, restartRun, hplan⟩ := bind_ok_inv hplan
        simp only [uncurry_apply_pair] at hplan
        have againLe : again = false →
            row1.incarnation.congestion.cwnd.val ≤ planned.incarnation.congestion.cwnd.val := by
          intro notAgain
          have run := restartRun
          unfold output.Conn.restart_after_idle at run
          obtain ⟨_, -, run⟩ := bind_ok_inv run
          obtain ⟨_, -, run⟩ := bind_ok_inv run
          obtain ⟨⟨cong, cc⟩, -, run⟩ := bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨ha, hp⟩ := Prod.mk.inj (ok_inj run)
          rw [← hp]
          rw [notAgain] at ha
          change row1.incarnation.congestion.cwnd.val ≤ cong.cwnd.val
          simp only [decide_eq_false_iff_not, UScalar.lt_equiv, not_lt] at ha
          exact ha
        have plannedFrame : ∃ cwnd cc, planned =
            { row1 with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
            cwnd.val ≤ row1.incarnation.congestion.cwnd.val := by
          unfold output.Conn.restart_after_idle at restartRun
          obtain ⟨_, -, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨_, -, restartRun⟩ := bind_ok_inv restartRun
          obtain ⟨⟨cong, cc⟩, update, restartRun⟩ := bind_ok_inv restartRun
          simp only [uncurry_apply_pair] at restartRun
          have stateEq := (Prod.mk.inj (ok_inj restartRun)).2.symm
          have changed : ∃ cwnd, cong = { row1.congestion with cwnd := cwnd } ∧
              cwnd.val ≤ row1.incarnation.congestion.cwnd.val := by
            cases algorithm : row1.settings.algorithm <;> rw [algorithm] at update
            · obtain ⟨result, run, write⟩ := bind_ok_inv update
              rw [← (Prod.mk.inj (ok_inj write)).1]
              unfold congestion.idle_restart at run
              split at run
              · obtain ⟨_, -, run⟩ := bind_ok_inv run
                obtain ⟨cwnd, minRun, run⟩ := bind_ok_inv run
                exact ⟨cwnd, (ok_inj run).symm,
                  (TcpLayerScoreboard.min64_val minRun).trans_le (Nat.min_le_right _ _)⟩
              · exact ⟨_, (ok_inj run).symm, Nat.le_refl _⟩
            · obtain ⟨⟨result, cubic⟩, run, write⟩ := bind_ok_inv update
              simp only [uncurry_apply_pair] at write
              rw [← (Prod.mk.inj (ok_inj write)).1]
              unfold congestion.cubic_idle_restart at run
              split at run
              · obtain ⟨_, -, run⟩ := bind_ok_inv run
                obtain ⟨cwnd, minRun, run⟩ := bind_ok_inv run
                exact ⟨cwnd, (Prod.mk.inj (ok_inj run)).1.symm,
                  (TcpLayerScoreboard.min64_val minRun).trans_le (Nat.min_le_right _ _)⟩
              · exact ⟨_, (Prod.mk.inj (ok_inj run)).1.symm, Nat.le_refl _⟩
          obtain ⟨cwnd, congFrame, nonincrease⟩ := changed
          exact ⟨cwnd, cc, by rw [stateEq, congFrame], nonincrease⟩
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at hplan
          have noIncrease : planned.incarnation.congestion.cwnd.val ≤
              row1.incarnation.congestion.cwnd.val := by
            obtain ⟨_, _, same, nonincrease⟩ := plannedFrame
            rw [same]
            exact nonincrease
          have cwndEq := Nat.le_antisymm (againLe (Bool.eq_false_iff.mpr retry)) noIncrease
        case' pos =>
          rw [ite_eq_left retry] at hplan
          obtain ⟨rfl, rfl, -⟩ := Prod.mk.inj (ok_inj hplan)
          obtain ⟨_, _, eq, _⟩ := plannedFrame
          refine ⟨fun _ => ?_, fun code => (oneNotAgain code.symm).elim⟩
          rw [eq]
          exact restartWf _ _
    all_goals
      obtain ⟨_, _, plannedEq, _⟩ := plannedFrame
      have hwfPlanned : BurstRowWf lwE clk planned := plannedEq.symm ▸ restartWf _ _
      have hftPlanned : HasFourTuple planned.state := by rw [plannedEq]; exact hft1
      have planFacts : PlanFacts planned pl := by
        rw [plannedEq]
        exact ⟨hpf1.seq_ge_una_or_ka, hpf1.seq_le_max, hpf1.progress, hpf1.ka_exact⟩
      have twQuietPlanned (tw : planned.state = .TimeWait) :
          pl.text = 0#u64 ∧ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
        rw [plannedEq] at tw
        exact twQuiet tw
      have sendEq : row1.send = planned.send := by rw [plannedEq]
      have srcEq : ({ row1 with incarnation.congestion.cwnd := planned.incarnation.congestion.cwnd, incarnation.cc := planned.incarnation.cc } : conn.Conn B E) = planned := by rw [plannedEq]
      have sackEq : row1.sacked = planned.sacked := by rw [plannedEq]
      have seatPlanned : SynSeated planned := by rw [plannedEq]; exact hseat1
      have startPlanned : TcpLayerTopTimersBurstSent.PlanStart planned pl := by
        rw [plannedEq]; exact hstart1
      have unsentPlanned : planned.incarnation.send.next = planned.incarnation.send.iss →
          planned.incarnation.send.max = planned.incarnation.send.iss →
          planned.incarnation.state ≠ .TimeWait → pl.flags.val.testBit 1 = true ∧
            pl.seq = planned.incarnation.send.iss := by
        rw [plannedEq]
        intro hni _ hntw
        exact plan_unsent_syn iR iM eR eM row1 pl hp hni hntw
      have owedPlanned : planned.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed →
          planned.incarnation.send.next = planned.incarnation.send.iss →
          planned.incarnation.state ≠ .TimeWait → pl.flags.val.testBit 1 = true := by
        rw [plannedEq]
        intro _ hni hntw
        exact (plan_unsent_syn iR iM eR eM row1 pl hp hni hntw).1
      split at hplan
      · rename_i hseqLt
        simp only [lift, bind_ok] at hplan
        split at hplan
        · obtain ⟨⟨allow, row2⟩, hcr, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
          cases allow with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hplan
            obtain ⟨reached, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨timers, settled, hplan⟩ := bind_ok_inv hplan
            obtain ⟨ack, hAck, hplan⟩ := bind_ok_inv hplan
            cases ack with
            | none =>
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
              exact no_output rfl
            | some ack =>
              obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
              obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
              cases o with
              | none =>
                obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
                exact no_output rfl
              | some b1 =>
                simp only [lift, bind_ok] at hplan
                obtain ⟨one, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
                refine built_output one.symm ?_
                have hwf2 := retransmission_allowed_preserves_wf iR iM eR eM lwE clk now planned row2 pl.flags
                  false hwfPlanned hcr
                obtain ⟨_, _, checked, denied, _⟩ :=
                  TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM planned pl.flags now
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans checked))
                have state2 : row2.state = planned.state := by
                  rw [(denied rfl).2]
                have hft2 : HasFourTuple row2.state := state2 ▸ hftPlanned
                have cleaned : BurstRowWf lwE clk { row2 with incarnation.timers := timers } := by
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
                have seat2 : SynSeated { row2 with incarnation.timers := timers } := by
                  rw [(denied rfl).2]; exact seatPlanned
                have ackFacts := plan_ack_facts iR iM eR eM { row2 with incarnation.timers := timers } ack
                  lower upper lowerNext upperNext hAck
                have quiet := plan_ack_quiet iR iM eR eM { row2 with incarnation.timers := timers } ack hAck
                exact hbuild_ready { row2 with incarnation.timers := timers } ack i_now cleaned ackFacts.1
                  (fun positive => by rw [quiet.1] at positive; exact False.elim (Nat.lt_irrefl 0 positive))
                  (Or.inr (by
                    unfold output.Conn.plan_ack at hAck
                    obtain ⟨_, _, hAck⟩ := bind_ok_inv hAck
                    split at hAck
                    · rename_i guard
                      have owed := ((Bool.and_eq_true _ _).mp guard).1
                      obtain rfl := Option.some.inj (ok_inj hAck)
                      exact ⟨rfl, rfl, rfl, owed⟩
                    · cases ok_inj hAck))
                  hft2 (fun _ => quiet) seat2 (fun hni hmi hntw => by
                    exfalso
                    have hsend : row2.incarnation.send = planned.incarnation.send := by
                      rw [(denied rfl).2]
                    have hst2 : row2.incarnation.state = planned.incarnation.state := by
                      rw [(denied rfl).2]
                    change row2.incarnation.send.next = row2.incarnation.send.iss at hni
                    change row2.incarnation.send.max = row2.incarnation.send.iss at hmi
                    change row2.incarnation.state ≠ .TimeWait at hntw
                    rw [hsend] at hni hmi
                    rw [hst2] at hntw
                    have hseq := (unsentPlanned hni hmi hntw).2
                    have hlt : pl.seq.val < planned.incarnation.send.max.val := hseqLt
                    rw [hseq, hmi] at hlt
                    exact Nat.lt_irrefl _ hlt)
                  (fun hfo hni hntw => by
                    -- an owed first SYN,ACK at SND.NXT = ISS is exempt, so it was not denied
                    exfalso
                    have hrow2 := (denied rfl).2
                    have hsend : row2.incarnation.send = planned.incarnation.send := by rw [hrow2]
                    have hst2 : row2.incarnation.state = planned.incarnation.state := by rw [hrow2]
                    have hfo2 : row2.incarnation.send_cold = planned.incarnation.send_cold := by
                      rw [hrow2]
                    change row2.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed at hfo
                    change row2.incarnation.send.next = row2.incarnation.send.iss at hni
                    change row2.incarnation.state ≠ .TimeWait at hntw
                    rw [hfo2] at hfo
                    rw [hsend] at hni
                    rw [hst2] at hntw
                    have hx := TcpLayerRetransAllowed.exempt_of_testBit hfo
                      (owedPlanned hfo hni hntw)
                    have hgo := TcpLayerRetransAllowed.retransmission_allowed_exempt iR iM eR eM
                      planned pl.flags now hx
                    have hbad := (Prod.mk.inj (ok_inj (hcr.symm.trans hgo))).1
                    cases hbad)
                  (TcpLayerTopTimersBurstSent.planStart_of_quiet quiet.1 quiet.2) ho
          | true =>
            simp only [↓reduceIte] at hplan
            obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
            cases o with
            | none =>
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
              exact no_output rfl
            | some b1 =>
              simp only [lift, bind_ok] at hplan
              obtain ⟨one, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
              refine built_output one.symm ?_
              have hwf2 := retransmission_allowed_preserves_wf iR iM eR eM lwE clk now planned row2 pl.flags
                true hwfPlanned hcr
              obtain ⟨al', r2', hcr', _, hcr_t⟩ :=
                TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM planned pl.flags now
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
              rw [(hcr_t rfl).1] at ho ⊢
              exact hbuild_ready planned pl i_now hwfPlanned planFacts (fun _ => ⟨row1, sendEq, sackEq, hp⟩) (Or.inl ⟨row1, srcEq, cwndEq, hp⟩) hftPlanned twQuietPlanned seatPlanned (fun a b c => (unsentPlanned a b c).1) owedPlanned startPlanned ho
        · obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
          obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
          cases o with
          | none =>
            obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
            exact no_output rfl
          | some b1 =>
            simp only [lift, bind_ok] at hplan
            obtain ⟨one, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
            refine built_output one.symm ?_
            exact hbuild_ready planned pl i_now hwfPlanned planFacts (fun _ => ⟨row1, sendEq, sackEq, hp⟩) (Or.inl ⟨row1, srcEq, cwndEq, hp⟩) hftPlanned twQuietPlanned seatPlanned (fun a b c => (unsentPlanned a b c).1) owedPlanned startPlanned ho
      · obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
        obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
        cases o with
        | none =>
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan)
          exact no_output rfl
        | some b1 =>
          simp only [lift, bind_ok] at hplan
          obtain ⟨one, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
          refine built_output one.symm ?_
          exact hbuild_ready planned pl i_now hwfPlanned planFacts (fun _ => ⟨row1, sendEq, sackEq, hp⟩) (Or.inl ⟨row1, srcEq, cwndEq, hp⟩) hftPlanned twQuietPlanned seatPlanned (fun a b c => (unsentPlanned a b c).1) owedPlanned startPlanned ho

section HostBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `offerTail` (the plan step of `Tcp.offer` and `Tcp.offer_after_tick`) on a
well-formed row never raises `burst`. -/
private theorem offerTail_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (row : conn.Conn Bf Rn) (back0 : Option (conn.Conn Bf Rn) → Rw)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hmut0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back0))
    (hwf1 : BurstRowWf lwE s.clock row)
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back0 = ok (o, s1)) :
    retryBurst mem s1 ≤ retryBurst mem s ∧
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len)) := by
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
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
      have hcnt_m : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_mid.rows = ok n := hcnt_mid.trans hcnt
      have hb_rst := (offer_reset_burst_and_retry_le mem hRows s_mid s1 at_ (TcpLayerStepClock.clockAt now)
        o n hcnt_m hat h).2
      obtain ⟨hc_rst, _, hcnt_rst, hprep_rst, hoth_rst⟩ := offer_reset_facts mem hRows s_mid s1 at_ now o h
      have hread_mid_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_mid.rows at_ = ok (some row) := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
        rw [hread_mid at_]; simp
      have hothers_mid j (different : j ≠ at_) :
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_mid.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
        rw [hread_mid j]; simp [different]
      have hburst_mid : retryBurst mem s_mid ≤ retryBurst mem s := by
        have previous := burst_le_of_row_update mem (s := s) (s' := s_mid)
          rfl (le_refl _) (le_refl _) hcnt hcnt_m hat hrow0 hread_mid_eq hothers_mid (rowBurstLe_refl s.clock row)
        have mss := mssBudget_update mem (s := s) (s' := s_mid) hcnt hcnt_m hat hrow0 hread_mid_eq hothers_mid
        exact retryBurst_le mem previous (by omega)
      refine ⟨le_trans hb_rst hburst_mid, hc_rst, hcnt_rst.trans hcnt_m,
        fun ho j hj => ((hoth_rst ho).2.2.2.2 j hj).trans (by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 _) j = _; rw [hread_mid j]; simp [hj]),
        fun len ho => Or.inl (hprep_rst len ho)⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i_clk, eff2⟩, hieff, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hi_ge : s.clock.val ≤ i_clk.val := by
        split at hieff
        · rename_i hgt; obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hieff); have : s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt; have := TcpLayerStepClock.clockAt_val now; omega
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hieff); exact le_refl _
      have hr1_eq : { row with reset := r_rst } = row := by rw [hrst_eq]
      obtain ⟨⟨res, row3, b5_built⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      rw [hr1_eq] at hplan
      obtain ⟨firstRank, firstMss⟩ :=
        plan_row_burst_and_mss _ _ _ _ s.clock eff2 s.key row row3 s.built b5_built res hplan
      have firstReady := plan_row_ready_or_retry _ _ _ _ lwE s.clock eff2 s.key
        row row3 s.built b5_built res hwf1 hplan
      obtain ⟨⟨finalBuilt, row4, finalCode⟩, selected, h⟩ := bind_ok_inv h
      change (if res = PLAN_AGAIN then do
        let (code, next, built) ←
          plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s.key b5_built eff2
        ok (built, next, code)
      else ok (b5_built, row3, res)) = ok (finalBuilt, row4, finalCode) at selected
      simp only [uncurry_apply_pair] at h
      have finalFacts : rowBurstLe s.clock row row4 ∧ rowMssBudget row4 = rowMssBudget row ∧
          (finalCode = 1#u8 → ∀ len, output.Built.length finalBuilt = ok len →
            PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row4 finalBuilt len) := by
        by_cases retry : res = PLAN_AGAIN
        · rw [ite_eq_left retry] at selected
          obtain ⟨⟨code, row5, retryBuilt⟩, retried, selected⟩ := bind_ok_inv selected
          simp only [uncurry_apply_pair] at selected
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj selected)
          obtain ⟨secondRank, secondMss⟩ :=
            plan_row_burst_and_mss _ _ _ _ s.clock eff2 s.key row3 row4 b5_built retryBuilt finalCode retried
          have secondReady := plan_row_ready_or_retry _ _ _ _ lwE s.clock eff2 s.key
            row3 row4 b5_built retryBuilt finalCode (firstReady.1 retry) retried
          exact ⟨rowBurstLe_trans firstRank secondRank, secondMss.trans firstMss, secondReady.2⟩
        · rw [ite_eq_right retry] at selected
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj selected)
          exact ⟨firstRank, firstMss, firstReady.2⟩
      obtain ⟨hrb_plan, mss_plan, ready⟩ := finalFacts
      obtain ⟨hcnt3, hread3⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row4
      have hburst_row4 : ∀ (s_out : Tcp M Bf Rn Rw Ow),
          s_out.clock = i_clk → s_out.rows = back0 (some row4) →
          s_out.owed_len = s.owed_len → s_out.deferred_mask = s.deferred_mask →
          s_out.deferred_at = s.deferred_at →
          retryBurst mem s_out ≤ retryBurst mem s := by
        intro s_out hco hro howo hdmo hdao
        by_cases hgt : s.clock.val < i_clk.val
        · exact Nat.le_of_lt (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hco]; exact hgt)))
        · have hce2 : s_out.clock = s.clock := by rw [hco]; exact UScalar.eq_of_val_eq (by omega)
          have newCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_out.rows = ok n := by
            rw [hro]; exact hcnt3.trans hcnt
          have newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_out.rows at_ = ok (some row4) := by
            rw [hro, hread3 at_]; simp
          have other j (different : j ≠ at_) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_out.rows j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
            rw [hro, hread3 j]; simp [different]
          have previous := burst_le_of_row_update mem (s := s) (s' := s_out) hce2
            (by unfold L5; rw [hdmo, hdao, hce2]) (by rw [howo])
            hcnt newCount hat hrow0 newRead other hrb_plan
          have mss := mssBudget_update mem (s := s) (s' := s_out) hcnt newCount hat hrow0 newRead other
          exact retryBurst_le mem previous (by omega)
      by_cases hasFrame : finalCode = 1#u8
      · simp only [hasFrame, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨len1, hlen1, h⟩ := bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨hburst_row4 _ rfl rfl rfl rfl rfl, hi_ge, hcnt3.trans hcnt,
          (fun hc _ _ => by cases hc), fun len hlo => ?_⟩
        obtain rfl := Option.some.inj hlo
        refine Or.inr ⟨rfl, row4, ?_, ready hasFrame len1 hlen1⟩
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row4)) at_ = _
        rw [hread3 at_]
        simp
      · have noFrame : (finalCode != 1#u8) = true := by simp [hasFrame]
        simp only [noFrame, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨hburst_row4 _ rfl rfl rfl rfl rfl, hi_ge, hcnt3.trans hcnt,
          fun _ j hj => by
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row4)) j = _
            rw [hread3 j]
            simp [hj],
          fun _ hc => by cases hc⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
    have newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = ok (some row) := by
      rw [hread1 at_]; simp
    have other j (different : j ≠ at_) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
      rw [hread1 j]; simp [different]
    have hb_le : retryBurst mem { s with rows := back0 (some row) } ≤ retryBurst mem s := by
      have previous := burst_le_of_row_update mem (s := s) (s' := { s with rows := back0 (some row) })
        rfl (le_refl _) (le_refl _) hcnt (hcnt1.trans hcnt) hat hrow0 newRead other (rowBurstLe_refl s.clock row)
      have mss := mssBudget_update mem (s := s) (s' := { s with rows := back0 (some row) })
        hcnt (hcnt1.trans hcnt) hat hrow0 newRead other
      exact retryBurst_le mem previous (by omega)
    exact ⟨hb_le, le_refl _, hcnt1.trans hcnt,
      fun _ j hj => by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _; rw [hread1 j]; simp [hj],
      fun _ hc => by cases hc⟩

/-- `Tcp.offer_after_tick` on a well-formed row that is due never raises `burst`: the tick
(and `settle_listen` when it closes the row) either moves the clock forward or never
raises the row's burst, and the plan step after it is `offerTail`. -/
private theorem offer_after_tick_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now eff : U64) (o : Option Usize)
    (row : conn.Conn Bf Rn)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row))
    (hwf : BurstRowWf lwE s0.clock row)
    (heff : s0.clock.val ≤ eff.val)
    (hwake : TcpLayerTier1.offerWakeActive row = true)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (o, s1)) :
    retryBurst mem s1 ≤ retryBurst mem s0 ∧
    s0.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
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
  have htick : BurstRowWf lwE eff row1 ∧ (eff = s0.clock → rowBurstLe s0.clock row row1) ∧
      rowMssBudget row1 ≤ rowMssBudget row := by
    by_cases hnd : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
    · have hto := (tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hnd htk).1
      obtain ⟨tickWf, mss⟩ := tick_preserves_ft_wf _ _ _ _ lwE s0.clock eff row row1 hwf heff hto
      refine ⟨tickWf, (fun hce => ?_), mss⟩
      by_cases hft : HasFourTuple row.state
      · obtain ⟨_, _, _, _, _, _, _, hcfg, hbnd, _, hmin, hka_le, hidle, _, _⟩ := hwf.ft hft
        rw [hce] at htk
        exact tick_if_not_deferred_burst_le _ _ _ _ s0.clock row row1 _ hka_le hidle hcfg hbnd hmin (hwf.rto_cap hft) htk
      · exfalso
        rcases TcpLayerTier1.offerWakeActive_iff.mp hwake with finite | ⟨state, _⟩
        · have far : row.timers.wake = seq.FAR := by
            cases hs : row.state <;> simp [HasFourTuple, hs] at hft
            · exact hwf.closed_wake hs
            · exact hwf.listen_wake hs
          rw [far] at finite
          exact lt_irrefl _ finite
        · exact hft (by rw [show row.state = .TimeWait from state]; trivial)
    · obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred _ _ _ _ eff row row1 _ hnd htk
      exact ⟨burstRowWf_mono hwf heff, (fun _ => rowBurstLe_refl _ _), le_refl _⟩
  obtain ⟨hcnt_t, hread_t⟩ := hRows.2.1 s0.rows at_ row back0 hmut0 row1
  have hat_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) at_ = ok (some row1) := by
    rw [hread_t at_]; simp
  have hoth_t : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j := fun j hj => by
    rw [hread_t j]; simp [hj]
  have hself : self1.clock = eff ∧ self1.owed_len = s0.owed_len ∧
      self1.deferred_mask = s0.deferred_mask ∧ self1.deferred_at = s0.deferred_at ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok n ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j) ∧
      ∃ row2, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows at_ = ok (some row2) ∧
        BurstRowWf lwE eff row2 ∧ (eff = s0.clock → rowBurstLe s0.clock row row2) ∧
        rowMssBudget row2 ≤ rowMssBudget row := by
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
      · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) at_ = _ at hr0
        rw [hat_t] at hr0
        obtain rfl := Option.some.inj (ok_inj hr0)
        obtain ⟨closedWf, closedMss⟩ := close_row_preserves_wf _ _ _ _ lwE eff _ r1 htick.1 hcl
        exact ⟨r1, hr1, closedWf,
          (fun hce => rowBurstLe_trans (htick.2.1 hce) (close_row_burst_le _ _ _ _ s0.clock _ r1 hcl)),
          closedMss.trans htick.2.2⟩
    · obtain rfl := ok_inj hself1
      exact ⟨rfl, rfl, rfl, rfl, hcnt_t.trans hcnt, hoth_t, row1, hat_t, htick.1, htick.2⟩
  obtain ⟨hclk1, hown1, hdm1, hda1, hc1, hoth1, row2, hr2, hwf2, hrb2, mss2⟩ := hself
  obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
  rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr2] at hrow2; obtain rfl := ok_inj hrow2
  have hwf2' : BurstRowWf lwE self1.clock row2 := by rw [hclk1]; exact hwf2
  obtain ⟨hb, hcl, hcn, hoth, hsome⟩ :=
    offerTail_burst_le mem hRows lwE self1 s1 at_ n now o row2 back2 hc1 hat hmut2 hwf2' h
  have hb1 : retryBurst mem self1 ≤ retryBurst mem s0 := by
    by_cases hgt : s0.clock.val < eff.val
    · exact Nat.le_of_lt (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hclk1]; exact hgt)))
    · have hce : eff = s0.clock := UScalar.eq_of_val_eq (by omega)
      have previous := burst_le_of_row_update mem (s := s0) (s' := self1) (by rw [hclk1, hce])
        (by unfold L5; rw [hdm1, hda1, hclk1, hce]) (by rw [hown1]) hcnt hc1 hat hrow hr2 hoth1 (hrb2 hce)
      have reads := mssBudget_update mem (s := s0) (s' := self1) hcnt hc1 hat hrow hr2 hoth1
      exact retryBurst_le mem previous (by omega)
  refine ⟨le_trans hb hb1, by rw [hclk1] at hcl; omega, hcn,
    fun ho j hj => (hoth ho j hj).trans (hoth1 j hj), hsome⟩

private theorem offer_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      BurstRowWf lwE s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    retryBurst mem s1 ≤ retryBurst mem s ∧
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len)) := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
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
    by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwfar, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heff_ge : s.clock.val ≤ eff.val := by
        split at heff
        · obtain rfl := ok_inj heff; exact le_refl _
        · rename_i hge; obtain rfl := ok_inj heff; have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hge; have := TcpLayerStepClock.clockAt_val now; omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        let s0 : Tcp M Bf Rn Rw Ow := { s with rows := back0 (some row) }
        have hcnt0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows = ok n := hc0.trans hcnt
        have hrow_s0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
          rw [hread0 at_]; simp
        have hoth0 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hj => by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
          rw [hread0 j]; simp [hj]
        have hb0 : retryBurst mem s0 ≤ retryBurst mem s := by
          have previous := burst_le_of_row_update mem (s := s) (s' := s0) rfl (le_refl _) (le_refl _) hcnt hcnt0 hat
            hrow0 hrow_s0 hoth0 (rowBurstLe_refl s.clock row)
          have mss := mssBudget_update mem (s := s) (s' := s0) hcnt hcnt0 hat hrow0 hrow_s0 hoth0
          exact retryBurst_le mem previous (by omega)
        obtain ⟨hA, hB, hC, hD, hE⟩ := offer_after_tick_burst_le mem hRows lwE s0 s1 at_ n now eff o row
          hcnt0 hat hrow_s0 hwf heff_ge hwfar h
        exact ⟨le_trans hA hb0, hB, hC, fun ho j hj => (hD ho j hj).trans (hoth0 j hj), hE⟩
      · simp only [hle, ↓reduceIte] at h
        exact offerTail_burst_le mem hRows lwE s s1 at_ n now o row back0 hcnt hat hmut0 hwf h
    · simp only [hwfar, ↓reduceIte] at h
      exact offerTail_burst_le mem hRows lwE s s1 at_ n now o row back0 hcnt hat hmut0 hwf h

private theorem choose_rows_cold_loop_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      UnvisitedWf mem lwE s count at_ seen →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      retryBurst mem s1 ≤ retryBurst mem s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok count ∧
      (∀ ridx len, o = some (ridx, len) →
        ridx.val < count.val ∧
        ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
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
      have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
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
        have hloop' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (o, s1) := by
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
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      UnvisitedWf mem lwE s count at_ seen →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      retryBurst mem s1 ≤ retryBurst mem s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok count ∧
      (∀ len, o = some len →
        s1.prepared = Prepared.Reset ∨
        ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < count.val ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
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
      have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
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
        have hloop' : Tcp.choose_len_loop0 mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨hb3, hcnt3, hp3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt) huv2 hloop'
        exact ⟨le_trans hb3 hb2, hcnt3, hp3⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨le_refl _, hcnt, fun _ hc => by cases hc⟩

private theorem choose_len_loop1_burst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      UnvisitedWf mem lwE s count at_ seen →
      Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      retryBurst mem s1 ≤ retryBurst mem s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok count ∧
      (∀ len, o = some len →
        s1.prepared = Prepared.Reset ∨
        ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < count.val ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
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
      have hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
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
        have hloop' : Tcp.choose_len_loop1 mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨hb3, hcnt3, hp3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt) huv2 hloop'
        exact ⟨le_trans hb3 hb2, hcnt3, hp3⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨le_refl _, hcnt, fun _ hc => by cases hc⟩

theorem choose_len_retryBurst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (n : Usize) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hdef_clk : s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ s.clock.val)
    (hwf_all : ∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      BurstRowWf lwE s.clock row)
    (hfar : s.clock.val < seq.FAR.val)
    (h : Tcp.choose_len mem s now = ok (o, s1)) :
    retryBurst mem s1 ≤ retryBurst mem s ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      ∃ ridx c, s1.prepared = Prepared.Row ridx ∧ ridx.val < n.val ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
        PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len) := by
  have huv_of_all : ∀ (sx : Tcp M Bf Rn Rw Ow) (at_ : Usize),
      (∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sx.rows i = ok (some row) →
        BurstRowWf lwE sx.clock row) →
      UnvisitedWf mem lwE sx n at_ 0#usize :=
    fun sx at_ hall j row hj _ hr => hall j row hj hr
  unfold Tcp.choose_len at h
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
  split at h
  · rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at h; simp only [uncurry_apply_pair] at h
    let eff := effNow s now
    let s_st := stepped s now
    have hclk_st : s_st.clock = eff := stepped_clock s now
    have hclk_ge : s.clock.val ≤ eff.val := by rw [effNow_val]; omega
    have hb_st : retryBurst mem s_st ≤ retryBurst mem s := by
      by_cases hgt : s.clock.val < Machines.callTime now
      · exact Nat.le_of_lt (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hclk_st, effNow_val]; omega)))
      · have : s_st = s := by
          unfold s_st stepped
          have : ¬ (TcpLayerStepClock.clockAt now > s.clock) := fun hc => hgt (by
            have hv : s.clock.val < (TcpLayerStepClock.clockAt now).val := hc
            rwa [TcpLayerStepClock.clockAt_val] at hv)
          simp [this]
        rw [this]
    have hcnt_st : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_st.rows = ok n := by
      have : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
      rw [this]; exact hcnt
    have hwf_st : ∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_st.rows i = ok (some row) →
        BurstRowWf lwE s_st.clock row := by
      intro i row hi hr
      have : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
      rw [this] at hr
      exact burstRowWf_mono (hwf_all i row hi hr) (by rw [hclk_st]; exact hclk_ge)
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have hs2_props : retryBurst mem s2 ≤ retryBurst mem s_st ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok n ∧
        (∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row) →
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
          refine ⟨Nat.le_of_lt (retryBurst_lt_of_burst mem hb_cd), hc'.trans hcnt_st, fun i row hi hr => ?_⟩
          have hclk_eq : (TcpLayerTopTimersDeferred.cleared s_st t').clock = s_st.clock := rfl
          rw [hclk_eq]
          obtain ⟨row0, hrow0, heq_r⟩ := (hrows' i row).1 ⟨n, hc'.trans hcnt_st, hi, hr⟩
          obtain ⟨_, _, _, hrow0'⟩ := hrow0
          rw [heq_r]
          exact walkRow_preserves_wf s_st.clock _ row0 (hwf_st i row0 hi hrow0')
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
        have hc3' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt eff) n at_ 0#usize = ok (o3, s3) := by
          have hlt : eff.val < seq.FAR.val := TcpLayerStepClock.effNow_lt_far s now hfar
          have hmax : U64.max = 18446744073709551615 := U64.max_eq
          have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
          rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hc3
        obtain ⟨hb3, hcnt3, hp3⟩ := choose_rows_cold_loop_burst_le mem hRows lwE n.val s2 s3 eff n at_ 0#usize o3
          (by omega) hcnt2 (fun hlt => hat_lt (by omega)) (huv_of_all s2 at_ hwf2) hc3'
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

variable {M Bf Rn Rw Ow : Type}

theorem prepare_some_retry_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) :
    retryBurst mem s' ≤ retryBurst mem s ∧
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
  obtain ⟨hb1, hcnt1, hsome1⟩ := choose_len_retryBurst_le mem laws.rows (runsLaw laws) s s1 now n o
    hcnt hRel.clock_inv.deferred_clock (fun i row hi hr => burstRowWf_of_rel hRel ⟨n, hcnt, hi, hr⟩)
    hRel.clock_inv.clock_lt_far hcl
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

theorem prepare_some_spec {mem : memory.Memory M Bf Rn Rw Ow}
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
  obtain ⟨bound, ready⟩ := prepare_some_retry_spec now hd hRel hprep
  exact ⟨burst_le_of_retryBurst_le mem bound, ready⟩

theorem prepare_row_payload_bound {mem : memory.Memory M Bf Rn Rw Ow}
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

#print axioms prepare_some_spec
#print axioms prepare_row_payload_bound
#print axioms write_ok_of_built
end TcpLayerTopTimersBurstHost
