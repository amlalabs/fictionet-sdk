import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Send.Endpoint
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu
import TcpLayer.Lemmas.RetransAllowed
/-!
# Phase 4 (`TcpLayerTopTimersBurstHost`): `write_ok_of_built`, `offer_burst_le`,
`choose_len_retryBurst_le`, and Clauses 5–6 (`prepare_emit_burst_lt`, `prepare_unsent_burst_lt`)

Completes the `retryBurst` termination measure for `Phase4Timers.progress_step`.
- `write_ok_of_built`: `output.Conn.write c b out` always returns `true` when `b`
  came from `output.Conn.build c pl` and `out.length = b.header + b.plan.text`.
- `built_len_le_65535`: any `b` returned by `output.Conn.build` has total segment
  length `≤ 65535`.
- `offer_burst_le`, `choose_rows_cold_burst_le`, `choose_len_retryBurst_le`: host `retryBurst`
  never increases across `Tcp.choose_len`, and whenever `s'.prepared = .Row at_`, the
  prepared row `c` is ready for `write_ok_of_built` and `sent_burst_lt`.
- `prepare_emit_burst_lt` (Clause 5) and `prepare_unsent_burst_lt` (Clause 6).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress
open TcpLayerTopTimersWake (far_val)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

/-! ## 1. `write_ok_of_built` and `built_len_le_65535` -/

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

/-! ## 2. Row well-formedness (`BurstRowWf`) and preservation across `offer` -/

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
   le_trans hwf.now_le hle, hwf.rto_cap⟩

/-- The row's first SYN is not still to be seated (`user.Conn.syn_unsent` is
false, user.rs): `plan_row` seats the ISS of a row whose ISN is due before it
plans (`seat_syn_iss`, lib.rs). -/
def SynSeated {Bf Rn : Type} (c : conn.Conn Bf Rn) : Prop :=
  ¬ (c.incarnation.isn = conn.Isn.Due ∧ (c.state = .SynSent ∨ c.state = .SynReceived) ∧
    c.send.max = c.send.iss)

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
    source.send = c.send ∧ source.sacked = c.sacked ∧
    output.Conn.plan iR iM eR eM source = ok (.Segment built.plan)
  live : HasFourTuple c.incarnation.state
  occupied_not_time_wait : (0 < built.plan.text.val ∨
    (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    c.state ≠ .TimeWait
  syn_seated : SynSeated c
  /-- A row whose SYN has not gone sends it (`TcpLayerTopTimersBurstSent.plan_unsent_syn`):
  with SND.MAX = ISS no retransmission can be denied, so the planned SYN is the segment. -/
  unsent_syn : c.incarnation.send.next = c.incarnation.send.iss →
    c.incarnation.send.max = c.incarnation.send.iss → c.incarnation.state ≠ .TimeWait →
    built.plan.flags.val.testBit 1 = true
  /-- An occupying plan with no resend owed starts at SND.NXT and is a SYN, text within the
  send window, a FIN alone, a persist probe or Limited Transmit (`PlanStart`). -/
  plan_start : TcpLayerTopTimersBurstSent.PlanStart c built.plan
  /-- The plan was made before the idle restart, or selected as the owed ACK
  after retransmission was denied. -/
  planner_source : (∃ source : conn.Conn Bf Rn,
    ({ source with incarnation.congestion.cwnd := c.incarnation.congestion.cwnd, incarnation.cc := c.incarnation.cc, now := c.now } : conn.Conn Bf Rn) = c ∧
    source.incarnation.congestion.cwnd.val = c.incarnation.congestion.cwnd.val ∧
    output.Conn.plan iR iM eR eM source = ok (.Segment built.plan)) ∨
    (built.plan.text = 0#u64 ∧ built.plan.flags = arrive.ACK ∧
      built.plan.seq = c.incarnation.send.max ∧ c.incarnation.ack_owed = true)
  /-- A row that owes the first SYN,ACK after a crossing SYN, at SND.NXT = ISS, sends it: the
  planner plans the SYN,ACK there (`plan_unsent_syn`) and `retransmission_allowed` lets it go
  whatever R2 says. -/
  first_syn_ack : c.incarnation.send_cold.first_syn_ack = conn.FirstSynAck.Owed →
    c.incarnation.send.next = c.incarnation.send.iss → c.incarnation.state ≠ .TimeWait →
    built.plan.flags.val.testBit 1 = true

theorem PreparedRowReady.plan_source {Bf Rn : Type}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {c : conn.Conn Bf Rn} {built : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c built len)
    (occupies : 0 < built.plan.text.val ∨
      (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) :
    ∃ source : conn.Conn Bf Rn,
      ({ source with incarnation.congestion.cwnd := c.incarnation.congestion.cwnd, incarnation.cc := c.incarnation.cc, now := c.now } : conn.Conn Bf Rn) = c ∧
      source.incarnation.congestion.cwnd.val = c.incarnation.congestion.cwnd.val ∧
      output.Conn.plan iR iM eR eM source = ok (.Segment built.plan) := by
  rcases ready.planner_source with source | ⟨text, ack, _, _⟩
  · exact source
  · rw [text, ack, ack_bits_syn_fin] at occupies
    exact (occupies.elim (Nat.lt_irrefl 0) (fun h => h rfl)).elim

private theorem refresh_cold_mask_coldTx {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    c' = { c with incarnation.cold_mask := c'.incarnation.cold_mask } ∧ ColdTxSound c' := by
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
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.incarnation.state)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (b1, self1)) :
    BurstRowWf lwE now self1 ∧ (b1 = false → HasFourTuple self1.incarnation.state) ∧
      rowMssBudget self1 ≤ rowMssBudget row := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  obtain ⟨cl, r', hid_eq, hcl_t, hcl_f⟩ := TcpLayerTopTimersTickRow.idle_due_spec iR iM eR eM row now
    (fun _ => hiss) hwf.idle_exact
  rw [hid_eq] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  cases cl with
  | true =>
    obtain ⟨_, rs, rsNone, hr'_eq⟩ := hcl_t rfl
    subst hr'_eq
    refine ⟨⟨fun hc => by simp [HasFourTuple] at hc, fun hc => by simp [HasFourTuple] at hc, hwf.idle_off_iff,
      fun _ => rfl, fun _ => by unfold conn.Timers.NONE; rfl,
      (fun hc => by cases hc),
      (fun hsr _ _ => by cases hsr),
      ⟨by unfold conn.Timers.NONE; simp, fun _ => ⟨rfl, rfl⟩,
       fun _ => ⟨by unfold keepAliveDeadline; simp, by unfold userTimeoutDeadline; simp⟩⟩,
      (fun hc => by simp [HasFourTuple] at hc), hwf.now_le, (fun hc => by simp [HasFourTuple] at hc)⟩,
      (fun hc => by cases hc), ?_⟩
    have absent : rs.saved = none := by rw [← rsNone]; unfold conn.ReopenState.NONE; rfl
    simp [rowMssBudget, absent]
  | false =>
    obtain ⟨_, hbranch⟩ := hcl_f rfl
    rcases hbranch with ⟨_, rfl⟩ | ⟨hon, row1, ka, ut, idle_t, wake_t, hr1_disj, hr'_eq, hka_v, hut_v, hidle_v, _⟩
    · exact ⟨hwf, (fun _ => hft), le_refl _⟩
    · subst hr'_eq
      let updated : conn.Conn B E :=
        { row1 with
          incarnation.timers := { row1.incarnation.timers with idle := idle_t, wake := wake_t }
          incarnation.keep_alive_at := ka
          incarnation.user_timeout_at := ut }
      have frames :
          updated.state = row.state ∧ updated.send = row.send ∧ updated.rtt = row.rtt ∧
          updated.rtt_config = row.rtt_config ∧ updated.settings = row.settings ∧
          updated.idle = row.idle ∧ updated.sacked = row.sacked ∧ updated.resend = row.resend ∧
          updated.ends = row.ends ∧ updated.tx_base_sum = row.tx_base_sum ∧
          updated.tx_max_len = row.tx_max_len ∧ updated.ecn = row.ecn ∧
          updated.agreed = row.agreed ∧ updated.send_cold = row.send_cold ∧
          updated.early = row.early ∧ updated.cold_mask = row.cold_mask ∧
          updated.congestion = row.congestion ∧ updated.reopen = row.reopen ∧
          updated.now = row.now ∧ updated.keep_alive_from.val ≤ now.val := by
        rcases hr1_disj with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, hka_le⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, hka_le⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, le_refl _⟩
      obtain ⟨stateSame, sendSame, rttSame, cfgSame, settingsSame, idleSame, sackedSame, resendSame,
        endsSame, sumSame, lengthSame, ecnSame, agreedSame, coldSame, earlySame, maskSame,
        congestionSame, reopenSame, clockSame, kaClock⟩ := frames
      have idleOn : updated.idle = .On := idleSame.trans hon
      have kaSetting : updated.keep_alive_ms = row.keep_alive_ms :=
        congrArg conn.Settings.keep_alive_ms settingsSame
      have utSetting : updated.user_timeout_ms = row.user_timeout_ms :=
        congrArg conn.Settings.user_timeout_ms settingsSame
      have hka_d : kaDeadline updated = keepAliveDeadline row1 := by
        rw [kaDeadline_eq_keepAliveDeadline]; rfl
      have hut_d : utDeadline updated = userTimeoutDeadline row1 := by
        rw [utDeadline_eq_userTimeoutDeadline _ (fun _ => by rw [sendSame]; exact hiss)]; rfl
      have cold : ColdTxSound updated := by
        intro hct
        unfold coldTx at hct
        have tosSame : updated.tos = row.tos := congrArg conn.Settings.tos settingsSame
        have hopsSame : updated.hop_limit = row.hop_limit := congrArg conn.Settings.hop_limit settingsSame
        rw [tosSame, hopsSame, ecnSame, agreedSame, coldSame, congestionSame, stateSame, sendSame,
          earlySame, settingsSame] at hct
        change (updated.cold_mask.val &&& conn.COLD_TX.val) ≠ 0
        rw [maskSame]
        exact hcm hct
      have checksum : TxChecksumAndMtuOk updated := by
        unfold TxChecksumAndMtuOk at htx ⊢
        rwa [endsSame, sumSame, lengthSame]
      change BurstRowWf lwE now updated ∧ (false = false → HasFourTuple updated.state) ∧
        rowMssBudget updated ≤ rowMssBudget row
      refine ⟨{
        ka_ms_ok := ?_
        ut_ms_ok := ?_
        idle_off_iff := ?_
        idle_off_ka := ?_
        closed_wake := ?_
        listen_wake := ?_
        reopen_tw := ?_
        idle_exact := ?_
        ft := ?_
        now_le := ?_
        rto_cap := ?_ }, ?_, ?_⟩
      · rw [stateSame, kaSetting]
        exact hwf.ka_ms_ok
      · rw [stateSame, utSetting]
        exact hwf.ut_ms_ok
      · rw [idleSame, kaSetting, utSetting]
        exact hwf.idle_off_iff
      · intro off
        rw [idleOn] at off
        cases off
      · intro closed
        rw [stateSame] at closed
        simp [HasFourTuple, closed] at hft
      · intro listen
        rw [stateSame] at listen
        simp [HasFourTuple, listen] at hft
      · rw [stateSame, reopenSame]
        exact hwf.reopen_tw
      · exact ⟨hidle_v, (fun off => by rw [idleOn] at off; cases off), fun _ => ⟨hka_v, hut_v⟩⟩
      · intro _
        refine ⟨cold, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, kaClock, ?_, checksum, ?_⟩
        · rwa [sendSame]
        · rwa [sendSame]
        · rwa [stateSame, sendSame]
        · rwa [sendSame]
        · rwa [sendSame]
        · rwa [sendSame]
        · rwa [cfgSame]
        · rwa [rttSame]
        · rwa [rttSame]
        · rwa [cfgSame]
        · exact ⟨hidle_v, Nat.le_of_eq (hka_v.trans hka_d.symm), Nat.le_of_eq (hut_v.trans hut_d.symm), fun _ _ => idleOn⟩
        · rwa [stateSame, resendSame, sackedSame, sendSame]
      · rw [clockSame]
        exact hwf.now_le
      · rw [stateSame, cfgSame, rttSame]
        exact hwf.rto_cap
      · intro _
        rw [stateSame]
        exact hft
      · apply le_of_eq
        exact rowMssBudget_eq stateSame (congrArg conn.Agreed.send_mss agreedSame)
          (congrArg conn.ReopenState.saved reopenSame)

private theorem retransmit_timeout_idle_ok {B E : Type}
    (row c_res : conn.Conn B E)
    (hidle : IdleDeadlineOk row)
    (_hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hgt : row.incarnation.send.una.val < row.incarnation.send.max.val)
    (h1 : c_res.incarnation.timers.idle = row.incarnation.timers.idle)
    (h2 : c_res.incarnation.keep_alive_at = row.incarnation.keep_alive_at)
    (h3 : c_res.incarnation.user_timeout_at = row.incarnation.user_timeout_at)
    (h4 : c_res.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed)
    (h5 : c_res.incarnation.idle = row.incarnation.idle)
    (h6 : c_res.incarnation.state = row.incarnation.state)
    (h7 : c_res.incarnation.send.iss = row.incarnation.send.iss)
    (h8 : c_res.incarnation.send.una = row.incarnation.send.una)
    (h9 : c_res.incarnation.send.max = row.incarnation.send.max)
    (h10 : c_res.incarnation.send.window = row.incarnation.send.window)
    (h11 : c_res.settings.user_timeout_ms = row.settings.user_timeout_ms)
    (h12 : c_res.incarnation.probe_answered = row.incarnation.probe_answered)
    (h13 : c_res.incarnation.outstanding_since = row.incarnation.outstanding_since) :
    IdleDeadlineOk c_res := by
  refine ⟨by rw [h1, h2, h3]; exact hidle.1, ?_, ?_, fun hnt ho => by rw [h5]; exact hidle.2.2.2 (h6 ▸ hnt) (h4 ▸ ho)⟩
  · have hne : row.incarnation.send.max ≠ row.incarnation.send.una := fun heq => by have := congrArg UScalar.val heq; omega
    have hka1 : kaDeadline row = seq.FAR.val := by unfold kaDeadline; simp [hne]
    have hka2 : kaDeadline c_res = seq.FAR.val := by unfold kaDeadline; rw [h8, h9]; simp [hne]
    rw [h2, hka2, ← hka1]; exact hidle.2.1
  · have hut_eq : utDeadline c_res = utDeadline row := by
      unfold utDeadline; rw [h11, h6, h10, h12, h7, h8, h9, h13]
      by_cases hms : row.settings.user_timeout_ms = seq.FAR
      · simp [hms]
      · simp only [hms, ↓reduceIte]
        cases row.incarnation.state with
        | Closed | Listen | TimeWait => rfl
        | _ =>
          by_cases hza : row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧ row.incarnation.send.iss.val < row.incarnation.send.una.val <;>
            simp [hza, hgt]
    rw [h3, hut_eq]; exact hidle.2.2.1

private theorem stopped_burst_wf {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {now : U64} {row : conn.Conn B E}
    (state : row.state = .Closed ∨ row.state = .Listen)
    (timers : row.timers = conn.Timers.NONE)
    (ka : row.keep_alive_at = seq.FAR) (ut : row.user_timeout_at = seq.FAR)
    (idle : row.idle = .Off ↔ row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)
    (clock : row.now.val ≤ now.val) : BurstRowWf lwE now row := by
  have noTuple : ¬ HasFourTuple row.state := by
    rcases state with st | st <;> simp [HasFourTuple, st]
  refine ⟨fun h _ => (noTuple h).elim, fun h _ => (noTuple h).elim, idle,
    fun _ => ka, fun _ => ?_, fun _ => ?_, ?_, ?_, fun h => (noTuple h).elim, clock, fun h => (noTuple h).elim⟩
  · simp [timers, conn.Timers.NONE]
  · simp [timers, conn.Timers.NONE]
  · intro _ syn _ _
    exact (noTuple (by simp [syn, HasFourTuple])).elim
  · refine ⟨by simp [timers, ka, ut, conn.Timers.NONE], fun _ => ⟨ka, ut⟩, fun _ => ?_⟩
    rcases state with st | st <;> simp [keepAliveDeadline, userTimeoutDeadline, st, ka, ut]

private theorem restored_burst_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {lwE : PoolProofs.Lawful eR eM} {now : U64}
    (row : conn.Conn B E) (saved : conn.Incarnation) (mask : U8)
    (wf : SavedBurstRowWf saved) (clock : row.now.val ≤ now.val)
    (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
      (TcpLayerTopTimersTickRto.timeWaitRestoreRow row saved) =
        ok { TcpLayerTopTimersTickRto.timeWaitRestoreRow row saved with incarnation.cold_mask := mask }) :
    let restored : conn.Conn B E :=
      { TcpLayerTopTimersTickRto.timeWaitRestoreRow row saved with incarnation.cold_mask := mask, changed := true }
    BurstRowWf lwE now restored := by
  dsimp only
  let restored : conn.Conn B E :=
    { TcpLayerTopTimersTickRto.timeWaitRestoreRow row saved with incarnation.cold_mask := mask, changed := true }
  change BurstRowWf lwE now restored
  obtain ⟨_, native⟩ := wf.restore
  have state : restored.state = .TimeWait := rfl
  have sends : restored.send = saved.send := rfl
  have sameRtt : restored.rtt = saved.rtt := rfl
  have cfg : (RttProofs.config restored.rtt_config).Valid := by
    change (RttProofs.config saved.rtt_config).Valid
    obtain ⟨tc, run, readback⟩ := ok_of_spec RttProofs.config_default_spec
    have same : tc = saved.rtt_config := by
      unfold fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default at run
      exact (ok_inj run).symm.trans native.rtt_config.symm
    rw [← same, readback]
    simp [RttSpec.Tcp.Config.Valid]
  have cfgMin : 1000 ≤ restored.rtt_config.minimum.val := by
    change 1000 ≤ saved.rtt_config.minimum.val
    rw [native.rtt_config]
    decide
  have idleOff : restored.idle = .Off ↔ restored.keep_alive_ms = seq.FAR ∧ restored.user_timeout_ms = seq.FAR := by
    change (if (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR
      then conn.Idle.Off else .On) = .Off ↔
      row.settings.keep_alive_ms = seq.FAR ∧ row.settings.user_timeout_ms = seq.FAR
    by_cases far : (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR
    · simp only [far, ↓reduceIte, true_iff]
      exact (and_eq_far_iff _ _).mp far
    · simp only [far, ↓reduceIte, reduceCtorEq, false_iff]
      exact fun both => far ((and_eq_far_iff _ _).mpr both)
  have ka : restored.keep_alive_at = seq.FAR := rfl
  have ut : restored.user_timeout_at = seq.FAR := rfl
  have idleVal : restored.timers.idle.val = min restored.keep_alive_at.val restored.user_timeout_at.val := by
    simp [restored, TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Conn.timers, ka, ut,
      conn.Timers.NONE]
  have nativeKa : keepAliveDeadline restored = seq.FAR.val := by simp [keepAliveDeadline, state]
  have nativeUt : userTimeoutDeadline restored = seq.FAR.val := by simp [userTimeoutDeadline, state]
  have cold : ColdTxSound restored := (refresh_cold_mask_coldTx iR iM eR eM _ _ refresh).2
  have checksum : TxChecksumAndMtuOk restored := native.tx_checksum_mtu
  have issUna : restored.send.iss.val ≤ restored.send.una.val := by
    rw [sends, wf.una_max]
    exact wf.iss_le_max
  refine {
    ka_ms_ok := fun _ neq => (neq state).elim
    ut_ms_ok := fun _ neq => (neq state).elim
    idle_off_iff := idleOff
    idle_off_ka := fun _ => ka
    closed_wake := ?_
    listen_wake := ?_
    reopen_tw := ?_
    idle_exact := ?_
    ft := ?_
    now_le := clock
    rto_cap := fun _ => rto_le_standard_cap saved.rtt_config saved.rtt.rto.val
      native.rtt_config wf.rto_ceiling }
  · intro closed
    rw [state] at closed
    cases closed
  · intro listen
    rw [state] at listen
    cases listen
  · intro _ syn _ _
    rw [state] at syn
    cases syn
  · refine ⟨idleVal, fun _ => ⟨ka, ut⟩, fun _ => ?_⟩
    rw [ka, ut, nativeKa, nativeUt]
    exact ⟨rfl, rfl⟩
  · intro _
    refine ⟨cold, issUna, ?_, ?_, ?_, ?_, ?_, cfg, ?_, ?_, cfgMin, clock, ?_, checksum, ?_⟩
    · rw [sends, wf.next_max]
      exact wf.iss_le_max
    · intro _
      rw [sends, wf.una_max, wf.next_max]
    · rw [sends, wf.next_max]
    · rw [sends, wf.una_max]
    · rw [sends]
      exact wf.max_lt
    · rw [sameRtt]
      exact wf.rtt_bounded
    · rw [sameRtt]
      exact wf.rto_floor
    · refine ⟨idleVal, ?_, ?_, fun active _ => (active state).elim⟩
      · change restored.keep_alive_at.val ≤ kaDeadline restored
        rw [ka, kaDeadline_eq_keepAliveDeadline, nativeKa]
      · change restored.user_timeout_at.val ≤ utDeadline restored
        rw [ut, utDeadline_eq_userTimeoutDeadline restored (fun _ => issUna), nativeUt]
    · intro active _
      exact (active.2.2 state).elim

/-- The deferred first retry keeps the sender and reinstalls exact idle deadlines. -/
private theorem waiting_backoff_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {lwE : PoolProofs.Lawful eR eM} {clock : U64}
    (row after : conn.Conn B E) (now : U64) (syn : Bool)
    (wf : BurstRowWf lwE clock row) (tuple : HasFourTuple row.state)
    (_unheld : row.ecn.timer_hold = false)
    (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok after) :
    BurstRowWf lwE clock after ∧ ((after.state = .Closed ∨ after.state = .Listen) → after.timers = conn.Timers.NONE) ∧
      rowMssBudget after = rowMssBudget row := by
  obtain ⟨cold, iss, start, una, next, sendMax, limit, cfg, bounded, _, floor, kaFrom, _, checksum, loss⟩ := wf.ft tuple
  unfold output.Conn.backoff_waiting_first at run
  rw [TcpLayerTier1.waiting_first_ecn_read, bind_ok] at run
  obtain ⟨rtt, expiry, run⟩ := bind_ok_inv run
  obtain ⟨rto, _, run⟩ := bind_ok_inv run
  simp only [lift, bind_ok] at run
  let pending : conn.Conn B E :=
    { row with
      incarnation.rtt := rtt
      incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil row.send syn
      incarnation.congestion.recover := row.incarnation.send.una
      incarnation.timers.retransmit := core.num.U64.saturating_add now rto
      incarnation.keep_alive_owed := conn.KeepAlive.No }
  have selected := RttProofs.tcp_expire_spec row.rtt_config row.rtt syn cfg bounded
  rw [expiry] at selected
  have rttRead : RttProofs.tcp rtt =
      RttSpec.FiniteTcp.expire ⟨RttProofs.config row.rtt_config, cfg⟩ (RttProofs.tcp row.rtt) syn := by
    simpa using selected
  have boundedNext : (RttProofs.tcp rtt).Bounded := by
    rw [rttRead]
    exact rtt_expire_bounded _ _ _ bounded
  have rttNext : (RttProofs.tcp rtt).rto = min RttSpec.clockLimit
      (match (RttProofs.config row.rtt_config).maximum with
      | none => max (RttProofs.config row.rtt_config).minimum (2 * row.rtt.rto.val)
      | some cap => min cap (max (RttProofs.config row.rtt_config).minimum (2 * row.rtt.rto.val))) := by
    rw [rttRead, RttFacts.expire_eq]
    rfl
  have floorNext : 1000 ≤ rtt.rto.val := by
    change 1000 ≤ (RttProofs.tcp rtt).rto
    rw [rttNext]
    have clockFloor : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
    have cfgFloor : 1000 ≤ (RttProofs.config row.rtt_config).minimum := floor
    refine le_min clockFloor ?_
    cases ceiling : (RttProofs.config row.rtt_config).maximum with
    | none => exact le_max_of_le_left cfgFloor
    | some cap =>
      have cfgCap := (cfg.2.2.2 cap ceiling).2
      exact le_min (cfgFloor.trans (cfg.2.2.1.trans cfgCap)) (le_max_of_le_left cfgFloor)
  have capNext : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → rtt.rto.val ≤ cap := by
    intro cap ceiling
    change (RttProofs.tcp rtt).rto ≤ cap
    rw [rttNext, ceiling]
    exact min_le_of_right_le (min_le_left _ _)
  have shape : ∃ (ko : conn.KeepAlive) (timers : conn.Timers) (ka ut : U64),
      after = { pending with
        incarnation.keep_alive_owed := ko
        incarnation.timers := timers
        incarnation.keep_alive_at := ka
        incarnation.user_timeout_at := ut } ∧
      timers.idle.val = min ka.val ut.val ∧
      (row.idle = .Off → ka = seq.FAR ∧ ut = seq.FAR ∧ ko = conn.KeepAlive.No) ∧
      ka.val = keepAliveDeadline { pending with incarnation.keep_alive_owed := ko } ∧
      ut.val = userTimeoutDeadline pending := by
    change (do
      let active ← alive.Conn.idle_on iR iM eR eM pending
      if active then do
        let s1 ← alive.Conn.arm_idle iR iM eR eM pending
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.keep_alive_due iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1
      else ok pending) = ok after at run
    by_cases off : row.idle = .Off
    · have inactive : alive.Conn.idle_on iR iM eR eM pending = ok false := by
        change (match row.idle with | .Off => ok false | .On => ok true) = _
        rw [off]
      rw [inactive, bind_ok] at run
      obtain rfl := ok_inj run
      obtain ⟨kaFar, utFar⟩ := wf.idle_exact.2.1 off
      obtain ⟨kaOff, utOff⟩ := wf.idle_off_iff.1 off
      refine ⟨conn.KeepAlive.No, pending.timers, pending.keep_alive_at, pending.user_timeout_at, rfl,
        wf.idle_exact.1, (fun _ => ⟨kaFar, utFar, rfl⟩), ?_, ?_⟩
      · change row.keep_alive_at.val = _
        rw [kaFar]
        simp [keepAliveDeadline, pending, conn.Conn.keep_alive_ms, kaOff]
      · change row.user_timeout_at.val = _
        rw [utFar]
        simp [userTimeoutDeadline, pending, conn.Conn.user_timeout_ms, utOff]
    · have on : row.idle = .On := by
        cases state : row.idle
        · exact (off state).elim
        · rfl
      have active : alive.Conn.idle_on iR iM eR eM pending = ok true := by
        change (match row.idle with | .Off => ok false | .On => ok true) = _
        rw [on]
      rw [active, bind_ok] at run
      obtain ⟨ko, -, armRun⟩ :=
        TcpLayerTopTimersBackoffIdle.backoff_idle_tail iR iM eR eM pending after now rfl run
      obtain ⟨ka, ut, idleClock, wake, result, kaRead, utRead, idleRead, _⟩ :=
        TcpLayerTopTimersTickRow.arm_idle_spec iR iM eR eM
          { pending with incarnation.keep_alive_owed := ko } (fun _ => iss)
      have final := ok_inj (armRun.symm.trans result)
      exact ⟨ko, { pending.timers with idle := idleClock, wake }, ka, ut,
        final, idleRead, fun h => (off h).elim, kaRead, utRead⟩
  obtain ⟨ko, timers, ka, ut, shape, idleRead, disabled, kaRead, utRead⟩ := shape
  subst shape
  let armed : conn.Conn B E :=
    { pending with
      incarnation.keep_alive_owed := ko
      incarnation.timers := timers
      incarnation.keep_alive_at := ka
      incarnation.user_timeout_at := ut }
  change BurstRowWf lwE clock armed ∧ ((armed.state = .Closed ∨ armed.state = .Listen) → armed.timers = conn.Timers.NONE) ∧
    rowMssBudget armed = rowMssBudget row
  have active : ¬ (armed.state = .Closed ∨ armed.state = .Listen) := by
    change ¬ (row.state = .Closed ∨ row.state = .Listen)
    rintro (st | st) <;> simp [HasFourTuple, st] at tuple
  have idleOk : IdleDeadlineOk armed := by
    have snd : HasFourTuple armed.state → armed.send.iss.val ≤ armed.send.una.val := fun _ => iss
    refine ⟨idleRead, ?_, ?_, ?_⟩
    · rw [kaDeadline_eq_keepAliveDeadline]
      exact le_of_eq kaRead
    · rw [utDeadline_eq_userTimeoutDeadline armed snd]
      exact le_of_eq utRead
    · intro _ ho
      change row.incarnation.idle = .On
      cases hi : row.incarnation.idle with
      | Off =>
        have hno := (disabled hi).2.2
        change ko = conn.KeepAlive.Owed at ho
        rw [hno] at ho
        cases ho
      | On => rfl
  refine ⟨{
    ka_ms_ok := wf.ka_ms_ok
    ut_ms_ok := wf.ut_ms_ok
    idle_off_iff := wf.idle_off_iff
    idle_off_ka := fun h => (disabled h).1
    closed_wake := fun h => (active (Or.inl h)).elim
    listen_wake := fun h => (active (Or.inr h)).elim
    reopen_tw := wf.reopen_tw
    idle_exact := ⟨idleRead, fun h => ⟨(disabled h).1, (disabled h).2.1⟩, fun _ => ⟨kaRead, utRead⟩⟩
    ft := fun _ => ⟨cold, iss, start, una, next, sendMax, limit, cfg, boundedNext, floorNext,
      floor, kaFrom, idleOk, checksum, loss⟩
    now_le := wf.now_le
    rto_cap := fun _ => capNext }, (fun h => (active h).elim), rfl⟩

private theorem retransmit_timeout_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.state)
    (waitUnheld : row.send.max = row.send.una → row.ecn.timer_hold = false)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧
    ((row'.state = .Closed ∨ row'.state = .Listen) → row'.timers = conn.Timers.NONE) ∧
      rowMssBudget row' ≤ rowMssBudget row := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  let before := TcpLayerTopTimersTickRto.clearLimitedTransmit row
  have cleared : conn.Conn.clear_limited_transmit iR iM eR eM row = ok before :=
    TcpLayerTopTimersTickRto.clearLimitedTransmit_run iR iM eR eM row
  unfold output.Conn.retransmit_timeout at h
  rw [cleared, bind_ok] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨settings, _⟩, readSettings, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have settingsSame : settings = row.settings := by
    split at readSettings <;> exact (Prod.mk.inj (ok_inj readSettings)).1.symm
  subst settings
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨count, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨maskR1, advised, negative, settingsNow, reports⟩, advice, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have settingsNowSame : settingsNow = row.settings := by
    split at advice
    · obtain ⟨⟨_, _, newSettings, _⟩, marked, tail⟩ := bind_ok_inv advice
      simp only [uncurry_apply_pair] at tail
      have keep := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj tail)).2).2).2).1.symm
      rw [keep]
      split at marked
      · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj marked)).2).2).1.symm
      · simp only [lift, bind_ok] at marked
        obtain ⟨_, _, marked⟩ := bind_ok_inv marked
        obtain ⟨_, _, marked⟩ := bind_ok_inv marked
        exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj marked)).2).2).1.symm
    · exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (ok_inj advice)).2).2).2).1.symm
  have txMask : (maskR1.val &&& conn.COLD_TX.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) := by
    have limited : (before.incarnation.cold_mask.val &&& conn.COLD_TX.val) =
        (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) := by
      unfold before TcpLayerTopTimersTickRto.clearLimitedTransmit
      dsimp only
      split
      · rw [UScalar.val_and, Nat.and_assoc]
        have disjoint : (~~~conn.COLD_LIMITED).val &&& conn.COLD_TX.val = conn.COLD_TX.val := by
          unfold conn.COLD_LIMITED conn.COLD_TX
          decide
        rw [disjoint]
      · rfl
    split at advice
    · obtain ⟨⟨mask, _, _, _⟩, marked, tail⟩ := bind_ok_inv advice
      rw [← (Prod.mk.inj (ok_inj tail)).1]
      split at marked
      · rw [← (Prod.mk.inj (ok_inj marked)).1]
        exact limited
      · simp only [lift, bind_ok] at marked
        obtain ⟨_, _, marked⟩ := bind_ok_inv marked
        obtain ⟨_, _, marked⟩ := bind_ok_inv marked
        rw [← (Prod.mk.inj (ok_inj marked)).1, UScalar.val_or, Nat.and_or_distrib_right]
        have disjoint : conn.COLD_RX.val &&& conn.COLD_TX.val = 0 := by
          unfold conn.COLD_RX conn.COLD_TX
          decide
        rw [disjoint, Nat.or_zero]
        exact limited
    · rw [← (Prod.mk.inj (ok_inj advice)).1]
      exact limited
  subst settingsNow
  split at h
  · obtain ⟨⟨state, synRecv⟩, readState, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    have stateRead : state = row.state ∧ synRecv = (match row.state with | .SynReceived => true | _ => false) := by
      cases st : row.state <;> rw [show before.incarnation.state = _ from st] at readState <;>
        exact ⟨(Prod.mk.inj (ok_inj readState)).1.symm, (Prod.mk.inj (ok_inj readState)).2.symm⟩
    obtain ⟨rfl, synRead⟩ := stateRead
    obtain ⟨hasSaved, savedRun, h⟩ := bind_ok_inv h
    split at h
    · rename_i savedBranch
      have parts := (Bool.and_eq_true _ _).mp savedBranch
      obtain ⟨syn, fromTw⟩ := (Bool.and_eq_true _ _).mp parts.1
      have present := parts.2
      have synState : row.state = .SynReceived := by
        rw [synRead] at syn
        cases st : row.state <;> simp [st] at syn
        rfl
      have actualSaved : ∃ sv, row.reopen.saved = some sv := by
        subst hasSaved
        unfold conn.ReopenState.has_saved at savedRun
        change (match row.reopen.saved with | none => _ | some _ => _) = _ at savedRun
        cases record : row.reopen.saved with
        | none => simp [record] at savedRun
        | some sv => exact ⟨sv, rfl⟩
      obtain ⟨sv, saved⟩ := actualSaved
      let restoring : conn.Conn B E := { before with
        incarnation.state := row.state
        incarnation.cold_mask := maskR1
        incarnation.retrans.retransmissions := count
        incarnation.retrans.r1_advised := advised
        incarnation.retrans.negative_advice_owed := negative
        reports := reports }
      obtain ⟨mask, run, _, refresh⟩ :=
        TcpLayerTopTimersTickRto.restore_time_wait_refresh_spec iR iM eR eM restoring sv saved
      unfold arrive.Conn.restore_time_wait_at at h
      erw [run, bind_ok] at h
      obtain ⟨due, _, h⟩ := bind_ok_inv h
      have savedWf := hwf.reopen_tw synState fromTw saved
      have restored := restored_burst_wf iR iM eR eM (lwE := lwE) (now := now)
        restoring sv mask savedWf hwf.now_le refresh
      cases due
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain rfl := ok_inj h
        refine ⟨restored, (by rintro (finished | finished) <;> cases finished), ?_⟩
        change sv.agreed.send_mss.val + 0 ≤ rowMssBudget row
        simp only [rowMssBudget, saved, Option.map_some, Option.getD_some]
        omega
      · simp only [↓reduceIte] at h
        obtain ⟨_, closed, _, closeRun, closeShape, _, noneSaved, _, _⟩ :=
          TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
        rw [closeRun] at h
        obtain rfl := ok_inj h
        rw [closeShape]
        refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl restored.idle_off_iff hwf.now_le,
          (fun _ => rfl), ?_⟩
        simp [rowMssBudget, noneSaved]
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨_, listener, _, run, shape, _, _, _, noneSaved⟩ :=
          TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM _
        rw [run] at h
        obtain rfl := ok_inj h
        rw [shape]
        refine ⟨stopped_burst_wf (Or.inr rfl) rfl rfl rfl hwf.idle_off_iff hwf.now_le,
          (fun _ => rfl), ?_⟩
        simp [rowMssBudget, noneSaved]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, closed, _, run, shape, _, noneSaved, _, _⟩ :=
          TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
        rw [run] at h
        obtain rfl := ok_inj h
        rw [shape]
        refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl hwf.idle_off_iff hwf.now_le,
          (fun _ => rfl), ?_⟩
        simp [rowMssBudget, noneSaved]
  · split at h
    · rename_i emptyFlight
      let marked : conn.Conn B E := { before with
        incarnation.cold_mask := maskR1
        incarnation.retrans.retransmissions := count
        incarnation.retrans.r1_advised := advised
        incarnation.retrans.negative_advice_owed := negative
        reports := reports }
      have markShape : marked = { row with
          incarnation.cold_mask := maskR1
          incarnation.retrans := marked.incarnation.retrans
          incarnation.send_cold := marked.incarnation.send_cold
          reports := reports } := by
        rfl
      have txSame : coldTx marked = coldTx row := rfl
      have markedCold : ColdTxSound marked := by
        intro active
        rw [txSame] at active
        exact fun no => hcm active (txMask ▸ no)
      have markedWf : BurstRowWf lwE now marked := by
        rw [markShape]
        refine { hwf with ft := ?_ }
        intro tuple
        obtain ⟨_, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
          hwf.ft tuple
        exact ⟨markShape ▸ markedCold, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
          a13, a14, a15⟩
      obtain ⟨wellFormed, stopped, agrees⟩ :=
        waiting_backoff_preserves_wf iR iM eR eM marked row' now _ markedWf hft
          (waitUnheld emptyFlight) h
      exact ⟨wellFormed, stopped, le_of_eq agrees⟩
    · rename_i noFlightZero
      have hgt : row.send.una.val < row.send.max.val := by
        refine Nat.lt_of_le_of_ne huna_mx ?_
        intro equal
        apply noFlightZero
        exact (UScalar.eq_of_val_eq equal).symm
      obtain ⟨r1, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨a_ag, c_cc, _, c1_cc, settingsTail⟩, hac, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have mssFrame : a_ag.send_mss = row.agreed.send_mss := by
        have keep (p q : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings) :
            p = q → p.1.send_mss = q.1.send_mss :=
          congrArg (fun x : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings =>
            x.1.send_mss)
        split at hac
        · obtain ⟨_, _, hac⟩ := bind_ok_inv hac
          exact (keep _ _ (ok_inj hac)).symm
        · obtain ⟨⟨_, _⟩, _, hac⟩ := bind_ok_inv hac
          simp only [uncurry_apply_pair] at hac
          obtain ⟨_, _, hac⟩ := bind_ok_inv hac
          obtain ⟨_, _, hac⟩ := bind_ok_inv hac
          obtain ⟨⟨_, _⟩, _, hac⟩ := bind_ok_inv hac
          simp only [uncurry_apply_pair] at hac
          obtain ⟨_, _, hac⟩ := bind_ok_inv hac
          exact (keep _ _ (ok_inj hac)).symm
      have settingsTailSame : settingsTail = row.settings := by
        have keep (p : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings)
            (q : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings) :
            p = q → p.2.2.2.2 = q.2.2.2.2 := congrArg (fun x : conn.Agreed × congestion.Congestion × Bool × conn.Cc × conn.Settings =>
              x.2.2.2.2)
        split at hac
        · obtain ⟨_, _, hac⟩ := bind_ok_inv hac
          exact (keep _ _ (ok_inj hac)).symm
        · obtain ⟨⟨_, _⟩, _, hac⟩ := bind_ok_inv hac
          simp only [uncurry_apply_pair] at hac
          obtain ⟨_, _, hac⟩ := bind_ok_inv hac
          obtain ⟨_, _, hac⟩ := bind_ok_inv hac
          obtain ⟨⟨_, _⟩, _, hac⟩ := bind_ok_inv hac
          simp only [uncurry_apply_pair] at hac
          obtain ⟨_, _, hac⟩ := bind_ok_inv hac
          exact (keep _ _ (ok_inj hac)).symm
      subst settingsTail
      obtain ⟨self1, href, h⟩ := bind_ok_inv h
      obtain ⟨hm_eq, hcm1⟩ := refresh_cold_mask_coldTx iR iM eR eM _ self1 href
      obtain ⟨t, ht, h⟩ := bind_ok_inv h
      obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r4, hr4, h⟩ := bind_ok_inv h
      have r4Cases : r4 = .First ∨ r4 = .No := by
        split at hr4
        · exact Or.inl (ok_inj hr4).symm
        · exact Or.inr (ok_inj hr4).symm
      obtain ⟨i5_rto, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      obtain rfl := ok_inj h
      let i6_ret := core.num.U64.saturating_add now i5_rto
      have hi3_eq : i3 = if row.send.una = row.send.iss then self1.send.iss else self1.send.una := by
        have same : before.incarnation.send = row.incarnation.send := rfl
        rw [same] at hi3
        change i3 = if row.incarnation.send.una = row.incarnation.send.iss then
          self1.incarnation.send.iss else self1.incarnation.send.una
        split at hi3 <;> rename_i hs
        · rw [ite_eq_left hs]
          exact (ok_inj hi3).symm
        · rw [ite_eq_right hs]
          exact (ok_inj hi3).symm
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
      let updated : conn.Conn B E :=
        { self1 with
          incarnation.resend := r4
          incarnation.timers := { self1.timers with retransmit := i6_ret, persist := seq.FAR }
          incarnation.send.next := i3
          incarnation.rtt := t }
      change BurstRowWf lwE now updated ∧
        ((updated.state = .Closed ∨ updated.state = .Listen) → updated.timers = conn.Timers.NONE) ∧
        rowMssBudget updated ≤ rowMssBudget row
      have hst_out : updated.state = row.state := by change self1.state = _; rw [hm_eq]
      have hcm_out : ColdTxSound updated := by
        intro hct
        exact hcm1 (by simpa [coldTx, updated] using hct)
      have maxSame : updated.send.max = row.send.max := by change self1.send.max = _; rw [hm_eq]
      have unaSame : updated.send.una = row.send.una := by change self1.send.una = _; rw [hm_eq]
      have hka_d_eq : keepAliveDeadline updated = keepAliveDeadline row := by
        have hne : row.send.max ≠ row.send.una := fun eq => by
          have same := congrArg UScalar.val eq
          omega
        have updatedNe : updated.send.max ≠ updated.send.una := by rwa [maxSame, unaSame]
        simp [keepAliveDeadline, hne, updatedNe]
      have hut_d_eq : userTimeoutDeadline updated = userTimeoutDeadline row := by
        have ims : updated.user_timeout_ms = row.user_timeout_ms := by change self1.user_timeout_ms = _; rw [hm_eq]
        have window : updated.send.window = row.send.window := by change self1.send.window = _; rw [hm_eq]
        have iss : updated.send.iss = row.send.iss := by change self1.send.iss = _; rw [hm_eq]
        have probe : updated.probe_answered = row.probe_answered := by change self1.probe_answered = _; rw [hm_eq]
        have since : updated.outstanding_since = row.outstanding_since := by change self1.outstanding_since = _; rw [hm_eq]
        unfold userTimeoutDeadline
        simp only [ims, hst_out, window, iss, probe, since, unaSame, maxSame, hgt, ite_true]
      have settingsRead : updated.settings = row.settings := by change self1.settings = _; rw [hm_eq]
      have idleRead : updated.idle = row.idle := by change self1.idle = _; rw [hm_eq]
      have nowRead : updated.now = row.now := by change self1.now = _; rw [hm_eq]
      have reopenRead : updated.reopen = row.reopen := by change self1.reopen = _; rw [hm_eq]
      have kaRead : updated.keep_alive_at = row.keep_alive_at := by change self1.keep_alive_at = _; rw [hm_eq]
      have utRead : updated.user_timeout_at = row.user_timeout_at := by change self1.user_timeout_at = _; rw [hm_eq]
      have kaFrom : updated.keep_alive_from = row.keep_alive_from := by change self1.keep_alive_from = _; rw [hm_eq]
      have kaOwed : updated.keep_alive_owed = row.keep_alive_owed := by change self1.keep_alive_owed = _; rw [hm_eq]
      have cfgRead : updated.rtt_config = row.rtt_config := by change self1.rtt_config = _; rw [hm_eq]
      have idleTimerRead : updated.timers.idle = row.timers.idle := by
        change self1.timers.idle = _; rw [hm_eq]
      have snd : updated.send = { row.send with next := i3 } := by
        change { self1.send with next := i3 } = _
        rw [hm_eq]
      have sndNext : updated.send.next = if row.send.una = row.send.iss then row.send.iss else row.send.una := by
        rw [snd]
        exact hi3_eq.trans (by rw [hm_eq])
      have au : updated.send.iss.val ≤ updated.send.una.val := by rw [snd]; exact hiss
      have idleDeadline : IdleDeadlineOk updated :=
        retransmit_timeout_idle_ok row updated hidle hiss hgt idleTimerRead kaRead utRead
          kaOwed idleRead hst_out
          (by change updated.send.iss = _; rw [snd]) unaSame maxSame
          (by change updated.send.window = _; rw [snd])
          (congrArg conn.Settings.user_timeout_ms settingsRead)
          (by change self1.probe_answered = _; rw [hm_eq])
          (by change self1.outstanding_since = _; rw [hm_eq])
      have sameKA : updated.keep_alive_ms = row.keep_alive_ms :=
        congrArg conn.Settings.keep_alive_ms settingsRead
      have sameUT : updated.user_timeout_ms = row.user_timeout_ms :=
        congrArg conn.Settings.user_timeout_ms settingsRead
      have checksum : TxChecksumAndMtuOk updated := by
        change TxChecksumAndMtuOk self1
        unfold TxChecksumAndMtuOk at htx ⊢
        rwa [hm_eq]
      have noStop : ¬ (updated.state = .Closed ∨ updated.state = .Listen) := by
        rw [hst_out]
        rintro (st | st) <;> simp [HasFourTuple, st] at hft
      refine ⟨{
        ka_ms_ok := ?_
        ut_ms_ok := ?_
        idle_off_iff := ?_
        idle_off_ka := ?_
        closed_wake := fun hc => (noStop (Or.inl hc)).elim
        listen_wake := fun hl => (noStop (Or.inr hl)).elim
        reopen_tw := ?_
        idle_exact := ?_
        ft := ?_
        now_le := ?_
        rto_cap := ?_ }, (fun st => (noStop st).elim), ?_⟩
      · rw [hst_out, sameKA]
        exact hwf.ka_ms_ok
      · rw [hst_out, sameUT]
        exact hwf.ut_ms_ok
      · rw [idleRead, sameKA, sameUT]
        exact hwf.idle_off_iff
      · rw [idleRead, kaRead]
        exact hwf.idle_off_ka
      · rw [hst_out, reopenRead]
        exact hwf.reopen_tw
      · rw [idleRead, idleTimerRead, kaRead, utRead, hka_d_eq, hut_d_eq]
        exact hwf.idle_exact
      · intro _
        refine ⟨hcm_out, au, ?_, ?_, ?_, ?_, ?_, ?_, ht_bnd, ht_ge, ?_, ?_,
          idleDeadline, checksum, ?_⟩
        · have issSame : updated.send.iss = row.send.iss := by rw [snd]
          rw [sndNext, issSame]
          split
          · exact le_refl _
          · exact hiss
        · intro _
          rw [sndNext, unaSame]
          split
          · rename_i same
            rw [same]
          · rfl
        · rw [sndNext, maxSame]
          split <;> first | exact le_trans hiss huna_mx | exact huna_mx
        · rw [unaSame, maxSame]
          exact huna_mx
        · rw [maxSame]
          exact hmax_lt
        · rw [cfgRead]
          exact hcfg
        · rw [cfgRead]
          exact hmin
        · rw [kaFrom]
          exact hka_le
        · intro _ loss
          change r4 = .Lost at loss
          rcases r4Cases with same | same <;> rw [same] at loss <;> cases loss
      · rw [nowRead]
        exact hwf.now_le
      · intro _ cap maximum
        rw [cfgRead] at maximum
        have cfgCap : (RttProofs.config self1.rtt_config).maximum = some cap := by rwa [hm_eq]
        change t.rto.val ≤ cap
        change (RttProofs.tcp t).rto ≤ cap
        rw [hsp', RttFacts.expire_eq]
        rw [cfgCap]
        exact min_le_of_right_le (min_le_left _ _)
      · apply le_of_eq
        apply rowMssBudget_eq hst_out _ (congrArg conn.ReopenState.saved reopenRead)
        change self1.agreed.send_mss = _
        rw [hm_eq]
        exact mssFrame

private theorem tick_preserves_ft_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE clk row)
    (hclk_le : clk.val ≤ now.val)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧ rowMssBudget row' ≤ rowMssBudget row := by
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
      obtain ⟨b, run, due⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec iR iM eR eM { row with now := i0 } now
      rw [run] at htw
      obtain rfl := ok_inj htw
      cases b
      · rfl
      · have tw := (due.1 rfl).1
        change row.state = .TimeWait at tw
        rcases hcl_or_li with inactive | inactive <;> rw [inactive] at tw <;> cases tw
    obtain ⟨bw, hbw, h⟩ := bind_ok_inv h
    have hbw_f : bw = false := by
      unfold seq.reached at hbw; rw [hwake] at hbw
      have := ok_inj hbw; simp at this; exact this
    subst htw_f; subst hbw_f
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
      hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi0_le, hwf_now.rto_cap⟩, le_refl _⟩
  have hclose_wf : ∀ {c1 c2}, arrive.Conn.close_row iR iM eR eM c1 = ok c2 →
      c1.keep_alive_ms = row.keep_alive_ms → c1.user_timeout_ms = row.user_timeout_ms →
      c1.idle = row.idle → c1.now.val ≤ now.val →
      BurstRowWf lwE now c2 ∧ rowMssBudget c2 ≤ rowMssBudget row := by
    intro c1 c2 hcl hka1 hut1 hid1 hnow1
    obtain ⟨_, closed, _, run, shape, _, noneSaved, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM c1
    rw [run] at hcl
    obtain rfl := ok_inj hcl
    rw [shape]
    refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl ?_ hnow1, ?_⟩
    · change c1.idle = .Off ↔ c1.keep_alive_ms = seq.FAR ∧ c1.user_timeout_ms = seq.FAR
      rw [hid1, hka1, hut1]
      exact hwf_now.idle_off_iff
    · simp [rowMssBudget, noneSaved]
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
              if (decide (self1.incarnation.send.max = self1.incarnation.send.una) &&
                  self1.incarnation.ecn.timer_hold) = true then
                TcpLayerTopTimersTickRto.tickEcnReleaseNative iR iM eR eM self1 now
              else output.Conn.retransmit_timeout iR iM eR eM self1 now
            else ok self1
          let b3 ← seq.reached self2.timers.ack now
          let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (self2.ack_owed, self2.timers.ack)
          let b5 ← seq.reached self2.timers.persist now
          let i2 ← conn.Conn.unsent iR iM eR eM { self2 with incarnation.ack_owed := b4, incarnation.timers.ack := i1 }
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
          let i3 ← if b5 && (((i2 = 0#u64) || (self2.send.max != self2.send.una)) || b6)
            then ok seq.FAR else ok self2.timers.persist
          let t ← conn.Timers.settle { self2.timers with persist := i3, ack := i1 }
          ok { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t }) = ok row' →
      BurstRowWf lwE now row' ∧ rowMssBudget row' ≤ rowMssBudget row := by
    intro i_now tw_due hi hb
    cases tw_due with
    | true => simp only [↓reduceIte] at hb; exact hclose_wf hb rfl rfl rfl hi
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨b1, self1⟩, hidle_due, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      have hwf_row0 : BurstRowWf lwE now { row with owes := true, now := i_now } :=
        ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
          hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi, hwf_now.rto_cap⟩
      obtain ⟨hwf1, hft1, mss1⟩ := idle_due_preserves_wf iR iM eR eM lwE now _ self1 b1 hwf_row0 hft hidle_due
      cases b1 with
      | true => simp only [↓reduceIte] at hb; obtain rfl := ok_inj hb; exact ⟨hwf1, mss1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        have hft1' := hft1 rfl
        obtain ⟨b2, _, hb⟩ := bind_ok_inv hb
        obtain ⟨self2, hself2, hb⟩ := bind_ok_inv hb
        have hwf2_all : BurstRowWf lwE now self2 ∧
            ((self2.state = .Closed ∨ self2.state = .Listen) → self2.timers = conn.Timers.NONE) ∧
            rowMssBudget self2 ≤ rowMssBudget self1 := by
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself2; obtain rfl := ok_inj hself2
            exact ⟨hwf1, (by rintro (hcl | hli) <;> simp [HasFourTuple, *] at hft1'), le_refl _⟩
          | true =>
            simp only [↓reduceIte] at hself2
            split at hself2
            swap
            · rename_i noHold
              refine retransmit_timeout_preserves_wf iR iM eR eM lwE now self1 self2 hwf1 hft1' ?_ hself2
              intro empty
              apply Bool.eq_false_iff.mpr
              simpa only [empty, decide_true, Bool.true_and] using noHold
            · rw [TcpLayerTopTimersTickRto.tickEcnRelease_native_eq] at hself2
              have refreshed {deadline : U64} {ecn : conn.EcnState} {ready : conn.Conn B E}
                  (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
                    { self1 with
                      incarnation.timers.retransmit := deadline
                      incarnation.ecn := ecn } = ok ready) :
                  BurstRowWf lwE now ready ∧ HasFourTuple ready.state ∧
                    rowMssBudget ready = rowMssBudget self1 := by
                obtain ⟨hm_eq, hcm2⟩ := refresh_cold_mask_coldTx iR iM eR eM _ ready refresh
                obtain ⟨_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf1.ft hft1'
                refine ⟨⟨by rw [hm_eq]; exact hwf1.ka_ms_ok,
                  by rw [hm_eq]; exact hwf1.ut_ms_ok,
                  by rw [hm_eq]; exact hwf1.idle_off_iff,
                  fun hi => by rw [hm_eq]; exact hwf1.idle_off_ka (by rw [hm_eq] at hi; exact hi),
                  fun hcl => by rw [hm_eq] at hcl; change self1.state = .Closed at hcl; simp [HasFourTuple, hcl] at hft1',
                  fun hli => by rw [hm_eq] at hli; change self1.state = .Listen at hli; simp [HasFourTuple, hli] at hft1',
                  fun hsr hftw hact => by
                    rw [hm_eq] at hsr hftw hact
                    exact hwf1.reopen_tw hsr hftw hact,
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
                    by rw [hm_eq]; exact hwf1.now_le,
                    by rw [hm_eq]; exact hwf1.rto_cap⟩,
                  by rw [hm_eq]; exact hft1', by rw [hm_eq]; rfl⟩
              have keptResult {ready : conn.Conn B E} (wf : BurstRowWf lwE now ready)
                  (four : HasFourTuple ready.state) (budget : rowMssBudget ready = rowMssBudget self1) :
                  BurstRowWf lwE now ready ∧
                    ((ready.state = .Closed ∨ ready.state = .Listen) → ready.timers = conn.Timers.NONE) ∧
                    rowMssBudget ready ≤ rowMssBudget self1 :=
                ⟨wf, (by rintro (hcl | hli) <;> simp [HasFourTuple, *] at four), budget.le⟩
              cases marker : self1.retrans.first_handoff with
              | None =>
                rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff iR iM eR eM self1 now marker] at hself2
                obtain ⟨wf, four, budget⟩ := refreshed hself2
                exact keptResult wf four budget
              | Deferred =>
                obtain ⟨mask, deadline, _, refresh, selection⟩ :=
                  TcpLayerTopTimersTickRto.tickEcnRelease_deferred_step iR iM eR eM self1 now marker
                rw [selection] at hself2
                obtain ⟨wf, four, budget⟩ := refreshed refresh
                split at hself2
                · obtain ⟨resultWf, stopped, decreases⟩ :=
                    retransmit_timeout_preserves_wf iR iM eR eM lwE now _ self2 wf four
                      (fun _ => TcpLayerTopTimersTickRto.deferredReleaseEcn_hold_cleared self1 deadline now)
                      hself2
                  exact ⟨resultWf, stopped, decreases.trans budget.le⟩
                · obtain rfl := ok_inj hself2
                  exact keptResult wf four budget
        obtain ⟨hwf2, hcl2_none, mss2⟩ := hwf2_all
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
        have ht_ret : t.retransmit = self2.timers.retransmit := by
          unfold conn.Timers.settle at ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht
          rfl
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
        refine ⟨⟨fun hft2 hnt => hwf2.ka_ms_ok (hs2_eq ▸ hft2) (hs2_eq ▸ hnt),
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
               by unfold utDeadline; rw [hs2_eq]; exact a11.2.2.1, fun hnt ho => a11.2.2.2 (by change s ≠ .TimeWait at hnt; simpa only [hs2_eq, conn.Conn.state] using hnt) ho⟩,
              a12, fun hns hl => a13 (by rw [← hs2_eq]; exact hns) hl⟩,
          hwf2.now_le, (fun hft2 => hwf2.rto_cap (hs2_eq ▸ hft2))⟩, ?_⟩
        have same := rowMssBudget_eq (before := self2) (after :=
          { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t })
          hs2_eq rfl rfl
        rw [same]
        exact mss2.trans mss1
  unfold output.Conn.tick at h
  obtain ⟨i_now, hi_now, h⟩ := bind_ok_inv h
  have hi_le : i_now.val ≤ now.val := by
    split at hi_now <;> obtain rfl := ok_inj hi_now <;> first | exact le_refl _ | exact hwf_now.now_le
  obtain ⟨tw_due, _, h⟩ := bind_ok_inv h
  obtain ⟨bw, _, h⟩ := bind_ok_inv h
  cases bw with
  | true =>
    simp only [↓reduceIte] at h
    exact hbody i_now tw_due hi_le h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases tw_due with
    | true => simp only [↓reduceIte] at h; exact hbody i_now true hi_le h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := ok_inj h
      exact ⟨⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi_le, hwf_now.rto_cap⟩, le_refl _⟩

private theorem retransmission_allowed_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E) (flags : U8) (b : Bool)
    (hwf : BurstRowWf lwE clk row)
    (h : arrive.Conn.retransmission_allowed iR iM eR eM row flags now = ok (b, row')) :
    BurstRowWf lwE clk row' := by
  obtain ⟨allow, after, run, blocked, allowed⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM row flags now
  rw [run] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
  cases allow
  · rw [(blocked rfl).2]
    refine ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake,
      hwf.listen_wake, hwf.reopen_tw, hwf.idle_exact, ?_, hwf.now_le, hwf.rto_cap⟩
    intro tuple
    obtain ⟨cold, iss, start, una, next, sendMax, limit, cfg, rtt, floor, minRto, clock, idle, tx, _⟩ := hwf.ft tuple
    exact ⟨cold, iss, start, una, next, sendMax, limit, cfg, rtt, floor, minRto, clock, idle, tx,
      fun _ impossible => by cases impossible⟩
  · rw [(allowed rfl).1]
    exact hwf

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

/-! ## 3. `offer_burst_le` and loop-level `choose_len_retryBurst_le` -/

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
    BurstRowWf lwE clk c2 ∧ rowMssBudget c2 ≤ rowMssBudget c1 := by
  obtain ⟨_, closed, _, run, shape, _, noneSaved, _, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM c1
  rw [run] at hcl
  obtain rfl := ok_inj hcl
  rw [shape]
  refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl hwf.idle_off_iff hwf.now_le, ?_⟩
  simp [rowMssBudget, noneSaved]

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
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back0 = ok (o, s1)) :
    retryBurst mem s1 ≤ retryBurst mem s ∧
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
      have hb_rst := (offer_reset_burst_and_retry_le mem hRows s_mid s1 at_ (TcpLayerStepClock.clockAt now)
        o n hcnt_m hat h).2
      obtain ⟨hc_rst, _, hcnt_rst, hprep_rst, hoth_rst⟩ := offer_reset_facts mem hRows s_mid s1 at_ now o h
      have hread_mid_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_mid.rows at_ = ok (some row) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = _
        rw [hread_mid at_]; simp
      have hothers_mid j (different : j ≠ at_) :
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_mid.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _
        rw [hread_mid j]; simp [different]
      have hburst_mid : retryBurst mem s_mid ≤ retryBurst mem s := by
        have previous := burst_le_of_row_update mem (s := s) (s' := s_mid)
          rfl (le_refl _) (le_refl _) hcnt hcnt_m hat hrow0 hread_mid_eq hothers_mid (rowBurstLe_refl s.clock row)
        have mss := mssBudget_update mem (s := s) (s' := s_mid) hcnt hcnt_m hat hrow0 hread_mid_eq hothers_mid
        exact retryBurst_le mem previous (by omega)
      refine ⟨le_trans hb_rst hburst_mid, hc_rst, hcnt_rst.trans hcnt_m,
        fun ho j hj => ((hoth_rst ho).2.2.2.2 j hj).trans (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 _) j = _; rw [hread_mid j]; simp [hj]),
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
          have newCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_out.rows = ok n := by
            rw [hro]; exact hcnt3.trans hcnt
          have newRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_out.rows at_ = ok (some row4) := by
            rw [hro, hread3 at_]; simp
          have other j (different : j ≠ at_) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_out.rows j =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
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
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row4)) at_ = _
        rw [hread3 at_]
        simp
      · have noFrame : (finalCode != 1#u8) = true := by simp [hasFrame]
        simp only [noFrame, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨hburst_row4 _ rfl rfl rfl rfl rfl, hi_ge, hcnt3.trans hcnt,
          fun _ j hj => by
            change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row4)) j = _
            rw [hread3 j]
            simp [hj],
          fun _ hc => by cases hc⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
    have newRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = ok (some row) := by
      rw [hread1 at_]; simp
    have other j (different : j ≠ at_) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
      rw [hread1 j]; simp [different]
    have hb_le : retryBurst mem { s with rows := back0 (some row) } ≤ retryBurst mem s := by
      have previous := burst_le_of_row_update mem (s := s) (s' := { s with rows := back0 (some row) })
        rfl (le_refl _) (le_refl _) hcnt (hcnt1.trans hcnt) hat hrow0 newRead other (rowBurstLe_refl s.clock row)
      have mss := mssBudget_update mem (s := s) (s' := { s with rows := back0 (some row) })
        hcnt (hcnt1.trans hcnt) hat hrow0 newRead other
      exact retryBurst_le mem previous (by omega)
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
    (hwake : TcpLayerTier1.offerWakeActive row = true)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (o, s1)) :
    retryBurst mem s1 ≤ retryBurst mem s0 ∧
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
      · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) at_ = _ at hr0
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
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hwf_at : ∀ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) →
      BurstRowWf lwE s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    retryBurst mem s1 ≤ retryBurst mem s ∧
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
        have hcnt0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s0.rows = ok n := hc0.trans hcnt
        have hrow_s0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows at_ = ok (some row) := by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = _
          rw [hread0 at_]; simp
        have hoth0 : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows j =
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := fun j hj => by
          change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) j = _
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
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      retryBurst mem s1 ≤ retryBurst mem s ∧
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
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      UnvisitedWf mem lwE s count at_ seen →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      retryBurst mem s1 ≤ retryBurst mem s ∧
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
        have hloop' : Tcp.choose_len_loop0 mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (o, s1) := by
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
      Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      retryBurst mem s1 ≤ retryBurst mem s ∧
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
        have hloop' : Tcp.choose_len_loop1 mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (o, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        obtain ⟨hb3, hcnt3, hp3⟩ := ih s2 s1 now count nextAt seen1 o (by omega) hcnt2 (fun _ => hnext_lt) huv2 hloop'
        exact ⟨le_trans hb3 hb2, hcnt3, hp3⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨le_refl _, hcnt, fun _ hc => by cases hc⟩

theorem choose_len_retryBurst_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (n : Usize) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hdef_clk : s.deferred_mask ≠ 0#u8 → s.deferred_at.val ≤ s.clock.val)
    (hwf_all : ∀ i row, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) →
      BurstRowWf lwE s.clock row)
    (hfar : s.clock.val < seq.FAR.val)
    (h : Tcp.choose_len mem s now = ok (o, s1)) :
    retryBurst mem s1 ≤ retryBurst mem s ∧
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
    have hs2_props : retryBurst mem s2 ≤ retryBurst mem s_st ∧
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

theorem prepare_some_retry_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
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
  obtain ⟨bound, ready⟩ := prepare_some_retry_spec now hd hRel hprep
  exact ⟨burst_le_of_retryBurst_le mem bound, ready⟩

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
      (fun row' hsent => sent_burst_lt _ _ _ _ (effNow s' now) (rowAtClock (effNow s' now) row) row' s'.built
        (lt_of_le_of_lt hready.next_max hready.max_lt) hready.max_lt hready.iss_una hready.iss_next
        hready.next_max hready.una_max hready.rto_ge hready.ka_ms_ok hready.ut_ms_ok hready.idle_ok
        (hready.plan_facts.at_clock (effNow s' now)) hsent)
      hemit) hb

/-- A too-large refusal checks the selected row against the path MTU `pmtu`.
A smaller MSS leaves that row ready for another preparation. -/
private theorem too_large_chosen_row_readback {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s after : Tcp M Bf Rn Rw Ow}
    {now : U64} {pmtu : U32} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (selected : s.prepared = .Row i)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back))
    (run : Tcp.too_large_chosen mem s now pmtu = ok after) :
    ∃ checked,
      icmp.Conn.path_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row pmtu 0#u16 0#u16 = ok checked ∧
      (if checked.incarnation.agreed.send_mss < row.incarnation.agreed.send_mss then
        ok { s with rows := back (some checked), prepared := .Nothing }
      else Tcp.unsent_chosen mem { s with rows := back (some checked) } now) = ok after := by
  unfold Tcp.too_large_chosen at run
  rw [selected] at run
  simp only [read, bind_ok, uncurry_apply_pair] at run
  obtain ⟨checked, mtu, run⟩ := bind_ok_inv run
  refine ⟨checked, mtu, ?_⟩
  simpa only [selected] using run

/-- A resized refusal keeps the send and retransmit state available for a retry.
A terminal refusal runs the same logical send bookkeeping as before. -/
private theorem too_large_prepared_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s after : Tcp M Bf Rn Rw Ow} {i len : Usize} {old : conn.Conn Bf Rn} {now : U64} {pmtu : U32}
    (selected : s.prepared = .Row i) (present : SlotSome mem s i old)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built len)
    (run : Tcp.too_large_chosen mem s now pmtu = ok after) :
    retryBurst mem after < retryBurst mem s ∧
    ((∃ row, SlotSome mem after i row ∧ row.agreed.send_mss.val < old.agreed.send_mss.val ∧
      row.send = old.send ∧ row.rtt = old.rtt ∧ row.timers = old.timers ∧
      row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧ after.prepared = .Nothing) ∨
     ((0 < s.built.plan.text.val ∨
       (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ row, SlotSome mem after i row ∧ row.rtt = old.rtt ∧
      old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ after.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)))) := by
  obtain ⟨n, counted, bound, observed⟩ := present
  obtain ⟨o, back, read, edit⟩ := storage.1 s.rows i
  rw [observed] at read
  obtain rfl := ok_inj read
  obtain ⟨checked, mtu, tail⟩ := too_large_chosen_row_readback selected edit run
  obtain ⟨candidate, calculated, shape⟩ :=
    TcpLayerTopHandshakeIcmpSpecs.path_mtu_spec _ _ _ _ old _ _ _
  obtain rfl := ok_inj (calculated.symm.trans mtu)
  let adjusted (pmss smss cmss cwnd : U64) (owes : Bool) : conn.Conn Bf Rn :=
    { old with
      owes := owes,
      incarnation.agreed.send_mss := smss,
      incarnation.congestion := { old.congestion with mss := cmss, cwnd },
      incarnation.send_cold.path_mss := pmss }
  have written : ∃ pmss smss cmss cwnd owes, candidate = adjusted pmss smss cmss cwnd owes := by
    rcases shape with same | ⟨pmss, smss, cmss, cwnd, owes, _, _, _, _, _, write⟩
    · exact ⟨old.send_cold.path_mss, old.agreed.send_mss, old.congestion.mss, old.congestion.cwnd, old.owes, same⟩
    · exact ⟨pmss, smss, cmss, cwnd, owes, write⟩
  obtain ⟨pmss, smss, cmss, cwnd, owes, rfl⟩ := written
  let checked := adjusted pmss smss cmss cwnd owes
  let mid : Tcp M Bf Rn Rw Ow := { s with rows := back (some checked) }
  obtain ⟨sameCount, atIndex⟩ := storage.2.1 s.rows i old back edit checked
  have checkedCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count mid.rows = ok n :=
    sameCount.trans counted
  have checkedRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row mid.rows i = ok (some checked) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some checked)) i = _
    rw [atIndex i]
    simp
  have checkedOther j (different : j ≠ i) :
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row mid.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some checked)) j = _
    rw [atIndex j]
    simp [different]
  have allSums (f : conn.Conn Bf Rn → Nat) (frame : f checked = f old) :
      sumRows mem mid.rows f = sumRows mem s.rows f := by
    have changed := sumRows_update mem s.rows mid.rows f n i old checked counted checkedCount
      bound observed checkedRead checkedOther
    omega
  have unchanged : burst mem mid = burst mem s := by
    unfold burst L1 L2 L3 L4
    change lex6 _ _ _ _ _ (L6 s) (L5 s) (sumRows mem mid.rows probeAnsBit)
      (sumRows mem mid.rows (tickingCount s.clock)) (s.owed_len.val + sumRows mem mid.rows resetBit)
      (sumRows mem mid.rows rowSendProgress) = _
    rw [allSums probeAnsBit rfl, allSums (tickingCount s.clock) rfl,
      allSums resetBit rfl, allSums rowSendProgress rfl]
  change (if checked.incarnation.agreed.send_mss < old.incarnation.agreed.send_mss then
    ok { mid with prepared := .Nothing } else Tcp.unsent_chosen mem mid now) = _ at tail
  split at tail
  · rename_i lower
    obtain rfl := ok_inj tail
    have decrease := rowMssBudget_live_lt (before := old) (after := checked) ready.live rfl lower rfl
    have changeBudget := mssBudget_update mem (s := s) (s' := mid) counted checkedCount bound observed checkedRead checkedOther
    have decreases : mssBudget mem mid < mssBudget mem s := by omega
    refine ⟨retryBurst_lt_of_mss mem (s' := { mid with prepared := .Nothing }) unchanged decreases,
      Or.inl ⟨checked, ⟨_, checkedCount, bound, checkedRead⟩, lower, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have planFacts : PlanFacts checked mid.built.plan :=
      ⟨ready.plan_facts.seq_ge_una_or_ka, ready.plan_facts.seq_le_max, ready.plan_facts.progress,
        ready.plan_facts.ka_exact⟩
    have terminal := unsent_chosen_row_burst_lt mem storage mid after now i n checked selected
      checkedCount bound checkedRead
      (fun next sent => ⟨sent_burst_lt _ _ _ _ (effNow mid now) (rowAtClock (effNow mid now) checked) next mid.built
        (lt_of_le_of_lt ready.next_max ready.max_lt) ready.max_lt ready.iss_una ready.iss_next
        ready.next_max ready.una_max ready.rto_ge ready.ka_ms_ok ready.ut_ms_ok ready.idle_ok
        (planFacts.at_clock (effNow mid now)) sent,
        sent_next_le_max _ _ _ _ (effNow mid now) (rowAtClock (effNow mid now) checked) next mid.built ready.next_max sent⟩) tail
    refine ⟨retryBurst_lt_of_burst mem (terminal.trans_le (le_of_eq unchanged)), Or.inr ?_⟩
    intro occupied
    exact unsent_chosen_row_retransmit_armed mem storage (s := mid) (old := checked)
      ⟨_, checkedCount, bound, checkedRead⟩ selected ready.rto_ge
      occupied tail

/-- Refusal on a selected row is the too-large check against the row family's link MTU. -/
private theorem refused_prepared_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s after : Tcp M Bf Rn Rw Ow} {i len : Usize} {old : conn.Conn Bf Rn} {now : U64}
    (selected : s.prepared = .Row i) (present : SlotSome mem s i old)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built len)
    (run : Tcp.refused_chosen mem s now = ok after) :
    retryBurst mem after < retryBurst mem s ∧
    ((∃ row, SlotSome mem after i row ∧ row.agreed.send_mss.val < old.agreed.send_mss.val ∧
      row.send = old.send ∧ row.rtt = old.rtt ∧ row.timers = old.timers ∧
      row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧ after.prepared = .Nothing) ∨
     ((0 < s.built.plan.text.val ∨
       (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ row, SlotSome mem after i row ∧ row.rtt = old.rtt ∧
      old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ after.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)))) := by
  simp only [Tcp.refused_chosen, selected] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  exact too_large_prepared_row storage selected present ready run

theorem prepare_unsent_burst_lt {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (f : fictionet_interface_datagrams.SendRefusal)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hunsent : (tcpTakes mem).LayerInst.unsent s' now f = ok s'') :
    retryBurst mem s'' < retryBurst mem s := by
  change Tcp.refused_chosen mem s' now = ok s'' at hunsent
  obtain ⟨bound, reset | ⟨at_, row, selected, present, ready⟩⟩ :=
    prepare_some_retry_spec now hd hRel hprep
  · have terminal : Tcp.unsent_chosen mem s' now = ok s'' := by
      simpa only [Tcp.refused_chosen, reset] using hunsent
    exact lt_of_lt_of_le
      (retryBurst_lt_of_burst mem (unsent_chosen_reset_burst_lt mem s' s'' now reset terminal)) bound
  · exact lt_of_lt_of_le (refused_prepared_row laws.rows selected present ready hunsent).1 bound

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
        seq.FAR.val ≤ s''.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)) := by
  obtain ⟨_, hp | ⟨j, old, hp, present, ready⟩⟩ := prepare_some_spec now hd rel prep
  · rw [selected] at hp
    contradiction
  · obtain rfl := Prepared.Row.inj (hp.symm.trans selected)
    obtain ⟨row, endSeq, present', cursor, rtt, timer⟩ :=
      write_chosen_row_retransmit_armed mem laws.rows present hp ready.rto_ge
        occupied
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
    ∃ old, SlotSome mem s' i old ∧
      ((∃ row, SlotSome mem s'' i row ∧ row.agreed.send_mss.val < old.agreed.send_mss.val ∧
        row.send = old.send ∧ row.rtt = old.rtt ∧ row.timers = old.timers ∧
        row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧ s''.prepared = .Nothing) ∨
       (∃ row, SlotSome mem s'' i row ∧ row.rtt = old.rtt ∧
        old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val ∧
        (row.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ s''.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)))) := by
  obtain ⟨_, reset | ⟨j, old, hp, present, ready⟩⟩ := prepare_some_spec now hd rel prep
  · cases reset.symm.trans selected
  · obtain rfl := Prepared.Row.inj (hp.symm.trans selected)
    change Tcp.refused_chosen mem s' now = ok s'' at unsent
    refine ⟨old, present, ?_⟩
    rcases (refused_prepared_row laws.rows hp present ready unsent).2 with retry | terminal
    · exact Or.inl retry
    · exact Or.inr (terminal occupied)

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
    have empty := (matching.unsent_syn_no_syns four same).1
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
    (finish : plan.seq.val + plan.text.val ≤ row.send.una.val + row.send_buffer.len.val) :
    textStart row = row.send.una.val ∧ row.send.iss.val + 1 ≤ plan.seq.val ∧
      textStart row ≤ plan.seq.val ∧
      plan.seq.val + plan.text.val ≤ textStart row + row.send_buffer.len.val := by
  have acknowledged := established_row_una_gt_iss matching four live iss_una una_max
  have base : textStart row = row.send.una.val := by
    unfold textStart
    exact Nat.max_eq_left (by omega)
  exact ⟨base, by omega, by rwa [base], by rwa [base]⟩

#print axioms established_row_una_gt_iss
#print axioms established_plan_live_span

/-- Actual built and written payload that the canonical history counts as
new extends the native send maximum and takes the counter's exact source arm.
The live-buffer span comes from the planner. -/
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
      built.plan.seq.val + built.plan.text.val ≤ old.send.una.val + old.send_buffer.len.val ∧
      built.plan.flags.val.testBit 1 = false)
    (sack : TcpLayerSackInv.SackBoardInv lwE old)
    (plan : output.Conn.plan bR bM eR eM old = ok (.Segment built.plan))
    (pseudo : ∃ pc, fictionet_proto_tcp.segment.pseudo_const old.ends.network = ok pc ∧
      old.tx_base_sum.val = pc.val + old.ends.local_port.val + old.ends.remote_port.val)
    (maximum : fictionet_proto_tcp.segment.max_segment_len old.ends.network = ok old.tx_max_len)
    (buffer : ∃ st, bR.as_ref old.send_buffer.storage = ok st)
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
  have end_half : built.plan.seq.val + built.plan.text.val ≤ old.send.una.val + 2147483648 :=
    endpoint.trans (Nat.add_le_add_left (by decide : 1073741827 ≤ 2147483648) _)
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
      min (textStart old + old.send_buffer.len.val) (old.send.una.val + 2147483648) := by
    omega
  have newCount := TcpLayerSegmentFin.new_octets_from_span inc.agreed inc.proto x.seg
    built.plan.seq.val old.send.max.val (textStart old)
    (min (textStart old + old.send_buffer.len.val) (old.send.una.val + 2147483648))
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

namespace TcpLayerTopTimersProgressWrap

open TcpLayerTopTimersPlan (planOf_total)
open TcpLayerTopTimersQuiet (progress_clause4_quiet)
open TcpLayerTopTimersBurstHost

section ProgressStep

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)

abbrev TimerProgress : Prop :=
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ (rk bs : Tcp M Bf Rn Rw Ow → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rk s' < rk s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rk s' ≤ rk s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rk s' ≤ rk s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
        r.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rk s3 < rk s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        bs s'' < bs s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        bs s'' < bs s)

/-- Assemble timer progress using preservation of the host relation across preparation. -/
theorem progress_step_of_prepare_step
    (hprep_rel : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopRel mem laws config key s l h →
      ∃ o s' es, (tcpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
        TcpTopRel mem laws config key s' (l ++ es) h) :
    TimerProgress mem laws config key := by
  refine ⟨rank, retryBurst mem,
    fun now _ hRel hpull => progress_clause1 now hRel hpull,
    fun now _ hRel hpull => progress_clause2 now hRel hpull,
    fun now _ hRel hprep => progress_clause3 now hRel hprep,
    ?_,
    fun now hd _ out _ out' hRel hprep hlen hemit =>
      retryBurst_lt_of_burst mem (prepare_emit_burst_lt now hd out out' hRel hprep hlen hemit),
    fun now hd _ f _ hRel hprep hunsent => prepare_unsent_burst_lt now hd f hRel hprep hunsent⟩
  intro s l h now s' _ w hRel hprep _ hwake hw_ne hclk_lt
  obtain ⟨o0, s0, es0, hprep0, hRel0⟩ := hprep_rel now hRel
  rw [hprep] at hprep0
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
  obtain ⟨_, _, hRows', _, _⟩ := hRel0.witness
  have hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, TcpLayerTopTimersWake.planOf mem row = ok p :=
    fun _ _ hslot => planOf_total mem laws config key hRows' hslot
  obtain ⟨hlt_w, hadv⟩ := progress_clause4_quiet now w hRel hprep hwake hw_ne hclk_lt hplan_s'
  obtain ⟨o'', s3, _, hprep3, _⟩ := hprep_rel w hRel0
  refine ⟨hlt_w, o'', s3, hprep3, ?_⟩
  rcases hadv o'' s3 hprep3 with hsome | hrk
  · exact Or.inl hsome
  · exact Or.inr (Or.inr (Or.inr hrk))

#print axioms progress_step_of_prepare_step

/-- Slot-level preservation supplies both preparations needed by the
progress proof, including the preparation scheduled at the next wake. -/
theorem progress_step_of_offers
    (offer : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopRel mem laws config key s l h →
      ∀ count, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      ∀ asked current prior i, (asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now) →
      TcpTopRel mem laws config key current (l ++ prior) h → i < count →
      ∃ length after events, Tcp.offer mem current i asked = ok (length, after) ∧
        TcpTopRel mem laws config key after ((l ++ prior) ++ events) h ∧
        (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) events ∧
        OnTime (tcpHostForm config.receive_bytes key) (l ++ prior) events
          ((tcpHostForm config.receive_bytes key).clock l now)
          ((tcpHostForm config.receive_bytes key).clock l now)) :
    TimerProgress mem laws config key :=
  progress_step_of_prepare_step mem laws config key (by
    intro s l h now rel
    obtain ⟨_, _, rows, _, _⟩ := rel.witness
    obtain ⟨count, counted, _⟩ := rows.count_ok
    obtain ⟨header, after, events, run, kept, _, _⟩ :=
      prepare_records_of_offers mem now rel count counted (offer now rel count counted)
    exact ⟨header, after, events, run, kept⟩)

#print axioms progress_step_of_offers

end ProgressStep

end TcpLayerTopTimersProgressWrap
