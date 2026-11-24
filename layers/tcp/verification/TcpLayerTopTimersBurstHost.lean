import TcpLayerTopTimersBurstSent
import TcpLayerTopTimersReset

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
  ka_ms_ok : row.keep_alive_ms = seq.FAR ∨ 1 ≤ row.keep_alive_ms.val
  ut_ms_ok : row.user_timeout_ms = seq.FAR ∨ 1 ≤ row.user_timeout_ms.val
  idle_off_iff : row.idle = conn.Idle.Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)
  idle_off_ka : row.idle = conn.Idle.Off → row.keep_alive_at = seq.FAR
  closed_wake : row.state = .Closed → row.timers.wake = seq.FAR
  listen_wake : row.state = .Listen → row.timers.wake = seq.FAR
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
    (row.state ≠ .SynSent ∧ row.state ≠ .SynReceived → row.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view row.sacked.rows) row.sacked.len, r.2 ≤ row.send.max.val)

private theorem kaDeadline_eq_keepAliveDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    kaDeadline row = keepAliveDeadline row := by
  unfold kaDeadline keepAliveDeadline
  cases row.state <;> cases row.keep_alive_owed <;>
    by_cases hms : row.keep_alive_ms = seq.FAR <;>
    by_cases hmx : row.send.max = row.send.una <;>
    simp [hms, hmx]

private theorem utDeadline_eq_userTimeoutDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    utDeadline row = userTimeoutDeadline row := by
  unfold utDeadline userTimeoutDeadline
  cases row.state <;> cases row.probe_answered <;>
    by_cases hms : row.user_timeout_ms = seq.FAR <;>
    simp [hms]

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
  have hmin := hNb.rtt_min_floor i row hslot
  have hde := hNb.idle_deadlines_exact i row hslot
  have hidle_iff := hwf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hid : IdleDeadlineOk row := by
    refine ⟨hde.1, ?_, ?_, ?_⟩
    · cases hi : row.idle with
      | Off =>
        have hoff := hde.2.1 hi
        have hms := hidle_iff.1 hi
        rw [hoff.1, kaDeadline_eq_keepAliveDeadline]
        unfold keepAliveDeadline; simp [hms.1]
      | On =>
        rw [(hde.2.2 hi).1, kaDeadline_eq_keepAliveDeadline]
    · cases hi : row.idle with
      | Off =>
        have hoff := hde.2.1 hi
        have hms := hidle_iff.1 hi
        rw [hoff.2.1, utDeadline_eq_userTimeoutDeadline]
        unfold userTimeoutDeadline; simp [hms.2]
      | On =>
        rw [(hde.2.2 hi).2, utDeadline_eq_userTimeoutDeadline]
    · intro ho
      cases hi : row.idle with
      | On => rfl
      | Off => rw [(hde.2.1 hi).2.2] at ho; cases ho
  refine ⟨?_, ?_, hidle_iff, fun hi => (hde.2.1 hi).1,
    fun hcl => (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcl).2.1,
    fun hli => (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hli).1, fun hft => ?_⟩
  · rcases hwf.2.2.2.2.2.2.2.2.2.2.1 with h1 | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rcases hwf.2.2.2.2.2.2.2.2.2.2.2.1 with h1 | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · have hf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have hsb := TcpLayerSackInv.hlost_of_sack_inv (runsLaw laws) hwf.2.2.2.2.2.2.1
    exact ⟨hcm.1, hf.2.1, le_trans hf.2.1 hf.2.2.1, fun _ => hf.2.2.1, hf.2.2.2.1,
      le_trans hf.2.2.1 hf.2.2.2.1, hf.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hmin,
      le_trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_le,
      hid, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun _ hl => hsb hl⟩

/-- Monotonicity of `BurstRowWf` in the host clock `clk`. -/
private theorem burstRowWf_mono {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {c1 c2 : U64} {row : conn.Conn Bf Rn}
    (hwf : BurstRowWf lwE c1 row) (hle : c1.val ≤ c2.val) :
    BurstRowWf lwE c2 row :=
  ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
   fun hft => by
     obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.ft hft
     exact ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, le_trans a10 hle, a11, a12, a13⟩⟩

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
  ka_ms_ok : c.keep_alive_ms = seq.FAR ∨ 1 ≤ c.keep_alive_ms.val
  ut_ms_ok : c.user_timeout_ms = seq.FAR ∨ 1 ≤ c.user_timeout_ms.val
  idle_ok : IdleDeadlineOk c

private theorem refresh_cold_mask_coldTx {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    c' = { c with cold_mask := c'.cold_mask } ∧ ColdTxSound c' := by
  have heq : c' = { c with cold_mask := c'.cold_mask } := by
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM c
    rw [hm] at h; obtain rfl := ok_inj h; rfl
  refine ⟨heq, ?_⟩
  unfold conn.Conn.refresh_cold_mask at h
  obtain ⟨⟨o_hop, b_hop⟩, hhop, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨e_en, b_een⟩, heen, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨e_on, b_eon⟩, heon, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨⟨alg, b_reno⟩, halg, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  intro hct
  have hhop_e : b_hop = c.hop_limit.isSome := by
    cases h1 : c.hop_limit <;> rw [h1] at hhop <;> exact (Prod.mk.inj (ok_inj hhop)).2.symm
  have heen_e : b_een = (match c.ecn.enabled with | .On => true | .Off => false) := by
    cases h1 : c.ecn.enabled <;> rw [h1] at heen <;> exact (Prod.mk.inj (ok_inj heen)).2.symm
  have heon_e : b_eon = (match c.agreed.ecn with | .On => true | .Off => false) := by
    cases h1 : c.agreed.ecn <;> rw [h1] at heon <;> exact (Prod.mk.inj (ok_inj heon)).2.symm
  have hreno_e : decide (¬ b_reno = true) = (match c.cc.algorithm with | .Reno => false | .Cubic => true) := by
    cases h1 : c.cc.algorithm <;> rw [h1] at halg <;>
      have hb := (Prod.mk.inj (ok_inj halg)).2.symm <;> rw [hb] <;> rfl
  have hhop_s : o_hop = c.hop_limit := by
    cases h1 : c.hop_limit <;> rw [h1] at hhop <;> exact (Prod.mk.inj (ok_inj hhop)).1.symm
  have heen_s : e_en = c.ecn.enabled := by
    cases h1 : c.ecn.enabled <;> rw [h1] at heen <;> exact (Prod.mk.inj (ok_inj heen)).1.symm
  have heon_s : e_on = c.agreed.ecn := by
    cases h1 : c.agreed.ecn <;> rw [h1] at heon <;> exact (Prod.mk.inj (ok_inj heon)).1.symm
  have halg_s : alg = c.cc.algorithm := by
    cases h1 : c.cc.algorithm <;> rw [h1] at halg <;> exact (Prod.mk.inj (ok_inj halg)).1.symm
  have htx_true : ((((((((((c.tos != 0#u8) || b_hop) || b_een) || b_eon) || c.ecn.timer_hold) ||
      c.ecn.ece_owed) || c.ecn.cwr_owed) || c.send_cold.urgent_active) ||
      decide (c.recv.early.len > 0#usize)) || decide (¬ b_reno = true)) = true := by
    unfold coldTx at hct
    simp only [hhop_s, heen_s, heon_s, halg_s] at hct
    rw [hhop_e, heen_e, heon_e, hreno_e]
    have hgt_eq : decide (c.recv.early.len > 0#usize) = decide (0 < c.recv.early.len.val) := by
      simp [UScalar.lt_equiv]
    rw [hgt_eq]
    simp only [Bool.or_assoc] at hct ⊢
    exact hct
  have htx_true2 : (((((((((((c.tos != 0#u8) || b_hop) || b_een) || b_eon) || c.ecn.timer_hold) ||
      c.ecn.ece_owed) || c.ecn.cwr_owed) || c.send_cold.urgent_active) ||
      (c.send_cold.prev_loss_end != 0#u64)) ||
      decide (c.recv.early.len > 0#usize)) || decide (¬ b_reno = true)) = true := by
    simp only [Bool.or_eq_true] at htx_true ⊢
    rcases htx_true with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h4)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h5))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h6)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h7))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h8)))
    · exact Or.inl (Or.inr h9)
    · exact Or.inr h10
  dsimp only
  rw [htx_true2]
  intro hzero
  have h1 : (((UScalar.cast_fromBool UScalarTy.U8 true ||| i2) ||| (c.cold_mask &&& conn.COLD_DEFERRED)) &&& conn.COLD_TX).val = 0 := by
    simpa [UScalar.val_and] using hzero
  have hb0 := congrArg (fun x : Nat => x.testBit 0) h1
  have : (((UScalar.cast_fromBool UScalarTy.U8 true ||| i2) ||| (c.cold_mask &&& conn.COLD_DEFERRED)) &&& conn.COLD_TX).bv[0] = true := by
    simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or]
    have hct0 : conn.COLD_TX.bv[0] = true := by unfold conn.COLD_TX; exact (by decide : (1#u8).bv[0] = true)
    have ht0 : (UScalar.cast_fromBool UScalarTy.U8 true).bv[0] = true := by decide
    simp [hct0, ht0]
  have htb : (((UScalar.cast_fromBool UScalarTy.U8 true ||| i2) ||| (c.cold_mask &&& conn.COLD_DEFERRED)) &&& conn.COLD_TX).val.testBit 0 = true := this
  rw [htb] at hb0
  simp at hb0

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

private theorem idle_due_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (now : U64) (row self1 : conn.Conn B E) (b1 : Bool)
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.state)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (b1, self1)) :
    BurstRowWf lwE now self1 ∧ (b1 = false → HasFourTuple self1.state) := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  have hclose_wf : ∀ {c1 c2}, arrive.Conn.close_row iR iM eR eM c1 = ok c2 →
      c1.keep_alive_ms = row.keep_alive_ms → c1.user_timeout_ms = row.user_timeout_ms →
      c1.idle = row.idle → c1.keep_alive_at = row.keep_alive_at →
      BurstRowWf lwE now c2 := by
    intro c1 c2 hcl hka1 hut1 hid1 hkat1
    unfold arrive.Conn.close_row at hcl
    simp only [lift, bind_ok] at hcl
    obtain ⟨⟨_, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
    obtain rfl := ok_inj hcl
    exact ⟨by rw [hka1]; exact hwf.ka_ms_ok, by rw [hut1]; exact hwf.ut_ms_ok,
      by rw [hid1, hka1, hut1]; exact hwf.idle_off_iff,
      fun _ => rfl,
      fun _ => by unfold conn.Timers.NONE; rfl, (fun hc => by cases hc), (fun hc => by simp [HasFourTuple] at hc)⟩
  have hka_on_of_reached : row.keep_alive_at.val ≤ now.val ∧ row.keep_alive_at.val < seq.FAR.val →
      row.idle = conn.Idle.On := by
    intro hkr
    cases hid : row.idle with
    | On => rfl
    | Off => exfalso; rw [hwf.idle_off_ka hid] at hkr; exact lt_irrefl _ hkr.2
  have hstep_ka_arm : ∀ (c0 c1 c2 : conn.Conn B E),
      c0.state = row.state → c0.send = row.send → c0.rtt = row.rtt → c0.rtt_config = row.rtt_config →
      c0.keep_alive_ms = row.keep_alive_ms → c0.user_timeout_ms = row.user_timeout_ms →
      c0.idle = row.idle → c0.sacked = row.sacked → c0.resend = row.resend →
      c0.ends = row.ends → c0.tx_base_sum = row.tx_base_sum → c0.tx_max_len = row.tx_max_len →
      c0.tos = row.tos → c0.hop_limit = row.hop_limit → c0.ecn = row.ecn →
      c0.agreed = row.agreed → c0.send_cold = row.send_cold → c0.recv = row.recv →
      c0.cc = row.cc → c0.cold_mask = row.cold_mask → c0.keep_alive_from = row.keep_alive_from →
      c0.keep_alive_owed = row.keep_alive_owed →
      (c1 = c0 ∨ (row.idle = conn.Idle.On ∧ alive.Conn.keep_alive_due iR iM eR eM c0 now = ok c1)) →
      alive.Conn.arm_idle iR iM eR eM c1 = ok c2 →
      BurstRowWf lwE now c2 ∧ HasFourTuple c2.state := by
    intro c0 c1 c2 hs hsn hr hrc hkm hum hid hsk hre hen hbs hml ht hh he hag hsc hrv hcc hcm0 hkf hko hstep harm
    have hc1_fields : c1.state = row.state ∧ c1.send = row.send ∧ c1.rtt = row.rtt ∧
        c1.rtt_config = row.rtt_config ∧ c1.keep_alive_ms = row.keep_alive_ms ∧
        c1.user_timeout_ms = row.user_timeout_ms ∧ c1.idle = row.idle ∧
        c1.sacked = row.sacked ∧ c1.resend = row.resend ∧ c1.ends = row.ends ∧
        c1.tx_base_sum = row.tx_base_sum ∧ c1.tx_max_len = row.tx_max_len ∧
        c1.tos = row.tos ∧ c1.hop_limit = row.hop_limit ∧ c1.ecn = row.ecn ∧
        c1.agreed = row.agreed ∧ c1.send_cold = row.send_cold ∧ c1.recv = row.recv ∧
        c1.cc = row.cc ∧ c1.cold_mask = row.cold_mask ∧
        c1.keep_alive_from.val ≤ now.val ∧ (c1.keep_alive_owed = .Owed → c1.idle = .On) := by
      rcases hstep with rfl | ⟨hon, hkd⟩
      · exact ⟨hs, hsn, hr, hrc, hkm, hum, hid, hsk, hre, hen, hbs, hml, ht, hh, he, hag, hsc, hrv, hcc, hcm0,
          by rw [hkf]; exact hka_le, fun ho => by rw [hid]; exact hidle.2.2.2 (by rw [← hko]; exact ho)⟩
      · unfold alive.Conn.keep_alive_due at hkd
        obtain ⟨⟨s', _⟩, hss', hkd⟩ := bind_ok_inv hkd; simp only [uncurry_apply_pair] at hkd
        have hs'_e : s' = c0.state := by
          cases h1 : c0.state <;> rw [h1] at hss' <;> exact (Prod.mk.inj (ok_inj hss')).1.symm
        split at hkd
        · obtain rfl := ok_inj hkd
          exact ⟨by rw [hs'_e, hs], hsn, hr, hrc, hkm, hum, hid, hsk, hre, hen, hbs, hml, ht, hh, he, hag, hsc, hrv, hcc, hcm0,
            by rw [hkf]; exact hka_le, fun _ => by rw [hid]; exact hon⟩
        · obtain rfl := ok_inj hkd
          exact ⟨by rw [hs'_e, hs], hsn, hr, hrc, hkm, hum, hid, hsk, hre, hen, hbs, hml, ht, hh, he, hag, hsc, hrv, hcc, hcm0,
            le_refl _, fun _ => by rw [hid]; exact hon⟩
    obtain ⟨a1, a2, _, _, _, _, a7, a8, a9, a10, _, _, _, _, a15, a16, a17⟩ :=
      arm_idle_spec iR iM eR eM c1 c2 harm
    have harm_rest : c2.rtt = c1.rtt ∧ c2.rtt_config = c1.rtt_config ∧
        c2.keep_alive_ms = c1.keep_alive_ms ∧ c2.user_timeout_ms = c1.user_timeout_ms ∧
        c2.idle = c1.idle ∧ c2.sacked = c1.sacked ∧ c2.ends = c1.ends ∧
        c2.tx_base_sum = c1.tx_base_sum ∧ c2.tx_max_len = c1.tx_max_len ∧
        c2.tos = c1.tos ∧ c2.hop_limit = c1.hop_limit ∧ c2.ecn = c1.ecn ∧
        c2.agreed = c1.agreed ∧ c2.recv = c1.recv ∧ c2.cc = c1.cc ∧
        c2.keep_alive_from = c1.keep_alive_from ∧ c2.last_heard = c1.last_heard ∧
        c2.outstanding_since = c1.outstanding_since ∧ c2.probes_unanswered = c1.probes_unanswered ∧
        c2.probe_answered = c1.probe_answered := by
      unfold alive.Conn.arm_idle at harm
      obtain ⟨⟨_, _⟩, _, harm⟩ := bind_ok_inv harm; simp only [uncurry_apply_pair] at harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain rfl := ok_inj harm
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hka_d_eq : kaDeadline c2 = kaDeadline c1 := by
      unfold kaDeadline; rw [harm_rest.2.2.1, a1, a7, a10, harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, harm_rest.1]
    have hut_d_eq : utDeadline c2 = utDeadline c1 := by
      unfold utDeadline; rw [harm_rest.2.2.2.1, a1, a7, harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, harm_rest.2.2.1,
        harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, harm_rest.1]
    have hft2 : HasFourTuple c2.state := by rw [a1, hc1_fields.1]; exact hft
    have hcm2 : ColdTxSound c2 := by
      intro hct
      have hct0 : coldTx row = true := by
        unfold coldTx at hct ⊢
        rw [← hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.1, ← harm_rest.2.2.2.2.2.2.2.2.2.1,
          ← hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← harm_rest.2.2.2.2.2.2.2.2.2.2.1,
          ← hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← harm_rest.2.2.2.2.2.2.2.2.2.2.2.1,
          ← hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ← hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← a9,
          ← hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ← hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ← harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact hct
      rw [a2, hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hcm hct0
    have htx2 : TxChecksumAndMtuOk c2 := by
      unfold TxChecksumAndMtuOk at htx ⊢
      rw [harm_rest.2.2.2.2.2.2.1, harm_rest.2.2.2.2.2.2.2.1, harm_rest.2.2.2.2.2.2.2.2.1,
        hc1_fields.2.2.2.2.2.2.2.2.2.1, hc1_fields.2.2.2.2.2.2.2.2.2.2.1, hc1_fields.2.2.2.2.2.2.2.2.2.2.2.1]
      exact htx
    refine ⟨⟨by rw [harm_rest.2.2.1, hc1_fields.2.2.2.2.1]; exact hwf.ka_ms_ok,
      by rw [harm_rest.2.2.2.1, hc1_fields.2.2.2.2.2.1]; exact hwf.ut_ms_ok,
      by rw [harm_rest.2.2.2.2.1, harm_rest.2.2.1, harm_rest.2.2.2.1,
          hc1_fields.2.2.2.2.2.2.1, hc1_fields.2.2.2.2.1, hc1_fields.2.2.2.2.2.1]; exact hwf.idle_off_iff,
      fun hi => by
        apply UScalar.eq_of_val_eq
        rw [a15]; unfold kaDeadline
        have hms : row.keep_alive_ms = seq.FAR :=
          (hwf.idle_off_iff.1 (by rw [← hc1_fields.2.2.2.2.2.2.1, ← harm_rest.2.2.2.2.1]; exact hi)).1
        rw [hc1_fields.2.2.2.2.1, hms]; simp,
      fun hcl => by rw [a1, hc1_fields.1] at hcl; simp [HasFourTuple, hcl] at hft,
      fun hli => by rw [a1, hc1_fields.1] at hli; simp [HasFourTuple, hli] at hft,
      fun _ => ⟨hcm2,
        by rw [a7, hc1_fields.2.1]; exact hiss,
        by rw [a7, hc1_fields.2.1]; exact hiss_nx,
        fun hns => by rw [a7, hc1_fields.2.1]; exact huna (by rw [← hc1_fields.1, ← a1]; exact hns),
        by rw [a7, hc1_fields.2.1]; exact hnext,
        by rw [a7, hc1_fields.2.1]; exact huna_mx,
        by rw [a7, hc1_fields.2.1]; exact hmax_lt,
        by rw [harm_rest.2.1, hc1_fields.2.2.2.1]; exact hcfg,
        by rw [harm_rest.1, hc1_fields.2.2.1]; exact hbnd,
        by rw [harm_rest.1, hc1_fields.2.2.1]; exact hrto,
        by rw [harm_rest.2.1, hc1_fields.2.2.2.1]; exact hmin,
        by rw [harm_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        ⟨by rw [a17, a15, a16], by rw [a15, hka_d_eq], by rw [a16, hut_d_eq],
          fun ho => by rw [harm_rest.2.2.2.2.1]; exact hc1_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rw [← a10]; exact ho)⟩,
        htx2,
        fun hns hl => by
          rw [harm_rest.2.2.2.2.2.1, hc1_fields.2.2.2.2.2.2.2.1, a7, hc1_fields.2.1]
          exact hlost (by rw [← hc1_fields.1, ← a1]; exact hns) (by rw [← hc1_fields.2.2.2.2.2.2.2.2.1, ← a8]; exact hl)⟩⟩,
      hft2⟩
  unfold alive.Conn.idle_due at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rcases Prod.mk.inj (ok_inj h) with ⟨rfl, rfl⟩
    exact ⟨hwf, fun _ => hft⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨b1_u, hb1_u, h⟩ := bind_ok_inv h
    cases b1_u with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨s, _⟩, hss, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hs_eq : s = row.state := by cases h1 : row.state <;> rw [h1] at hss <;> exact (Prod.mk.inj (ok_inj hss)).1.symm
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        rcases Prod.mk.inj (ok_inj h) with ⟨rfl, rfl⟩
        have hstep : c1 = { row with state := s, outstanding_since := now } ∨
            (row.idle = conn.Idle.On ∧
              alive.Conn.keep_alive_due iR iM eR eM { row with state := s, outstanding_since := now } now = ok c1) := by
          cases b4 with
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at hc1; exact Or.inl (ok_inj hc1).symm
          | true =>
            simp only [↓reduceIte] at hc1
            exact Or.inr ⟨hka_on_of_reached (reached_true_of_ok row.keep_alive_at now hb4), hc1⟩
        have ⟨hw2, hft2⟩ := hstep_ka_arm { row with state := s, outstanding_since := now } c1 c2
          hs_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hstep hc2
        exact ⟨hw2, fun _ => hft2⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨c1, hcl, h⟩ := bind_ok_inv h
        rcases Prod.mk.inj (ok_inj h) with ⟨rfl, rfl⟩
        exact ⟨hclose_wf hcl rfl rfl rfl rfl, fun hc => by cases hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
      cases b2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨c0, hc0, h⟩ := bind_ok_inv h
        obtain rfl := ok_inj hc0
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        rcases Prod.mk.inj (ok_inj h) with ⟨rfl, rfl⟩
        have ⟨hw2, hft2⟩ := hstep_ka_arm row row c2
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (Or.inl rfl) hc2
        exact ⟨hw2, fun _ => hft2⟩
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        rcases Prod.mk.inj (ok_inj h) with ⟨rfl, rfl⟩
        have hon := hka_on_of_reached (reached_true_of_ok row.keep_alive_at now hb2)
        have ⟨hw2, hft2⟩ := hstep_ka_arm row c1 c2
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (Or.inr ⟨hon, hc1⟩) hc2
        exact ⟨hw2, fun _ => hft2⟩

private theorem retransmit_timeout_idle_ok {B E : Type}
    (row c_res : conn.Conn B E)
    (hidle : IdleDeadlineOk row)
    (hgt : row.send.una.val < row.send.max.val)
    (h1 : c_res.timers.idle = row.timers.idle)
    (h2 : c_res.keep_alive_at = row.keep_alive_at)
    (h3 : c_res.user_timeout_at = row.user_timeout_at)
    (h4 : c_res.keep_alive_owed = row.keep_alive_owed)
    (h5 : c_res.idle = row.idle)
    (h6 : c_res.state = row.state)
    (h7 : c_res.send.una = row.send.una)
    (h8 : c_res.send.max = row.send.max)
    (h9 : c_res.send.window = row.send.window)
    (h10 : c_res.user_timeout_ms = row.user_timeout_ms)
    (h11 : c_res.probe_answered = row.probe_answered)
    (h12 : c_res.outstanding_since = row.outstanding_since) :
    IdleDeadlineOk c_res := by
  refine ⟨by rw [h1, h2, h3]; exact hidle.1, ?_, ?_, fun ho => by rw [h5]; exact hidle.2.2.2 (h4 ▸ ho)⟩
  · have hne : row.send.max ≠ row.send.una := fun heq => by have := congrArg UScalar.val heq; omega
    have hka1 : kaDeadline row = seq.FAR.val := by unfold kaDeadline; simp [hne]
    have hka2 : kaDeadline c_res = seq.FAR.val := by unfold kaDeadline; rw [h7, h8]; simp [hne]
    rw [h2, hka2, ← hka1]; exact hidle.2.1
  · have hut_eq : utDeadline c_res = utDeadline row := by
      unfold utDeadline; rw [h10, h6, h9, h11, h7, h8, h12]
      by_cases hms : row.user_timeout_ms = seq.FAR
      · simp [hms]
      · simp only [hms, ↓reduceIte]
        cases row.state
        · rfl
        · rfl
        all_goals simp only [hgt, ↓reduceIte]
    rw [h3, hut_eq]; exact hidle.2.2.1

private theorem retransmit_timeout_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE now row) (hft : HasFourTuple row.state)
    (hgt : row.send.una.val < row.send.max.val)
    (h : output.Conn.retransmit_timeout iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧
    (row'.state = .Closed → row'.timers = conn.Timers.NONE) ∧
    row'.state ≠ .Listen := by
  obtain ⟨hcm, hiss, hiss_nx, huna, hnext, huna_mx, hmax_lt, hcfg, hbnd, hrto, hmin, hka_le, hidle, htx, hlost⟩ := hwf.ft hft
  unfold output.Conn.retransmit_timeout at h
  obtain ⟨⟨s, syn⟩, hss, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hst_syn : s = row.state ∧
      syn = (match row.state with | .SynSent | .SynReceived => true | _ => false) := by
    cases h1 : row.state <;> rw [h1] at hss <;>
      exact ⟨(Prod.mk.inj (ok_inj hss)).1.symm, (Prod.mk.inj (ok_inj hss)).2.symm⟩
  obtain ⟨hs_eq, hsyn_eq⟩ := hst_syn
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    unfold arrive.Conn.close_row at h
    simp only [lift, bind_ok] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain rfl := ok_inj h
    exact ⟨⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, fun _ => rfl,
      fun _ => by unfold conn.Timers.NONE; rfl, (fun hc => by cases hc), (fun hc => by simp [HasFourTuple] at hc)⟩,
      fun _ => rfl, fun hc => by cases hc⟩
  · obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
    obtain ⟨⟨e, _⟩, he, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have he_eq : e = row.agreed.ecn := by cases h1 : row.agreed.ecn <;> rw [h1] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨sc, hsc, h⟩ := bind_ok_inv h
    obtain ⟨self1, href, h⟩ := bind_ok_inv h
    obtain ⟨hm_eq, hcm1⟩ := refresh_cold_mask_coldTx iR iM eR eM _ self1 href
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨c_cc, c1_cc⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨t, ht, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨t1, ht1, h⟩ := bind_ok_inv h
    obtain ⟨i3_rto, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain rfl := ok_inj h
    let i4_ret := core.num.U64.saturating_add now i3_rto
    have ht1_id : t1.idle = row.timers.idle := by
      split at ht1 <;> (obtain rfl := ok_inj ht1; rw [hm_eq])
    have hi1_eq : i1 = if syn then self1.send.iss else self1.send.una := by
      split at hi1 <;> rename_i hs <;> simp [hs] <;> exact (ok_inj hi1).symm
    have hsp := RttProofs.tcp_expire_spec self1.rtt_config self1.rtt syn
      (by rw [hm_eq]; exact hcfg) (by rw [hm_eq]; exact hbnd)
    rw [ht] at hsp
    have hsp' : RttProofs.tcp t = RttSpec.FiniteTcp.expire ⟨RttProofs.config self1.rtt_config, by rw [hm_eq]; exact hcfg⟩
        (RttProofs.tcp self1.rtt) syn := by simpa using hsp
    have ht_bnd : (RttProofs.tcp t).Bounded := by
      rw [hsp']; exact rtt_expire_bounded _ _ syn (by rw [hm_eq]; exact hbnd)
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
    have hst_out : self1.state = row.state := by rw [hm_eq]; exact hs_eq
    have hcm_out : ColdTxSound ({ self1 with
        resend := conn.Resend.No,
        timers := { t1 with retransmit := i4_ret },
        send := { self1.send with next := i1 },
        congestion := c_cc, rtt := t,
        cc := { self1.cc with cubic := c1_cc } } : conn.Conn B E) := by
      intro hct
      exact hcm1 (by simpa [coldTx] using hct)
    refine ⟨⟨by rw [hm_eq]; exact hwf.ka_ms_ok,
      by rw [hm_eq]; exact hwf.ut_ms_ok,
      by rw [hm_eq]; exact hwf.idle_off_iff,
      fun hi => by rw [hm_eq]; exact hwf.idle_off_ka (by rw [hm_eq] at hi; exact hi),
      fun hcl => by rw [hst_out] at hcl; simp [HasFourTuple, hcl] at hft,
      fun hli => by rw [hst_out] at hli; simp [HasFourTuple, hli] at hft,
      (fun _ => by
        refine ⟨hcm_out, by rw [hm_eq]; exact hiss,
          by rw [hi1_eq]; split <;> [exact le_refl _; (rw [hm_eq]; exact hiss)],
          fun hns => by
            have hsyn_f : syn = false := by
              rw [hsyn_eq]; rw [hst_out] at hns
              cases hst : row.state <;> simp [hst] at hns ⊢
            rw [hi1_eq, hsyn_f]; exact le_refl _,
          by rw [hi1_eq]; split <;> (rw [hm_eq]; dsimp only; omega),
          by rw [hm_eq]; exact huna_mx,
          by rw [hm_eq]; exact hmax_lt,
          by rw [hm_eq]; exact hcfg, ht_bnd, ht_ge, by rw [hm_eq]; exact hmin,
          by rw [hm_eq]; exact hka_le,
          retransmit_timeout_idle_ok row _ hidle hgt ht1_id (by rw [hm_eq]) (by rw [hm_eq])
            (by rw [hm_eq]) (by rw [hm_eq]) hst_out (by rw [hm_eq]) (by rw [hm_eq])
            (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq]) (by rw [hm_eq]),
          by unfold TxChecksumAndMtuOk at htx ⊢; rw [hm_eq]; exact htx,
          fun _ hc => by cases hc⟩)⟩,
      fun hcl => by exfalso; rw [hst_out] at hcl; simp [HasFourTuple, hcl] at hft,
      fun hli => by rw [hst_out] at hli; simp [HasFourTuple, hli] at hft⟩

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
    obtain ⟨_, _, h⟩ := bind_ok_inv h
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
      hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.ft⟩
  have hclose_wf : ∀ {c1 c2}, arrive.Conn.close_row iR iM eR eM c1 = ok c2 →
      c1.keep_alive_ms = row.keep_alive_ms → c1.user_timeout_ms = row.user_timeout_ms →
      c1.idle = row.idle → c1.keep_alive_at = row.keep_alive_at →
      BurstRowWf lwE now c2 := by
    intro c1 c2 hcl hka1 hut1 hid1 hkat1
    unfold arrive.Conn.close_row at hcl
    simp only [lift, bind_ok] at hcl
    obtain ⟨⟨_, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
    obtain rfl := ok_inj hcl
    exact ⟨by rw [hka1]; exact hwf_now.ka_ms_ok, by rw [hut1]; exact hwf_now.ut_ms_ok,
      by rw [hid1, hka1, hut1]; exact hwf_now.idle_off_iff,
      fun _ => rfl,
      fun _ => by unfold conn.Timers.NONE; rfl, (fun hc => by cases hc), (fun hc => by simp [HasFourTuple] at hc)⟩
  have hbody : ∀ i_now (tw_due : Bool),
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
    intro i_now tw_due hb
    cases tw_due with
    | true => simp only [↓reduceIte] at hb; exact hclose_wf hb rfl rfl rfl rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨b1, self1⟩, hidle_due, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      have hwf_row0 : BurstRowWf lwE now { row with owes := true, now := i_now } :=
        ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
          hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.ft⟩
      obtain ⟨hwf1, hft1⟩ := idle_due_preserves_wf iR iM eR eM lwE now _ self1 b1 hwf_row0 hft hidle_due
      cases b1 with
      | true => simp only [↓reduceIte] at hb; obtain rfl := ok_inj hb; exact hwf1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        have hft1' := hft1 rfl
        obtain ⟨b2, _, hb⟩ := bind_ok_inv hb
        obtain ⟨self2, hself2, hb⟩ := bind_ok_inv hb
        have hwf2_all : BurstRowWf lwE now self2 ∧
            (self2.state = .Closed → self2.timers = conn.Timers.NONE) ∧
            self2.state ≠ .Listen := by
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself2; obtain rfl := ok_inj hself2
            exact ⟨hwf1, fun hcl => by exfalso; simp [HasFourTuple, hcl] at hft1',
              fun hli => by simp [HasFourTuple, hli] at hft1'⟩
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
                fun _ => ⟨hcm2, by rw [hm_eq]; exact a2, by rw [hm_eq]; exact a2',
                  by rw [hm_eq]; exact a3, by rw [hm_eq]; exact a4, by rw [hm_eq]; exact a4',
                  by rw [hm_eq]; exact a5, by rw [hm_eq]; exact a6, by rw [hm_eq]; exact a7,
                  by rw [hm_eq]; exact a8, by rw [hm_eq]; exact a9,
                  by rw [hm_eq]; exact a10, by rw [hm_eq]; exact a11,
                  by rw [hm_eq]; exact a12, by rw [hm_eq]; exact a13⟩⟩,
                fun hcl => by exfalso; rw [hm_eq] at hcl; dsimp only at hcl; simp [HasFourTuple, hcl] at hft1',
                fun hli => by rw [hm_eq] at hli; dsimp only at hli; simp [HasFourTuple, hli] at hft1'⟩
        obtain ⟨hwf2, hcl2_none, hne2_li⟩ := hwf2_all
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
        have hcl_wake : self2.state = .Closed → t.wake = seq.FAR := by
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
        exact ⟨hwf2.ka_ms_ok, hwf2.ut_ms_ok, hwf2.idle_off_iff, hwf2.idle_off_ka,
          fun hcl => hcl_wake (hs2_eq ▸ hcl),
          fun hli => absurd (hs2_eq ▸ hli) hne2_li,
          fun hft2 => by
            have hft2' : HasFourTuple self2.state := hs2_eq ▸ hft2
            obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf2.ft hft2'
            exact ⟨a1, a2, a2', fun hns => a3 (by rw [← hs2_eq]; exact hns), a4, a4', a5, a6, a7, a8, a9, a10,
              ⟨by rw [ht_id]; exact a11.1, by unfold kaDeadline; rw [hs2_eq]; exact a11.2.1,
               by unfold utDeadline; rw [hs2_eq]; exact a11.2.2.1, a11.2.2.2⟩,
              a12, fun hns hl => a13 (by rw [← hs2_eq]; exact hns) hl⟩⟩
  unfold output.Conn.tick at h
  obtain ⟨i_now, _, h⟩ := bind_ok_inv h
  obtain ⟨tw_due, _, h⟩ := bind_ok_inv h
  obtain ⟨bw, _, h⟩ := bind_ok_inv h
  cases bw with
  | true => simp only [↓reduceIte] at h; exact hbody i_now tw_due h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases tw_due with
    | true => simp only [↓reduceIte] at h; exact hbody i_now true h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := ok_inj h
      exact ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.ft⟩

private theorem check_fast_retrans_preserves_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E) (b : Bool)
    (hwf : BurstRowWf lwE clk row)
    (h : arrive.Conn.check_fast_retrans_r1_r2 iR iM eR eM row now = ok (b, row')) :
    BurstRowWf lwE clk row' := by
  unfold arrive.Conn.check_fast_retrans_r1_r2 at h
  obtain ⟨⟨r, _⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hr_eq : r = row.resend := by cases hr : row.resend <;> rw [hr] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
  split at h
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    have : { row with resend := r } = row := by rw [hr_eq]
    rw [this]; exact hwf
  · obtain ⟨⟨s, _⟩, hss, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hs_eq : s = row.state := by cases hs : row.state <;> rw [hs] at hss <;> exact (Prod.mk.inj (ok_inj hss)).1.symm
    obtain ⟨⟨a, _⟩, hab, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have ha_eq : a = row.probe_answered := by
      cases ha : row.probe_answered <;> rw [ha] at hab <;> exact (Prod.mk.inj (ok_inj hab)).1.symm
    split at h
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      have : { row with state := s, resend := r, probe_answered := a } = row := by rw [hs_eq, hr_eq, ha_eq]
      rw [this]; exact hwf
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        have hst : { row with state := s, resend := conn.Resend.No, probe_answered := a } =
            { row with resend := conn.Resend.No } := by rw [hs_eq, ha_eq]
        rw [hst]
        exact ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
          fun hft => by
            obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, _⟩ := hwf.ft hft
            exact ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, fun _ hc => by cases hc⟩⟩
      · split at h
        · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨self1, href, h⟩ := bind_ok_inv h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨hm_eq, hcm1⟩ := refresh_cold_mask_coldTx iR iM eR eM _ self1 href
          have hst : self1.state = row.state := by rw [hm_eq]; exact hs_eq
          refine ⟨by rw [hm_eq]; exact hwf.ka_ms_ok, by rw [hm_eq]; exact hwf.ut_ms_ok,
            by rw [hm_eq]; exact hwf.idle_off_iff,
            fun hi => by rw [hm_eq]; exact hwf.idle_off_ka (by rw [hm_eq] at hi; exact hi),
            fun hcl => by rw [hm_eq]; exact hwf.closed_wake (hst ▸ hcl),
            fun hli => by rw [hm_eq]; exact hwf.listen_wake (hst ▸ hli),
            fun hft => by
              obtain ⟨_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.ft (hst ▸ hft)
              exact ⟨hcm1, by rw [hm_eq]; exact a2, by rw [hm_eq]; exact a2',
                fun hns => by rw [hm_eq]; exact a3 (by rw [← hst]; exact hns),
                by rw [hm_eq]; exact a4, by rw [hm_eq]; exact a4', by rw [hm_eq]; exact a5,
                by rw [hm_eq]; exact a6, by rw [hm_eq]; exact a7,
                by rw [hm_eq]; exact a8, by rw [hm_eq]; exact a9,
                by rw [hm_eq]; exact a10,
                ⟨by rw [hm_eq]; exact a11.1,
                 by rw [hm_eq]; unfold kaDeadline; dsimp only; rw [hs_eq]; exact a11.2.1,
                 by rw [hm_eq]; unfold utDeadline; dsimp only; rw [hs_eq, ha_eq]; exact a11.2.2.1,
                 by rw [hm_eq]; exact a11.2.2.2⟩,
                by unfold TxChecksumAndMtuOk at a12 ⊢; rw [hm_eq]; exact a12,
                fun hns hl => by rw [hm_eq]; exact a13 (by rw [← hst]; exact hns) (by rw [hm_eq] at hl; exact hr_eq ▸ hl)⟩⟩
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
          have : { row with state := s, resend := r, probe_answered := a } = row := by rw [hs_eq, hr_eq, ha_eq]
          rw [this]; exact hwf

private theorem plan_row_ready {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (key : Std.Array U8 32#usize)
    (row row3 : conn.Conn B E) (built b5 : output.Built) (len : Usize)
    (hwf : BurstRowWf lwE clk row)
    (hplan : plan_row iR iM eR eM row key built now = ok (true, row3, b5))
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
      unfold user.Conn.seat_iss at hrow1
      simp only [lift, bind_ok] at hrow1
      obtain ⟨start, hstart, hrow1⟩ := bind_ok_inv hrow1
      obtain rfl := ok_inj hrow1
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
      refine ⟨hwf.ka_ms_ok, hwf.ut_ms_ok, hwf.idle_off_iff, hwf.idle_off_ka, hwf.closed_wake, hwf.listen_wake,
        fun _ => ⟨a1, le_refl _, le_refl _, fun _ => le_refl _, le_refl _, le_refl _, hstart_lt,
          a6, a7, a8, a9, a10, ?_, a12, fun hns _ => by
            exfalso; rcases hsyn_st.1 with h1 | h1
            · exact hns.1 h1
            · exact hns.2 h1⟩⟩
      have hka_eq : kaDeadline ({ row with send := { row.send with iss := start, una := start, next := start, max := start, wl2 := start }, isn := conn.Isn.Seated } : conn.Conn B E) =
          kaDeadline row := by
        unfold kaDeadline; rcases hsyn_st.1 with h1 | h1 <;> simp [h1]
      have hut_eq : utDeadline ({ row with send := { row.send with iss := start, una := start, next := start, max := start, wl2 := start }, isn := conn.Isn.Seated } : conn.Conn B E) =
          utDeadline row := by
        have hnot_lt_old : ¬ row.send.una.val < row.send.max.val := by
          have hmx : row.send.max.val = row.send.iss.val := congrArg UScalar.val hsyn_st.2
          omega
        unfold utDeadline
        by_cases hms : row.user_timeout_ms = seq.FAR
        · simp [hms]
        · simp only [hms, ↓reduceIte]
          rcases hsyn_st.1 with h1 | h1 <;> simp [h1, hnot_lt_old]
      exact ⟨a11.1, by rw [hka_eq]; exact a11.2.1, by rw [hut_eq]; exact a11.2.2.1, a11.2.2.2⟩
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    cases (Prod.mk.inj (ok_inj hplan)).1
  | Nothing =>
    cases (Prod.mk.inj (ok_inj hplan)).1
  | Segment pl =>
    obtain ⟨i_now, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨o, ho, hplan⟩ := bind_ok_inv hplan
    cases o with
    | none => cases (Prod.mk.inj (ok_inj hplan)).1
    | some b1 =>
      obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hplan)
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
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, _, _, a8, _, _, a11, a12, a13⟩ := hwf1.ft hft1
      have hpl_eq : b5.plan = pl :=
        (build_header_and_len iR iM eR eM { row1 with now := i_now } pl b5 a1 a12 ho).1
      have hpf : PlanFacts row1 pl :=
        plan_gives_facts iR iM eR eM row1 pl (fun _ => a2) (fun _ => a2') (fun _ hns => a3 hns)
          (fun _ => a4) (fun _ => a4') (fun _ hns hl => a13 hns hl) hp
      have hpf' : PlanFacts { row1 with now := i_now } b5.plan := by
        rw [hpl_eq]
        exact ⟨hpf.seq_ge_una_or_ka, hpf.seq_le_max, hpf.progress⟩
      exact ⟨hlen_eq, by rwa [hpl_eq], hpf', a1, a12, a2, a2', a4, a4', a5, a8, hwf1.ka_ms_ok, hwf1.ut_ms_ok, a11⟩

/-! ## 3. `offer_burst_le` and loop-level `choose_len_burst_le` -/

section HostBurst

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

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
    obtain ⟨⟨b_rep, clk1, row1⟩, htick_part, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have htick_props : s.clock.val ≤ clk1.val ∧
        (clk1 = s.clock → rowBurstLe s.clock row row1) ∧
        BurstRowWf lwE clk1 row1 := by
      split at htick_part
      · rename_i hlt_far
        obtain ⟨eff, heff, htick_part⟩ := bind_ok_inv htick_part
        have heff_ge : s.clock.val ≤ eff.val := by
          split at heff
          · obtain rfl := ok_inj heff; exact le_refl _
          · rename_i hge; obtain rfl := ok_inj heff; have : ¬ now.val < s.clock.val := hge; omega
        split at htick_part
        · obtain ⟨⟨_, row2⟩, ht2, htick_part⟩ := bind_ok_inv htick_part; simp only [uncurry_apply_pair] at htick_part
          obtain ⟨_, _, htick_part⟩ := bind_ok_inv htick_part
          obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj htick_part)
          have hwf2 : BurstRowWf lwE clk1 row1 := by
            unfold tick_if_not_deferred at ht2
            simp only [lift, bind_ok] at ht2
            split at ht2
            · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht2); exact burstRowWf_mono hwf heff_ge
            · obtain ⟨r2, hr2, ht2⟩ := bind_ok_inv ht2
              obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj ht2)
              exact tick_preserves_ft_wf _ _ _ _ lwE s.clock clk1 row r2 hwf heff_ge hr2
          refine ⟨heff_ge, fun hce => ?_, hwf2⟩
          by_cases hft : HasFourTuple row.state
          · obtain ⟨_, _, _, _, _, _, _, hcfg, hbnd, _, hmin, hka_le, hidle, _, _⟩ := hwf.ft hft
            rw [hce] at ht2
            exact tick_if_not_deferred_burst_le _ _ _ _ s.clock row row1 _ hka_le hidle hcfg hbnd hmin ht2
          · exfalso
            have hwake : row.timers.wake = seq.FAR := by
              cases hs : row.state <;> simp [HasFourTuple, hs] at hft
              · exact hwf.closed_wake hs
              · exact hwf.listen_wake hs
            have hlt_v : row.timers.wake.val < seq.FAR.val := hlt_far
            rw [hwake] at hlt_v
            exact lt_irrefl _ hlt_v
        · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj htick_part)
          exact ⟨le_refl _, fun _ => rowBurstLe_refl s.clock row, hwf⟩
      · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj htick_part)
        exact ⟨le_refl _, fun _ => rowBurstLe_refl s.clock row, hwf⟩
    obtain ⟨hclk1_ge, hrb1, hwf1⟩ := htick_props
    split at h
    · obtain ⟨⟨r_rst, b1_rst⟩, hrst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hrst_eq : r_rst = row1.reset := by
        cases hr : row1.reset <;> rw [hr] at hrst <;> exact (Prod.mk.inj (ok_inj hrst)).1.symm
      cases b1_rst with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hr1_eq : { row1 with reset := r_rst } = row1 := by rw [hrst_eq]
        rw [hr1_eq] at h
        let s_mid : Tcp M Bf Rn Rw Ow :=
          { s with rows := back0 (some row1), reports_owed := b_rep, clock := clk1 }
        obtain ⟨hcnt_mid, hread_mid⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row1
        have hcnt_m : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_mid.rows = ok n := hcnt_mid.trans hcnt
        have hb_rst := offer_reset_burst_le mem hRows s_mid s1 at_ now o n hcnt_m hat h
        obtain ⟨hc_rst, _, hcnt_rst, hprep_rst, hoth_rst⟩ := offer_reset_facts mem hRows s_mid s1 at_ now o h
        have hburst_mid : burst mem s_mid ≤ burst mem s := by
          by_cases hgt : s.clock.val < clk1.val
          · exact Nat.le_of_lt (burst_lt_of_clock_gt mem hgt)
          · have hce : clk1 = s.clock := UScalar.eq_of_val_eq (by omega)
            exact burst_le_of_row_update mem (s := s) (s' := s_mid) hce
              (by unfold L5; change (if s.deferred_mask ≠ 0#u8 ∧ s.deferred_at.val < clk1.val then 1 else 0) ≤ _; rw [hce])
              (le_refl _) hcnt hcnt_m hat hrow0
              (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) at_ = _; rw [hread_mid at_]; simp)
              (fun j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) j = _; rw [hread_mid j]; simp [hj])
              (hrb1 hce)
        refine ⟨le_trans hb_rst hburst_mid, le_trans hclk1_ge hc_rst, hcnt_rst.trans hcnt_m,
          fun ho j hj => ((hoth_rst ho).2.2.2.2 j hj).trans (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 _) j = _; rw [hread_mid j]; simp [hj]),
          fun len ho => Or.inl (hprep_rst len ho)⟩
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨i_clk, eff2⟩, hieff, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hi_ge : clk1.val ≤ i_clk.val := by
          split at hieff
          · rename_i hgt; obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hieff); have : clk1.val < now.val := hgt; omega
          · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hieff); exact le_refl _
        obtain ⟨⟨r1_res, b2_res⟩, hres1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hres1_eq : r1_res = row1.resend := by
          cases hr : row1.resend <;> rw [hr] at hres1 <;> exact (Prod.mk.inj (ok_inj hres1)).1.symm
        obtain ⟨⟨b3_rep, row2⟩, hrow2, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hrow1_id : { row1 with resend := r1_res, reset := r_rst } = row1 := by rw [hres1_eq, hrst_eq]
        have hrow2_props : rowBurstLe s.clock row1 row2 ∧ BurstRowWf lwE clk1 row2 := by
          cases b2_res with
          | true =>
            simp only [↓reduceIte] at hrow2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrow2)
            rw [hrow1_id]; exact ⟨rowBurstLe_refl s.clock row1, hwf1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrow2
            obtain ⟨⟨_, row3_c⟩, hcf, hrow2⟩ := bind_ok_inv hrow2; simp only [uncurry_apply_pair] at hrow2
            obtain ⟨_, _, hrow2⟩ := bind_ok_inv hrow2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrow2)
            rw [hrow1_id] at hcf
            exact ⟨check_fast_retrans_burst_le _ _ _ _ s.clock eff2 row1 row3_c _ hcf,
              check_fast_retrans_preserves_wf _ _ _ _ lwE clk1 eff2 row1 row3_c _ hwf1 hcf⟩
        obtain ⟨⟨b4_ok, row3, b5_built⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hrb_plan := plan_row_burst_le _ _ _ _ s.clock eff2 s.key row2 row3 s.built b5_built b4_ok hplan
        obtain ⟨hcnt3, hread3⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row3
        have hburst_row3 : ∀ (s_out : Tcp M Bf Rn Rw Ow),
            s_out.clock = i_clk → s_out.rows = back0 (some row3) →
            s_out.owed_len = s.owed_len → s_out.deferred_mask = s.deferred_mask →
            s_out.deferred_at = s.deferred_at →
            burst mem s_out ≤ burst mem s := by
          intro s_out hco hro howo hdmo hdao
          by_cases hgt : s.clock.val < i_clk.val
          · exact Nat.le_of_lt (burst_lt_of_clock_gt mem (by rw [hco]; exact hgt))
          · have hce1 : clk1 = s.clock := UScalar.eq_of_val_eq (by omega)
            have hce2 : s_out.clock = s.clock := by rw [hco]; exact UScalar.eq_of_val_eq (by omega)
            have hrb_all : rowBurstLe s.clock row row3 :=
              rowBurstLe_trans (hrb1 hce1) (rowBurstLe_trans hrow2_props.1 hrb_plan)
            exact burst_le_of_row_update mem (s := s) (s' := s_out) hce2
              (by unfold L5; rw [hdmo, hdao, hce2]) (by rw [howo])
              hcnt (by rw [hro]; exact hcnt3.trans hcnt) hat hrow0
              (by rw [hro, hread3 at_]; simp)
              (fun j hj => by rw [hro, hread3 j]; simp [hj]) hrb_all
        cases b4_ok with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨len1, hlen1, h⟩ := bind_ok_inv h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          refine ⟨hburst_row3 _ rfl rfl rfl rfl rfl, le_trans hclk1_ge hi_ge, hcnt3.trans hcnt,
            (fun hc _ _ => by cases hc),
            fun len hlo => ?_⟩
          obtain rfl := Option.some.inj hlo
          refine Or.inr ⟨rfl, row3, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row3)) at_ = _; rw [hread3 at_]; simp, ?_⟩
          exact plan_row_ready _ _ _ _ lwE clk1 eff2 s.key row2 row3 s.built b5_built len1 hrow2_props.2 hplan hlen1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨hburst_row3 _ rfl rfl rfl rfl rfl, le_trans hclk1_ge hi_ge, hcnt3.trans hcnt,
            fun _ j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row3)) j = _; rw [hread3 j]; simp [hj],
            fun _ hc => by cases hc⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row1
      have hb_le : burst mem { s with rows := back0 (some row1), reports_owed := b_rep, clock := clk1 } ≤ burst mem s := by
        by_cases hgt : s.clock.val < clk1.val
        · exact Nat.le_of_lt (burst_lt_of_clock_gt mem hgt)
        · have hce : clk1 = s.clock := UScalar.eq_of_val_eq (by omega)
          exact burst_le_of_row_update mem (s := s) (s' := { s with rows := back0 (some row1), reports_owed := b_rep, clock := clk1 }) hce
            (by unfold L5; change (if s.deferred_mask ≠ 0#u8 ∧ s.deferred_at.val < clk1.val then 1 else 0) ≤ _; rw [hce])
            (le_refl _) hcnt (hcnt1.trans hcnt) hat hrow0
            (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) at_ = _; rw [hread1 at_]; simp)
            (fun j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) j = _; rw [hread1 j]; simp [hj])
            (hrb1 hce)
      exact ⟨hb_le, hclk1_ge, hcnt1.trans hcnt,
        fun _ j hj => by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) j = _; rw [hread1 j]; simp [hj],
        fun _ hc => by cases hc⟩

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
        fun hft => ?_⟩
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
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          exact ⟨le_trans hb3 (le_trans hb2 hb_st), hcnt3, fun _ _ => Or.inl rfl⟩
        | some p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨hr_lt, c, hc, hready⟩ := hp3 p.1 p.2 rfl
          exact ⟨le_trans hb3 (le_trans hb2 hb_st), hcnt3,
            fun len hlo => by obtain rfl := Option.some.inj hlo; exact Or.inr ⟨p.1, c, rfl, hr_lt, hc, hready⟩⟩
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
  obtain ⟨cs, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨n, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, s') at hprep
  change Tcp.write_chosen mem s' now out = ok (s'', out') at hemit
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
      exact lt_of_lt_of_le (write_chosen_reset_burst_lt mem s1 s'' now out out' hp hemit) hb1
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
        rw [hs'_eq] at hemit
        have hlt2 := write_chosen_row_burst_lt mem laws.rows s1 s'' now out out' at_ n c
          hp hcnt1 hr_lt hrow_c
          (fun bw out2 hwr => write_ok_of_built _ _ _ _ c s1.built.plan s1.built out out2 bw
            hready.cold_tx_sound hready.tx_ok hready.built_ok (by rw [hlen, hd_len, hready.len_eq]) hwr)
          (fun c1 hsent => sent_burst_lt _ _ _ _ (effNow s1 now) c c1 s1.built
            (lt_of_le_of_lt hready.next_max hready.max_lt) hready.max_lt hready.iss_una hready.iss_next
            hready.next_max hready.una_max hready.rto_ge hready.ka_ms_ok hready.ut_ms_ok hready.idle_ok hready.plan_facts hsent)
          hemit
        exact lt_of_lt_of_le hlt2 hb1

theorem prepare_unsent_burst_lt {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (f : fictionet_interface_datagrams.SendRefusal)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hunsent : (tcpTakes mem).LayerInst.unsent s' now f = ok s'') :
    burst mem s'' < burst mem s := by
  obtain ⟨cs, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨n, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, s') at hprep
  change Tcp.unsent_chosen mem s' now = ok s'' at hunsent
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
      exact lt_of_lt_of_le (unsent_chosen_reset_burst_lt mem s1 s'' now hp hunsent) hb1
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
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
        have hs'_eq : ({ s1 with prepared := Prepared.Row at_, built := b_out } : Tcp M Bf Rn Rw Ow) = s1 := by
          rw [← hp, hb_eq]
        rw [hs'_eq] at hunsent
        have hlt2 := unsent_chosen_row_burst_lt mem laws.rows s1 s'' now at_ n c
          hp hcnt1 hr_lt hrow_c
          (fun c1 hsent => sent_burst_lt _ _ _ _ (effNow s1 now) c c1 s1.built
            (lt_of_le_of_lt hready.next_max hready.max_lt) hready.max_lt hready.iss_una hready.iss_next
            hready.next_max hready.una_max hready.rto_ge hready.ka_ms_ok hready.ut_ms_ok hready.idle_ok hready.plan_facts hsent)
          hunsent
        exact lt_of_lt_of_le hlt2 hb1

#print axioms write_ok_of_built
#print axioms prepare_emit_burst_lt
#print axioms prepare_unsent_burst_lt

end TcpLayerTopTimersBurstHost
