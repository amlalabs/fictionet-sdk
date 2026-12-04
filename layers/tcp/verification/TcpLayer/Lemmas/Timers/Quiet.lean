import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Progress
import TcpLayer.Lemmas.Timers.Retransmit
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.RetransAllowed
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake TcpLayerTopTimersChosen
open TcpLayerStepClock
  TcpLayerTopTimersWakeStep TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersReset TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val max64_val sub0_val)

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

private theorem fill_sack_loop0_bound :
    ∀ (fuel : Nat) (a : Std.Array U64 4#usize) (opts opts' : fictionet_proto_tcp.segment.Summary)
      (max_blocks : Usize) (rows : Slice assemble.Run) (len : Usize)
      (used used' : Std.Array Usize 4#usize) (out out' r rlen : Usize),
      4 - r.val ≤ fuel →
      out.val ≤ max_blocks.val →
      output.Conn.fill_sack_loop0 a opts max_blocks rows len used out r rlen = ok (opts', used', out') →
      opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
      opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted ∧
      out'.val ≤ max_blocks.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro a opts opts' max_blocks rows len used used' out out' r rlen hfuel hout h
    rw [output.Conn.fill_sack_loop0] at h
    have hnot : ¬ (r.val < 4) := by omega
    have hf : ((decide (r < rlen) && decide (r < 4#usize)) && decide (out < max_blocks)) = false := by
      have : ¬ (r < 4#usize) := hnot; simp [this]
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, rfl, rfl, rfl, hout⟩
  | succ k ih =>
    intro a opts opts' max_blocks rows len used used' out out' r rlen hfuel hout h
    rw [output.Conn.fill_sack_loop0] at h
    by_cases hcond : ((decide (r < rlen) && decide (r < 4#usize)) && decide (out < max_blocks)) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hr_lt : r.val < 4 := hcond.1.2
      have ho_lt : out.val < max_blocks.val := hcond.2
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨opts1, used1, out1⟩, h1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have h1_p : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
          opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted ∧
          out1.val ≤ max_blocks.val := by
        split at h1
        · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨out2, hout2, h1⟩ := bind_ok_inv h1
          have hov := add_ok out 1#usize out2 hout2
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
          have h1u : (1#usize).val = 1 := rfl
          exact ⟨rfl, rfl, rfl, rfl, by omega⟩
        · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl, hout⟩
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
      have hr1v := add_ok r 1#usize r1 hr1
      have h1u : (1#usize).val = 1 := rfl
      obtain ⟨a', b', c', d', e'⟩ := ih a opts1 opts' max_blocks rows len used1 used' out1 out' r1 rlen
        (by omega) h1_p.2.2.2.2 h
      exact ⟨a'.trans h1_p.1, b'.trans h1_p.2.1, c'.trans h1_p.2.2.1, d'.trans h1_p.2.2.2.1, e'⟩
    · have hf : ((decide (r < rlen) && decide (r < 4#usize)) && decide (out < max_blocks)) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, rfl, rfl, rfl, hout⟩

private theorem fill_sack_loop1_bound :
    ∀ (fuel : Nat) (opts opts' : fictionet_proto_tcp.segment.Summary)
      (max_blocks : Usize) (rows : Slice assemble.Run) (len : Usize)
      (used : Std.Array Usize 4#usize) (out out' i : Usize),
      len.val - i.val ≤ fuel →
      out.val ≤ max_blocks.val →
      output.Conn.fill_sack_loop1 opts max_blocks rows len used out i = ok (opts', out') →
      opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
      opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted ∧
      out'.val ≤ max_blocks.val := by
  intro fuel
  induction fuel with
  | zero =>
    intro opts opts' max_blocks rows len used out out' i hfuel hout h
    rw [output.Conn.fill_sack_loop1] at h
    have hnot : ¬ (i.val < len.val) := by omega
    have hf : (decide (i < len) && decide (out < max_blocks)) = false := by
      have : ¬ (i < len) := hnot; simp [this]
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨rfl, rfl, rfl, rfl, hout⟩
  | succ k ih =>
    intro opts opts' max_blocks rows len used out out' i hfuel hout h
    rw [output.Conn.fill_sack_loop1] at h
    by_cases hcond : (decide (i < len) && decide (out < max_blocks)) = true
    · simp only [hcond, ↓reduceIte] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hi_lt : i.val < len.val := hcond.1
      have ho_lt : out.val < max_blocks.val := hcond.2
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨opts1, used1, out1⟩, h1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have h1_p : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
          opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted ∧
          out1.val ≤ max_blocks.val := by
        split at h1
        · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨_, _, h1⟩ := bind_ok_inv h1
          obtain ⟨out2, hout2, h1⟩ := bind_ok_inv h1
          have hov := add_ok out 1#usize out2 hout2
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
          have h1u : (1#usize).val = 1 := rfl
          exact ⟨rfl, rfl, rfl, rfl, by omega⟩
        · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
          exact ⟨rfl, rfl, rfl, rfl, hout⟩
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v := add_ok i 1#usize i1 hi1
      have h1u : (1#usize).val = 1 := rfl
      obtain ⟨a, b, c, d, e⟩ := ih opts1 opts' max_blocks rows len used1 out1 out' i1 (by omega) h1_p.2.2.2.2 h
      exact ⟨a.trans h1_p.1, b.trans h1_p.2.1, c.trans h1_p.2.2.1, d.trans h1_p.2.2.2.1, e⟩
    · have hf : (decide (i < len) && decide (out < max_blocks)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨rfl, rfl, rfl, rfl, hout⟩

private theorem fill_sack_bound {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (opts opts' : fictionet_proto_tcp.segment.Summary) (cap : Usize)
    (hcap : cap.val ≤ 4) (h0 : opts.sack_len = 0#u8)
    (h : output.Conn.fill_sack iR iM eR eM c opts cap = ok opts') :
    opts'.mss = opts.mss ∧ opts'.window_scale = opts.window_scale ∧
    opts'.timestamps = opts.timestamps ∧ opts'.sack_permitted = opts.sack_permitted ∧
    opts'.sack_len.val ≤ cap.val := by
  unfold output.Conn.fill_sack at h
  split at h
  · obtain rfl := ok_inj h; rw [h0]; exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le _⟩
  · rename_i hne
    have hcap_pos : 1 ≤ cap.val := by
      by_contra hlt; apply hne; apply UScalar.eq_of_val_eq
      have : (0#usize).val = 0 := rfl; omega
    obtain ⟨rows, _, h⟩ := bind_ok_inv h
    obtain ⟨first, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨opts1, used1, out⟩, h1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have h1_p : opts1.mss = opts.mss ∧ opts1.window_scale = opts.window_scale ∧
        opts1.timestamps = opts.timestamps ∧ opts1.sack_permitted = opts.sack_permitted ∧
        out.val ≤ cap.val := by
      split at h1
      · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨_, _, h1⟩ := bind_ok_inv h1
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, hcap_pos⟩
      · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
        exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le _⟩
    obtain ⟨⟨opts2, used2, out1⟩, hloop0, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨a0, b0, d0, e0, ho0⟩ := fill_sack_loop0_bound 4 c.incarnation.recv_cold.sack_recent opts1 opts2 cap rows
      c.early.len used1 used2 out out1 0#usize c.incarnation.recv_cold.sack_recent_len (by simp) h1_p.2.2.2.2 hloop0
    obtain ⟨⟨opts3, out2⟩, hloop1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨a1, b1, d1, e1, ho1⟩ := fill_sack_loop1_bound c.early.len.val opts2 opts3 cap rows
      c.early.len used2 out1 out2 0#usize (by simp) ho0 hloop1
    simp only [lift, bind_ok] at h
    obtain rfl := ok_inj h
    have hcv : (UScalar.cast UScalarTy.U8 out2).val = out2.val := by
      rw [UScalar.cast_val_eq]
      have h256 : 2 ^ UScalarTy.U8.numBits = 256 := by decide
      rw [h256]; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨a1.trans (a0.trans h1_p.1), b1.trans (b0.trans h1_p.2.1),
      d1.trans (d0.trans h1_p.2.2.1), e1.trans (e0.trans h1_p.2.2.2.1), by rw [hcv]; exact ho1⟩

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

private theorem data_mss_cold_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U64)
    (h : output.Conn.data_mss_cold iR iM eR eM c = ok m) :
    m.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss_cold at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact le_refl _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [sub0_val h]; omega

private theorem data_mss_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (m : U64)
    (h : output.Conn.data_mss iR iM eR eM c = ok m) :
    m.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact le_refl _
  · exact data_mss_cold_le iR iM eR eM c m h

private theorem fits_le_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (unsent mss res : U64)
    (h : output.Conn.fits iR iM eR eM c unsent mss = ok res) :
    res.val ≤ mss.val := by
  unfold output.Conn.fits at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  rw [min64_val h]; exact Nat.min_le_right _ _

private theorem sendable_unsent_le_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (unsent mss res : U64)
    (h : output.Conn.sendable_unsent iR iM eR eM c unsent mss = ok res) :
    res.val ≤ mss.val := by
  unfold output.Conn.sendable_unsent at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    rw [min64_val h]; exact Nat.min_le_right _ _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · rw [min64_val h]; exact Nat.min_le_right _ _
    · obtain rfl := ok_inj h; exact Nat.zero_le _

private theorem sendable_pick_le_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (counted : Bool) (unsent mss res : U64)
    (h : (if counted then output.Conn.sendable_counted iR iM eR eM c unsent mss
      else output.Conn.sendable_unsent iR iM eR eM c unsent mss) = ok res) :
    res.val ≤ mss.val := by
  split at h
  · unfold output.Conn.sendable_counted at h
    obtain ⟨t, ht, h⟩ := bind_ok_inv h
    have htm := sendable_unsent_le_mss iR iM eR eM c unsent mss t ht
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      rw [min64_val h]; omega
    · obtain rfl := ok_inj h; exact htm
  · exact sendable_unsent_le_mss iR iM eR eM c unsent mss res h

private theorem plan_ack_text_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (h : output.Conn.plan_ack iR iM eR eM c = ok (some pl)) :
    pl.text.val = 0 := by
  unfold output.Conn.plan_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); rfl
  · cases ok_inj h

private theorem plan_syn_text_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (pl : output.Plan)
    (h : output.Conn.plan_syn iR iM eR eM c fl = ok (some pl)) :
    pl.text.val = 0 := by
  unfold output.Conn.plan_syn at h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); rfl
  · exact plan_ack_text_zero iR iM eR eM c pl h

private theorem plan_again_text_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (start text : U64) (pl : output.Plan)
    (h : output.Conn.plan_again iR iM eR eM c start text = ok pl) :
    pl.text = text := by
  unfold output.Conn.plan_again at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · simp only [lift, bind_ok] at h; obtain rfl := ok_inj h; rfl
  · obtain rfl := ok_inj h; rfl

private theorem plan_text_le_1460 {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan)
    (hmss : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent → c.incarnation.state ≠ .TimeWait → c.incarnation.agreed.send_mss.val ≤ 1460)
    (hp : output.Conn.plan iR iM eR eM c = ok (output.Planned.Segment pl)) :
    pl.text.val ≤ 1460 := by
  have hseg : ∀ o, output.segment_or_nothing o = ok (output.Planned.Segment pl) → o = some pl := by
    intro o h; unfold output.segment_or_nothing at h
    cases o with
    | none => cases ok_inj h
    | some p => obtain rfl := output.Planned.Segment.inj (ok_inj h); rfl
  have htail_cold : ∀ (c1 : conn.Conn B E) (unsent m ts_room : U64) (cond : Bool),
      m.val ≤ 1460 →
      (if cond = true then do
          let i ← output.Conn.fits iR iM eR eM c1 unsent m
          let fits ← seq.min64 i ts_room
          let i1 ← lift (arrive.ACK ||| arrive.PSH)
          if fits > 0#u64 then ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := fits, flags := i1 })
          else ok (output.Planned.Segment { seq := c1.incarnation.send.next, text := 1#u64, flags := i1 })
        else do
          let b1 ← match c1.incarnation.keep_alive_owed with | .No => ok false | .Owed => ok true
          if (b1 && (c1.incarnation.send.max = c1.incarnation.send.una)) && (¬ c1.incarnation.ack_owed) then do
            let i ← c1.incarnation.send.next - 1#u64
            ok (output.Planned.Segment { seq := i, text := 0#u64, flags := arrive.ACK })
          else do
            let o ← output.Conn.plan_ack iR iM eR eM c1
            match o with
            | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
            | some p => ok (output.Planned.Segment p)) = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent m ts_room cond hm h
    split at h
    · obtain ⟨f0, hf0, h⟩ := bind_ok_inv h
      obtain ⟨f, hf, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      have h1 := fits_le_mss iR iM eR eM c1 unsent m f0 hf0
      have h2 := min64_val hf
      have h1u : (1#u64).val = 1 := rfl
      split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : unsent > 0#u64 <;> simp [hu] at h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          rw [plan_ack_text_zero iR iM eR eM c1 p ho]; exact Nat.zero_le _
  have hecn_hold : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_ecn_hold iR iM eR eM c1 unsent = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
    obtain ⟨m, hm_ok, h⟩ := bind_ok_inv h
    have hm_le := data_mss_cold_le iR iM eR eM c1 m hm_ok
    obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
    obtain ⟨rr, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨i, hi, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨txt, htxt, h⟩ := bind_ok_inv h
      have hi_le := sendable_unsent_le_mss iR iM eR eM c1 unsent m i hi
      have hi1_le := min64_val hi1
      have htxt_le := min64_val htxt
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega)
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
        · exact htail_cold c1 unsent m ts_room false (by omega) (by rw [ite_eq_right Bool.false_ne_true]; exact h)
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
      · exact htail_cold c1 unsent m ts_room false (by omega) (by rw [ite_eq_right Bool.false_ne_true]; exact h)
  have hnew_tx : ∀ (c1 : conn.Conn B E) (unsent : U64) (counted : Bool),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new_tx iR iM eR eM c1 unsent counted = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent counted hm h
    unfold output.Conn.plan_new_tx at h
    split at h
    · exact hecn_hold c1 unsent hm h
    · obtain ⟨m, hm_ok, h⟩ := bind_ok_inv h
      have hm_le := data_mss_cold_le iR iM eR eM c1 m hm_ok
      obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨hold, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨⟨s, r1, txt⟩, htxt, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have htxt_le : txt.val ≤ m.val := by
          split at htxt
          · obtain ⟨i, hi, htxt⟩ := bind_ok_inv htxt
            obtain ⟨raw, hraw, htxt⟩ := bind_ok_inv htxt
            obtain ⟨⟨r2, b⟩, _, htxt⟩ := bind_ok_inv htxt; simp only [uncurry_apply_pair] at htxt
            obtain ⟨⟨s1, i1⟩, hi1, htxt⟩ := bind_ok_inv htxt; simp only [uncurry_apply_pair] at htxt
            have h1 := sendable_pick_le_mss iR iM eR eM _ counted unsent m i hi
            have h2 := min64_val hraw
            have h3 : i1.val ≤ raw.val := by
              split at hi1
              · obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                simp only [lift, bind_ok] at hi1
                obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                obtain ⟨t1, ht1, hi1⟩ := bind_ok_inv hi1
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hi1)
                split at ht1
                · obtain rfl := ok_inj ht1; exact Nat.zero_le _
                · have bound := min64_val ht1; omega
              · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hi1); exact le_refl _
            obtain ⟨_, _, rfl⟩ := Prod.mk.inj (ok_inj htxt)
            omega
          · obtain ⟨_, _, rfl⟩ := Prod.mk.inj (ok_inj htxt); exact Nat.zero_le _
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega
          · obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          let c2 : conn.Conn B E := { c1 with
            incarnation.send := s
            incarnation.congestion.recovery := r
            incarnation.congestion.repair := r1 }
          exact htail_cold c2 unsent m ts_room _ (by omega) h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        exact htail_cold { c1 with incarnation.congestion.recovery := r } unsent m ts_room _ (by omega) h
  have hnew_text : ∀ (c1 : conn.Conn B E) (unsent txt : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 → txt.val ≤ c1.incarnation.agreed.send_mss.val →
      output.Conn.plan_new_text iR iM eR eM c1 unsent txt = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent txt hm htm h
    unfold output.Conn.plan_new_text at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega
      · obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨f, hf_ok, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        have hf_le := fits_le_mss iR iM eR eM c1 unsent c1.incarnation.agreed.send_mss f hf_ok
        have h1u : (1#u64).val = 1 := rfl
        split at h <;> (obtain rfl := output.Planned.Segment.inj (ok_inj h); dsimp only; omega)
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h
          cases o with
          | none => by_cases hu : unsent > 0#u64 <;> simp [hu] at h
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            rw [plan_ack_text_zero iR iM eR eM _ p ho]; exact Nat.zero_le _
  have hlimited (c1 : conn.Conn B E) (unsent : U64) (hm : c1.incarnation.agreed.send_mss.val ≤ 1460)
      (next : Result output.Planned) (keep : next = ok (.Segment pl) → pl.text.val ≤ 1460)
      (run : (do
        let offered ← output.Conn.plan_limited_transmit iR iM eR eM c1 unsent
        match offered with
        | none => next
        | some chosen => ok (.Segment chosen)) = ok (.Segment pl)) : pl.text.val ≤ 1460 := by
    obtain ⟨offered, limited, run⟩ := bind_ok_inv run
    cases offered with
    | none => exact keep run
    | some chosen =>
      obtain rfl := output.Planned.Segment.inj (ok_inj run)
      unfold output.Conn.plan_limited_transmit at limited
      obtain ⟨_, _, limited⟩ := bind_ok_inv limited
      split at limited
      · cases ok_inj limited
      · obtain ⟨mss, mssResult, limited⟩ := bind_ok_inv limited
        obtain ⟨room, roomResult, limited⟩ := bind_ok_inv limited
        obtain ⟨_, _, limited⟩ := bind_ok_inv limited
        obtain ⟨text, textResult, limited⟩ := bind_ok_inv limited
        obtain ⟨_, _, limited⟩ := bind_ok_inv limited
        simp only [lift, bind_ok] at limited
        obtain ⟨_, _, limited⟩ := bind_ok_inv limited
        obtain ⟨_, _, limited⟩ := bind_ok_inv limited
        split at limited
        · cases ok_inj limited
        · obtain rfl := Option.some.inj (ok_inj limited)
          have mssBound := data_mss_cold_le iR iM eR eM c1 mss mssResult
          have roomBound := min64_val roomResult
          have textBound := min64_val textResult
          dsimp only
          omega
  have hnew_cold : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new_cold iR iM eR eM c1 unsent = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    unfold output.Conn.plan_new_cold at h
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact hlimited c1 unsent hm _ (hnew_tx c1 unsent true hm) h
      · apply hlimited c1 unsent hm _ _ h
        intro h
        obtain ⟨⟨a, txt⟩, hat, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        have hat_p : a = c1.incarnation.agreed ∧ txt.val ≤ c1.incarnation.agreed.send_mss.val := by
          split at hat
          · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
            exact ⟨rfl, sendable_pick_le_mss iR iM eR eM c1 true unsent c1.incarnation.agreed.send_mss t1 ht1⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat); exact ⟨rfl, Nat.zero_le _⟩
        obtain ⟨rfl, htm⟩ := hat_p
        exact hnew_text c1 unsent txt hm htm h
    · exact hlimited c1 unsent hm _ (hnew_tx c1 unsent false hm) h
  have hnew_fast : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.incarnation.agreed.send_mss.val ≤ 1460 →
      (do
        let (a, text) ←
          if unsent > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c1 unsent c1.incarnation.agreed.send_mss
            ok (c1.incarnation.agreed, text1)
          else ok (c1.incarnation.agreed, 0#u64)
        output.Conn.plan_new_text iR iM eR eM { c1 with incarnation := { c1.incarnation with agreed := a } } unsent text) =
          ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    obtain ⟨⟨a, txt⟩, hat, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hat_p : a = c1.incarnation.agreed ∧ txt.val ≤ c1.incarnation.agreed.send_mss.val := by
      split at hat
      · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, sendable_unsent_le_mss iR iM eR eM c1 unsent c1.incarnation.agreed.send_mss t1 ht1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat); exact ⟨rfl, Nat.zero_le _⟩
    obtain ⟨rfl, htm⟩ := hat_p
    exact hnew_text c1 unsent txt hm htm h
  have hnew : ∀ (c1 : conn.Conn B E), c1.incarnation.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new iR iM eR eM c1 = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 hm h
    unfold output.Conn.plan_new at h
    obtain ⟨unsent, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hf_eq : f = c1.incarnation.send.fin := by
        cases h1 : c1.incarnation.send.fin <;> rw [h1] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have howed_eq : owed = c1.incarnation.keep_alive_owed := by
        cases h1 : c1.incarnation.keep_alive_owed <;> rw [h1] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
      subst hf_eq; subst howed_eq
      split at h
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        rw [plan_ack_text_zero iR iM eR eM _ pl (hseg o h ▸ ho)]; exact Nat.zero_le _
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        simp only [lift, bind_ok] at h
        split at h
        · exact hnew_cold _ unsent hm h
        · exact hnew_fast c1 unsent hm h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      simp only [lift, bind_ok] at h
      split at h
      · exact hnew_cold c1 unsent hm h
      · exact hnew_fast c1 unsent hm h
  have hopen : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent → c.incarnation.state ≠ .TimeWait →
      output.Conn.plan_open iR iM eR eM c = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro hft hns hntw h
    have hm := hmss hft hns hntw
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg o h ▸ ho)]; exact Nat.zero_le _
    · obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · exact hnew { c with incarnation.resend := r } hm h
      · unfold output.Conn.plan_owed at h
        obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => exact hnew { c with incarnation.resend := r } hm h
        | some p =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
            cases o1 with
            | none => cases ok_inj h
            | some a =>
              obtain rfl := output.Planned.Segment.inj (ok_inj h)
              rw [plan_ack_text_zero iR iM eR eM _ _ ho1]; exact Nat.zero_le _
          have hp_eq : p = pl := output.Planned.Segment.inj (ok_inj h)
          subst hp_eq
          unfold output.Conn.plan_resend at ho
          obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
          split at ho
          · unfold output.Conn.plan_lost at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            split at ho
            · cases ok_inj ho
            · simp only [lift, bind_ok] at ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain ⟨m, hm_ok, ho⟩ := bind_ok_inv ho
              obtain ⟨i6, hi6, ho⟩ := bind_ok_inv ho
              obtain ⟨txt, htxt, ho⟩ := bind_ok_inv ho
              split at ho
              · cases ok_inj ho
              · obtain ⟨p1, hp1, ho⟩ := bind_ok_inv ho
                obtain rfl := Option.some.inj (ok_inj ho)
                have hte := plan_again_text_eq iR iM eR eM _ _ txt p1 hp1
                have hm_le := data_mss_le iR iM eR eM _ m hm_ok
                have hi6_le := min64_val hi6
                have htxt_le := min64_val htxt
                rw [hte]; dsimp only at hm_le; omega
          · unfold output.Conn.plan_first at ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨m0, hm0_ok, ho⟩ := bind_ok_inv ho
            split at ho
            · rename_i hc
              obtain ⟨_, _, ho⟩ := bind_ok_inv ho
              obtain rfl := Option.some.inj (ok_inj ho)
              have hm_le := data_mss_le iR iM eR eM _ m0 hm0_ok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              have hpos : 0 < m0.val := hc.2
              have h1 : (1#u64 : U64).val = 1 := rfl
              dsimp only at hm_le ⊢; omega
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨⟨_, _⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            simp only [lift, bind_ok] at ho
            obtain ⟨_, _, ho⟩ := bind_ok_inv ho
            obtain ⟨m, hm_ok, ho⟩ := bind_ok_inv ho
            obtain ⟨i3, hi3, ho⟩ := bind_ok_inv ho
            obtain ⟨i4, hi4, ho⟩ := bind_ok_inv ho
            obtain ⟨p1, hp1, ho⟩ := bind_ok_inv ho
            split at ho
            · cases ok_inj ho
            · obtain rfl := Option.some.inj (ok_inj ho)
              have hte := plan_again_text_eq iR iM eR eM _ _ i4 p1 hp1
              have hm_le := data_mss_le iR iM eR eM _ m hm_ok
              have hi3_le := min64_val hi3
              have hi4_le := min64_val hi4
              rw [hte]; dsimp only at hm_le; omega
  unfold output.Conn.plan at hp
  cases hst : c.incarnation.state <;> rw [hst] at hp <;> dsimp only at hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    rw [plan_ack_text_zero iR iM eR eM c pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    rw [plan_ack_text_zero iR iM eR eM c pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
  · unfold output.Conn.plan_syn_received at hp
    split at hp
    · simp only [lift, bind_ok] at hp
      obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
      rw [plan_syn_text_zero iR iM eR eM c _ pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
    · obtain ⟨⟨_, _⟩, _, hp⟩ := bind_ok_inv hp; simp only [uncurry_apply_pair] at hp
      split at hp
      · split at hp
        · simp only [lift, bind_ok] at hp; obtain rfl := output.Planned.Segment.inj (ok_inj hp)
          have : (0#u64).val = 0 := rfl; dsimp only; omega
        · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
          rw [plan_ack_text_zero iR iM eR eM _ pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
      · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
        rw [plan_ack_text_zero iR iM eR eM _ pl (hseg o hp ▸ ho)]; exact Nat.zero_le _
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · exact hopen (by rw [hst]; trivial) (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h) hp
  · obtain ⟨o, ho, hp⟩ := bind_ok_inv hp
    rw [plan_ack_text_zero iR iM eR eM c pl (hseg o hp ▸ ho)]; exact Nat.zero_le _

/-- `output.Conn.build` NEVER returns `ok none` for any plan with `pl.text.val ≤ 1460`. -/
private theorem build_some_of_text_le {B E : Type}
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

/-- `output.Conn.build` NEVER returns `ok none` for a segment planned by `output.Conn.plan`
on a row with `agreed.send_mss ≤ 1460` (when `state ≠ SynSent, TimeWait`). -/
theorem build_some_of_plan {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_now : conn.Conn B E) (pl : output.Plan)
    (_hnow : c_now = { c with now := c_now.now })
    (hmss : HasFourTuple c.incarnation.state → c.incarnation.state ≠ .SynSent → c.incarnation.state ≠ .TimeWait → c.incarnation.agreed.send_mss.val ≤ 1460)
    (hp : output.Conn.plan iR iM eR eM c = ok (output.Planned.Segment pl)) :
    output.Conn.build iR iM eR eM c_now pl ≠ ok none :=
  build_some_of_text_le iR iM eR eM c_now pl (plan_text_le_1460 iR iM eR eM c pl hmss hp)

/-! ## 2. `QuietRowWf`, `tick_quiet_timers`, and `offer_none_quiet` -/

/-- Exact idle-deadline invariant matching `NotBeforeInv.idle_deadlines_exact`. -/
def IdleExact {B E : Type} (row : conn.Conn B E) : Prop :=
  row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
  (row.incarnation.idle = conn.Idle.Off →
    row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR ∧ row.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
  (row.incarnation.idle = conn.Idle.On →
    row.incarnation.keep_alive_at.val = kaDeadline row ∧ row.incarnation.user_timeout_at.val = utDeadline row)

/-- Per-row well-formedness for quietness after `Tcp.offer` returns `none`. -/
structure QuietRowWf {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (clk : U64) (row : conn.Conn Bf Rn) : Prop where
  burst : BurstRowWf lwE clk row
  live_no_reset : row.incarnation.state ≠ .Closed → row.reset = conn.Reset.None
  tw_only : row.incarnation.state ≠ .TimeWait → row.incarnation.timers.time_wait = seq.FAR ∧ row.incarnation.tw_at_far = false
  wake_eq : row.incarnation.timers.wake.val =
    min row.incarnation.timers.retransmit.val
      (min row.incarnation.timers.ack.val
        (min row.incarnation.timers.time_wait.val
          (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val)))
  idle_exact : IdleExact row
  send_mss_le : HasFourTuple row.incarnation.state → row.incarnation.state ≠ .SynSent → row.incarnation.agreed.send_mss.val ≤ 1460
  tw_buf_zero : row.incarnation.state = .TimeWait → row.send_buffer.len = 0#usize
  native_limits : HasFourTuple row.incarnation.state →
    row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 ∧
    row.incarnation.congestion.mss.val ≤ 65535 ∧
    row.incarnation.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 } ∧
    row.incarnation.rtt.rto.val ≤ 60000

private theorem timeWait_buf_zero_of_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key s l h) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (htw : row.incarnation.state = .TimeWait) :
    row.send_buffer.len = 0#usize := by
  obtain ⟨cs, reads, rows, notBefore, _⟩ := hRel.witness
  have fourTuple : HasFourTuple row.incarnation.state := by rw [htw]; trivial
  have facts := (rows.slot_wf i row hslot).connected fourTuple
  obtain ⟨inc, last, matched, _⟩ := facts.matched
  have active : ActiveRowInc mem laws s cs l i row inc := by
    refine ⟨hslot, ?_, last, matched⟩
    change row.incarnation.state ≠ .Closed
    rw [htw]
    intro closed
    cases closed
  exact (TcpLayerTopCloseArriveCommon.timeWait_send_clean
    reads rows notBefore active htw).2.2.1

theorem quietRowWf_of_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) :
    QuietRowWf (runsLaw laws) s.clock row := by
  obtain ⟨cs, _, hRows, hNb, _⟩ := hRel.witness
  have hde := hNb.idle_deadlines_exact i row hslot
  have hwf := hRows.slot_wf i row hslot
  have hiss_una : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := fun hft =>
    (hwf.connected hft).iss_le_una
  refine ⟨burstRowWf_of_rel hRel hslot, hRows.live_no_reset i row hslot,
    hNb.time_wait_only i row hslot, hNb.timers_wake_eq i row hslot,
    ⟨hde.1, hde.2.2.1, fun hi => ⟨by rw [(hde.2.2.2.1 hi).1, kaDeadline_eq_keepAliveDeadline],
      by rw [(hde.2.2.2.1 hi).2, utDeadline_eq_userTimeoutDeadline row hiss_una]⟩⟩,
    fun hft hns => ?_, fun htw => timeWait_buf_zero_of_rel hRel hslot htw, ?_⟩
  · have hf := hwf.connected hft
    obtain ⟨_, _, hmatch, _⟩ := hf.matched
    have hag := (hmatch.agreed_sync hft hns).1
    change row.agreed.send_mss.val ≤ 1460
    cases h1 : row.ends.network <;> cases h2 : row.agreed.stamps <;>
      rw [h1, h2] at hag <;> dsimp only at hag <;> omega
  · intro hft
    have facts := hwf.connected hft
    have span := facts.send_room
    have cap := facts.rto_max
    have congestion := facts.congestion_wf
    exact ⟨(span_of_room span), congestion.1, (hNb.rtt_min_floor i row hslot).2, cap⟩

private theorem quietRowWf_mono {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {c1 c2 : U64} {row : conn.Conn Bf Rn}
    (hwf : QuietRowWf lwE c1 row) (hle : c1.val ≤ c2.val) :
    QuietRowWf lwE c2 row :=
  ⟨⟨hwf.burst.ka_ms_ok, hwf.burst.ut_ms_ok, hwf.burst.idle_off_iff, hwf.burst.idle_off_ka,
    hwf.burst.closed_wake, hwf.burst.listen_wake, hwf.burst.reopen_tw, hwf.burst.idle_exact, fun hft => by
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.burst.ft hft
      exact ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, le_trans a10 hle, a11, a12, a13⟩,
    le_trans hwf.burst.now_le hle, hwf.burst.rto_cap⟩,
   hwf.live_no_reset, hwf.tw_only, hwf.wake_eq, hwf.idle_exact, hwf.send_mss_le, hwf.tw_buf_zero,
   hwf.native_limits⟩

/-- Helper: `conn.Timers.settle` computes `wake = min(retransmit, ack, time_wait, persist, idle)`. -/
private theorem timers_settle_wake (t t' : conn.Timers)
    (h : conn.Timers.settle t = ok t') :
    t' = { t with wake := t'.wake } ∧
    t'.wake.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  unfold conn.Timers.settle at h
  obtain ⟨m1, h1, h⟩ := bind_ok_inv h
  obtain ⟨m2, h2, h⟩ := bind_ok_inv h
  obtain ⟨m3, h3, h⟩ := bind_ok_inv h
  obtain ⟨m4, h4, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  have v1 := min64_val h1; have v2 := min64_val h2
  have v3 := min64_val h3; have v4 := min64_val h4
  refine ⟨rfl, ?_⟩
  dsimp only; omega

/-- Helper: after `alive.Conn.idle_due` returns `(false, self1)`, `self1.incarnation.timers.idle` is strictly
greater than `now` (when `now < FAR`). -/
private structure QuietKeepAliveStep {B E : Type} (row before after : conn.Conn B E)
    (now : U64) : Prop where
  deadline_gt : now.val < kaDeadline after
  state : after.incarnation.state = row.incarnation.state
  now : after.now = row.now
  owes : after.owes = row.owes
  reset : after.reset = row.reset
  send : after.incarnation.send = row.incarnation.send
  rtt : after.incarnation.rtt = row.incarnation.rtt
  rtt_config : after.incarnation.rtt_config = row.incarnation.rtt_config
  agreed : after.incarnation.agreed = row.incarnation.agreed
  timers : after.incarnation.timers = row.incarnation.timers
  reopen : after.reopen = row.reopen
  keep_alive_ms : after.settings.keep_alive_ms = row.settings.keep_alive_ms
  user_timeout_ms : after.settings.user_timeout_ms = row.settings.user_timeout_ms
  probes_unanswered : after.incarnation.probes_unanswered = row.incarnation.probes_unanswered
  probe_answered : after.incarnation.probe_answered = row.incarnation.probe_answered
  last_heard : after.incarnation.last_heard = row.incarnation.last_heard
  outstanding_since : after.incarnation.outstanding_since = before.incarnation.outstanding_since
  keep_alive_from_mono : row.incarnation.keep_alive_from.val ≤ after.incarnation.keep_alive_from.val

private theorem idle_due_false_gt {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row self1 : conn.Conn B E)
    (hnow_lt : now.val < seq.FAR.val)
    (hka_ms : row.incarnation.state ≠ .TimeWait → row.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ row.settings.keep_alive_ms.val)
    (hidle_off : row.incarnation.idle = conn.Idle.Off → row.settings.keep_alive_ms = seq.FAR)
    (_hrto : 1000 ≤ row.incarnation.rtt.rto.val)
    (hiss : HasFourTuple row.incarnation.state →
      row.incarnation.send.iss.val ≤ row.incarnation.send.una.val)
    (hie : IdleExact row)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (false, self1)) :
    now.val < self1.incarnation.timers.idle.val ∧
    self1.incarnation.state = row.incarnation.state ∧
    self1.now = row.now ∧
    self1.owes = row.owes ∧
    self1.reset = row.reset ∧
    self1.incarnation.send = row.incarnation.send ∧
    self1.incarnation.rtt = row.incarnation.rtt ∧
    self1.incarnation.rtt_config = row.incarnation.rtt_config ∧
    self1.incarnation.agreed = row.incarnation.agreed ∧
    self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
    self1.incarnation.timers.ack = row.incarnation.timers.ack ∧
    self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
    self1.incarnation.timers.persist = row.incarnation.timers.persist ∧
    self1.reopen = row.reopen := by
  have harm_gt : ∀ (c1 c2 : conn.Conn B E),
      alive.Conn.arm_idle iR iM eR eM c1 = ok c2 →
      now.val < kaDeadline c1 → now.val < utDeadline c1 →
      c1.incarnation.state = row.incarnation.state → c1.now = row.now → c1.owes = row.owes → c1.reset = row.reset →
      c1.incarnation.send = row.incarnation.send → c1.incarnation.rtt = row.incarnation.rtt → c1.incarnation.rtt_config = row.incarnation.rtt_config → c1.incarnation.agreed = row.incarnation.agreed →
      c1.incarnation.timers.retransmit = row.incarnation.timers.retransmit → c1.incarnation.timers.ack = row.incarnation.timers.ack →
      c1.incarnation.timers.time_wait = row.incarnation.timers.time_wait → c1.incarnation.timers.persist = row.incarnation.timers.persist →
      c1.reopen = row.reopen →
      now.val < c2.incarnation.timers.idle.val ∧ c2.incarnation.state = row.incarnation.state ∧ c2.now = row.now ∧
      c2.owes = row.owes ∧ c2.reset = row.reset ∧ c2.incarnation.send = row.incarnation.send ∧ c2.incarnation.rtt = row.incarnation.rtt ∧
      c2.incarnation.rtt_config = row.incarnation.rtt_config ∧ c2.incarnation.agreed = row.incarnation.agreed ∧
      c2.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧ c2.incarnation.timers.ack = row.incarnation.timers.ack ∧
      c2.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧ c2.incarnation.timers.persist = row.incarnation.timers.persist ∧
      c2.reopen = row.reopen := by
    intro c1 c2 harm hka_gt hut_gt hs hn ho hr hsn hrtt hrc hag htr hta htt htp hreo
    have established : HasFourTuple c1.incarnation.state →
        c1.incarnation.send.iss.val ≤ c1.incarnation.send.una.val := by
      rw [hs, hsn]
      exact hiss
    obtain ⟨ka, ut, idle, _, arm, kaVal, utVal, idleVal, _⟩ :=
      TcpLayerTopTimersTickRow.arm_idle_spec iR iM eR eM c1 established
    have prepared := ok_inj (harm.symm.trans arm)
    subst c2
    rw [← kaDeadline_eq_keepAliveDeadline c1] at kaVal
    rw [← utDeadline_eq_userTimeoutDeadline c1 established] at utVal
    refine ⟨?_, hs, hn, ho, hr, hsn, hrtt, hrc, hag, htr, hta, htt, htp, hreo⟩
    change now.val < idle.val
    rw [idleVal, kaVal, utVal]
    exact lt_min hka_gt hut_gt
  have hka_step_gt : ∀ (c0 c1 : conn.Conn B E) (b4 : Bool),
      seq.reached row.incarnation.keep_alive_at now = ok b4 →
      (if b4 = true then alive.Conn.keep_alive_due iR iM eR eM c0 now else ok c0) = ok c1 →
      c0.incarnation.state = row.incarnation.state → c0.now = row.now → c0.owes = row.owes → c0.reset = row.reset →
      c0.incarnation.send = row.incarnation.send → c0.incarnation.rtt = row.incarnation.rtt → c0.incarnation.rtt_config = row.incarnation.rtt_config → c0.incarnation.agreed = row.incarnation.agreed →
      c0.incarnation.timers = row.incarnation.timers → c0.reopen = row.reopen →
      c0.settings.keep_alive_ms = row.settings.keep_alive_ms → c0.settings.user_timeout_ms = row.settings.user_timeout_ms →
      c0.incarnation.keep_alive_from = row.incarnation.keep_alive_from → c0.incarnation.keep_alive_owed = row.incarnation.keep_alive_owed →
      c0.incarnation.probes_unanswered = row.incarnation.probes_unanswered → c0.incarnation.probe_answered = row.incarnation.probe_answered →
      c0.incarnation.last_heard = row.incarnation.last_heard →
      c0.incarnation.last_keep_alive = row.incarnation.last_keep_alive →
      QuietKeepAliveStep row c0 c1 now := by
    intro c0 c1 b4 hb4 hc1 hs hn ho hr hsn hrtt hrc hag htm hreo hkm hum hkf hko hpu hpa hlh hlka
    cases b4 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1
      obtain rfl := ok_inj hc1
      have hgt_ka : now.val < row.incarnation.keep_alive_at.val := by
        unfold seq.reached at hb4
        have hf := ok_inj hb4
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
        rcases hf with h1 | h2
        · omega
        · have hle : row.incarnation.keep_alive_at.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
          omega
      have hka_gt_c0 : now.val < kaDeadline c0 := by
        have hkeq : kaDeadline c0 = kaDeadline row := by
          unfold kaDeadline; rw [hkm, hs, hsn, hko, hkf, hpu, hrtt, hlka]
        rw [hkeq]
        cases hi : row.incarnation.idle with
        | Off =>
          unfold kaDeadline; simp [hidle_off hi, hnow_lt]
        | On => rw [← (hie.2.2 hi).1]; exact hgt_ka
      exact ⟨hka_gt_c0, hs, hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, by rw [hkf]⟩
    | true =>
      simp only [↓reduceIte] at hc1
      unfold alive.Conn.keep_alive_due at hc1
      obtain ⟨⟨s', _⟩, hss', hc1⟩ := bind_ok_inv hc1; simp only [uncurry_apply_pair] at hc1
      have hs'_e : s' = c0.incarnation.state := by
        cases h1 : c0.incarnation.state <;> rw [h1] at hss' <;> exact (Prod.mk.inj (ok_inj hss')).1.symm
      split at hc1
      · obtain rfl := ok_inj hc1
        refine ⟨by unfold kaDeadline; simp [hnow_lt],
          by rw [hs'_e, hs], hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, by rw [hkf]⟩
      · obtain rfl := ok_inj hc1
        have hka_gt : now.val < kaDeadline ({ c0 with incarnation.state := s', incarnation.keep_alive_from := now } : conn.Conn B E) := by
          by_cases htw : row.incarnation.state = .TimeWait
          · unfold kaDeadline; dsimp only; rw [hs'_e, hs, htw]; simp [hnow_lt]
          · open Classical in
            have hcore : ∀ (el : Bool) (lk : U64),
                now.val <
                  (if row.settings.keep_alive_ms = seq.FAR ∨ el = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una ∨
                      row.incarnation.keep_alive_owed = conn.KeepAlive.Owed
                   then seq.FAR.val
                   else
                     if lk = seq.FAR then
                       (if 0 < c0.incarnation.probes_unanswered.val then
                         max (min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                           (min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                       else min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                     else max
                       (if 0 < c0.incarnation.probes_unanswered.val then
                         max (min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                           (min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                       else min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                       (min (lk.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)) := by
              intro el lk
              split
              · exact hnow_lt
              · rename_i hcond
                have hkm_ne : row.settings.keep_alive_ms ≠ seq.FAR := fun h => hcond (Or.inl h)
                have hkm_pos : 1 ≤ row.settings.keep_alive_ms.val := by
                  rcases hka_ms htw with h1 | h1
                  · exact absurd h1 hkm_ne
                  · exact h1
                have hbp : now.val <
                    (if 0 < c0.incarnation.probes_unanswered.val then
                      max (min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                        (min (now.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                    else min (now.val + row.settings.keep_alive_ms.val) seq.FAR.val) := by
                  split
                  · exact lt_of_lt_of_le (lt_min (by omega) hnow_lt) (le_max_left _ _)
                  · exact lt_min (by omega) hnow_lt
                split
                · exact hbp
                · exact lt_of_lt_of_le hbp (le_max_left _ _)
            unfold kaDeadline; dsimp only
            rw [hkm, hs'_e, hs, hsn, hko, hrtt]
            exact hcore _ _
        have hle_kf : row.incarnation.keep_alive_from.val ≤ now.val := by
          unfold seq.reached at hb4
          have ht := ok_inj hb4
          simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, UScalar.lt_equiv] at ht
          cases hi : row.incarnation.idle with
          | Off => rw [(hie.2.1 hi).1] at ht; exact absurd ht.2 (lt_irrefl _)
          | On =>
            have hke := (hie.2.2 hi).1
            unfold kaDeadline at hke
            dsimp only at hke
            open Classical in
            have hcore : ∀ (el : Bool) (lk : U64),
                row.incarnation.keep_alive_at.val =
                  (if row.settings.keep_alive_ms = seq.FAR ∨ el = false ∨ row.incarnation.send.max ≠ row.incarnation.send.una ∨
                      row.incarnation.keep_alive_owed = conn.KeepAlive.Owed
                   then seq.FAR.val
                   else
                     if lk = seq.FAR then
                       (if 0 < row.incarnation.probes_unanswered.val then
                         max (min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                           (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                       else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                     else max
                       (if 0 < row.incarnation.probes_unanswered.val then
                         max (min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                           (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                       else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                       (min (lk.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)) →
                row.incarnation.keep_alive_from.val ≤ now.val := by
              intro el lk hke'
              split at hke'
              · have := ht.2; omega
              · have hbp : min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val ≤
                    (if 0 < row.incarnation.probes_unanswered.val then
                      max (min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val)
                        (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
                    else min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val) := by
                  split
                  · exact Nat.le_max_left _ _
                  · exact le_refl _
                have h1 : min (row.incarnation.keep_alive_from.val + row.settings.keep_alive_ms.val) seq.FAR.val ≤
                    row.incarnation.keep_alive_at.val := by
                  split at hke'
                  · rw [hke']; exact hbp
                  · rw [hke']; exact le_trans hbp (Nat.le_max_left _ _)
                have := ht.1; have := ht.2; omega
            exact hcore _ _ hke
        exact ⟨hka_gt, by rw [hs'_e, hs], hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, hle_kf⟩
  unfold alive.Conn.idle_due at h
  obtain ⟨b_pa, hb_pa, h⟩ := bind_ok_inv h
  have hb_pa_eq : b_pa = (match row.incarnation.probe_answered with | .Yes => true | .No => false) := by
    cases h1 : row.incarnation.probe_answered <;> rw [h1] at hb_pa <;> exact (ok_inj hb_pa).symm
  obtain ⟨⟨s, b1⟩, hss, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs_eq : s = row.incarnation.state := by
    cases h1 : row.incarnation.state <;> rw [h1] at hss <;> exact (Prod.mk.inj (ok_inj hss)).1.symm
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  have hnow_ne_far : (now = seq.FAR) ↔ False := by
    constructor
    · intro heq; rw [heq] at hnow_lt; exact lt_irrefl _ hnow_lt
    · intro hf; exact hf.elim
  cases b3 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hgt : now.val < row.incarnation.timers.idle.val := by
      unfold seq.reached at hb3
      have hf := ok_inj hb3
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
      rcases hf with h1 | h2
      · omega
      · have hle : row.incarnation.timers.idle.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
        omega
    have hb2_f : b2 = false := by
      unfold seq.reached at hb2
      have hle_ut : row.incarnation.timers.idle.val ≤ row.incarnation.user_timeout_at.val := by rw [hie.1]; exact Nat.min_le_right _ _
      have h1 : ¬ (row.incarnation.user_timeout_at.val ≤ now.val) := by omega
      have := ok_inj hb2; simp [UScalar.le_equiv, h1] at this; exact this
    subst hb2_f
    simp only [hnow_ne_far, decide_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨hgt, hs_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at h
    cases b2 with
    | true =>
      simp only [Bool.true_or, ↓reduceIte] at h
      split at h
      · rename_i hzw
        obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
        obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
        obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        have hka_p := hka_step_gt { row with incarnation.state := s, incarnation.outstanding_since := now } c1 b4 hb4 hc1
          hs_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hut_gt : now.val < utDeadline c1 := by
          unfold utDeadline
          rw [hka_p.user_timeout_ms, hka_p.state, hka_p.send, hka_p.probe_answered]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hzw
          rw [hb_pa_eq] at hzw
          split
          · exact hnow_lt
          · cases hst : row.incarnation.state with
            | Closed | Listen | TimeWait => exact hnow_lt
            | _ =>
              dsimp only
              split
              · exact hnow_lt
              · rename_i hno_zw
                exfalso; apply hno_zw
                refine ⟨hzw.1.1, ?_, hzw.2⟩
                cases hpa : row.incarnation.probe_answered with
                | No => rw [hpa] at hzw; simp at hzw
                | Yes => rfl
        exact harm_gt c1 c2 hc2 hka_p.deadline_gt hut_gt hka_p.state hka_p.now hka_p.owes hka_p.reset
          hka_p.send hka_p.rtt hka_p.rtt_config hka_p.agreed
          (by rw [hka_p.timers]) (by rw [hka_p.timers])
          (by rw [hka_p.timers]) (by rw [hka_p.timers])
          hka_p.reopen
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [hnow_ne_far, decide_false, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
      obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
      obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨hka1, hs1, hn1, ho1, hr1, hsn1, hrtt1, hrc1, hag1, htm1, hreo1,
        hkm1, hum1, hpu1, hpa1, hlh1, hos1, hkf1⟩ := hka_step_gt { row with incarnation.state := s } c1 b4 hb4 hc1
        hs_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hgt_ut_row : now.val < row.incarnation.user_timeout_at.val := by
        unfold seq.reached at hb2
        have hf := ok_inj hb2
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
        rcases hf with h1 | h2
        · omega
        · have hle : row.incarnation.user_timeout_at.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
          omega
      have hut_gt : now.val < utDeadline c1 := by
        have hut_ge_row : utDeadline row ≤ utDeadline c1 := by
          unfold utDeadline
          rw [hum1, hs1, hsn1, hpa1, hos1, hkm1, hpu1, hlh1, hrtt1]
          split
          · exact le_refl _
          · cases row.incarnation.state with
            | Closed | Listen | TimeWait => exact le_refl _
            | _ =>
              dsimp only
              split
              · exact le_refl _
              · split
                · exact le_refl _
                · split
                  · omega
                  · exact le_refl _
        cases hi : row.incarnation.idle with
        | Off =>
          exfalso
          unfold seq.reached at hb3
          have ht := ok_inj hb3
          simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv] at ht
          have h1 := hie.1
          rw [(hie.2.1 hi).1, (hie.2.1 hi).2.1] at h1
          omega
        | On =>
          have hue := (hie.2.2 hi).2
          omega
      exact harm_gt c1 c2 hc2 hka1 hut_gt hs1 hn1 ho1 hr1 hsn1 hrtt1 hrc1 hag1
        (by rw [htm1]) (by rw [htm1]) (by rw [htm1]) (by rw [htm1]) hreo1

open Classical in
/-- After `output.Conn.tick row now = ok row1`:
- `timers.ack` is always strictly `> now` unless `timers.ack = seq.FAR` (even at `now = seq.FAR`),
- when `now < seq.FAR`, all four non-persist timers (`retransmit`, `ack`, `time_wait`, `idle`) are
  strictly `> now`, AND either `now < timers.persist` or `row1` is an open-state row with
  `owes = true`, `reset = None`, and `unsent > 0`,
- plus `1000 ≤ row1.incarnation.rtt.rto.val` (when `HasFourTuple`), `send_mss ≤ 1460` (when `HasFourTuple ∧ ≠ SynSent, TimeWait`),
  and `live_no_reset`. -/
private theorem tick_quiet_timers {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row1 : conn.Conn B E)
    (hwf : QuietRowWf lwE clk row) (hclk : clk.val ≤ now.val)
    (htick : output.Conn.tick iR iM eR eM row now = ok row1) :
    (row1.incarnation.timers.ack ≠ seq.FAR → now.val < row1.incarnation.timers.ack.val) ∧
    (now.val < seq.FAR.val →
      now.val < row1.incarnation.timers.retransmit.val ∧
      now.val < row1.incarnation.timers.ack.val ∧
      now.val < row1.incarnation.timers.time_wait.val ∧
      now.val < row1.incarnation.timers.idle.val ∧
      (now.val < row1.incarnation.timers.persist.val ∨
        (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
          (row1.incarnation.state = .Established ∨ row1.incarnation.state = .FinWait1 ∨ row1.incarnation.state = .FinWait2 ∨
            row1.incarnation.state = .CloseWait ∨ row1.incarnation.state = .Closing ∨ row1.incarnation.state = .LastAck) ∧
          ∃ u, conn.Conn.unsent iR iM eR eM row1 = ok u ∧ 0 < u.val))) ∧
    (HasFourTuple row1.incarnation.state → 1000 ≤ row1.incarnation.rtt.rto.val) ∧
    (HasFourTuple row1.incarnation.state → row1.incarnation.state ≠ .SynSent → row1.incarnation.state ≠ .TimeWait → row1.incarnation.agreed.send_mss.val ≤ 1460) ∧
    (row1.incarnation.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
    row1.incarnation.timers.wake.val =
      min row1.incarnation.timers.retransmit.val
        (min row1.incarnation.timers.ack.val
          (min row1.incarnation.timers.time_wait.val
            (min row1.incarnation.timers.persist.val row1.incarnation.timers.idle.val))) := by
  have hwf_now := quietRowWf_mono hwf hclk
  have hnot_reached : ∀ t : U64, seq.reached t now = ok false →
      (t ≠ seq.FAR → now.val < t.val) ∧ (now.val < seq.FAR.val → now.val < t.val) := by
    intro t hr
    unfold seq.reached at hr
    have hf := ok_inj hr
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
    have hle : t.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
    refine ⟨fun hne => ?_, fun hlt => ?_⟩
    · rcases hf with h1 | h2
      · omega
      · exfalso; exact hne (UScalar.eq_of_val_eq (by omega))
    · rcases hf with h1 | h2 <;> omega
  by_cases hft : HasFourTuple row.incarnation.state
  swap
  · have hcl_or_li : row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen := by
      cases hs : row.incarnation.state <;> simp [HasFourTuple, hs] at hft ⊢
    have hwake_far : row.incarnation.timers.wake = seq.FAR := by
      rcases hcl_or_li with h1 | h1
      · exact hwf_now.burst.closed_wake h1
      · exact hwf_now.burst.listen_wake h1
    unfold output.Conn.tick at htick
    obtain ⟨i_now, _, htick⟩ := bind_ok_inv htick
    obtain ⟨tw_due, htw_due, htick⟩ := bind_ok_inv htick
    have htw_f : tw_due = false := by
      unfold conn.Conn.time_wait_due at htw_due
      rcases hcl_or_li with h1 | h1 <;> simp [h1] at htw_due <;> exact htw_due
    obtain ⟨bw, hbw, htick⟩ := bind_ok_inv htick
    have hbw_f : bw = false := by
      unfold seq.reached at hbw; rw [hwake_far] at hbw
      have := ok_inj hbw; simp at this; exact this
    subst htw_f; subst hbw_f
    simp only [Bool.false_eq_true, ↓reduceIte] at htick
    obtain rfl := ok_inj htick
    have hweq := hwf_now.wake_eq
    have hack_far : row.incarnation.timers.ack = seq.FAR := by
      rw [hwake_far] at hweq
      have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
      exact UScalar.eq_of_val_eq (by omega)
    refine ⟨fun hne => absurd hack_far hne, fun hlt => ?_,
      fun hft' => absurd hft' hft, fun hft' _ _ => absurd hft' hft, hwf_now.live_no_reset, hweq⟩
    rw [hwake_far] at hweq
    have hwg : now.val < min row.incarnation.timers.retransmit.val (min row.incarnation.timers.ack.val
        (min row.incarnation.timers.time_wait.val (min row.incarnation.timers.persist.val row.incarnation.timers.idle.val))) := by
      rw [← hweq]; exact hlt
    simp only [Nat.lt_min] at hwg
    exact ⟨hwg.1, hwg.2.1, hwg.2.2.1, hwg.2.2.2.2, Or.inl hwg.2.2.2.1⟩
  unfold output.Conn.tick at htick
  obtain ⟨i_now, hi_now, htick⟩ := bind_ok_inv htick
  obtain ⟨tw_due, htw_due, htick⟩ := bind_ok_inv htick
  obtain ⟨bw, hbw, htick⟩ := bind_ok_inv htick
  have hbody : (if tw_due = true then
        arrive.Conn.close_row iR iM eR eM
          { row with owes := true, now := i_now, reports := { row.reports with close := conn.CloseReport.Normal, pending := true } }
      else do
        let (b1, self1) ← alive.Conn.idle_due iR iM eR eM { row with owes := true, now := i_now } now
        if b1 then ok self1
        else do
          let b2 ← seq.reached self1.incarnation.timers.retransmit now
          let self2 ← if b2 then
              if (self1.incarnation.send.max = self1.incarnation.send.una) && self1.incarnation.ecn.timer_hold then do
                let (fh, pending) ← match self1.incarnation.retrans.first_handoff with
                  | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
                  | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
                let deadline ← if pending then do
                    let rto ← conn.Conn.rto_ms iR iM eR eM
                      { self1 with incarnation.retrans.first_handoff := fh,
                                   incarnation.ecn.timer_hold := false }
                    ok (core.num.U64.saturating_add self1.incarnation.retrans.retry_since rto)
                  else ok seq.FAR
                let due ← seq.reached deadline now
                let reduced ← if (decide (¬ pending = true) || due) = true
                  then self1.incarnation.send.data_end else ok self1.incarnation.ecn.reduced_until
                let ready ← conn.Conn.refresh_cold_mask iR iM eR eM
                  { self1 with incarnation.timers.retransmit := deadline,
                               incarnation.retrans.first_handoff := fh,
                               incarnation.ecn := { self1.incarnation.ecn with reduced_until := reduced, timer_hold := false } }
                if due then output.Conn.retransmit_timeout iR iM eR eM ready now else ok ready
              else
                output.Conn.retransmit_timeout iR iM eR eM self1 now
            else ok self1
          let b3 ← seq.reached self2.incarnation.timers.ack now
          let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (self2.incarnation.ack_owed, self2.incarnation.timers.ack)
          let b5 ← seq.reached self2.incarnation.timers.persist now
          let i2 ← conn.Conn.unsent iR iM eR eM { self2 with incarnation.ack_owed := b4, incarnation.timers.ack := i1 }
          let (s, b6) ← match self2.incarnation.state with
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
          let i3 ← if b5 && (((i2 = 0#u64) || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6)
            then ok seq.FAR else ok self2.incarnation.timers.persist
          let t ← conn.Timers.settle { self2.incarnation.timers with persist := i3, ack := i1 }
          ok { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t }) = ok row1 →
      (row1.incarnation.timers.ack ≠ seq.FAR → now.val < row1.incarnation.timers.ack.val) ∧
      (now.val < seq.FAR.val →
        now.val < row1.incarnation.timers.retransmit.val ∧
        now.val < row1.incarnation.timers.ack.val ∧
        now.val < row1.incarnation.timers.time_wait.val ∧
        now.val < row1.incarnation.timers.idle.val ∧
        (now.val < row1.incarnation.timers.persist.val ∨
          (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
            (row1.incarnation.state = .Established ∨ row1.incarnation.state = .FinWait1 ∨ row1.incarnation.state = .FinWait2 ∨
              row1.incarnation.state = .CloseWait ∨ row1.incarnation.state = .Closing ∨ row1.incarnation.state = .LastAck) ∧
            ∃ u, conn.Conn.unsent iR iM eR eM row1 = ok u ∧ 0 < u.val))) ∧
      (HasFourTuple row1.incarnation.state → 1000 ≤ row1.incarnation.rtt.rto.val) ∧
      (HasFourTuple row1.incarnation.state → row1.incarnation.state ≠ .SynSent → row1.incarnation.state ≠ .TimeWait → row1.incarnation.agreed.send_mss.val ≤ 1460) ∧
      (row1.incarnation.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
      row1.incarnation.timers.wake.val =
        min row1.incarnation.timers.retransmit.val
          (min row1.incarnation.timers.ack.val
            (min row1.incarnation.timers.time_wait.val
              (min row1.incarnation.timers.persist.val row1.incarnation.timers.idle.val))) := by
    intro hb
    cases tw_due with
    | true =>
      simp only [↓reduceIte] at hb
      let reporting := { row with
        owes := true
        now := i_now
        reports := { row.reports with close := .Normal, pending := true } }
      obtain ⟨_, after, _, run, shape, _, _, _, _⟩ :=
        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM reporting
      rw [run] at hb
      obtain rfl := ok_inj hb
      subst after
      exact ⟨fun hne => absurd (by unfold conn.Timers.NONE; rfl) hne,
        fun hlt => ⟨by unfold conn.Timers.NONE; exact hlt, by unfold conn.Timers.NONE; exact hlt,
          by unfold conn.Timers.NONE; exact hlt, by unfold conn.Timers.NONE; exact hlt,
          Or.inl (by unfold conn.Timers.NONE; exact hlt)⟩,
        fun hft' => by simp [HasFourTuple] at hft',
        fun hft' _ _ => by simp [HasFourTuple] at hft',
        fun hne => absurd rfl hne,
        by unfold conn.Timers.NONE; simp⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨b1, self1⟩, hidle, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      obtain ⟨_, hiss, _, _, _, _, _, _, _, hrto, hmin, _, _, _, _⟩ := hwf_now.burst.ft hft
      obtain ⟨cl_s, r_s, hid_sp, hcl_t, hcl_f⟩ := TcpLayerTopTimersTickRow.idle_due_spec iR iM eR eM
        { row with owes := true, now := i_now } now (fun _ => hiss) hwf_now.burst.idle_exact
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidle.symm.trans hid_sp))
      cases b1 with
      | true =>
        simp only [↓reduceIte] at hb; obtain rfl := ok_inj hb
        obtain ⟨_, _, _, hr'_eq⟩ := hcl_t rfl
        subst hr'_eq
        exact ⟨fun hne => absurd (by unfold conn.Timers.NONE; rfl) hne,
          fun hlt => ⟨by unfold conn.Timers.NONE; exact hlt, by unfold conn.Timers.NONE; exact hlt,
            by unfold conn.Timers.NONE; exact hlt, by unfold conn.Timers.NONE; exact hlt,
            Or.inl (by unfold conn.Timers.NONE; exact hlt)⟩,
          fun hft' => by simp [HasFourTuple] at hft',
          fun hft' _ _ => by simp [HasFourTuple] at hft',
          fun hne => absurd rfl hne,
          by unfold conn.Timers.NONE; simp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨b2, hb2, hb⟩ := bind_ok_inv hb
        obtain ⟨self2, hself2, hb⟩ := bind_ok_inv hb
        obtain ⟨b3, hb3, hb⟩ := bind_ok_inv hb
        obtain ⟨⟨b4, i1⟩, hi1, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
        obtain ⟨b5, hb5, hb⟩ := bind_ok_inv hb
        obtain ⟨i2, hi2, hb⟩ := bind_ok_inv hb
        obtain ⟨⟨s, b6⟩, hss, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
        have hs_b6 : s = self2.incarnation.state ∧
            b6 = (match self2.incarnation.state with | .SynSent | .SynReceived => true | _ => false) := by
          cases hst : self2.incarnation.state <;> rw [hst] at hss <;>
            exact ⟨(Prod.mk.inj (ok_inj hss)).1.symm, (Prod.mk.inj (ok_inj hss)).2.symm⟩
        obtain ⟨i3, hi3, hb⟩ := bind_ok_inv hb
        obtain ⟨t, ht, hb⟩ := bind_ok_inv hb
        obtain rfl := ok_inj hb
        obtain ⟨ht_eq, ht_wake⟩ := timers_settle_wake _ t ht
        have hack_gt : i1 ≠ seq.FAR → now.val < i1.val := by
          cases b3 with
          | true =>
            simp only [↓reduceIte] at hi1
            have := (Prod.mk.inj (ok_inj hi1)).2.symm
            intro hne; exact absurd this hne
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hi1
            rw [(Prod.mk.inj (ok_inj hi1)).2.symm]
            exact (hnot_reached self2.incarnation.timers.ack hb3).1
        have hidle_basic : self1.incarnation.state = row.incarnation.state ∧ self1.now = i_now ∧ self1.owes = true ∧
            self1.reset = row.reset ∧ self1.incarnation.send = row.incarnation.send ∧ self1.incarnation.rtt = row.incarnation.rtt ∧
            self1.incarnation.rtt_config = row.incarnation.rtt_config ∧ self1.incarnation.agreed = row.incarnation.agreed ∧
            self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧ self1.incarnation.timers.ack = row.incarnation.timers.ack ∧
            self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧ self1.incarnation.timers.persist = row.incarnation.timers.persist ∧
            self1.reopen = row.reopen := by
          obtain ⟨_, hbr⟩ := hcl_f rfl
          rcases hbr with ⟨_, rfl⟩ | ⟨_, row_i, _, _, _, _, hdisj, hr'_eq, _, _, _, _⟩
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · subst hr'_eq
            rcases hdisj with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have idleBuffer : self1.send_buffer = row.send_buffer := by
          obtain ⟨_, outcome⟩ := hcl_f rfl
          rcases outcome with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, changed, same, _, _, _, _⟩
          · rfl
          · subst same
            rcases changed with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
        have hs2_struct :
            (self2.incarnation.timers = conn.Timers.NONE ∧ (self2.incarnation.state = .Closed ∨ (self2.incarnation.state = .Listen ∧ self2.reset = row.reset))) ∨
            (self2.incarnation.state = .TimeWait ∧ self2.reset = row.reset ∧
             1000 ≤ self2.incarnation.rtt.rto.val ∧
             self2.send_buffer.len = 0#usize ∧
             self2.incarnation.timers.retransmit = seq.FAR ∧ self2.incarnation.timers.ack = seq.FAR ∧
             self2.incarnation.timers.persist = seq.FAR ∧ self2.incarnation.timers.idle = seq.FAR ∧
             (now.val < seq.FAR.val → now.val < self2.incarnation.timers.time_wait.val)) ∨
            (self2.incarnation.state = row.incarnation.state ∧ self2.owes = true ∧ self2.reset = row.reset ∧
             self2.now = i_now ∧ self2.incarnation.agreed = row.incarnation.agreed ∧ self2.send_buffer = row.send_buffer ∧
             1000 ≤ self2.incarnation.rtt.rto.val ∧
             self2.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
             (now.val < seq.FAR.val → now.val < self1.incarnation.timers.idle.val →
               now.val < self2.incarnation.timers.idle.val) ∧
             (now.val < seq.FAR.val → now.val < self2.incarnation.timers.retransmit.val)) := by
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself2
            obtain rfl := ok_inj hself2
            right; right
            exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
              hidle_basic.2.2.2.2.2.2.2.1, idleBuffer,
              by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
              hidle_basic.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h,
              fun hlt => (hnot_reached self1.incarnation.timers.retransmit hb2).2 hlt⟩
          | true =>
            simp only [↓reduceIte] at hself2
            split at hself2
            · -- The hold release restores a retained deadline and runs the ordinary retry when due.
              obtain ⟨⟨fh, pending⟩, _, hself2⟩ := bind_ok_inv hself2
              simp only [uncurry_apply_pair] at hself2
              obtain ⟨deadline, _, hself2⟩ := bind_ok_inv hself2
              obtain ⟨due, hdue, hself2⟩ := bind_ok_inv hself2
              obtain ⟨reduced, _, hself2⟩ := bind_ok_inv hself2
              obtain ⟨readyRow, hready, hself2⟩ := bind_ok_inv hself2
              let released : conn.Conn B E := { self1 with
                incarnation.timers.retransmit := deadline
                incarnation.retrans.first_handoff := fh
                incarnation.ecn := { self1.incarnation.ecn with reduced_until := reduced, timer_hold := false } }
              obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM released
              obtain rfl := ok_inj (hready.symm.trans refreshed)
              set ready : conn.Conn B E := { released with incarnation.cold_mask := mask } with readyDef
              cases due with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hself2
                obtain rfl := ok_inj hself2
                right; right
                exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
                  hidle_basic.2.2.2.2.2.2.2.1, idleBuffer,
                  by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
                  hidle_basic.2.2.2.2.2.2.2.2.2.2.1, fun _ h => h,
                  fun hlt => (hnot_reached _ hdue).2 hlt⟩
              | true =>
                simp only [↓reduceIte] at hself2
                have idleCong1 : self1.incarnation.congestion = row.incarnation.congestion := by
                  obtain ⟨_, outcome⟩ := hcl_f rfl
                  rcases outcome with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, changed, same, _, _, _, _⟩
                  · rfl
                  · subst same
                    rcases changed with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
                have hidle_basic : ready.incarnation.state = row.incarnation.state ∧ ready.now = i_now ∧
                    ready.owes = true ∧ ready.reset = row.reset ∧
                    ready.incarnation.send = row.incarnation.send ∧
                    ready.incarnation.rtt = row.incarnation.rtt ∧
                    ready.incarnation.rtt_config = row.incarnation.rtt_config ∧
                    ready.incarnation.agreed = row.incarnation.agreed ∧ True ∧
                    ready.incarnation.timers.ack = row.incarnation.timers.ack ∧
                    ready.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
                    ready.incarnation.timers.persist = row.incarnation.timers.persist ∧
                    ready.reopen = row.reopen :=
                  ⟨hidle_basic.1, hidle_basic.2.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1,
                    hidle_basic.2.2.2.2.1, hidle_basic.2.2.2.2.2.1, hidle_basic.2.2.2.2.2.2.1,
                    hidle_basic.2.2.2.2.2.2.2.1, trivial, hidle_basic.2.2.2.2.2.2.2.2.2.1,
                    hidle_basic.2.2.2.2.2.2.2.2.2.2.1, hidle_basic.2.2.2.2.2.2.2.2.2.2.2.1,
                    hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2⟩
                have idleBuffer : ready.send_buffer = row.send_buffer := idleBuffer
                obtain ⟨_, _, _, _, _, una, _, valid, bounded, floor, _, _, _, _, _⟩ := hwf_now.burst.ft hft
                obtain ⟨span, mss, cfg, cap⟩ := hwf_now.native_limits hft
                have idleCong : ready.incarnation.congestion = row.incarnation.congestion := idleCong1
                have sameSend : ready.send = row.send := hidle_basic.2.2.2.2.1
                have sameCongestion : ready.congestion = row.congestion := idleCong
                have sameConfig : ready.rtt_config = row.rtt_config := hidle_basic.2.2.2.2.2.2.1
                have sameRtt : ready.rtt = row.rtt := hidle_basic.2.2.2.2.2.1
                obtain ⟨after, actual, closing, waiting⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
                  iR iM eR eM ready now
                  (by rw [sameSend]; exact una)
                  (by rw [sameSend]; exact span)
                  (by rw [sameCongestion]; exact mss)
                  (by rw [sameConfig]; exact cfg)
                  (by rw [sameConfig]; exact valid)
                  (by rw [sameRtt]; exact bounded)
                  (by rw [sameRtt]; exact floor)
                  (by rw [sameRtt]; exact cap)
                have native := ok_inj (hself2.symm.trans actual)
                subst self2
                let syn := decide (ready.send.una = ready.send.iss)
                let zwp := !syn && (ready.send.window == 0#u64)
                let since := if zwp then ready.retrans.probe_since else ready.retrans.retry_since
                let marked : conn.Conn B E :=
                  if since.val < seq.FAR.val ∧
                      conn.R1_RETRANSMISSIONS.val ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount ready).val ∧
                      ¬ (ready.send.una ≠ ready.send.iss ∧ ready.send.window = 0#u64 ∧
                        ready.incarnation.probe_answered = conn.Answered.Yes) then
                    { TcpLayerTopTimersTickRto.clearLimitedTransmit ready with
                      incarnation.cold_mask := if ready.incarnation.retrans.r1_advised then
                          (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).incarnation.cold_mask
                        else (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).incarnation.cold_mask ||| conn.COLD_RX
                      incarnation.retrans := { ready.incarnation.retrans with
                        retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount ready
                        r1_advised := true
                        negative_advice_owed := true }
                      reports := match ready.incarnation.retrans.r1_advised, ready.settings.reports with
                        | false, .On => { ready.reports with r1 := true, pending := true }
                        | _, _ => ready.reports }
                  else
                    { TcpLayerTopTimersTickRto.clearLimitedTransmit ready with
                      incarnation.retrans := { ready.incarnation.retrans with
                        retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount ready } }
                have markedFrame :
                    marked.incarnation.state = ready.incarnation.state ∧ marked.reset = ready.reset ∧
                    marked.reopen = ready.reopen ∧ marked.now = ready.now ∧ marked.owes = ready.owes ∧
                    marked.incarnation.agreed = ready.incarnation.agreed ∧
                    marked.send_buffer = ready.send_buffer ∧
                    marked.incarnation.timers = ready.incarnation.timers := by
                  unfold marked
                  split <;> simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
                obtain ⟨markedState, markedReset, markedReopen, markedNow, markedOwes, markedAgreed,
                  markedBuffer, markedTimers⟩ := markedFrame
                by_cases hit : TcpLayerTopTimersTickReturnRun.R2Hit ready now
                · obtain ⟨restore, listen, close⟩ := closing hit
                  by_cases saved : ready.incarnation.state = .SynReceived ∧
                      ready.reopen.from_tw = true ∧ ready.reopen.saved.isSome = true
                  · obtain ⟨restored, due, restoreRun, dueRun, stops, continues⟩ := restore saved
                    have nativeSaved : ∃ sv : conn.Incarnation, ready.reopen.saved = some sv := by
                      cases witness : ready.reopen.saved with
                      | none => simp [witness] at saved
                      | some sv => exact ⟨sv, rfl⟩
                    obtain ⟨sv, present⟩ := nativeSaved
                    have sameSaved : row.reopen.saved = some sv := by
                      rw [← hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2]
                      exact present
                    have savedWf := hwf_now.burst.reopen_tw
                      (hidle_basic.1.symm.trans saved.1)
                      (hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2 ▸ saved.2.1) sameSaved
                    have recorded : marked.reopen.saved = some sv := by rw [markedReopen, present]
                    obtain ⟨m, restoreNative, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec
                      iR iM eR eM marked sv recorded
                    change arrive.Conn.restore_time_wait iR iM eR eM marked = ok restored at restoreRun
                    have concrete := ok_inj (restoreRun.symm.trans restoreNative)
                    subst restored
                    cases due with
                    | true =>
                      obtain ⟨_, closed, _, closedRun, shape, _, _, _, _⟩ :=
                        TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
                      have done := ok_inj ((stops rfl).symm.trans closedRun)
                      subst after
                      subst closed
                      exact Or.inl ⟨rfl, Or.inl rfl⟩
                    | false =>
                      have same := continues rfl
                      subst after
                      right; left
                      refine ⟨rfl, markedReset.trans hidle_basic.2.2.2.1, savedWf.rto_floor,
                        rfl, by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
                        by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
                        by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
                        by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
                        fun finite => ?_⟩
                      obtain ⟨value, tested, dueCond⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
                        iR iM eR eM _ now
                      have noDue := ok_inj (tested.symm.trans dueRun)
                      subst value
                      by_contra hlate
                      exact Bool.false_ne_true (dueCond.mpr ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
                  · by_cases passive : ready.incarnation.state = .SynReceived ∧ ready.incarnation.opened = .Passive
                    · obtain ⟨_, result, _, listenRun, shape, _, _, _, _⟩ :=
                        TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM marked
                      have found := listen ⟨passive.1, fun h => saved ⟨passive.1, h⟩, passive.2⟩
                      change arrive.Conn.listen_again iR iM eR eM marked = ok after at found
                      have same := ok_inj (found.symm.trans listenRun)
                      subst after
                      subst result
                      exact Or.inl ⟨rfl, Or.inr ⟨rfl, markedReset.trans hidle_basic.2.2.2.1⟩⟩
                    · obtain ⟨_, _, shape⟩ := close (by
                        rintro ⟨syn, within | opened⟩
                        · exact saved ⟨syn, within⟩
                        · exact passive ⟨syn, opened⟩)
                      rw [shape]
                      exact Or.inl ⟨rfl, Or.inl rfl⟩
                · have backoff := waiting hit
                  have later (deadline : U64) (rtt : fictionet_core.rtt.Tcp)
                      (deadlineValue : deadline.val = min (now.val + rtt.rto.val) seq.FAR.val)
                      (rttFloor : 1000 ≤ rtt.rto.val) :
                      now.val < seq.FAR.val → now.val < deadline.val := by
                    rw [deadlineValue]
                    intro nonFar
                    exact lt_min (by omega) nonFar
                  have state := markedState.trans hidle_basic.1
                  have work := markedOwes.trans hidle_basic.2.2.1
                  have reset := markedReset.trans hidle_basic.2.2.2.1
                  have clock := markedNow.trans hidle_basic.2.1
                  have agreed := markedAgreed.trans hidle_basic.2.2.2.2.2.2.2.1
                  have buffer := markedBuffer.trans idleBuffer
                  have idleDeadline : marked.incarnation.timers.idle = ready.incarnation.timers.idle :=
                    congrArg (fun x : conn.Timers => x.idle) markedTimers
                  have tw := (congrArg conn.Timers.time_wait markedTimers).trans
                    hidle_basic.2.2.2.2.2.2.2.2.2.2.1
                  rcases backoff with ⟨_, rtt, deadline, _, doubled, rttFloor, _, _, deadlineValue, shape⟩ |
                    ⟨_, _, _, rtt, _, _, _, _, _, _, _, deadline, _, _, _, _, rttFloor, _, _, _, deadlineValue,
                      _, _, _, _, shape, _⟩
                  · rcases shape with ⟨_, shape⟩ | ⟨_, ko, ka, ut, idle, wake, hko, arm, shape⟩
                    · rw [shape]
                      exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                        fun _ h => by
                          change now.val < marked.timers.idle.val
                          rw [idleDeadline]; exact h,
                        later deadline rtt deadlineValue rttFloor⟩)
                    · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, idleOk, _, _⟩ := hwf_now.burst.ft hft
                      have cached : ready.timers.idle.val ≤ min (kaDeadline ready) (utDeadline ready) :=
                        TcpLayerTopTimersBurstHost.idle_due_cached_deadline iR iM eR eM
                          { row with owes := true, now := i_now } self1 now (fun _ => hiss)
                          idleOk hwf_now.burst.idle_exact hid_sp
                      have markedCached : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := by
                        unfold marked
                        split <;> exact cached
                      have markedSender : HasFourTuple marked.state → marked.send.iss.val ≤ marked.send.una.val := by
                        intro _
                        unfold marked
                        split <;> (change ready.send.iss.val ≤ ready.send.una.val; rw [sameSend]; exact hiss)
                      have markedCap : marked.rtt.rto.val ≤ 60000 := by
                        unfold marked
                        split <;> (change ready.rtt.rto.val ≤ 60000; rw [sameRtt]; exact cap)
                      have doubledGrowth : marked.rtt.rto.val ≤ 2 * marked.rtt.rto.val := by
                        rw [Nat.two_mul]
                        exact Nat.le_add_right _ _
                      have grows : marked.rtt.rto.val ≤ rtt.rto.val :=
                        (le_min markedCap doubledGrowth).trans_eq doubled.symm
                      have idleLater := TcpLayerTopTimersBurstHost.waiting_idle_rearm_owed iR iM eR eM
                        { marked with incarnation.congestion.recover := marked.incarnation.send.una, incarnation.ecn.reduced_until :=
                            TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)) }
                        after rtt deadline now ko markedSender markedCached grows hko arm
                      have dueLater : now.val < seq.FAR.val → now.val < ready.timers.idle.val →
                          now.val < after.timers.idle.val := by
                        rw [← idleDeadline]
                        exact idleLater
                      rw [shape] at dueLater ⊢
                      exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                        dueLater, later deadline rtt deadlineValue rttFloor⟩)
                  · rw [shape]
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                      fun _ h => by
                          change now.val < marked.timers.idle.val
                          rw [idleDeadline]; exact h,
                        later deadline rtt deadlineValue rttFloor⟩)
            · obtain ⟨_, _, _, _, _, una, _, valid, bounded, floor, _, _, _, _, _⟩ := hwf_now.burst.ft hft
              obtain ⟨span, mss, cfg, cap⟩ := hwf_now.native_limits hft
              have idleCong : self1.incarnation.congestion = row.incarnation.congestion := by
                obtain ⟨_, outcome⟩ := hcl_f rfl
                rcases outcome with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, changed, same, _, _, _, _⟩
                · rfl
                · subst same
                  rcases changed with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl
              have sameSend : self1.send = row.send := hidle_basic.2.2.2.2.1
              have sameCongestion : self1.congestion = row.congestion := idleCong
              have sameConfig : self1.rtt_config = row.rtt_config := hidle_basic.2.2.2.2.2.2.1
              have sameRtt : self1.rtt = row.rtt := hidle_basic.2.2.2.2.2.1
              obtain ⟨after, actual, closing, waiting⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
                iR iM eR eM self1 now
                (by rw [sameSend]; exact una)
                (by rw [sameSend]; exact span)
                (by rw [sameCongestion]; exact mss)
                (by rw [sameConfig]; exact cfg)
                (by rw [sameConfig]; exact valid)
                (by rw [sameRtt]; exact bounded)
                (by rw [sameRtt]; exact floor)
                (by rw [sameRtt]; exact cap)
              have native := ok_inj (hself2.symm.trans actual)
              subst self2
              let syn := decide (self1.send.una = self1.send.iss)
              let zwp := !syn && (self1.send.window == 0#u64)
              let since := if zwp then self1.retrans.probe_since else self1.retrans.retry_since
              let marked : conn.Conn B E :=
                if since.val < seq.FAR.val ∧
                    conn.R1_RETRANSMISSIONS.val ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount self1).val ∧
                    ¬ (self1.send.una ≠ self1.send.iss ∧ self1.send.window = 0#u64 ∧
                      self1.incarnation.probe_answered = conn.Answered.Yes) then
                  { TcpLayerTopTimersTickRto.clearLimitedTransmit self1 with
                    incarnation.cold_mask := if self1.incarnation.retrans.r1_advised then
                        (TcpLayerTopTimersTickRto.clearLimitedTransmit self1).incarnation.cold_mask
                      else (TcpLayerTopTimersTickRto.clearLimitedTransmit self1).incarnation.cold_mask ||| conn.COLD_RX
                    incarnation.retrans := { self1.incarnation.retrans with
                      retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount self1
                      r1_advised := true
                      negative_advice_owed := true }
                    reports := match self1.incarnation.retrans.r1_advised, self1.settings.reports with
                      | false, .On => { self1.reports with r1 := true, pending := true }
                      | _, _ => self1.reports }
                else
                  { TcpLayerTopTimersTickRto.clearLimitedTransmit self1 with
                    incarnation.retrans := { self1.incarnation.retrans with
                      retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount self1 } }
              have markedFrame :
                  marked.incarnation.state = self1.incarnation.state ∧ marked.reset = self1.reset ∧
                  marked.reopen = self1.reopen ∧ marked.now = self1.now ∧ marked.owes = self1.owes ∧
                  marked.incarnation.agreed = self1.incarnation.agreed ∧
                  marked.send_buffer = self1.send_buffer ∧
                  marked.incarnation.timers = self1.incarnation.timers := by
                unfold marked
                split <;> simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
              obtain ⟨markedState, markedReset, markedReopen, markedNow, markedOwes, markedAgreed,
                markedBuffer, markedTimers⟩ := markedFrame
              by_cases hit : TcpLayerTopTimersTickReturnRun.R2Hit self1 now
              · obtain ⟨restore, listen, close⟩ := closing hit
                by_cases saved : self1.incarnation.state = .SynReceived ∧
                    self1.reopen.from_tw = true ∧ self1.reopen.saved.isSome = true
                · obtain ⟨restored, due, restoreRun, dueRun, stops, continues⟩ := restore saved
                  have nativeSaved : ∃ sv : conn.Incarnation, self1.reopen.saved = some sv := by
                    cases witness : self1.reopen.saved with
                    | none => simp [witness] at saved
                    | some sv => exact ⟨sv, rfl⟩
                  obtain ⟨sv, present⟩ := nativeSaved
                  have sameSaved : row.reopen.saved = some sv := by
                    rw [← hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2]
                    exact present
                  have savedWf := hwf_now.burst.reopen_tw
                    (hidle_basic.1.symm.trans saved.1)
                    (hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2 ▸ saved.2.1) sameSaved
                  have recorded : marked.reopen.saved = some sv := by rw [markedReopen, present]
                  obtain ⟨m, restoreNative, _⟩ := TcpLayerTopTimersTickRto.restore_time_wait_spec
                    iR iM eR eM marked sv recorded
                  change arrive.Conn.restore_time_wait iR iM eR eM marked = ok restored at restoreRun
                  have concrete := ok_inj (restoreRun.symm.trans restoreNative)
                  subst restored
                  cases due with
                  | true =>
                    obtain ⟨_, closed, _, closedRun, shape, _, _, _, _⟩ :=
                      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM _
                    have done := ok_inj ((stops rfl).symm.trans closedRun)
                    subst after
                    subst closed
                    exact Or.inl ⟨rfl, Or.inl rfl⟩
                  | false =>
                    have same := continues rfl
                    subst after
                    right; left
                    refine ⟨rfl, markedReset.trans hidle_basic.2.2.2.1, savedWf.rto_floor,
                      rfl, by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
                      by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
                      by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
                      by simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE],
                      fun finite => ?_⟩
                    obtain ⟨value, tested, dueCond⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec
                      iR iM eR eM _ now
                    have noDue := ok_inj (tested.symm.trans dueRun)
                    subst value
                    by_contra hlate
                    exact Bool.false_ne_true (dueCond.mpr ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩)
                · by_cases passive : self1.incarnation.state = .SynReceived ∧ self1.incarnation.opened = .Passive
                  · obtain ⟨_, result, _, listenRun, shape, _, _, _, _⟩ :=
                      TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM marked
                    have found := listen ⟨passive.1, fun h => saved ⟨passive.1, h⟩, passive.2⟩
                    change arrive.Conn.listen_again iR iM eR eM marked = ok after at found
                    have same := ok_inj (found.symm.trans listenRun)
                    subst after
                    subst result
                    exact Or.inl ⟨rfl, Or.inr ⟨rfl, markedReset.trans hidle_basic.2.2.2.1⟩⟩
                  · obtain ⟨_, _, shape⟩ := close (by
                      rintro ⟨syn, within | opened⟩
                      · exact saved ⟨syn, within⟩
                      · exact passive ⟨syn, opened⟩)
                    rw [shape]
                    exact Or.inl ⟨rfl, Or.inl rfl⟩
              · have backoff := waiting hit
                have later (deadline : U64) (rtt : fictionet_core.rtt.Tcp)
                    (deadlineValue : deadline.val = min (now.val + rtt.rto.val) seq.FAR.val)
                    (rttFloor : 1000 ≤ rtt.rto.val) :
                    now.val < seq.FAR.val → now.val < deadline.val := by
                  rw [deadlineValue]
                  intro nonFar
                  exact lt_min (by omega) nonFar
                have state := markedState.trans hidle_basic.1
                have work := markedOwes.trans hidle_basic.2.2.1
                have reset := markedReset.trans hidle_basic.2.2.2.1
                have clock := markedNow.trans hidle_basic.2.1
                have agreed := markedAgreed.trans hidle_basic.2.2.2.2.2.2.2.1
                have buffer := markedBuffer.trans idleBuffer
                have idleDeadline : marked.incarnation.timers.idle = self1.incarnation.timers.idle :=
                  congrArg (fun x : conn.Timers => x.idle) markedTimers
                have tw := (congrArg conn.Timers.time_wait markedTimers).trans
                  hidle_basic.2.2.2.2.2.2.2.2.2.2.1
                rcases backoff with ⟨_, rtt, deadline, _, doubled, rttFloor, _, _, deadlineValue, shape⟩ |
                  ⟨_, _, _, rtt, _, _, _, _, _, _, _, deadline, _, _, _, _, rttFloor, _, _, _, deadlineValue,
                    _, _, _, _, shape, _⟩
                · rcases shape with ⟨_, shape⟩ | ⟨_, ko, ka, ut, idle, wake, hko, arm, shape⟩
                  · rw [shape]
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                      fun _ h => by
                        change now.val < marked.timers.idle.val
                        rw [idleDeadline]; exact h,
                      later deadline rtt deadlineValue rttFloor⟩)
                  · have ⟨_, _, _, _, _, _, _, _, _, _, _, _, idleOk, _, _⟩ := hwf_now.burst.ft hft
                    have cached : self1.timers.idle.val ≤ min (kaDeadline self1) (utDeadline self1) :=
                      TcpLayerTopTimersBurstHost.idle_due_cached_deadline iR iM eR eM
                        { row with owes := true, now := i_now } self1 now (fun _ => hiss)
                        idleOk hwf_now.burst.idle_exact hid_sp
                    have markedCached : marked.timers.idle.val ≤ min (kaDeadline marked) (utDeadline marked) := by
                      unfold marked
                      split <;> exact cached
                    have markedSender : HasFourTuple marked.state → marked.send.iss.val ≤ marked.send.una.val := by
                      intro _
                      unfold marked
                      split <;> (change self1.send.iss.val ≤ self1.send.una.val; rw [sameSend]; exact hiss)
                    have markedCap : marked.rtt.rto.val ≤ 60000 := by
                      unfold marked
                      split <;> (change self1.rtt.rto.val ≤ 60000; rw [sameRtt]; exact cap)
                    have doubledGrowth : marked.rtt.rto.val ≤ 2 * marked.rtt.rto.val := by
                      rw [Nat.two_mul]
                      exact Nat.le_add_right _ _
                    have grows : marked.rtt.rto.val ≤ rtt.rto.val :=
                      (le_min markedCap doubledGrowth).trans_eq doubled.symm
                    have idleLater := TcpLayerTopTimersBurstHost.waiting_idle_rearm_owed iR iM eR eM
                      { marked with incarnation.congestion.recover := marked.incarnation.send.una, incarnation.ecn.reduced_until :=
                          TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss)) }
                      after rtt deadline now ko markedSender markedCached grows hko arm
                    have dueLater : now.val < seq.FAR.val → now.val < self1.timers.idle.val →
                        now.val < after.timers.idle.val := by
                      rw [← idleDeadline]
                      exact idleLater
                    rw [shape] at dueLater ⊢
                    exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                      dueLater, later deadline rtt deadlineValue rttFloor⟩)
                · rw [shape]
                  exact Or.inr (Or.inr ⟨state, work, reset, clock, agreed, buffer, rttFloor, tw,
                    fun _ h => by
                        change now.val < marked.timers.idle.val
                        rw [idleDeadline]; exact h,
                      later deadline rtt deadlineValue rttFloor⟩)
        refine ⟨by rw [ht_eq]; exact hack_gt, fun hnow_lt => ?_, ?_, ?_, ?_, by rw [ht_wake, ht_eq]⟩
        · rcases hs2_struct with ⟨hnone2, _⟩ | ⟨_, _, _, _, hret_f, hack_f, hpers_f, hid_f, htw_gt⟩ |
              ⟨hst2, how2, hrst2, _, _, hbuf2, _, htw2_eq, hid2_eq, hret_gt⟩
          · have hi1_far : i1 = seq.FAR := by
              split at hi1
              · exact (Prod.mk.inj (ok_inj hi1)).2.symm
              · rw [(Prod.mk.inj (ok_inj hi1)).2.symm, hnone2]; unfold conn.Timers.NONE; rfl
            have hi3_far : i3 = seq.FAR := by
              split at hi3
              · exact (ok_inj hi3).symm
              · rw [(ok_inj hi3).symm, hnone2]; unfold conn.Timers.NONE; rfl
            rw [ht_eq, hi1_far, hi3_far, hnone2]; unfold conn.Timers.NONE
            exact ⟨hnow_lt, hnow_lt, hnow_lt, hnow_lt, Or.inl hnow_lt⟩
          · have hi1_far : i1 = seq.FAR := by
              split at hi1
              · exact (Prod.mk.inj (ok_inj hi1)).2.symm
              · rw [(Prod.mk.inj (ok_inj hi1)).2.symm, hack_f]
            have hi3_far : i3 = seq.FAR := by
              split at hi3
              · exact (ok_inj hi3).symm
              · rw [(ok_inj hi3).symm, hpers_f]
            rw [ht_eq, hi1_far, hi3_far, hret_f, hid_f]
            exact ⟨hnow_lt, hnow_lt, htw_gt hnow_lt, hnow_lt, Or.inl hnow_lt⟩
          · have hidle_p := idle_due_false_gt iR iM eR eM now { row with owes := true, now := i_now } self1
              hnow_lt (hwf_now.burst.ka_ms_ok hft) (fun hi => (hwf_now.burst.idle_off_iff.1 hi).1) hrto
              (fun _ => hiss) hwf_now.idle_exact (by rw [hid_sp])
            have htw_gt : now.val < row.incarnation.timers.time_wait.val := by
              by_cases htw_st : row.incarnation.state = .TimeWait
              · unfold conn.Conn.time_wait_due at htw_due
                rw [htw_st] at htw_due; simp only [bind_ok, ↓reduceIte] at htw_due
                obtain ⟨b1_tw, hb1_tw, htw_due⟩ := bind_ok_inv htw_due
                cases b1_tw with
                | true => simp only [↓reduceIte] at htw_due; cases ok_inj htw_due
                | false => exact (hnot_reached row.incarnation.timers.time_wait hb1_tw).2 hnow_lt
              · rw [(hwf_now.tw_only htw_st).1]; exact hnow_lt
            have hi1_gt : now.val < i1.val := by
              by_cases hfar : i1 = seq.FAR
              · rw [hfar]; exact hnow_lt
              · exact hack_gt hfar
            refine ⟨by rw [ht_eq]; exact hret_gt hnow_lt, by rw [ht_eq]; exact hi1_gt,
              by rw [ht_eq, htw2_eq]; exact htw_gt, by rw [ht_eq]; exact hid2_eq hnow_lt hidle_p.1, ?_⟩
            by_cases hi3_gt : now.val < i3.val
            · left; rw [ht_eq]; exact hi3_gt
            · right
              have hb5_t : b5 = true := by
                cases b5 with
                | true => rfl
                | false =>
                  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hi3
                  obtain rfl := ok_inj hi3
                  exact absurd ((hnot_reached self2.incarnation.timers.persist hb5).2 hnow_lt) hi3_gt
              have hcond_f : (((decide (i2 = 0#u64) || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6)) = false := by
                cases hc : ((decide (i2 = 0#u64) || (self2.incarnation.send.max != self2.incarnation.send.una)) || b6) with
                | false => rfl
                | true =>
                  rw [hb5_t, hc] at hi3; simp at hi3; subst hi3; exact absurd hnow_lt hi3_gt
              have hi2_pos : 0 < i2.val := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcond_f
                by_contra h0; apply hcond_f.1.1; apply UScalar.eq_of_val_eq
                have : (0#u64).val = 0 := rfl; omega
              have hb6_f : b6 = false := by
                simp only [Bool.or_eq_false_iff] at hcond_f; exact hcond_f.2
              have hne_tw : row.incarnation.state ≠ .TimeWait := by
                intro htw
                have hbz := hwf_now.tw_buf_zero htw
                unfold conn.Conn.unsent at hi2
                obtain ⟨_, _, hi2⟩ := bind_ok_inv hi2
                simp only [lift, bind_ok] at hi2
                have hv := sub0_val hi2
                rw [hbuf2, hbz] at hv
                have h0 : (UScalar.cast UScalarTy.U64 0#usize).val = 0 := by simp [UScalar.cast_val_eq]
                rw [h0] at hv; omega
              have hopen_st : s = .Established ∨ s = .FinWait1 ∨ s = .FinWait2 ∨
                  s = .CloseWait ∨ s = .Closing ∨ s = .LastAck := by
                rw [hs_b6.1, hst2]
                rw [hs_b6.2, hst2] at hb6_f
                cases hst : row.incarnation.state <;> simp [HasFourTuple, hst] at hft hb6_f hne_tw ⊢
              have hreset_none : self2.reset = conn.Reset.None := by
                rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
              exact ⟨how2, hreset_none, hopen_st, i2, hi2, hi2_pos⟩
        · intro hft'
          rcases hs2_struct with ⟨_, hcl2 | ⟨hli2, _⟩⟩ | ⟨_, _, hrto2, _, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, hrto2, _, _, _⟩
          · rw [hs_b6.1, hcl2] at hft'; simp [HasFourTuple] at hft'
          · rw [hs_b6.1, hli2] at hft'; simp [HasFourTuple] at hft'
          · exact hrto2
          · exact hrto2
        · intro hft' hns' hntw'
          rcases hs2_struct with ⟨_, hcl2 | ⟨hli2, _⟩⟩ | ⟨htw2, _, _, _, _, _, _, _, _⟩ | ⟨hst2, _, _, _, hag2, _, _, _, _, _⟩
          · rw [hs_b6.1, hcl2] at hft'; simp [HasFourTuple] at hft'
          · rw [hs_b6.1, hli2] at hft'; simp [HasFourTuple] at hft'
          · exact absurd (hs_b6.1.trans htw2) hntw'
          · rw [hag2]; exact hwf_now.send_mss_le hft (by rw [hs_b6.1, hst2] at hns'; exact hns')
        · intro hne
          rcases hs2_struct with ⟨_, hcl2 | ⟨_, hrst2⟩⟩ | ⟨_, hrst2, _, _, _, _, _, _, _⟩ | ⟨_, _, hrst2, _, _, _, _, _, _, _⟩
          · exact absurd (hs_b6.1.trans hcl2) hne
          · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
          · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
          · rw [hrst2]; exact hwf_now.live_no_reset (by intro hcl; simp [HasFourTuple, hcl] at hft)
  cases bw with
  | true => simp only [↓reduceIte] at htick; exact hbody htick
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at htick
    cases tw_due with
    | true => simp only [↓reduceIte] at htick; exact hbody htick
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at htick
      obtain rfl := ok_inj htick
      have hw_gt := hnot_reached row.incarnation.timers.wake hbw
      have hweq := hwf_now.wake_eq
      refine ⟨fun hne => ?_, fun hlt => ?_,
        fun _ => (hwf_now.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
        fun hft' hns' _ => hwf_now.send_mss_le hft' hns', hwf_now.live_no_reset, hweq⟩
      · by_cases hwf_far : row.incarnation.timers.wake = seq.FAR
        · rw [hwf_far] at hweq
          have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
          have heq : row.incarnation.timers.ack.val = seq.FAR.val := by omega
          exact absurd (UScalar.eq_of_val_eq heq) hne
        · have h1 := hw_gt.1 hwf_far
          have h2 : row.incarnation.timers.wake.val ≤ row.incarnation.timers.ack.val := by
            rw [hweq]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
          exact Nat.lt_of_lt_of_le h1 h2
      · have hwg := hw_gt.2 hlt
        rw [hweq] at hwg
        simp only [Nat.lt_min] at hwg
        exact ⟨hwg.1, hwg.2.1, hwg.2.2.1, hwg.2.2.2.2, Or.inl hwg.2.2.2.1⟩

/-! ## 3. `offer_none_quiet` and `choose_len_none_quiet` -/

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem hold_quiet_timers {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (eff eff2 : U64) (row row' : conn.Conn B E)
    (heff : eff.val ≤ eff2.val)
    (hrto : 1000 ≤ row.incarnation.rtt.rto.val)
    (hack_gt : row.incarnation.timers.ack ≠ seq.FAR → eff.val < row.incarnation.timers.ack.val)
    (h4_gt : eff.val < seq.FAR.val →
      eff.val < row.incarnation.timers.retransmit.val ∧ eff.val < row.incarnation.timers.ack.val ∧
      eff.val < row.incarnation.timers.time_wait.val ∧ eff.val < row.incarnation.timers.idle.val)
    (h : output.Conn.hold iR iM eR eM row eff2 = ok row') :
    row'.owes = row.owes ∧
    (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
    (row'.incarnation.timers.ack ≠ seq.FAR → eff.val < row'.incarnation.timers.ack.val) := by
  unfold output.Conn.hold at h
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨⟨s_st, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨t_pre, ht_pre, h⟩ := bind_ok_inv h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨ht_eq, ht_wake⟩ := timers_settle_wake t_pre t ht
  have hs1_p : self1.owes = row.owes ∧ self1.incarnation.timers.retransmit = row.incarnation.timers.retransmit ∧
      self1.incarnation.timers.ack = row.incarnation.timers.ack ∧ self1.incarnation.timers.time_wait = row.incarnation.timers.time_wait ∧
      self1.incarnation.timers.idle = row.incarnation.timers.idle ∧
      (eff.val < seq.FAR.val → eff.val < self1.incarnation.timers.persist.val) := by
    unfold output.Conn.arm_persist at hs1
    split at hs1
    · obtain rfl := ok_inj hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => hlt⟩
    · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      split at hs1
      · obtain rfl := ok_inj hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => hlt⟩
      · obtain ⟨b_ap, hb_ap, hs1⟩ := bind_ok_inv hs1
        split at hs1
        · obtain rfl := ok_inj hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => (h4_gt hlt).1⟩
        · split at hs1
          · obtain ⟨rto_v, hrto_v, hs1⟩ := bind_ok_inv hs1
            simp only [lift, bind_ok] at hs1
            obtain rfl := ok_inj hs1
            have hrto_pos : 0 < rto_v.val := by
              obtain ⟨r_ms, hr_ms, hr_msv⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec iR iM eR eM row
              unfold output.Conn.persist_ms at hrto_v
              rw [hr_ms, bind_ok] at hrto_v
              split at hrto_v
              · obtain rfl := ok_inj hrto_v
                rw [output.SWS_OVERRIDE_MS]
                decide
              · obtain rfl := ok_inj hrto_v
                rw [hr_msv, far_val]; omega
            refine ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => ?_⟩
            rw [core.num.U64.saturating_add_val_eq]
            have hu64 : UScalar.max UScalarTy.U64 = seq.FAR.val := by rw [far_val]; scalar_tac
            rw [hu64]; omega
          · rename_i hnot_ap
            obtain rfl := ok_inj hs1
            refine ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => ?_⟩
            rw [TcpLayerTopTimersTickRow.seq_reached_eq] at hb_ap
            obtain rfl := ok_inj hb_ap
            have hne_far : row.incarnation.timers.persist ≠ seq.FAR := fun hf =>
              hnot_ap (by simp [hf])
            have hnot_r : ¬ (row.incarnation.timers.persist.val ≤ eff2.val ∧ row.incarnation.timers.persist.val < seq.FAR.val) := fun hr =>
              hnot_ap (by simp [hr])
            have hlt_far : row.incarnation.timers.persist.val < seq.FAR.val := by
              have hb := TcpLayerTopTimersTickRow.u64_val_le_far row.incarnation.timers.persist
              have hne_v : row.incarnation.timers.persist.val ≠ seq.FAR.val := fun hv => hne_far (UScalar.eq_of_val_eq hv)
              omega
            omega
  have ht_pre_p : t_pre.retransmit = self1.incarnation.timers.retransmit ∧ t_pre.ack = self1.incarnation.timers.ack ∧
      t_pre.time_wait = self1.incarnation.timers.time_wait ∧ t_pre.idle = self1.incarnation.timers.idle ∧
      (eff.val < seq.FAR.val → eff.val < t_pre.persist.val) := by
    split at ht_pre
    · simp only [lift, bind_ok] at ht_pre
      obtain ⟨i1, hi1, ht_pre⟩ := bind_ok_inv ht_pre
      obtain rfl := ok_inj ht_pre
      refine ⟨rfl, rfl, rfl, rfl, fun hlt => ?_⟩
      have hnext_gt : eff.val < (core.num.U64.saturating_add eff2 1#u64).val := by
        rw [core.num.U64.saturating_add_val_eq]
        have hu64 : UScalar.max UScalarTy.U64 = seq.FAR.val := by rw [far_val]; scalar_tac
        have h1u : (1#u64).val = 1 := rfl
        rw [hu64]; omega
      split at hi1
      · obtain rfl := ok_inj hi1; exact hnext_gt
      · obtain rfl := ok_inj hi1; exact hs1_p.2.2.2.2.2 hlt
    · obtain rfl := ok_inj ht_pre
      exact ⟨rfl, rfl, rfl, rfl, hs1_p.2.2.2.2.2⟩
  refine ⟨hs1_p.1, fun hlt => ?_, fun hne => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h4_gt hlt
    have h5 := ht_pre_p.2.2.2.2 hlt
    rw [ht_wake, ht_pre_p.1, ht_pre_p.2.1, ht_pre_p.2.2.1, ht_pre_p.2.2.2.1,
      hs1_p.2.1, hs1_p.2.2.1, hs1_p.2.2.2.1, hs1_p.2.2.2.2.1]
    omega
  · rw [ht_eq, ht_pre_p.2.1, hs1_p.2.2.1] at hne ⊢
    exact hack_gt hne

/-- What `tick_quiet_timers` proves of a row ticked at `eff`, and what the plan step of
`Tcp.offer` needs of the row it plans to leave it quiet. -/
private def TickedQuiet (eff : U64) (row1 : conn.Conn Bf Rn) : Prop :=
  (row1.incarnation.timers.ack ≠ seq.FAR → eff.val < row1.incarnation.timers.ack.val) ∧
  (eff.val < seq.FAR.val →
    eff.val < row1.incarnation.timers.retransmit.val ∧
    eff.val < row1.incarnation.timers.ack.val ∧
    eff.val < row1.incarnation.timers.time_wait.val ∧
    eff.val < row1.incarnation.timers.idle.val ∧
    (eff.val < row1.incarnation.timers.persist.val ∨
      (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
        (row1.incarnation.state = .Established ∨ row1.incarnation.state = .FinWait1 ∨ row1.incarnation.state = .FinWait2 ∨
          row1.incarnation.state = .CloseWait ∨ row1.incarnation.state = .Closing ∨ row1.incarnation.state = .LastAck) ∧
        ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row1 = ok u ∧ 0 < u.val))) ∧
  (HasFourTuple row1.incarnation.state → 1000 ≤ row1.incarnation.rtt.rto.val) ∧
  (HasFourTuple row1.incarnation.state → row1.incarnation.state ≠ .SynSent → row1.incarnation.state ≠ .TimeWait →
    row1.incarnation.agreed.send_mss.val ≤ 1460) ∧
  (row1.incarnation.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
  row1.incarnation.timers.wake.val =
    min row1.incarnation.timers.retransmit.val
      (min row1.incarnation.timers.ack.val
        (min row1.incarnation.timers.time_wait.val
          (min row1.incarnation.timers.persist.val row1.incarnation.timers.idle.val)))

/-- A row `close_row` closed is quiet at any time: it has no timers and no four-tuple. -/
private theorem closed_tickedQuiet (eff : U64) (r r' : conn.Conn Bf Rn)
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok r') :
    TickedQuiet mem eff r' := by
  obtain ⟨rs, row1, _, hcl', hrow1, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst r
  rw [hcl'] at hcl
  have e := ok_inj hcl
  subst e
  have ht : row1.incarnation.timers = conn.Timers.NONE := by rw [hrow1]
  have hs : row1.incarnation.state = conn.State.Closed := by rw [hrow1]
  unfold TickedQuiet
  rw [ht, hs]
  refine ⟨fun hne => ?_, fun hlt => ?_, fun hft => by simp [HasFourTuple] at hft,
    fun hft => by simp [HasFourTuple] at hft, fun hne => (hne rfl).elim, by simp [conn.Timers.NONE]⟩
  · exact (hne (by simp [conn.Timers.NONE])).elim
  · simp only [conn.Timers.NONE]
    exact ⟨hlt, hlt, hlt, hlt, Or.inl hlt⟩

private theorem idle_plan_frame
    (row after : conn.Conn Bf Rn) (now : U64) (lowered : Bool)
    (run : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (lowered, after)) :
    ∃ cwnd cc,
      after = { row with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
      cwnd.val ≤ row.incarnation.congestion.cwnd.val ∧
      lowered = decide (cwnd < row.incarnation.congestion.cwnd) ∧
      (lowered = true → ∃ limit, congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
        cwnd.val = limit.val) := by
  unfold output.Conn.restart_after_idle at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨⟨cong, cc⟩, update, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have ⟨loweredEq, afterEq⟩ := Prod.mk.inj (ok_inj run)
  have changed : ∃ cwnd,
      cong = { row.incarnation.congestion with cwnd := cwnd } ∧
      cwnd.val ≤ row.incarnation.congestion.cwnd.val ∧
      (cwnd < row.incarnation.congestion.cwnd →
        ∃ limit, congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
          cwnd.val = limit.val) := by
    have clamp {limit cwnd : U64}
        (window : congestion.initial_window row.incarnation.congestion.mss = ok limit)
        (minRun : seq.min64 limit row.incarnation.congestion.cwnd = ok cwnd) :
        cwnd.val ≤ row.incarnation.congestion.cwnd.val ∧
        (cwnd < row.incarnation.congestion.cwnd →
          ∃ limit, congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
            cwnd.val = limit.val) := by
      have hmin := min64_val minRun
      refine ⟨by rw [hmin]; exact Nat.min_le_right _ _, ?_⟩
      intro decreased
      exact ⟨limit, window, by have : cwnd.val < row.incarnation.congestion.cwnd.val := decreased; omega⟩
    cases algorithm : row.settings.algorithm <;> rw [algorithm] at update
    · obtain ⟨result, run, write⟩ := bind_ok_inv update
      have eq := (Prod.mk.inj (ok_inj write)).1
      unfold congestion.idle_restart at run
      split at run
      · obtain ⟨limit, hlimit, run⟩ := bind_ok_inv run
        obtain ⟨cwnd, minimum, run⟩ := bind_ok_inv run
        exact ⟨cwnd, ((ok_inj run).trans eq).symm, clamp hlimit minimum⟩
      · exact ⟨_, ((ok_inj run).trans eq).symm, Nat.le_refl _, fun impossible => (Nat.lt_irrefl _ impossible).elim⟩
    · obtain ⟨⟨result, _⟩, run, write⟩ := bind_ok_inv update
      simp only [uncurry_apply_pair] at write
      have eq := (Prod.mk.inj (ok_inj write)).1
      unfold congestion.cubic_idle_restart at run
      split at run
      · obtain ⟨limit, hlimit, run⟩ := bind_ok_inv run
        obtain ⟨cwnd, minimum, run⟩ := bind_ok_inv run
        exact ⟨cwnd, (((Prod.mk.inj (ok_inj run)).1).trans eq).symm, clamp hlimit minimum⟩
      · exact ⟨_, (((Prod.mk.inj (ok_inj run)).1).trans eq).symm, Nat.le_refl _,
          fun impossible => (Nat.lt_irrefl _ impossible).elim⟩
  obtain ⟨cwnd, congEq, bounded, clamp⟩ := changed
  rw [congEq] at afterEq loweredEq
  refine ⟨cwnd, cc, afterEq.symm, bounded, loweredEq.symm, ?_⟩
  intro yes
  exact clamp (of_decide_eq_true (loweredEq.trans yes))

private theorem idle_retry_frame
    (row after : conn.Conn Bf Rn) (now : U64)
    (run : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (true, after)) :
    ∃ cwnd cc limit,
      after = { row with incarnation.congestion.cwnd := cwnd, incarnation.cc := cc } ∧
      congestion.initial_window row.incarnation.congestion.mss = ok limit ∧
      cwnd.val = limit.val ∧ cwnd.val < row.incarnation.congestion.cwnd.val := by
  obtain ⟨cwnd, cc, frame, _, reduced, clamp⟩ := idle_plan_frame mem row after now true run
  obtain ⟨limit, hlimit, atLimit⟩ := clamp rfl
  exact ⟨cwnd, cc, limit, frame, hlimit, atLimit, of_decide_eq_true reduced.symm⟩

private theorem plan_row_retry_source (row after : conn.Conn Bf Rn) (key : Array U8 32#usize)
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
  have zero : (0#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  have one : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
  unfold plan_row at run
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

/-- A native retry selected positive text strictly after one RTO since
the original row's last send. Seating the SYN does not change either clock. -/
theorem plan_row_idle_guard (row after : conn.Conn Bf Rn) (key : Array U8 32#usize)
    (built result : output.Built) (now : U64)
    (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (PLAN_AGAIN, after, result)) :
    ∃ (selected : conn.Conn Bf Rn) (plan : output.Plan) (rto : U64),
      output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst selected = ok (.Segment plan) ∧
      0 < plan.text.val ∧
      conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok rto ∧
      row.incarnation.last_send.val + rto.val < now.val := by
  obtain ⟨selected, seated, _, plan, idle, rto, planned, hasText, idleRun, rtoRun, due⟩ :=
    plan_row_retry_source mem row after key built result now run
  have clocks : selected.incarnation.last_send = row.incarnation.last_send ∧
      selected.incarnation.rtt = row.incarnation.rtt := by
    rcases seated with ⟨rfl, -⟩ | ⟨_, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  rw [clocks.1] at idleRun
  have before : idle.val = now.val - row.incarnation.last_send.val := sub0_val idleRun
  have strict : rto.val < idle.val := due
  refine ⟨selected, plan, rto, planned, hasText, ?_, by omega⟩
  unfold conn.Conn.rto_ms at rtoRun ⊢
  rw [clocks.2] at rtoRun
  exact rtoRun

#print axioms plan_row_idle_guard

private theorem plan_row_retry_facts (eff now : U64) (row after : conn.Conn Bf Rn)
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

private theorem plan_row_zero_quiet (eff eff2 : U64) (row1 row3 : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built built' : output.Built) (res : U8)
    (heff2_ge : eff.val ≤ eff2.val) (hq : TickedQuiet mem eff row1) (hbit0 : res = 0#u8)
    (hplan : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row1 key built eff2 = ok (res, row3, built')) :
    row3.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row3.incarnation.timers.wake.val) ∧
      (row3.incarnation.timers.ack ≠ seq.FAR → eff.val < row3.incarnation.timers.ack.val) := by
  obtain ⟨hack1, hwake1, hrto1, hmss1, _, hweq1⟩ := hq
  unfold plan_row at hplan
  obtain ⟨bsyn, hbsyn, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row_p, hrow_p, hplan⟩ := bind_ok_inv hplan
  have hrp_f : row_p.incarnation.state = row1.incarnation.state ∧ row_p.now = row1.now ∧ row_p.incarnation.timers = row1.incarnation.timers ∧
      row_p.incarnation.agreed = row1.incarnation.agreed ∧ row_p.incarnation.rtt = row1.incarnation.rtt ∧ row_p.reset = row1.reset ∧
      (row1.incarnation.state ≠ .SynSent → row1.incarnation.state ≠ .SynReceived → row_p = row1) := by
    cases bsyn with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrow_p
      obtain rfl := ok_inj hrow_p
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | true =>
      simp only [↓reduceIte] at hrow_p
      have hsyn_st : row1.incarnation.state = .SynSent ∨ row1.incarnation.state = .SynReceived := by
        unfold user.Conn.syn_unsent at hbsyn
        obtain ⟨b0, _, hbsyn⟩ := bind_ok_inv hbsyn
        split at hbsyn
        · obtain ⟨b1, hb1, hbsyn⟩ := bind_ok_inv hbsyn
          cases hst : row1.incarnation.state <;> rw [hst] at hb1 <;> obtain rfl := ok_inj hb1 <;>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbsyn
          · cases ok_inj hbsyn
          · cases ok_inj hbsyn
          · exact Or.inl rfl
          · exact Or.inr rfl
          all_goals cases ok_inj hbsyn
        · cases ok_inj hbsyn
      unfold seat_syn_iss at hrow_p
      obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
      obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
      obtain ⟨_, seating, stamp⟩ := bind_ok_inv hrow_p
      rw [← ok_inj stamp]
      unfold user.Conn.seat_iss at seating
      simp only [lift, bind_ok] at seating
      obtain ⟨_, _, hrow_p⟩ := bind_ok_inv seating
      split at hrow_p
      · obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
        obtain rfl := ok_inj hrow_p
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h1 h2 => by rcases hsyn_st with h | h <;> contradiction⟩
      · obtain rfl := ok_inj hrow_p
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h1 h2 => by rcases hsyn_st with h | h <;> contradiction⟩
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Segment pl =>
    dsimp only at hplan
    have hbuild_absurd : ∀ (c_b : conn.Conn Bf Rn) (i_now_p : U64),
        (do
          let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { c_b with now := i_now_p } pl
          match o with
          | none => ok (0#u8, { c_b with now := i_now_p }, built)
          | some b1 => ok (1#u8, { c_b with now := i_now_p }, b1)) = ok (res, row3, built') →
        False := by
      intro c_b i_now_p hdo
      obtain ⟨o_b, ho_b, hdo⟩ := bind_ok_inv hdo
      cases o_b with
      | some _ =>
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hdo)
        exact (by decide : (1#u8) ≠ 0#u8) hbit0
      | none =>
        have htxt : pl.text.val ≤ 1460 := plan_text_le_1460 _ _ _ _ row_p pl
          (fun hft hns hntw => by
            rw [hrp_f.2.2.2.1]
            exact hmss1 (hrp_f.1 ▸ hft) (hrp_f.1 ▸ hns) (hrp_f.1 ▸ hntw)) hp
        exact build_some_of_text_le _ _ _ _ { c_b with now := i_now_p } pl htxt ho_b
    by_cases hasText : pl.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hplan
      let planned := row_p
      have unchanged : planned = row_p := rfl
      rw [← unchanged] at hplan
      have plannedTimers : planned.incarnation.timers = row_p.incarnation.timers := rfl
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
        have plannedTimers : planned.incarnation.timers = row_p.incarnation.timers := rfl
      case' pos =>
        rw [ite_eq_left idleDue] at hplan
        obtain ⟨⟨again, planned⟩, restart, hplan⟩ := bind_ok_inv hplan
        simp only [uncurry_apply_pair] at hplan
        by_cases retry : again = true
        case' pos =>
          rw [ite_eq_left retry] at hplan
          exact ((by unfold PLAN_AGAIN; decide : PLAN_AGAIN ≠ (0#u8 : U8))
            ((Prod.mk.inj (ok_inj hplan)).1.trans hbit0)).elim
        case' neg =>
          rw [ite_eq_right retry] at hplan
          have plannedTimers : planned.incarnation.timers = row_p.incarnation.timers := by
            unfold output.Conn.restart_after_idle at restart
            obtain ⟨_, _, restart⟩ := bind_ok_inv restart
            obtain ⟨_, _, restart⟩ := bind_ok_inv restart
            obtain ⟨⟨_, _⟩, _, restart⟩ := bind_ok_inv restart
            simp only [uncurry_apply_pair] at restart
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj restart)
            rfl
    all_goals
      split at hplan
      · simp only [lift, bind_ok] at hplan
        split at hplan
        · obtain ⟨⟨allow, row2⟩, hcr, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
          obtain ⟨al', r2', hcr', hcr_f, hcr_t⟩ :=
            TcpLayerRetransAllowed.retransmission_allowed_spec _ _ _ _ planned pl.flags eff2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
          cases allow with
          | true =>
            simp only [↓reduceIte] at hplan
            obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
            exact False.elim (hbuild_absurd row2 i_now_p hplan)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hplan
            have hr2_timers : row2.incarnation.timers = row_p.incarnation.timers := by
              obtain ⟨_, _, _, _, _, rfl⟩ := hcr_f rfl; exact plannedTimers
            obtain ⟨b_p, hb_p, hplan⟩ := bind_ok_inv hplan
            obtain ⟨t_p, ht_p, hplan⟩ := bind_ok_inv hplan
            obtain ⟨ack, hack, hfinal⟩ := bind_ok_inv hplan
            have hno_ack : ack = none := by
              cases ack with
              | none => rfl
              | some ack =>
                obtain ⟨i_ack, _, hfinal⟩ := bind_ok_inv hfinal
                obtain ⟨out, hout, hfinal⟩ := bind_ok_inv hfinal
                cases out with
                | none =>
                  have htext := plan_ack_text_zero _ _ _ _ _ ack hack
                  exact False.elim (build_some_of_text_le _ _ _ _
                    { row2 with now := i_ack, incarnation.timers := t_p } ack
                    (by rw [htext]; exact Nat.zero_le _) hout)
                | some built =>
                  simp only [lift, bind_ok] at hfinal
                  obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hfinal)
                  exact False.elim ((by decide : (1#u8) ≠ 0#u8) hbit0)
            simp only [hno_ack] at hfinal
            cases b_p with
            | true =>
              simp only [↓reduceIte] at ht_p
              have hr3_eq : row3 = { row2 with owes := false, incarnation.timers := t_p } :=
                (Prod.mk.inj (Prod.mk.inj (ok_inj hfinal)).2).1.symm
              obtain ⟨htp_eq, htp_wake⟩ := timers_settle_wake _ t_p ht_p
              refine ⟨by rw [hr3_eq], fun hlt => ?_, fun hne => ?_⟩
              · obtain ⟨h1, h2, h3, h4, _⟩ := hwake1 hlt
                rw [hr3_eq]; dsimp only; rw [htp_wake]; dsimp only
                rw [hr2_timers, hrp_f.2.2.1]
                have hlt_e : eff.val < seq.FAR.val := hlt
                omega
              · rw [hr3_eq] at hne ⊢; dsimp only at hne ⊢
                rw [htp_eq] at hne ⊢; dsimp only at hne ⊢
                rw [hr2_timers, hrp_f.2.2.1] at hne ⊢
                exact hack1 hne
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at ht_p
              obtain rfl := ok_inj ht_p
              have hr3_eq : row3 = { row2 with owes := false } :=
                (Prod.mk.inj (Prod.mk.inj (ok_inj hfinal)).2).1.symm
              have hpers_gt : eff.val < seq.FAR.val → eff.val < row2.incarnation.timers.persist.val := by
                intro hlt
                unfold seq.reached at hb_p
                have hf := ok_inj hb_p
                have hle := TcpLayerTopTimersTickRow.u64_val_le_far row2.incarnation.timers.persist
                by_cases h1 : row2.incarnation.timers.persist.val ≤ eff2.val
                · by_cases h2 : row2.incarnation.timers.persist.val < seq.FAR.val
                  · simp [UScalar.le_equiv, UScalar.lt_equiv, h1, h2] at hf
                  · omega
                · omega
              refine ⟨by rw [hr3_eq], fun hlt => ?_, fun hne => ?_⟩
              · obtain ⟨h1, h2, h3, h4, _⟩ := hwake1 hlt
                have h5 := hpers_gt hlt
                rw [hr3_eq]; dsimp only; rw [hr2_timers, hrp_f.2.2.1, hweq1]
                rw [hr2_timers, hrp_f.2.2.1] at h5
                omega
              · rw [hr3_eq] at hne ⊢; dsimp only at hne ⊢
                rw [hr2_timers, hrp_f.2.2.1] at hne ⊢
                exact hack1 hne
        · obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
          exact False.elim (hbuild_absurd planned i_now_p hplan)
      · obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
        exact False.elim (hbuild_absurd planned i_now_p hplan)
  | Held =>
    obtain ⟨row_h, hhold, hplan⟩ := bind_ok_inv hplan
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
    have hft_p : HasFourTuple row_p.incarnation.state := by
      by_contra hn
      have hcl_li : row_p.incarnation.state = .Closed ∨ row_p.incarnation.state = .Listen := by
        cases hs : row_p.incarnation.state <;> simp [HasFourTuple, hs] at hn ⊢
      unfold output.Conn.plan at hp
      rcases hcl_li with h1 | h1 <;> rw [h1] at hp
      · obtain ⟨o, _, hp⟩ := bind_ok_inv hp; unfold output.segment_or_nothing at hp; cases o <;> cases ok_inj hp
      · obtain ⟨o, _, hp⟩ := bind_ok_inv hp; unfold output.segment_or_nothing at hp; cases o <;> cases ok_inj hp
    have hhp := hold_quiet_timers
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      eff eff2 { row_p with owes := false } row3
      heff2_ge
      (by dsimp only; rw [hrp_f.2.2.2.2.1]; exact hrto1 (hrp_f.1 ▸ hft_p))
      (fun hne => by dsimp only at hne ⊢; rw [hrp_f.2.2.1] at hne ⊢; exact hack1 hne)
      (fun hlt => by
        obtain ⟨h1, h2, h3, h4, _⟩ := hwake1 hlt
        dsimp only; rw [hrp_f.2.2.1]; exact ⟨h1, h2, h3, h4⟩)
      hhold
    refine ⟨hhp.1, fun hlt => by exact hhp.2.1 hlt,
      fun hne => by exact hhp.2.2 hne⟩
  | Nothing =>
    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
    have hwake_not_pers : eff.val < seq.FAR.val → eff.val < row_p.incarnation.timers.wake.val := by
      intro hlt
      obtain ⟨h1, h2, h3, h4, h5⟩ := hwake1 hlt
      rcases h5 with hp_gt | hpers
      · rw [hrp_f.2.2.1, hweq1]; omega
      · exfalso
        obtain ⟨_, _, hopen_st, u, hu, hu_pos⟩ := hpers
        have hrp_eq : row_p = row1 := hrp_f.2.2.2.2.2.2
          (by rcases hopen_st with h | h | h | h | h | h <;> rw [h] <;> intro hc <;> cases hc)
          (by rcases hopen_st with h | h | h | h | h | h <;> rw [h] <;> intro hc <;> cases hc)
        rw [hrp_eq] at hp
        exact TcpLayerTopTimersPlan.plan_ne_nothing_of_unsent_pos
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          row1 u hopen_st hu hu_pos hp
    refine ⟨rfl,
      fun hlt => by dsimp only; exact hwake_not_pers hlt,
      fun hne => by dsimp only at hne ⊢; rw [hrp_f.2.2.1] at hne ⊢; exact hack1 hne⟩


/-- `offerTail` returning `none` on a row that is quiet at `eff` (with nothing owed on the
host and room for it) leaves a row that owes nothing and is quiet past `eff`. -/
private theorem offerTail_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row1 : conn.Conn Bf Rn)
    (back0 : Option (conn.Conn Bf Rn) → Rw)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row1, back0))
    (heff_le : eff.val ≤ max s.clock.val (callTime now))
    (hq : TickedQuiet mem eff row1)
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row1 back0 = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
      (row'.incarnation.timers.ack ≠ seq.FAR → eff.val < row'.incarnation.timers.ack.val) := by
  have ⟨hack1, hwake1, _, _, _, hweq1⟩ := hq
  unfold offerTail at h
  obtain ⟨_, hread_fn⟩ := hRows.2.1 s.rows at_ row1 back0 hmut row1
  cases howes1 : row1.owes with
  | false =>
    simp only [howes1, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨row1, by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) at_ = _; rw [hread_fn at_]; simp,
      howes1, fun hlt => ?_, fun hne => by exact hack1 hne⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwake1 hlt
    rcases h5 with hp_gt | hpers
    · rw [hweq1]; omega
    · rw [howes1] at hpers; cases hpers.1
  | true =>
    simp only [howes1, ↓reduceIte] at h
    obtain ⟨⟨r_rst, b1_rst⟩, hrst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrst_eq : r_rst = row1.reset ∧ b1_rst = (match row1.reset with | .None => true | .Owed .. => false) := by
      cases hr : row1.reset <;> rw [hr] at hrst <;>
        exact ⟨(Prod.mk.inj (ok_inj hrst)).1.symm, (Prod.mk.inj (ok_inj hrst)).2.symm⟩
    cases b1_rst with
    | false =>
      exfalso
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold Tcp.offer_reset at h
      obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
      have hpos : 0 < sl.length := hcap sl hsl
      have hnot_ge : ¬ (s.owed_len >= Slice.len sl) := by
        rw [howed]; intro hge
        have : (Slice.len sl).val ≤ (0#usize).val := hge
        rw [Slice.len_val] at this; have : (0#usize).val = 0 := rfl; omega
      simp only [hnot_ge, ↓reduceIte] at h
      obtain ⟨⟨_, s_st⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hst_rows : s_st.rows = back0 (some { row1 with owes := true, reset := r_rst }) := by
        rw [TcpLayerStepClock.step_clock_clockAt] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst)
        unfold stepped; split <;> rfl
      obtain ⟨o_r, back_r, hrow_r, hmut_r⟩ := hRows.1 s_st.rows at_
      rw [hmut_r, bind_ok] at h; simp only [uncurry_apply_pair] at h
      have hor_eq : o_r = some { row1 with owes := true, reset := r_rst } := by
        obtain ⟨_, hread_r⟩ := hRows.2.1 s.rows at_ row1 back0 hmut { row1 with owes := true, reset := r_rst }
        rw [hst_rows, hread_r at_] at hrow_r; simp at hrow_r; exact hrow_r.symm
      rw [hor_eq] at h
      cases hr : row1.reset with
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
      have hrow1_id : ({ row1 with owes := true, reset := r_rst } : conn.Conn Bf Rn) = row1 := by
        rw [← howes1, hrst_eq.1]
      obtain ⟨⟨i_clk, eff2⟩, hieff, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have heff2_ge : eff.val ≤ eff2.val := by
        split at hieff
        · rename_i hlt; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hieff)
          have h1 : s.clock.val < (TcpLayerStepClock.clockAt now).val := hlt; have := TcpLayerStepClock.clockAt_val now
          exact le_trans heff_le (Nat.max_le.mpr ⟨by omega, by omega⟩)
        · rename_i hge; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hieff)
          have h1 : ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val := hge; have := TcpLayerStepClock.clockAt_val now
          exact le_trans heff_le (Nat.max_le.mpr ⟨le_refl _, by omega⟩)
      obtain ⟨⟨res, row3, b5_built⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      rw [hrow1_id] at hplan
      obtain ⟨⟨built4, row4, flags⟩, replanned, h⟩ := bind_ok_inv h
      change (if res = PLAN_AGAIN then do
        let (code, next, built) ←
          plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s.key b5_built eff2
        ok (built, next, code)
      else ok (b5_built, row3, res)) = ok (built4, row4, flags) at replanned
      simp only [uncurry_apply_pair] at h
      have noFrame : flags ≠ 1#u8 := by
        intro ready
        simp only [ready, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
      have notReady : (flags != 1#u8) = true := by simp [noFrame]
      simp only [notReady, ↓reduceIte] at h
      have hs1_rows : s1.rows = back0 (some row4) := by
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        rfl
      obtain ⟨_, hread4⟩ := hRows.2.1 s.rows at_ row1 back0 hmut row4
      have hslot4 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row4) := by
        rw [hs1_rows, hread4 at_]; simp
      refine ⟨row4, hslot4, ?_⟩
      by_cases again : res = PLAN_AGAIN
      · rw [ite_eq_left again] at replanned
        obtain ⟨⟨_, _, _⟩, second, replanned⟩ := bind_ok_inv replanned
        simp only [uncurry_apply_pair] at replanned
        have ⟨builtEq, pairEq⟩ := Prod.mk.inj (ok_inj replanned)
        have ⟨rowEq, flagsEq⟩ := Prod.mk.inj pairEq
        rw [builtEq, rowEq, flagsEq] at second
        rw [again] at hplan
        obtain ⟨limit, window, mssEq, _, cap, _, quiet⟩ :=
          plan_row_retry_facts mem eff eff2 row1 row3 s.key s.built b5_built hplan
        rcases (TcpLayerTopTimersEmitRow.plan_row_result _ _ _ _ row3 row4 s.key b5_built
          built4 eff2 flags second).2 with zero | ⟨one, _⟩ | retry
        · exact plan_row_zero_quiet mem eff eff2 row3 row4 s.key b5_built
            built4 flags heff2_ge (quiet hq) zero second
        · exact (noFrame one).elim
        · rw [retry] at second
          obtain ⟨limit', window', _, _, cap', reduced, _⟩ :=
            plan_row_retry_facts mem eff eff2 row3 row4 s.key b5_built built4 second
          -- The second planner cannot lower cwnd below the same restart window.
          rw [mssEq, window] at window'
          have limitEq := ok_inj window'
          rw [limitEq] at cap
          exact False.elim (by omega)
      · rw [ite_eq_right again] at replanned
        have ⟨builtEq, pairEq⟩ := Prod.mk.inj (ok_inj replanned)
        have ⟨rowEq, flagsEq⟩ := Prod.mk.inj pairEq
        rw [builtEq, rowEq, flagsEq] at hplan
        rcases (TcpLayerTopTimersEmitRow.plan_row_result _ _ _ _ row1 row4 s.key s.built
          built4 eff2 flags hplan).2 with zero | ⟨one, _⟩ | retry
        · exact plan_row_zero_quiet mem eff eff2 row1 row4 s.key s.built
            built4 flags heff2_ge hq zero hplan
        · exact (noFrame one).elim
        · exact (again (flagsEq.trans retry)).elim

private theorem tick_if_not_deferred_ticked {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool × Bool)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    output.Conn.tick iR iM eR eM row now = ok row' := by
  have hzero : row.incarnation.cold_mask &&& conn.COLD_DEFERRED = 0#u8 :=
    UScalar.eq_of_val_eq hnodef
  unfold tick_if_not_deferred at h
  simp only [lift, bind_ok, hzero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨state, _⟩, selected, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have same : state = row.incarnation.state := by
    cases hs : row.incarnation.state <;> simp only [hs] at selected <;>
      exact (Prod.mk.inj (ok_inj selected)).1.symm
  have before : ({ row with incarnation.state := state } : conn.Conn B E) = row := by
    rw [same]
  rw [before] at h
  obtain ⟨after, ticked, h⟩ := bind_ok_inv h
  obtain ⟨⟨state', _⟩, selected', h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have same' : state' = after.incarnation.state := by
    cases hs : after.incarnation.state <;> simp only [hs] at selected' <;>
      exact (Prod.mk.inj (ok_inj selected')).1.symm
  have afterEq : ({ after with incarnation.state := state' } : conn.Conn B E) = after := by
    rw [same']
  rw [afterEq] at h
  rw [← (Prod.mk.inj (ok_inj h)).2]
  exact ticked

/-- `Tcp.offer_after_tick` returning `none` on a non-deferred well-formed row (nothing owed
on the host, room for it) leaves a row at `at_` that owes nothing and is quiet past `eff`,
whether or not `settle_listen` closed it. -/
private theorem offer_after_tick_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row : conn.Conn Bf Rn)
    (howed : s0.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s0.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows at_ = ok (some row))
    (hnotdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hwf : QuietRowWf lwE s0.clock row)
    (heff : s0.clock.val ≤ eff.val)
    (hnow : callTime now ≤ eff.val)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
      (row'.incarnation.timers.ack ≠ seq.FAR → eff.val < row'.incarnation.timers.ack.val) := by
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
  have hto := tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hnotdef htk
  have hq1 : TickedQuiet mem eff row1 :=
    tick_quiet_timers _ _ _ _ lwE s0.clock eff row row1 hwf heff hto
  obtain ⟨_, hread_t⟩ := hRows.2.1 s0.rows at_ row back0 hmut0 row1
  have hat_t : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) at_ = ok (some row1) := by
    rw [hread_t at_]; simp
  have hself : self1.clock = eff ∧ self1.owed_len = s0.owed_len ∧ self1.owed = s0.owed ∧
      ∃ row2, mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows at_ = ok (some row2) ∧
        TickedQuiet mem eff row2 := by
    split at hself1
    · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
      simp only [uncurry_apply_pair] at hself1
      obtain rfl := ok_inj hself1
      obtain ⟨hs2, _, _, hat2⟩ := TcpLayerTopTimersProgress.settle_listen_facts mem hRows _ _ at_ _ hset
      have e1 : self2.clock = eff := by rw [hs2]
      have e2 : self2.owed_len = s0.owed_len := by rw [hs2]
      have e3 : self2.owed = s0.owed := by rw [hs2]
      refine ⟨e1, e2, e3, ?_⟩
      rcases hat2 with hsame | ⟨r0, r1, hr0, hcl, hr1⟩
      · exact ⟨row1, hsame.trans hat_t, hq1⟩
      · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row1)) at_ = _ at hr0
        rw [hat_t] at hr0
        obtain rfl := Option.some.inj (ok_inj hr0)
        exact ⟨r1, hr1, closed_tickedQuiet mem eff _ r1 hcl⟩
    · obtain rfl := ok_inj hself1
      exact ⟨rfl, rfl, rfl, row1, hat_t, hq1⟩
  obtain ⟨hclk1, hown1, howd1, row2, hr2, hq2⟩ := hself
  obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
  rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr2] at hrow2; obtain rfl := ok_inj hrow2
  exact offerTail_none_quiet mem hRows self1 s1 at_ now eff row2 back2 (hown1.trans howed)
    (fun sl hsl => hcap sl (by rw [← howd1]; exact hsl)) hmut2 (by rw [hclk1]; omega) hq2 h

/-- Core single-slot quietness theorem: when `Tcp.offer` returns `none` on a non-deferred
well-formed row at `at_` with `s.owed_len = 0` and `0 < cap`, the updated row has `owes = false`,
`timers.wake > max s.clock now` (when `< FAR`), and `timers.ack ≠ FAR → timers.ack > max s.clock now`. -/
private theorem offer_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hnotdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hwf : QuietRowWf lwE s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row'.incarnation.timers.wake.val) ∧
      (row'.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row'.incarnation.timers.ack.val) := by
  let eff := effNow s now
  have heff_v : eff.val = max s.clock.val (callTime now) := by rw [effNow_val, Nat.max_comm]
  suffices hsuf : ∃ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
      (row'.incarnation.timers.ack ≠ seq.FAR → eff.val < row'.incarnation.timers.ack.val) by
    obtain ⟨row', h1, h2, h3, h4⟩ := hsuf
    exact ⟨row', h1, h2, fun hlt => by rw [← heff_v]; exact h3 (heff_v ▸ hlt),
      fun hne => by rw [← heff_v]; exact h4 hne⟩
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff1, heff1, h⟩ := bind_ok_inv h
    have heff1_eq : eff1 = eff := by
      apply UScalar.eq_of_val_eq; rw [heff_v]
      split at heff1
      · rename_i hlt; obtain rfl := ok_inj heff1; have : (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now; omega
      · rename_i hge; obtain rfl := ok_inj heff1; have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hge; have := TcpLayerStepClock.clockAt_val now; omega
    subst heff1_eq
    by_cases hle : row.incarnation.timers.wake <= eff
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      exact offer_after_tick_none_quiet mem hRows lwE ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff row howed hcap
        (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = _
            rw [hread0 at_]; simp)
        hnotdef hwf (by rw [heff_v]; exact Nat.le_max_left _ _) (by rw [heff_v]; exact Nat.le_max_right _ _) h
    · simp only [hle, ↓reduceIte] at h
      have hw_gt : eff.val < row.incarnation.timers.wake.val := by
        have : ¬ row.incarnation.timers.wake.val ≤ eff.val := hle; omega
      have hweq := hwf.wake_eq
      exact offerTail_none_quiet mem hRows s s1 at_ now eff row back0 howed hcap hmut0 (le_of_eq heff_v)
        ⟨fun _ => by omega, fun _ => ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩,
          fun hft => (hwf.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
          fun hft hns _ => hwf.send_mss_le hft hns, hwf.live_no_reset, hweq⟩ h
  · simp only [hwfar, ↓reduceIte] at h
    have hw_far : row.incarnation.timers.wake.val = seq.FAR.val := by
      have hle : row.incarnation.timers.wake.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
      have : ¬ row.incarnation.timers.wake.val < seq.FAR.val :=
        fun finite => hwfar (TcpLayerTier1.offerWakeActive_of_finite finite)
      omega
    have hweq := hwf.wake_eq
    have hack_far : row.incarnation.timers.ack = seq.FAR := by
      have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
      exact UScalar.eq_of_val_eq (by omega)
    exact offerTail_none_quiet mem hRows s s1 at_ now eff row back0 howed hcap hmut0 (le_of_eq heff_v)
      ⟨fun hne => absurd hack_far hne, fun hlt => ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩,
        fun hft => (hwf.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
        fun hft hns _ => hwf.send_mss_le hft hns, hwf.live_no_reset, hweq⟩ h

/-- Unvisited-slot well-formedness loop invariant for `choose_len` quietness. -/
private def UnvisitedQuietWf
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s : Tcp M Bf Rn Rw Ow) (count at_ seen : Usize) : Prop :=
  ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
    QuietRowWf lwE s.clock row

private theorem cycDist_step_q (count at_ at1 j0 : Nat)
    (hat : at_ < count) (hj0 : j0 < count) (hne : j0 ≠ at_)
    (hat1 : at1 = if at_ + 1 = count then 0 else at_ + 1) :
    at1 < count ∧ cycDist count at1 j0 + 1 = cycDist count at_ j0 := by
  unfold cycDist; split at hat1 <;> (subst hat1; split <;> split <;> omega)

private theorem unvisitedQuietWf_step
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    {s s1 : Tcp M Bf Rn Rw Ow} {count at_ at1 seen seen1 : Usize}
    (hlt : seen.val < count.val) (hat : at_.val < count.val)
    (hseen1 : seen1.val = seen.val + 1) (hat1 : at1.val = at_.val + 1)
    (hclk : s.clock.val ≤ s1.clock.val)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (huv : UnvisitedQuietWf mem lwE s count at_ seen) :
    let nextAt : Usize := if at1 = count then 0#usize else at1
    nextAt.val < count.val ∧ UnvisitedQuietWf mem lwE s1 count nextAt seen1 := by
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
  have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j.val hat hj hne_v hnv
  exact quietRowWf_mono (huv j row hj (by omega) hrow0) hclk

/-- `offerTail` returning `none` leaves the owed queue as it was.
-/
private theorem offerTail_none_owed
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back0 : Option (conn.Conn Bf Rn) → Rw)
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back0 = ok (none, s1)) :
    s1.owed = s.owed := by
  unfold offerTail at h
  split at h
  · obtain ⟨⟨_, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold Tcp.offer_reset at h
      obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
      dsimp only at h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
      · obtain ⟨⟨_, s_st⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hst_o : s_st.owed = s.owed := by
          rw [TcpLayerStepClock.step_clock_clockAt] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst); unfold stepped; split <;> rfl
        obtain ⟨o_r, _, _, hmut_r⟩ := hRows.1 s_st.rows at_
        rw [hmut_r, bind_ok] at h; simp only [uncurry_apply_pair] at h
        cases o_r with
        | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact hst_o
        | some rr =>
          dsimp only at h
          cases hr_rr : rr.reset with
          | None => rw [hr_rr] at h; dsimp only at h; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact hst_o
          | Owed _ _ _ _ _ _ _ =>
            rw [hr_rr] at h; dsimp only at h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨o1, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases (Prod.mk.inj (ok_inj h)).1
            · cases (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl

/-- `Tcp.offer_after_tick` returning `none` leaves the owed queue as it was. -/
private theorem offer_after_tick_none_owed
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    s1.owed = s0.owed := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s0.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
  | some row =>
    obtain ⟨⟨⟨_, _, _⟩, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
    have hown1 : self1.owed = s0.owed := by
      split at hself1
      · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
        simp only [uncurry_apply_pair] at hself1
        obtain rfl := ok_inj hself1
        obtain ⟨hs2, _⟩ := TcpLayerTopTimersProgress.settle_listen_facts mem hRows _ _ at_ _ hset
        rw [hs2]
      · obtain rfl := ok_inj hself1; rfl
    obtain ⟨o2, back2, _, hmut2⟩ := hRows.1 self1.rows at_
    rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases o2 with
    | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact hown1
    | some row2 => exact (offerTail_none_owed mem hRows self1 s1 at_ now row2 back2 h).trans hown1

/-- `Tcp.offer` returning `none` leaves the owed queue as it was. -/
private theorem offer_none_owed
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    s1.owed = s.owed := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
  | some row =>
    by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwfar, ↓reduceIte] at h
      obtain ⟨eff, _, h⟩ := bind_ok_inv h
      by_cases hle : row.incarnation.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        exact offer_after_tick_none_owed mem hRows ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff h
      · simp only [hle, ↓reduceIte] at h
        exact offerTail_none_owed mem hRows s s1 at_ now row back0 h
    · simp only [hwfar, ↓reduceIte] at h
      exact offerTail_none_owed mem hRows s s1 at_ now row back0 h

/-- A retry leaves no initial `<SYN>` unsent: the first planner seated it or
had none to seat. -/
private theorem plan_row_again_seated (row after : conn.Conn Bf Rn) (key : Array U8 32#usize)
    (built result : output.Built) (now : U64)
    (run : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (PLAN_AGAIN, after, result)) :
    user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst after = ok false := by
  obtain ⟨selected, seated, retry, _⟩ := plan_row_retry_source mem row after key built result now run
  obtain ⟨cwnd, cc, limit, frame, _, _, _⟩ := idle_retry_frame mem selected after now retry
  rw [frame, TcpLayerTopTimersEmitRow.syn_unsent_spec]
  rcases seated with ⟨rfl, unsent⟩ | ⟨start, sendCold, _, rfl⟩
  · rw [TcpLayerTopTimersEmitRow.syn_unsent_spec] at unsent
    exact unsent
  · simp

private def PlanRowRetains (after row : conn.Conn Bf Rn) (code : U8) : Prop :=
  after.incarnation.ecn = row.incarnation.ecn ∧
    after.incarnation.cold_mask = row.incarnation.cold_mask ∧
    (code ≠ PLAN_AGAIN → user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false →
      after.incarnation.congestion = row.incarnation.congestion)

private theorem plan_row_readback (row row3 : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built built' : output.Built) (now : U64) (res : U8)
    (hplan : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now = ok (res, row3, built')) :
    PlanRowRetains mem row3 row res := by
  unfold plan_row at hplan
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

/-- A retry leaves the sampled congestion state in the actual final row,
including when the second planner prepares no segment. -/
theorem plan_row_idle_record_readback (now : U64) (row restarted after : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built retryBuilt finalBuilt : output.Built) (flags : U8)
    (first : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now =
        ok (PLAN_AGAIN, restarted, retryBuilt))
    (second : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted key retryBuilt now =
        ok (flags, after, finalBuilt)) :
    flags ≠ PLAN_AGAIN ∧ after.incarnation.ecn = row.incarnation.ecn ∧
      after.incarnation.congestion = restarted.incarnation.congestion ∧
      after.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      after.incarnation.congestion.ssthresh = row.incarnation.congestion.ssthresh ∧
      after.incarnation.congestion.cwnd.val < row.incarnation.congestion.cwnd.val ∧
      after.incarnation.congestion.cwnd.val = initialWindow after.incarnation.congestion.mss.val := by
  obtain ⟨limit, window, mss, threshold, atLimit, reduced, _⟩ :=
    plan_row_retry_facts mem now now row restarted key built retryBuilt first
  have final : flags ≠ PLAN_AGAIN := by
    intro retry
    have run := second
    rw [retry] at run
    obtain ⟨limit', window', _, _, atLimit', reduced', _⟩ :=
      plan_row_retry_facts mem now now restarted after key retryBuilt finalBuilt run
    rw [mss, window] at window'
    rw [ok_inj window'] at atLimit
    omega
  have firstFrame := plan_row_readback mem row restarted key built retryBuilt now PLAN_AGAIN first
  have finalFrame := plan_row_readback mem restarted after key retryBuilt finalBuilt now flags second
  have congestion := finalFrame.2.2 final
    (plan_row_again_seated mem row restarted key built retryBuilt now first)
  refine ⟨final, finalFrame.1.trans firstFrame.1, congestion, ?_⟩
  rw [congestion]
  exact ⟨mss, threshold, reduced, atLimit.trans (by
    rw [mss]
    exact TcpLayerCongestion.initial_window_rfc _ _ window)⟩

/-- The selected planner retry supplies a single internal congestion
sample at the planner clock. Its projection leaves the protocol trace alone. -/
theorem plan_row_idle_record (now : U64) (row restarted after : conn.Conn Bf Rn)
    (key : Array U8 32#usize) (built retryBuilt finalBuilt : output.Built) (flags : U8)
    {lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (est : established inc.agreed inc.proto = true)
    (first : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row key built now =
        ok (PLAN_AGAIN, restarted, retryBuilt))
    (second : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst restarted key retryBuilt now =
        ok (flags, after, finalBuilt)) :
    let cv : CongestionVars := ⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
      after.congestion.mss.val⟩
    ∃ pc, congestionNow (entries inc.log) = some pc ∧
      cv.cwnd < pc.cwnd ∧ cv.ssthresh = pc.ssthresh ∧ cv.smss = pc.smss ∧
      proj (entries inc.log ++ [.congestion now.val cv]) = inc.proto ∧
      congestionNow (entries inc.log ++ [.congestion now.val cv]) = some cv ∧
      cv.cwnd = initialWindow cv.smss := by
  obtain ⟨pc, known, cwnd, ssthresh, smss⟩ := (matched.cong_sync four est).1
  obtain ⟨_, _, _, hmss, hssthresh, decrease, atWindow⟩ :=
    plan_row_idle_record_readback mem now row restarted after key built retryBuilt finalBuilt flags first second
  dsimp only
  refine ⟨pc, known, ?_, ?_, ?_, ?_, ?_, atWindow⟩
  · rw [cwnd]; exact decrease
  · rw [ssthresh]; exact congrArg UScalar.val hssthresh
  · rw [smss]; exact congrArg UScalar.val hmss
  · change _ = proj (entries inc.log)
    simp [proj, List.filterMap_append, Entry.event?]
  · simp [congestionNow, List.reverse_append]

/-- Read a restart record from the row that the offer actually writes back.
The output option is immaterial to the internal sample. -/
theorem offer_tail_idle_record
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s after : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {out : Option Usize}
    {row restarted : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {retryBuilt : output.Built}
    {lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst}
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (four : HasFourTuple row.state) (est : established inc.agreed inc.proto = true)
    (first : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
        ok (PLAN_AGAIN, restarted, retryBuilt))
    (run : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (out, after)) :
    ∃ final, SlotSome mem after at_ final ∧ after.clock = effNow s now ∧
      let cv : CongestionVars := ⟨final.congestion.cwnd.val, final.congestion.ssthresh.val,
        final.congestion.mss.val⟩
      ∃ pc, congestionNow (entries inc.log) = some pc ∧
        cv.cwnd < pc.cwnd ∧ cv.ssthresh = pc.ssthresh ∧ cv.smss = pc.smss ∧
        proj (entries inc.log ++ [.congestion after.clock.val cv]) = inc.proto ∧
        congestionNow (entries inc.log ++ [.congestion after.clock.val cv]) = some cv ∧
        cv.cwnd = initialWindow cv.smss := by
  have unchanged : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have clock : (if TcpLayerStepClock.clockAt now > s.clock then ok (TcpLayerStepClock.clockAt now, TcpLayerStepClock.clockAt now) else ok (s.clock, s.clock)) =
      ok (effNow s now, effNow s now) := by
    unfold effNow
    split <;> rfl
  unfold offerTail at run
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, unchanged, clock, first] at run
  obtain ⟨⟨built, selected, flags⟩, replan, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  change (if PLAN_AGAIN = PLAN_AGAIN then do
    let (code, next, packet) ←
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst restarted s.key retryBuilt (effNow s now)
    ok (packet, next, code)
  else ok (retryBuilt, restarted, PLAN_AGAIN)) = ok (built, selected, flags) at replan
  rw [ite_eq_left rfl] at replan
  obtain ⟨⟨_, _, _⟩, second, replan⟩ := bind_ok_inv replan
  simp only [uncurry_apply_pair] at replan
  have ⟨builtEq, pairEq⟩ := Prod.mk.inj (ok_inj replan)
  have ⟨selectedEq, flagsEq⟩ := Prod.mk.inj pairEq
  rw [builtEq, selectedEq, flagsEq] at second
  have record := plan_row_idle_record mem (effNow s now) row restarted selected s.key s.built
    retryBuilt built flags matched four est first second
  have writeBack : after.rows = back (some selected) ∧ after.clock = effNow s now := by
    split at run
    · obtain rfl := (Prod.mk.inj (ok_inj run)).2
      exact ⟨rfl, rfl⟩
    · obtain ⟨_, _, run⟩ := bind_ok_inv run
      obtain rfl := (Prod.mk.inj (ok_inj run)).2
      exact ⟨rfl, rfl⟩
  obtain ⟨count, counted, bound, _⟩ := slot
  obtain ⟨sameCount, readBack⟩ := rows.2.1 s.rows at_ row back read selected
  refine ⟨selected, ⟨count, ?_, bound, ?_⟩, writeBack.2, ?_⟩
  · rw [writeBack.1]
    exact sameCount.trans counted
  · rw [writeBack.1, readBack at_]
    simp
  · rw [writeBack.2]
    exact record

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
private theorem offerTail_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row' : conn.Conn Bf Rn)
    (back0 : Option (conn.Conn Bf Rn) → Rw)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back0))
    (hrow' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row'))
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
      unfold Tcp.offer_reset at h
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
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row4)) at_ = _ at hrow'
        rw [hread4 at_] at hrow'; simp at hrow'; subst hrow'
        rw [finalMask]; exact hdef
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨_, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut row
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = ok (some row') at hrow'
    rw [hread1 at_] at hrow'; simp at hrow'; subst hrow'; exact hdef

/-- `Tcp.offer_after_tick` on a deferred row leaves the row as it was, so its plan step is
`offerTail` on that row and keeps `COLD_DEFERRED`. -/
private theorem offer_after_tick_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row row' : conn.Conn Bf Rn)
    (howed : s0.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s0.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s0.rows at_ = ok (some row))
    (hrow' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row'))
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

/-- If a row at `at_` has `COLD_DEFERRED` set before `Tcp.offer` returns `none` (with `owed_len = 0`
and `0 < cap`), then the resulting row at `at_` STILL has `COLD_DEFERRED` set. -/
private theorem offer_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row' : conn.Conn Bf Rn)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hrow' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row'))
    (hdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff, _, h⟩ := bind_ok_inv h
    by_cases hle : row.incarnation.timers.wake <= eff
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      exact offer_after_tick_none_preserves_deferred mem hRows
        ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff row row' howed hcap
        (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = _
            rw [hread0 at_]; simp)
        hrow' hdef h
    · simp only [hle, ↓reduceIte] at h
      exact offerTail_none_preserves_deferred mem hRows s s1 at_ now row row' back0 howed hcap hmut0 hrow' hdef h
  · simp only [hwfar, ↓reduceIte] at h
    exact offerTail_none_preserves_deferred mem hRows s s1 at_ now row row' back0 howed hcap hmut0 hrow' hdef h

/-- Every slot in the unvisited window `cycDist count at_ j < count - seen` whose final row
has `COLD_DEFERRED = 0` becomes quiet after `choose_len_loop0` returns `none`. -/
private theorem choose_len_loop0_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      s.owed_len = 0#usize →
      (∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length) →
      UnvisitedQuietWf mem lwE s count at_ seen →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (none, s1) →
      ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j = ok (some row) →
        ((row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
         ∀ r0, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r0) →
           (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
        row.owes = false ∧
        (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
        (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen hfuel _ _ _ _ _ _ j row _ hdist _ _
    omega
  | succ k ih =>
    intro s s1 now count at_ seen hfuel hcnt hat howed hcap huv hloop j row hj hdist hrow1 hnd_row
    rw [Tcp.choose_len_loop0] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o1, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o1 with
      | some len => cases (Prod.mk.inj (ok_inj hloop)).1
      | none =>
        obtain ⟨hclk2_ge, hclk2_le, howed2, _, _, _, hcnt2, hother2, _⟩ := offer_none_facts mem hRows s s2 at_ now hoff
        have hcnt2' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok count := hcnt2.trans hcnt
        have hcap2 : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok sl → 0 < sl.length := by
          have howed_eq : s2.owed = s.owed := offer_none_owed mem hRows s s2 at_ now hoff
          rw [howed_eq]; exact hcap
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := by simpa using add_ok seen 1#usize seen1 hseen1
        have hat1v : at1.val = at_.val + 1 := by simpa using add_ok at_ 1#usize at1 hat1
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have ⟨hnext_lt, huv2⟩ := unvisitedQuietWf_step mem lwE hlt (hat hlt) hseen1v hat1v hclk2_ge hother2 huv
        have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
          dsimp [nextAt]; split
          · rename_i heq; have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
            simp [h1]
          · rename_i hne1; have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
            simp [h1, hat1v]
        have hloop' : Tcp.choose_len_loop0 mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (none, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        by_cases hjeq : j = at_
        · subst hjeq
          have hrow_same : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j := by
            have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
              unfold cycDist; rw [hnv]; split <;> (split <;> omega)
            have huntouched : ∀ (f : Nat) (sa sb : Tcp M Bf Rn Rw Ow) (a0 s0 : Usize),
                count.val - s0.val ≤ f →
                mem.fictionet_corelayerRowsSelf_RowsConnInst.count sa.rows = ok count →
                (s0.val < count.val → a0.val < count.val) →
                count.val - s0.val ≤ cycDist count.val a0.val j.val →
                Tcp.choose_len_loop0 mem sa (TcpLayerStepClock.clockAt now) count a0 s0 = ok (none, sb) →
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row sb.rows j =
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row sa.rows j := by
              intro f
              induction f with
              | zero =>
                intro sa sb a0 s0 hf _ _ _ hl
                rw [Tcp.choose_len_loop0] at hl
                have hge : ¬ (s0 < count) := fun h => by have : s0.val < count.val := h; omega
                simp only [hge, ↓reduceIte] at hl
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl); rfl
              | succ m ihm =>
                intro sa sb a0 s0 hf hc ha hcd' hl
                rw [Tcp.choose_len_loop0] at hl
                by_cases hltm : s0.val < count.val
                · have hltm' : s0 < count := hltm
                  simp only [hltm', ↓reduceIte] at hl
                  obtain ⟨⟨om, sc⟩, hofm, hl⟩ := bind_ok_inv hl; simp only [uncurry_apply_pair] at hl
                  cases om with
                  | some _ => cases (Prod.mk.inj (ok_inj hl)).1
                  | none =>
                    obtain ⟨_, _, _, _, _, _, hcm, hothm, _⟩ := offer_none_facts mem hRows sa sc a0 now hofm
                    obtain ⟨s0', hs0', hl⟩ := bind_ok_inv hl
                    obtain ⟨a0', ha0', hl⟩ := bind_ok_inv hl
                    have hs0'v : s0'.val = s0.val + 1 := by simpa using add_ok s0 1#usize s0' hs0'
                    have ha0'v : a0'.val = a0.val + 1 := by simpa using add_ok a0 1#usize a0' ha0'
                    have hne_m : j ≠ a0 := by
                      intro he; subst he; unfold cycDist at hcd'; simp at hcd'; omega
                    have hne_mv : j.val ≠ a0.val := fun hv => hne_m (UScalar.eq_of_val_eq hv)
                    let na : Usize := if a0' = count then 0#usize else a0'
                    have hnav : na.val = if a0.val + 1 = count.val then 0 else a0.val + 1 := by
                      dsimp [na]; split
                      · rename_i he; have : a0.val + 1 = count.val := by have := congrArg UScalar.val he; omega
                        simp [this]
                      · rename_i hn; have : a0.val + 1 ≠ count.val := fun he => hn (UScalar.eq_of_val_eq (by omega))
                        simp [this, ha0'v]
                    have ⟨hna_lt, hds_m⟩ := cycDist_step_q count.val a0.val na.val j.val (ha hltm) hj hne_mv hnav
                    have hl' : Tcp.choose_len_loop0 mem sc (TcpLayerStepClock.clockAt now) count na s0' = ok (none, sb) := by
                      dsimp [na]; split at hl <;> (rename_i he; simp only [he, ↓reduceIte]; exact hl)
                    exact (ihm sc sb na s0' (by omega) (hcm.trans hc) (fun _ => hna_lt) (by omega) hl').trans (hothm j hne_m)
                · have hge : ¬ (s0 < count) := hltm
                  simp only [hge, ↓reduceIte] at hl
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl); rfl
            exact huntouched (count.val - seen1.val) s2 s1 nextAt seen1 (le_refl _) hcnt2' (fun _ => hnext_lt) (by omega) hloop'
          rw [hrow_same] at hrow1
          obtain ⟨o0, _, hrow0, hmut0⟩ := hRows.1 s.rows j
          cases o0 with
          | none =>
            exfalso
            unfold Tcp.offer at hoff
            simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at hoff
            rw [hmut0, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hoff)
            rw [hRows.2.2.2 s.rows j _ hmut0, hrow0] at hrow1; cases ok_inj hrow1
          | some r0 =>
            have hwf0 := huv j r0 hj (by unfold cycDist; simp; omega) hrow0
            have hnd0 : (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
              rcases hnd_row with hnd_f | hnd_i
              · by_contra hne
                exact offer_none_preserves_deferred mem hRows s s2 j now r0 row howed hcap hrow0 hrow1 hne hoff hnd_f
              · exact hnd_i r0 hrow0
            obtain ⟨row', hrow', how', hw', ha'⟩ := offer_none_quiet mem hRows lwE s s2 j now r0 howed hcap hrow0 hnd0 hwf0 hoff
            rw [hrow'] at hrow1; obtain rfl := Option.some.inj (ok_inj hrow1)
            exact ⟨how', hw', ha'⟩
        · have hne_v : j.val ≠ at_.val := fun hv => hjeq (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j.val (hat hlt) hj hne_v hnv
          have hnd_next : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
              ∀ r0, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = ok (some r0) →
                (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
            rcases hnd_row with h1 | h2
            · exact Or.inl h1
            · exact Or.inr fun r0 hr0 => h2 r0 (by rw [← hother2 j hjeq]; exact hr0)
          have hih := ih s2 s1 now count nextAt seen1 (by omega) hcnt2' (fun _ => hnext_lt)
            (howed2.trans howed) hcap2 huv2 hloop' j row hj (by omega) hrow1 hnd_next
          have hmax_eq : max s2.clock.val (callTime now) = max s.clock.val (callTime now) := by omega
          rw [hmax_eq] at hih
          exact hih
    · omega

private theorem choose_len_loop1_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      s.owed_len = 0#usize →
      (∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length) →
      UnvisitedQuietWf mem lwE s count at_ seen →
      (∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some row) →
        (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
      Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (none, s1) →
      ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j = ok (some row) →
        row.owes = false ∧
        (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
        (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
  -- Identical body to `choose_len_loop0`!
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen hfuel _ _ _ _ _ _ _ j row _ hdist _
    omega
  | succ k ih =>
    intro s s1 now count at_ seen hfuel hcnt hat howed hcap huv hnd hloop j row hj hdist hrow1
    rw [Tcp.choose_len_loop1] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o1, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o1 with
      | some len => cases (Prod.mk.inj (ok_inj hloop)).1
      | none =>
        obtain ⟨hclk2_ge, hclk2_le, howed2, _, _, _, hcnt2, hother2, _⟩ := offer_none_facts mem hRows s s2 at_ now hoff
        have hcnt2' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok count := hcnt2.trans hcnt
        have hcap2 : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok sl → 0 < sl.length := by
          have howed_eq : s2.owed = s.owed := offer_none_owed mem hRows s s2 at_ now hoff
          rw [howed_eq]; exact hcap
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := by simpa using add_ok seen 1#usize seen1 hseen1
        have hat1v : at1.val = at_.val + 1 := by simpa using add_ok at_ 1#usize at1 hat1
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have ⟨hnext_lt, huv2⟩ := unvisitedQuietWf_step mem lwE hlt (hat hlt) hseen1v hat1v hclk2_ge hother2 huv
        have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
          dsimp [nextAt]; split
          · rename_i heq; have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
            simp [h1]
          · rename_i hne1; have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
            simp [h1, hat1v]
        have hloop' : Tcp.choose_len_loop1 mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (none, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        have hnd2 : ∀ j' r', j'.val < count.val → cycDist count.val nextAt.val j'.val < count.val - seen1.val →
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j' = ok (some r') →
            (r'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
          intro j' r' hj' hd' hr'
          have hne' : j' ≠ at_ := by
            intro heq; subst heq
            have hcd : cycDist count.val nextAt.val j'.val = count.val - 1 := by
              unfold cycDist; rw [hnv]; split <;> (split <;> omega)
            omega
          rw [hother2 j' hne'] at hr'
          have hne_v : j'.val ≠ at_.val := fun hv => hne' (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j'.val (hat hlt) hj' hne_v hnv
          exact hnd j' r' hj' (by omega) hr'
        by_cases hjeq : j = at_
        · subst hjeq
          have hrow_same : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j =
              mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j := by
            have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
              unfold cycDist; rw [hnv]; split <;> (split <;> omega)
            have huntouched : ∀ (f : Nat) (sa sb : Tcp M Bf Rn Rw Ow) (a0 s0 : Usize),
                count.val - s0.val ≤ f →
                mem.fictionet_corelayerRowsSelf_RowsConnInst.count sa.rows = ok count →
                (s0.val < count.val → a0.val < count.val) →
                count.val - s0.val ≤ cycDist count.val a0.val j.val →
                Tcp.choose_len_loop1 mem sa (TcpLayerStepClock.clockAt now) count a0 s0 = ok (none, sb) →
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row sb.rows j =
                  mem.fictionet_corelayerRowsSelf_RowsConnInst.row sa.rows j := by
              intro f
              induction f with
              | zero =>
                intro sa sb a0 s0 hf _ _ _ hl
                rw [Tcp.choose_len_loop1] at hl
                have hge : ¬ (s0 < count) := fun h => by have : s0.val < count.val := h; omega
                simp only [hge, ↓reduceIte] at hl
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl); rfl
              | succ m ihm =>
                intro sa sb a0 s0 hf hc ha hcd' hl
                rw [Tcp.choose_len_loop1] at hl
                by_cases hltm : s0.val < count.val
                · have hltm' : s0 < count := hltm
                  simp only [hltm', ↓reduceIte] at hl
                  obtain ⟨⟨om, sc⟩, hofm, hl⟩ := bind_ok_inv hl; simp only [uncurry_apply_pair] at hl
                  cases om with
                  | some _ => cases (Prod.mk.inj (ok_inj hl)).1
                  | none =>
                    obtain ⟨_, _, _, _, _, _, hcm, hothm, _⟩ := offer_none_facts mem hRows sa sc a0 now hofm
                    obtain ⟨s0', hs0', hl⟩ := bind_ok_inv hl
                    obtain ⟨a0', ha0', hl⟩ := bind_ok_inv hl
                    have hs0'v : s0'.val = s0.val + 1 := by simpa using add_ok s0 1#usize s0' hs0'
                    have ha0'v : a0'.val = a0.val + 1 := by simpa using add_ok a0 1#usize a0' ha0'
                    have hne_m : j ≠ a0 := by
                      intro he; subst he; unfold cycDist at hcd'; simp at hcd'; omega
                    have hne_mv : j.val ≠ a0.val := fun hv => hne_m (UScalar.eq_of_val_eq hv)
                    let na : Usize := if a0' = count then 0#usize else a0'
                    have hnav : na.val = if a0.val + 1 = count.val then 0 else a0.val + 1 := by
                      dsimp [na]; split
                      · rename_i he; have : a0.val + 1 = count.val := by have := congrArg UScalar.val he; omega
                        simp [this]
                      · rename_i hn; have : a0.val + 1 ≠ count.val := fun he => hn (UScalar.eq_of_val_eq (by omega))
                        simp [this, ha0'v]
                    have ⟨hna_lt, hds_m⟩ := cycDist_step_q count.val a0.val na.val j.val (ha hltm) hj hne_mv hnav
                    have hl' : Tcp.choose_len_loop1 mem sc (TcpLayerStepClock.clockAt now) count na s0' = ok (none, sb) := by
                      dsimp [na]; split at hl <;> (rename_i he; simp only [he, ↓reduceIte]; exact hl)
                    exact (ihm sc sb na s0' (by omega) (hcm.trans hc) (fun _ => hna_lt) (by omega) hl').trans (hothm j hne_m)
                · have hge : ¬ (s0 < count) := hltm
                  simp only [hge, ↓reduceIte] at hl
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl); rfl
            exact huntouched (count.val - seen1.val) s2 s1 nextAt seen1 (le_refl _) hcnt2' (fun _ => hnext_lt) (by omega) hloop'
          rw [hrow_same] at hrow1
          obtain ⟨o0, _, hrow0, hmut0⟩ := hRows.1 s.rows j
          cases o0 with
          | none =>
            exfalso
            unfold Tcp.offer at hoff
            simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at hoff
            rw [hmut0, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hoff)
            rw [hRows.2.2.2 s.rows j _ hmut0, hrow0] at hrow1; cases ok_inj hrow1
          | some r0 =>
            have hwf0 := huv j r0 hj (by unfold cycDist; simp; omega) hrow0
            have hnd0 := hnd j r0 hj (by unfold cycDist; simp; omega) hrow0
            obtain ⟨row', hrow', how', hw', ha'⟩ := offer_none_quiet mem hRows lwE s s2 j now r0 howed hcap hrow0 hnd0 hwf0 hoff
            rw [hrow'] at hrow1; obtain rfl := Option.some.inj (ok_inj hrow1)
            exact ⟨how', hw', ha'⟩
        · have hne_v : j.val ≠ at_.val := fun hv => hjeq (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j.val (hat hlt) hj hne_v hnv
          have hih := ih s2 s1 now count nextAt seen1 (by omega) hcnt2' (fun _ => hnext_lt)
            (howed2.trans howed) hcap2 huv2 hnd2 hloop' j row hj (by omega) hrow1
          have hmax_eq : max s2.clock.val (callTime now) = max s.clock.val (callTime now) := by omega
          rw [hmax_eq] at hih
          exact hih
    · omega

private theorem walkRow_preserves_quiet_wf
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    (clk : U64) (b : Bool) (r : conn.Conn Bf Rn) (hwf : QuietRowWf lwE clk r) :
    QuietRowWf lwE clk (TcpLayerTopTimersDeferred.walkRow b r) := by
  have burst := walkRow_preserves_wf clk b r hwf.burst
  cases b with
  | false => simpa only [TcpLayerTopTimersDeferred.walkRow, Bool.false_eq_true, ↓reduceIte] using hwf
  | true =>
    unfold TcpLayerTopTimersDeferred.walkRow at burst ⊢
    simp only [↓reduceIte] at burst ⊢
    unfold TcpLayerTopTimersDeferred.clrRow at burst ⊢
    by_cases deferred : ((r.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true
    · simp only [deferred, ↓reduceIte] at burst ⊢
      exact ⟨burst, hwf.live_no_reset, hwf.tw_only, hwf.wake_eq, hwf.idle_exact,
        hwf.send_mss_le, hwf.tw_buf_zero, hwf.native_limits⟩
    · simpa only [deferred, Bool.false_eq_true, ↓reduceIte] using hwf

private theorem walkRow_clears_deferred (r : conn.Conn Bf Rn) :
    ((TcpLayerTopTimersDeferred.walkRow true r).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
  simp only [↓reduceIte]
  split
  · have hbit : ((r.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq; intro k hk
      simp only [UScalar.bv_and, UScalar.bv_not, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases (conn.COLD_DEFERRED.bv[k]'hk) <;> simp
    have hv := congrArg BitVec.toNat hbit
    change ((r.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).val = 0 at hv
    rw [UScalar.val_and] at hv; exact hv
  · rename_i h0
    simpa [bne_iff_ne, UScalar.val_and] using h0

/-- Master post-`none` quietness theorem for `Layer.prepare`:
when `prepare s now = ok (none, s')` from a `TcpTopRel` state `s`, every non-deferred row
in `s'` has `owes = false` (so `¬ Hot row p` for every `p`), `timers.wake > max s.clock now`
(when `< FAR`), and `timers.ack ≠ FAR → timers.ack > max s.clock now`. -/
theorem prepare_none_quiet {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row →
      ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row →
      row.owes = false ∧
      (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
      (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
  obtain ⟨cs, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
  have hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length := by
    intro sl hsl
    have hview := (owedLaw laws).as_ref s.owed
    rw [hsl] at hview; obtain rfl := ok_inj hview
    exact hRel.clock_inv.owed_cap_pos
  have hwf_all : ∀ i r, i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some r) →
      QuietRowWf (runsLaw laws) s.clock r :=
    fun i r hi hr => quietRowWf_of_rel hRel ⟨count, hcnt, hi, hr⟩
  have hnd_of_zero : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 →
      ∀ i r, i.val < count.val → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some r) →
      (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    intro hzero i r hi hr
    by_cases hcl_st : r.incarnation.state = .Closed
    · exact ((hRows.slot_wf i r ⟨count, hcnt, hi, hr⟩).closed hcl_st).2.2
    · by_contra hne
      exact hRel.host_queue.deferred_rows_sync ⟨i, r, ⟨count, hcnt, hi, hr⟩, hcl_st, hne⟩ hzero
  intro j row hslot hnotdef
  obtain ⟨n', hn', hj', hrow'⟩ := hslot
  unfold Tcp.choose_len at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  split at hcl
  · -- `s.owed_len > 0 ∨ s.deferred_mask ≠ 0`
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    let eff := effNow s now
    let s_st := stepped s now
    have hclk_st : s_st.clock = eff := stepped_clock s now
    have heff_v : eff.val = max s.clock.val (callTime now) := by rw [effNow_val, Nat.max_comm]
    have hst_rows : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
    have hst_owed : s_st.owed = s.owed := by unfold s_st stepped; split <;> rfl
    have hst_olen : s_st.owed_len = s.owed_len := by unfold s_st stepped; split <;> rfl
    have hst_dm : s_st.deferred_mask = s.deferred_mask := by unfold s_st stepped; split <;> rfl
    have hcnt_st : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_st.rows = ok count := by rw [hst_rows]; exact hcnt
    have hwf_st : ∀ i r, i.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_st.rows i = ok (some r) →
        QuietRowWf (runsLaw laws) s_st.clock r := by
      intro i r hi hr; rw [hst_rows] at hr
      exact quietRowWf_mono (hwf_all i r hi hr) (by rw [hclk_st, heff_v]; omega)
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    -- `s2` has `s2.owed_len = 0` (else `choose_len` returns `some`, contradicting `none`!)
    have hs2_props : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok count ∧
        s2.clock = eff ∧ s2.owed = s.owed ∧
        (∀ i r, i.val < count.val → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some r) →
          QuietRowWf (runsLaw laws) s2.clock r) ∧
        (s2.deferred_mask = 0#u8 → ∀ i r, i.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows i = ok (some r) →
          (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
        (s2.deferred_mask ≠ 0#u8 → s2 = s_st) := by
      split at hs2
      · unfold Tcp.maybe_clear_deferred at hs2
        split at hs2
        · obtain ⟨t', ht', hc', hrows'⟩ := clear_deferred_spec mem laws.rows s_st (fun _ => ⟨count, hcnt_st⟩)
          rw [ht'] at hs2; obtain rfl := ok_inj hs2
          refine ⟨hc'.trans hcnt_st, hclk_st, hst_owed, fun i r hi hr => ?_, fun _ i r hi hr => ?_, fun hne => absurd rfl hne⟩
          · obtain ⟨r0, hr0, heq_r⟩ := (hrows' i r).1 ⟨count, hc'.trans hcnt_st, hi, hr⟩
            obtain ⟨_, _, _, hr0'⟩ := hr0
            rw [heq_r]; exact walkRow_preserves_quiet_wf mem s_st.clock _ r0 (hwf_st i r0 hi hr0')
          · obtain ⟨r0, hr0, heq_r⟩ := (hrows' i r).1 ⟨count, hc'.trans hcnt_st, hi, hr⟩
            rw [heq_r]
            have hb_rows : ((s_st.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true ∨
                ((s_st.deferred_mask &&& DEFERRED_ROWS) = 0#u8) := by
              cases h : ((s_st.deferred_mask &&& DEFERRED_ROWS) != 0#u8)
              · right; exact bne_eq_false_iff_eq.mp h
              · left; rfl
            rcases hb_rows with ht | hf
            · rw [ht]; exact walkRow_clears_deferred r0
            · have hf_b : ((s_st.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = false := by rw [hf]; rfl
              rw [hf_b]; unfold TcpLayerTopTimersDeferred.walkRow; simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, _, _, hr0'⟩ := hr0; rw [hst_rows] at hr0'
              exact hnd_of_zero (hst_dm ▸ hf) i r0 hi hr0'
        · obtain rfl := ok_inj hs2
          refine ⟨hcnt_st, hclk_st, hst_owed, hwf_st, fun h0 i r hi hr => ?_, fun _ => rfl⟩
          rw [hst_rows] at hr
          exact hnd_of_zero (by rw [← hst_dm, h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; change (0 &&& DEFERRED_ROWS.val) = 0; simp) i r hi hr
      · rename_i hdm0
        obtain rfl := ok_inj hs2
        have h0 : s.deferred_mask = 0#u8 := by
          rw [← hst_dm]; apply UScalar.eq_of_val_eq; simpa [bne_iff_ne] using hdm0
        refine ⟨hcnt_st, hclk_st, hst_owed, hwf_st, fun _ i r hi hr => ?_, fun hne => absurd (hst_dm ▸ h0) hne⟩
        rw [hst_rows] at hr
        exact hnd_of_zero (by rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; change (0 &&& DEFERRED_ROWS.val) = 0; simp) i r hi hr
    obtain ⟨hcnt2, hclk2, how2, hwf2, hnd2_z, hnd2_nz⟩ := hs2_props
    split at hcl
    · -- `s2.owed_len > 0` ALWAYS returns `some`, contradicting `none`!
      simp only [lift, bind_ok] at hcl
      split at hcl
      · obtain ⟨⟨o3, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        cases o3 with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
          · cases (Prod.mk.inj (ok_inj hcl)).1
        | some _ => cases (Prod.mk.inj (ok_inj hcl)).1
      · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        split at hcl
        · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
        · cases (Prod.mk.inj (ok_inj hcl)).1
    · rename_i howed2_not_pos
      have howed2 : s2.owed_len = 0#usize := by
        apply UScalar.eq_of_val_eq
        have : ¬ (0#usize).val < s2.owed_len.val := howed2_not_pos
        have : (0#usize).val = 0 := rfl; omega
      obtain ⟨c2, hc2, hcl⟩ := bind_ok_inv hcl
      rw [hcnt2] at hc2; obtain rfl := ok_inj hc2
      obtain ⟨at_, hat_, hcl⟩ := bind_ok_inv hcl
      have hat_lt : 0 < count.val → at_.val < count.val := by
        intro hpos; split at hat_
        · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
        · obtain rfl := ok_inj hat_; exact hpos
      have hf0 := choose_len_loop0_facts mem laws.rows count.val s2 s' now count at_ 0#usize none
        (by simp) hcl
      have hcnt'_eq : n' = count := by rw [hf0.2.1.trans hcnt2] at hn'; exact (ok_inj hn').symm
      have hj_lt : j.val < count.val := by rw [← hcnt'_eq]; exact hj'
      have hdm'_eq : s'.deferred_mask = s2.deferred_mask := (hf0.2.2.2 rfl).2.2.1
      have hnd_row : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
          ∀ r0, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = ok (some r0) →
            (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
        by_cases hdm_r : ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
        · left; by_contra hne; exact hnotdef ⟨hdm_r, hne⟩
        · right
          have hdm_r0 : (s2.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
            rw [← hdm'_eq]; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hdm_r)
          by_cases hdm2 : s2.deferred_mask = 0#u8
          · exact fun r0 hr0 => hnd2_z hdm2 j r0 hj_lt hr0
          · have hs2_eq := hnd2_nz hdm2
            intro r0 hr0; rw [hs2_eq, hst_rows] at hr0
            rw [hs2_eq, hst_dm] at hdm_r0
            exact hnd_of_zero hdm_r0 j r0 hj_lt hr0
      have hdist_j : cycDist count.val at_.val j.val < count.val - (0#usize).val := by
        have : (0#usize).val = 0 := rfl
        have := hat_lt (by omega)
        unfold cycDist; split <;> omega
      have hres := choose_len_loop0_none_quiet mem laws.rows (runsLaw laws) count.val s2 s' now count at_ 0#usize
        (by simp) hcnt2 (fun h => hat_lt (by omega)) howed2 (by rw [how2]; exact hcap)
        (fun i r hi _ hr => hwf2 i r hi hr) hcl j row hj_lt hdist_j hrow' hnd_row
      have hmax2 : max s2.clock.val (callTime now) = max s.clock.val (callTime now) := by rw [hclk2, heff_v]; omega
      rw [hmax2] at hres
      exact hres
  · -- `s.owed_len = 0 ∧ s.deferred_mask = 0`: `choose_len_loop1`
    rename_i hfast
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hfast
    have howed0 : s.owed_len = 0#usize := by
      apply UScalar.eq_of_val_eq
      have : ¬ (0#usize).val < s.owed_len.val := hfast.1
      have : (0#usize).val = 0 := rfl; omega
    have hdm0 : s.deferred_mask = 0#u8 := by
      by_contra hne; exact hfast.2 hne
    have hdm_r0 : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
      rw [hdm0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      change (0 &&& DEFERRED_ROWS.val) = 0; simp
    obtain ⟨c2, hc2, hcl⟩ := bind_ok_inv hcl
    rw [hcnt] at hc2; obtain rfl := ok_inj hc2
    obtain ⟨at_, hat_, hcl⟩ := bind_ok_inv hcl
    have hat_lt : 0 < count.val → at_.val < count.val := by
      intro hpos; split at hat_
      · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
      · obtain rfl := ok_inj hat_; exact hpos
    have hcnt'_eq : n' = count := by
      have hf := choose_len_loop1_facts mem laws.rows count.val s s' now count at_ 0#usize none
        (by simp) hcl
      rw [hf.2.1.trans hcnt] at hn'; exact (ok_inj hn').symm
    have hj_lt : j.val < count.val := by rw [← hcnt'_eq]; exact hj'
    have hdist_j : cycDist count.val at_.val j.val < count.val - (0#usize).val := by
      have : (0#usize).val = 0 := rfl
      have := hat_lt (by omega)
      unfold cycDist; split <;> omega
    exact choose_len_loop1_none_quiet mem laws.rows (runsLaw laws) count.val s s' now count at_ 0#usize
      (by simp) hcnt (fun h => hat_lt (by omega)) howed0 hcap
      (fun i r hi _ hr => hwf_all i r hi hr) (fun i r hi _ hr => hnd_of_zero hdm_r0 i r hi hr)
      hcl j row hj_lt hdist_j hrow'

end QuietHost

/-! ## 4. Clause 4 (`progress_clause4_quiet`) and `o = none` `OnTime` / `¬ Due` -/

/-- Discharges `hquiet` of `progress_clause4_advance` completely from `prepare_none_quiet`. -/
theorem progress_clause4_quiet {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hclk_lt : (tcpHostForm config.receive_bytes key).clock l now < U64.max / 2)
    (hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, planOf mem row = ok p) :
    let r := tcpHostForm config.receive_bytes key
    r.clock l now < w.val ∧
      ∀ o'' s3, (tcpTakes mem).LayerInst.prepare s' w = ok (o'', s3) →
        o''.isSome = true ∨ rank s3 < rank s' := by
  have hmax_lt : max s.clock.val (callTime now) < seq.FAR.val := by
    unfold Machines.Rfc.clock at hclk_lt
    rw [← hRel.clock_inv.clock_eq] at hclk_lt
    rw [far_val]
    have : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
    omega
  exact progress_clause4_advance now w hRel hprep hwake hw_ne hclk_lt hplan_s'
    (fun j row p hslot hnd _ => by
      obtain ⟨how, hw, _⟩ := prepare_none_quiet mem now hRel hprep j row hslot hnd
      exact ⟨fun hhot => (by have h1 := hhot.1; rw [how] at h1; cases h1), hw hmax_lt⟩)

/-- For the `o = none` branch of `prepare_step`: `OnTime r l es (r.clock l now + 1) (r.clock l now)`
follows directly from `prepare_none_quiet` + `recoverable_of_rel_due_at_sync`. -/
theorem prepare_none_onTime {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hot0 : OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now)) :
    OnTime (tcpHostForm config.receive_bytes key) l es
      ((tcpHostForm config.receive_bytes key).clock l now + 1)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  intro hrec
  have hrec' := hot0 hrec
  obtain ⟨cs', hR', hRows', _, hDue'⟩ := hRel'.witness
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
  obtain ⟨_, _, _, hnone⟩ := choose_len_facts mem laws.rows s s' now none count hcnt
    hRel.clock_inv.clock_lt_far hcl
  obtain ⟨hclk'_le, _, hdef_clk', _, _⟩ := hnone rfl
  have hrclk : (tcpHostForm config.receive_bytes key).clock l now = max s.clock.val (callTime now) := by
    unfold Machines.Rfc.clock; rw [← hRel.clock_inv.clock_eq]; omega
  have hclk'_le_r : s'.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
    rw [hrclk]; exact hclk'_le
  have hrec_lat : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes key).latest (l ++ es)) :=
    recoverable_mono_le (by rw [← hRel'.clock_inv.clock_eq]; exact hclk'_le_r) hrec'
  apply recoverable_of_rel_due_at_sync hRel'.clock_inv hRel'.host_queue hR' hRows' hDue'
    (by omega) hrec_lat
  intro i row inc hact
  by_cases hdef : isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row
  · left
    have hdm_ne : s'.deferred_mask ≠ 0#u8 := by
      intro h0; have := hdef.1; rw [h0] at this
      have h0' : (0#u8 &&& DEFERRED_ROWS) = 0#u8 := by
        apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; change (0 &&& DEFERRED_ROWS.val) = 0; simp
      rw [h0'] at this; simp at this
    have hda_eq := (hdef_clk' hdm_ne).2
    rw [← hda_eq]
    exact hRel'.host_queue.deferred_row_logged i row hact.1 hact.2.1 hdef.2
  · right
    obtain ⟨how, _, hack⟩ := prepare_none_quiet mem now hRel hprep i row hact.1 hdef
    exact ⟨fun _ _ _ ⟨_, ho⟩ => (by rw [how] at ho; cases ho),
      fun hne => by rw [hrclk]; have := hack hne; omega⟩

/-- `¬ r.Due (l ++ es) (r.clock l now)` for `tcpHostForm` (whose `Due` is `False`). -/
theorem prepare_none_not_due {config : memory.Config} {key : Std.Array U8 32#usize}
    (l es : List (CallsEv Msg)) (now : U64) :
    ¬ (tcpHostForm config.receive_bytes key).Due (l ++ es)
      ((tcpHostForm config.receive_bytes key).clock l now) :=
  fun h => h

#print axioms plan_row_idle_record_readback
#print axioms offer_tail_idle_record
#print axioms build_some_of_plan
#print axioms prepare_none_quiet
#print axioms progress_clause4_quiet
#print axioms prepare_none_onTime
#print axioms prepare_none_not_due

end TcpLayerTopTimersQuiet
