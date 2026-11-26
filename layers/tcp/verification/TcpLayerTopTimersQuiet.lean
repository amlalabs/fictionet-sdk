import TcpLayerTopTimersBurstHost

/-!
# Phase 4 (`TcpLayerTopTimersQuiet`): post-`none` quietness, Clause 4 advance, and `o = none` `OnTime`

Proves:
1. **`build_some_of_plan`**: whenever `output.Conn.plan c = ok (.Segment pl)` on a
   well-formed row (`TxChecksumAndMtuOk c` and `c.state ≠ .SynSent → c.agreed.send_mss.val ≤ 1460`),
   `output.Conn.build c pl ≠ ok none`.
2. **`tick_quiet_timers`** + **`plan_segment_of_persist_due`** + **`offer_none_quiet`**:
   whenever `Tcp.offer mem s at_ now = ok (none, s1)` on a non-deferred well-formed row
   with `s.owed_len = 0#usize` and `0 < cap`, the updated row `row'` satisfies:
   - `row'.owes = false` (hence `¬ Hot row' p` for every `p`),
   - `max s.clock.val now.val < seq.FAR.val → max s.clock.val now.val < row'.timers.wake.val`,
   - `row'.timers.ack ≠ seq.FAR → max s.clock.val now.val < row'.timers.ack.val`.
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
    obtain ⟨a0, b0, d0, e0, ho0⟩ := fill_sack_loop0_bound 4 c.recv_cold.sack_recent opts1 opts2 cap rows
      c.recv.early.len used1 used2 out out1 0#usize c.recv_cold.sack_recent_len (by simp) h1_p.2.2.2.2 hloop0
    obtain ⟨⟨opts3, out2⟩, hloop1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨a1, b1, d1, e1, ho1⟩ := fill_sack_loop1_bound c.recv.early.len.val opts2 opts3 cap rows
      c.recv.early.len used2 out1 out2 0#usize (by simp) ho0 hloop1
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
    cap.val ≤ (match c.agreed.stamps with | .On => 3 | .Off => 4) := by
  unfold output.Conn.sack_blocks_cap at h
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  split at h
  · obtain rfl := ok_inj h; cases c.agreed.stamps <;> simp
  · obtain ⟨st, hst, h⟩ := bind_ok_inv h
    have hst_e : st = (match c.agreed.stamps with | .On => true | .Off => false) := by
      cases hs : c.agreed.stamps <;> rw [hs] at hst <;> exact (ok_inj hst).symm
    obtain ⟨mb, hmb, h⟩ := bind_ok_inv h
    have hmb_v : mb.val = (match c.agreed.stamps with | .On => 3 | .Off => 4) := by
      rw [hst_e] at hmb
      cases hs : c.agreed.stamps <;> rw [hs] at hmb <;> simp at hmb <;> subst hmb <;> rfl
    obtain ⟨raw, hraw, h⟩ := bind_ok_inv h
    have hraw_le : raw.val ≤ mb.val := by
      split at hraw
      · rename_i hlt; obtain rfl := ok_inj hraw; exact Nat.le_of_lt hlt
      · obtain rfl := ok_inj hraw; exact le_refl _
    split at h
    · obtain rfl := ok_inj h; cases c.agreed.stamps <;> simp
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
          rw [h64]; exact Nat.mod_eq_of_lt (by cases hs : c.agreed.stamps <;> rw [hs] at hmb_v <;> dsimp only at hmb_v <;> omega)
        have hfle : fit.val ≤ raw.val := by
          have : ¬ (UScalar.cast UScalarTy.U64 raw).val < fit.val := hge
          rw [hraw64] at this; omega
        have hfv : (UScalar.cast UScalarTy.Usize fit).val = fit.val := by
          rw [UScalar.cast_val_eq]
          have hmin : 4 < 2 ^ UScalarTy.Usize.numBits := by
            rcases System.Platform.numBits_eq with h | h <;>
              (simp only [UScalarTy.numBits, h]; decide)
          exact Nat.mod_eq_of_lt (by cases hs : c.agreed.stamps <;> rw [hs] at hmb_v <;> dsimp only at hmb_v <;> omega)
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
  have hs_eq : s = c.agreed.stamps ∧
      st_on = (match c.agreed.stamps with | .On => true | .Off => false) := by
    cases hs : c.agreed.stamps <;> rw [hs] at hst <;>
      exact ⟨(Prod.mk.inj (ok_inj hst)).1.symm, (Prod.mk.inj (ok_inj hst)).2.symm⟩
  obtain ⟨rfl, hst_on⟩ := hs_eq
  simp only [lift, bind_ok] at h
  obtain ⟨opts1, hopts1, h⟩ := bind_ok_inv h
  have hopts1_p : opts1.mss = none ∧ opts1.window_scale = none ∧
      opts1.sack_permitted = fictionet_proto_tcp.segment.Permitted.No ∧
      opts1.sack_len = 0#u8 ∧
      (flags &&& arrive.SYN = 0#u8 → opts1.timestamps.isSome = (match c.agreed.stamps with | .On => true | .Off => false)) := by
    split at hopts1
    · rename_i hcond
      obtain ⟨_, _, hopts1⟩ := bind_ok_inv hopts1
      obtain ⟨_, _, hopts1⟩ := bind_ok_inv hopts1
      obtain rfl := ok_inj hopts1
      refine ⟨hopts0_p.1, hopts0_p.2.1, hopts0_p.2.2.2.1, hopts0_p.2.2.2.2, fun hns => ?_⟩
      rw [hst_on] at hcond
      simp only [hns, bne_self_eq_false, Bool.false_and, Bool.or_false] at hcond
      cases hs : c.agreed.stamps <;> rw [hs] at hcond <;> simp at hcond ⊢
    · rename_i hcond
      obtain rfl := ok_inj hopts1
      refine ⟨hopts0_p.1, hopts0_p.2.1, hopts0_p.2.2.2.1, hopts0_p.2.2.2.2, fun hns => ?_⟩
      rw [hopts0_p.2.2.1]
      rw [hst_on] at hcond
      simp only [hns, bne_self_eq_false, Bool.false_and, Bool.or_false] at hcond
      cases hs : c.agreed.stamps <;> rw [hs] at hcond <;> simp at hcond ⊢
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
      have hcap_4 : cap.val ≤ 4 := by cases hs : c.agreed.stamps <;> rw [hs] at hcap_b <;> dsimp only at hcap_b <;> omega
      split at h
      · obtain ⟨a, b, d, e, hsl⟩ := fill_sack_bound iR iM eR eM _ opts1 opts cap hcap_4 hopts1_p.2.2.2.1 h
        have hob := optBytesR_len_bound opts
        rw [a, hopts1_p.1, b, hopts1_p.2.1, e, hopts1_p.2.2.1, d] at hob
        refine ⟨le_trans hsl hcap_4, ?_⟩
        cases hs : c.agreed.stamps <;> rw [hs] at hcap_b hts_e <;> dsimp only at hcap_b hts_e <;>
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
    m.val ≤ c.agreed.send_mss.val := by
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
    m.val ≤ c.agreed.send_mss.val := by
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
    (hmss : HasFourTuple c.state → c.state ≠ .SynSent → c.state ≠ .TimeWait → c.agreed.send_mss.val ≤ 1460)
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
          if fits > 0#u64 then ok (output.Planned.Segment { seq := c1.send.next, text := fits, flags := i1 })
          else ok (output.Planned.Segment { seq := c1.send.next, text := 1#u64, flags := i1 })
        else do
          let b1 ← match c1.keep_alive_owed with | .No => ok false | .Owed => ok true
          if b1 && (c1.send.max = c1.send.una) then do
            let i ← c1.send.next - 1#u64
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
      c1.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_ecn_hold iR iM eR eM c1 unsent = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    unfold output.Conn.plan_ecn_hold at h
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
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          exact htail_cold c1 unsent m ts_room _ (by omega) h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [lift, bind_ok] at h; obtain rfl := output.Planned.Segment.inj (ok_inj h)
        have h0u : (0#u64).val = 0 := rfl; dsimp only; omega
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        exact htail_cold c1 unsent m ts_room _ (by omega) h
  have hnew_cold : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new_cold iR iM eR eM c1 unsent = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    unfold output.Conn.plan_new_cold at h
    split at h
    · exact hecn_hold c1 unsent hm h
    · obtain ⟨m, hm_ok, h⟩ := bind_ok_inv h
      have hm_le := data_mss_cold_le iR iM eR eM c1 m hm_ok
      obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨r, in_fast⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        exact htail_cold { c1 with congestion := { c1.congestion with recovery := r } } unsent m ts_room _ (by omega) h
      · obtain ⟨⟨s, r1, txt⟩, htxt, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have htxt_le : txt.val ≤ m.val := by
          split at htxt
          · obtain ⟨i, hi, htxt⟩ := bind_ok_inv htxt
            obtain ⟨raw, hraw, htxt⟩ := bind_ok_inv htxt
            obtain ⟨⟨r2, b⟩, _, htxt⟩ := bind_ok_inv htxt; simp only [uncurry_apply_pair] at htxt
            obtain ⟨⟨s1, i1⟩, hi1, htxt⟩ := bind_ok_inv htxt; simp only [uncurry_apply_pair] at htxt
            have h1 := sendable_unsent_le_mss iR iM eR eM _ unsent m i hi
            have h2 := min64_val hraw
            have h3 : i1.val ≤ raw.val := by
              split at hi1
              · obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                simp only [lift, bind_ok] at hi1
                obtain ⟨_, _, hi1⟩ := bind_ok_inv hi1
                obtain ⟨t1, ht1, hi1⟩ := bind_ok_inv hi1
                have := min64_val ht1
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hi1)
                omega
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
          exact htail_cold { c1 with send := s, congestion := { c1.congestion with recovery := r, repair := r1 } }
            unsent m ts_room _ (by omega) h
  have hnew_fast : ∀ (c1 : conn.Conn B E) (unsent : U64),
      c1.agreed.send_mss.val ≤ 1460 →
      (do
        let (a, text) ←
          if unsent > 0#u64 then do
            let text1 ← output.Conn.sendable_unsent iR iM eR eM c1 unsent c1.agreed.send_mss
            ok (c1.agreed, text1)
          else ok (c1.agreed, 0#u64)
        let fin ← output.Conn.fin_goes iR iM eR eM { c1 with agreed := a } text unsent
        if (text > 0#u64) || fin then do
          let flags ← if text > 0#u64 then ok (arrive.ACK ||| arrive.PSH) else ok arrive.ACK
          if fin then do
            let flags1 ← lift (flags ||| arrive.FIN)
            ok (output.Planned.Segment { seq := c1.send.next, text, flags := flags1 })
          else ok (output.Planned.Segment { seq := c1.send.next, text, flags })
        else do
          let b ← seq.reached c1.timers.persist c1.now
          if (b && (unsent > 0#u64)) && (a.send_mss > 0#u64) then do
            let fits ← output.Conn.fits iR iM eR eM { c1 with agreed := a } unsent a.send_mss
            let i1 ← lift (arrive.ACK ||| arrive.PSH)
            if fits > 0#u64 then ok (output.Planned.Segment { seq := c1.send.next, text := fits, flags := i1 })
            else ok (output.Planned.Segment { seq := c1.send.next, text := 1#u64, flags := i1 })
          else do
            let b1 ← match c1.keep_alive_owed with | .No => ok false | .Owed => ok true
            if b1 && (c1.send.max = c1.send.una) then do
              let i1 ← c1.send.next - 1#u64
              ok (output.Planned.Segment { seq := i1, text := 0#u64, flags := arrive.ACK })
            else do
              let o ← output.Conn.plan_ack iR iM eR eM { c1 with agreed := a }
              match o with
              | none => if unsent > 0#u64 then ok output.Planned.Held else ok output.Planned.Nothing
              | some p => ok (output.Planned.Segment p)) = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 unsent hm h
    obtain ⟨⟨a, txt⟩, hat, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hat_p : a = c1.agreed ∧ txt.val ≤ c1.agreed.send_mss.val := by
      split at hat
      · obtain ⟨t1, ht1, hat⟩ := bind_ok_inv hat
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat)
        exact ⟨rfl, sendable_unsent_le_mss iR iM eR eM c1 unsent c1.agreed.send_mss t1 ht1⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hat); exact ⟨rfl, Nat.zero_le _⟩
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
        have hf_le := fits_le_mss iR iM eR eM { c1 with agreed := a } unsent a.send_mss f hf_ok
        rw [hat_p.1] at hf_le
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
  have hnew : ∀ (c1 : conn.Conn B E), c1.agreed.send_mss.val ≤ 1460 →
      output.Conn.plan_new iR iM eR eM c1 = ok (output.Planned.Segment pl) →
      pl.text.val ≤ 1460 := by
    intro c1 hm h
    unfold output.Conn.plan_new at h
    obtain ⟨unsent, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hf_eq : f = c1.send.fin := by
        cases h1 : c1.send.fin <;> rw [h1] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
      obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have howed_eq : owed = c1.keep_alive_owed := by
        cases h1 : c1.keep_alive_owed <;> rw [h1] at hob <;> exact (Prod.mk.inj (ok_inj hob)).1.symm
      subst hf_eq; subst howed_eq
      split at h
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        rw [plan_ack_text_zero iR iM eR eM _ pl (hseg o h ▸ ho)]; exact Nat.zero_le _
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · exact hnew_cold _ unsent hm h
        · exact hnew_fast c1 unsent hm h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · exact hnew_cold c1 unsent hm h
      · exact hnew_fast c1 unsent hm h
  have hopen : HasFourTuple c.state → c.state ≠ .SynSent → c.state ≠ .TimeWait →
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
      · exact hnew _ hm h
      · unfold output.Conn.plan_owed at h
        obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => exact hnew _ hm h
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
  cases hst : c.state <;> rw [hst] at hp <;> dsimp only at hp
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
  have hml_ge : 65515 ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf c_now.ends.network) := by
    cases c_now.ends.network <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hfull : ∀ {c1 : conn.Conn B E} (win : U16),
      output.Conn.full_header_len iR iM eR eM c1 pl win (UScalar.cast UScalarTy.Usize pl.text) = ok none →
      c1.ends.network = c_now.ends.network → False := by
    intro c1 win hf hnet
    unfold output.Conn.full_header_len at hf
    obtain ⟨outg, houtg, hf⟩ := bind_ok_inv hf
    obtain ⟨hsl, hob⟩ := outgoing_options_bound iR iM eR eM c1 pl win outg houtg
    obtain ⟨r_hl, hr_hl, hsp⟩ := ok_of_spec
      (TcpSegmentRfc.header_len_spec c1.ends.network outg 0#usize (UScalar.cast UScalarTy.Usize pl.text))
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
    (hmss : HasFourTuple c.state → c.state ≠ .SynSent → c.state ≠ .TimeWait → c.agreed.send_mss.val ≤ 1460)
    (hp : output.Conn.plan iR iM eR eM c = ok (output.Planned.Segment pl)) :
    output.Conn.build iR iM eR eM c_now pl ≠ ok none :=
  build_some_of_text_le iR iM eR eM c_now pl (plan_text_le_1460 iR iM eR eM c pl hmss hp)

/-! ## 2. `QuietRowWf`, `tick_quiet_timers`, and `offer_none_quiet` -/

/-- Exact idle-deadline invariant matching `NotBeforeInv.idle_deadlines_exact`. -/
def IdleExact {B E : Type} (row : conn.Conn B E) : Prop :=
  row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
  (row.idle = conn.Idle.Off →
    row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR ∧ row.keep_alive_owed = conn.KeepAlive.No) ∧
  (row.idle = conn.Idle.On →
    row.keep_alive_at.val = kaDeadline row ∧ row.user_timeout_at.val = utDeadline row)

/-- Per-row well-formedness for quietness after `Tcp.offer` returns `none`. -/
structure QuietRowWf {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (clk : U64) (row : conn.Conn Bf Rn) : Prop where
  burst : BurstRowWf lwE clk row
  live_no_reset : row.state ≠ .Closed → row.reset = conn.Reset.None
  tw_only : row.state ≠ .TimeWait → row.timers.time_wait = seq.FAR ∧ row.reopen.tw_at_far = false
  wake_eq : row.timers.wake.val =
    min row.timers.retransmit.val
      (min row.timers.ack.val
        (min row.timers.time_wait.val
          (min row.timers.persist.val row.timers.idle.val)))
  idle_exact : IdleExact row
  send_mss_le : HasFourTuple row.state → row.state ≠ .SynSent → row.agreed.send_mss.val ≤ 1460
  tw_buf_zero : row.state = .TimeWait → row.send.buffer.len = 0#usize

private theorem kaDeadline_eq_keepAliveDeadline' {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    kaDeadline row = keepAliveDeadline row := by
  unfold kaDeadline keepAliveDeadline
  cases row.state <;> cases row.keep_alive_owed <;>
    by_cases hms : row.keep_alive_ms = seq.FAR <;>
    by_cases hmx : row.send.max = row.send.una <;>
    simp [hms, hmx]

private theorem utDeadline_eq_userTimeoutDeadline' {Bf Rn : Type} (row : conn.Conn Bf Rn)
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

private theorem prefixesAux_append {α : Type} (acc l1 l2 : List α) :
    TcpProtoSpec.prefixesAux acc (l1 ++ l2) =
      TcpProtoSpec.prefixesAux acc l1 ++ TcpProtoSpec.prefixesAux (acc ++ l1) l2 := by
  induction l1 generalizing acc with
  | nil => simp [TcpProtoSpec.prefixesAux]
  | cons a rest ih =>
    simp only [List.cons_append, TcpProtoSpec.prefixesAux]
    rw [ih (acc ++ [a]), List.append_assoc, List.singleton_append]

private theorem mem_prefixes_append_cons {α : Type} (pre : List α) (e : α) (suf : List α) :
    (pre, e) ∈ TcpProtoSpec.prefixes (pre ++ e :: suf) := by
  unfold TcpProtoSpec.prefixes
  rw [prefixesAux_append]
  simp [TcpProtoSpec.prefixesAux]

/-- Helper: in any `EndpointTraceUntimed` trace, once `ourFinSeq (proj tr) = some fs`,
every written octet has already been sent (`written tr ≤ sentNew a tr`). -/
private theorem written_le_sentNew_of_ourFinSeq {a : TcpProtoSpec.Agreed}
    {tr : List (TcpProtoSpec.Entry Msg)} {fs : UInt32}
    (hshape : TcpProtoSpec.ShapeOk tr)
    (hsac : TcpProtoSpec.SendAfterCloseOk tr)
    (hfac : TcpProtoSpec.FinAfterCloseOk a tr)
    (hfin : TcpProtoSpec.ourFinSeq (TcpProtoSpec.proj tr) = some fs) :
    TcpProtoSpec.written tr ≤ TcpProtoSpec.sentNew a tr := by
  have hex : ∃ pre x n suf, tr = pre ++ [.sent x n] ++ suf ∧
      x.seg.header.flags.fin = true ∧ x.seg.header.flags.rst = false := by
    unfold TcpProtoSpec.ourFinSeq at hfin
    rw [Option.map_eq_some_iff] at hfin
    obtain ⟨tx, hfind, _⟩ := hfin
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
    have hmem_tr : ∃ n, TcpProtoSpec.Entry.sent tx n ∈ tr := by
      clear hfind hsac hfac
      induction tr with
      | nil => simp [TcpProtoSpec.proj, TcpProtoSpec.txs] at hmem
      | cons e rest ih =>
        have hshape_rest : TcpProtoSpec.ShapeOk rest := fun e' he' => hshape e' (List.mem_cons_of_mem _ he')
        cases e with
        | sent x n =>
          simp only [TcpProtoSpec.proj, TcpProtoSpec.txs, TcpProtoSpec.Entry.event?,
            List.filterMap_cons, TcpProtoSpec.Event.tx?] at hmem
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact ⟨n, List.mem_cons_self⟩
          · obtain ⟨n', hn'⟩ := ih hshape_rest hm; exact ⟨n', List.mem_cons_of_mem _ hn'⟩
        | wire w =>
          cases w with
          | sent s => exact False.elim (hshape (.wire (.sent s)) List.mem_cons_self)
          | _ =>
            simp only [TcpProtoSpec.proj, TcpProtoSpec.txs, TcpProtoSpec.Entry.event?,
              List.filterMap_cons, TcpProtoSpec.Event.tx?] at hmem
            change tx ∈ TcpProtoSpec.txs (TcpProtoSpec.proj rest) at hmem
            obtain ⟨n', hn'⟩ := ih hshape_rest hmem; exact ⟨n', List.mem_cons_of_mem _ hn'⟩
        | received _ _ =>
          simp only [TcpProtoSpec.proj, TcpProtoSpec.txs, TcpProtoSpec.Entry.event?,
            List.filterMap_cons, TcpProtoSpec.Event.tx?] at hmem
          change tx ∈ TcpProtoSpec.txs (TcpProtoSpec.proj rest) at hmem
          obtain ⟨n', hn'⟩ := ih hshape_rest hmem; exact ⟨n', List.mem_cons_of_mem _ hn'⟩
        | user t c =>
          cases c <;> (
            simp only [TcpProtoSpec.proj, TcpProtoSpec.txs, TcpProtoSpec.Entry.event?,
              List.filterMap_cons, TcpProtoSpec.Event.tx?] at hmem
            change tx ∈ TcpProtoSpec.txs (TcpProtoSpec.proj rest) at hmem
            obtain ⟨n', hn'⟩ := ih hshape_rest hmem; exact ⟨n', List.mem_cons_of_mem _ hn'⟩)
        | _ =>
          simp only [TcpProtoSpec.proj, TcpProtoSpec.txs, TcpProtoSpec.Entry.event?,
            List.filterMap_cons, TcpProtoSpec.Event.tx?] at hmem
          change tx ∈ TcpProtoSpec.txs (TcpProtoSpec.proj rest) at hmem
          obtain ⟨n', hn'⟩ := ih hshape_rest hmem; exact ⟨n', List.mem_cons_of_mem _ hn'⟩
    obtain ⟨n, hmem_e⟩ := hmem_tr
    obtain ⟨pre, suf, htr⟩ := List.append_of_mem hmem_e
    exact ⟨pre, tx, n, suf, by simpa [List.append_assoc] using htr, hpred.1, hpred.2⟩
  obtain ⟨pre, x, n, suf, rfl, hfin_f, hrst_f⟩ := hex
  have hpe_mem : (pre, TcpProtoSpec.Entry.sent x n) ∈ TcpProtoSpec.prefixes (pre ++ [.sent x n] ++ suf) := by
    have : pre ++ [.sent x n] ++ suf = pre ++ TcpProtoSpec.Entry.sent x n :: suf := by simp [List.append_assoc]
    rw [this]; exact mem_prefixes_append_cons pre (.sent x n) suf
  have hfac_x := hfac (pre, .sent x n) hpe_mem hfin_f hrst_f
  dsimp only at hfac_x
  have hcl_pre : pre.any TcpProtoSpec.Entry.closeCall = true := hfac_x.1
  have hwr_pre : TcpProtoSpec.sentNew a pre + TcpProtoSpec.newOctets a (TcpProtoSpec.proj pre) x.seg =
      TcpProtoSpec.written pre := hfac_x.2
  have hsent_eq : TcpProtoSpec.sentNew a (pre ++ [.sent x n]) =
      TcpProtoSpec.sentNew a pre + TcpProtoSpec.newOctets a (TcpProtoSpec.proj pre) x.seg := by
    unfold TcpProtoSpec.sentNew TcpProtoSpec.prefixes
    rw [prefixesAux_append]
    simp [TcpProtoSpec.prefixesAux]
  have hno_send_suf : ∀ e ∈ suf, ∀ t d p u, e ≠ TcpProtoSpec.Entry.user t (.send d p u) := by
    intro e he t d p u heq; subst heq
    obtain ⟨s1, s2, hsuf⟩ := List.append_of_mem he
    have hpe2 : (pre ++ [.sent x n] ++ s1, TcpProtoSpec.Entry.user t (.send d p u)) ∈
        TcpProtoSpec.prefixes (pre ++ [.sent x n] ++ suf) := by
      rw [hsuf]
      have : pre ++ [.sent x n] ++ (s1 ++ TcpProtoSpec.Entry.user t (.send d p u) :: s2) =
          (pre ++ [.sent x n] ++ s1) ++ TcpProtoSpec.Entry.user t (.send d p u) :: s2 := by
        simp [List.append_assoc]
      rw [this]; exact mem_prefixes_append_cons _ _ _
    have hfalse := hsac _ hpe2
    dsimp only at hfalse
    simp [List.any_append, hcl_pre] at hfalse
  have hwr_suf : TcpProtoSpec.written (pre ++ [.sent x n] ++ suf) = TcpProtoSpec.written pre := by
    have hss_app : ∀ l1 l2 : List (TcpProtoSpec.Entry Msg),
        TcpProtoSpec.sendStream (l1 ++ l2) = TcpProtoSpec.sendStream l1 ++ TcpProtoSpec.sendStream l2 := by
      intro l1 l2; unfold TcpProtoSpec.sendStream; rw [List.filterMap_append, List.flatten_append]
    have hmid : TcpProtoSpec.sendStream ([TcpProtoSpec.Entry.sent x n] : List (TcpProtoSpec.Entry Msg)) = [] := rfl
    have hsuf_nil : TcpProtoSpec.sendStream suf = [] := by
      unfold TcpProtoSpec.sendStream
      rw [List.flatten_eq_nil_iff]
      intro bs hbs
      rw [List.mem_filterMap] at hbs
      obtain ⟨e, he, hbe⟩ := hbs
      cases e with
      | user t c =>
        cases c with
        | send d p u => exact False.elim (hno_send_suf _ he t d p u rfl)
        | _ => simp at hbe
      | _ => simp at hbe
    unfold TcpProtoSpec.written
    rw [hss_app, hss_app, hmid, hsuf_nil, List.append_nil, List.append_nil]
  have hsn_mono : TcpProtoSpec.sentNew a (pre ++ [.sent x n]) ≤
      TcpProtoSpec.sentNew a (pre ++ [.sent x n] ++ suf) := by
    unfold TcpProtoSpec.sentNew TcpProtoSpec.prefixes
    have hp := prefixesAux_append [] (pre ++ [.sent x n]) suf
    rw [hp, List.map_append, List.sum_append]
    omega
  omega

private theorem timeWait_buf_zero_of_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (htw : row.state = .TimeWait) :
    row.send.buffer.len = 0#usize := by
  obtain ⟨cs, hR, hRows, _, _⟩ := hRel.witness
  have hwf := hRows.slot_wf i row hslot
  have hft : HasFourTuple row.state := by rw [htw]; trivial
  have hf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, h_iu, h_un, h_nm, _, h_mud, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hfin_wf_all, _, _, inc, hlast, hmatch, _⟩ := hf
  have hfa : TcpProtoSpec.ourFinAcked inc.agreed inc.proto = true := by
    have := (hmatch.state_sync hft).2.2.2; rw [htw] at this; exact this
  unfold TcpProtoSpec.ourFinAcked at hfa
  cases hfs : TcpProtoSpec.ourFinSeq inc.proto with
  | none => rw [hfs] at hfa; cases hfa
  | some fs =>
    rw [hfs] at hfa
    have hfin_sent : ∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧ UInt32.ofNat at'.val = fs := by
      cases hsf : row.send.fin with
      | None =>
        have := (hmatch.fin_sent_iff hft).2 (Or.inl hsf); rw [hfs] at this; cases this
      | Queued =>
        have := (hmatch.fin_sent_iff hft).2 (Or.inr hsf); rw [hfs] at this; cases this
      | Sent at' =>
        have := (hmatch.fin_sent_iff hft).1 at' hsf; rw [hfs] at this
        exact ⟨at', rfl, (Option.some.inj this).symm⟩
    obtain ⟨at', hfin_eq, hfs_eq⟩ := hfin_sent
    have hfin_wf := hfin_wf_all at' hfin_eq
    by_cases hlt : at'.val < row.send.una.val
    · exact UScalar.eq_of_val_eq (hfin_wf.2 hlt)
    · exfalso
      have hle : row.send.una.val ≤ at'.val := Nat.le_of_not_lt hlt
      have hat_eq : at'.val = textStart row + row.send.buffer.len.val := hfin_wf.1 hle
      have hinc_mem := List.mem_of_getLast? hlast
      obtain ⟨_, _, _, het⟩ := (hR.1 (slotRecordId i row) hmatch.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
      rcases het with ⟨hshape, _, _, _, hvalid, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsac, hfac, _⟩
      have hproj_eq : TcpProtoSpec.proj (entries inc.log) = inc.proto := rfl
      have hwr_le := written_le_sentNew_of_ourFinSeq hshape hsac hfac (hproj_eq.symm ▸ hfs)
      have hwr_eq := hmatch.written_eq hft
      have hts_le_max : textStart row + row.send.buffer.len.val ≤ max row.send.max.val (textStart row) := by omega
      have hiss_lt_max : row.send.iss.val < row.send.max.val := by
        by_contra hge
        have hmx_eq : row.send.max.val = row.send.iss.val := by omega
        have hno_syns := hmatch.unsent_syn_no_syns hft hmx_eq
        have hsyn_nil : ∀ t ∈ TcpProtoSpec.txs inc.proto, t.seg.isSyn = false := by
          intro t ht; by_contra hsyn
          have hne : TcpProtoSpec.ourSyns inc.proto ≠ [] := by
            unfold TcpProtoSpec.ourSyns
            intro hnil
            have hmem : t.seg ∈ ((TcpProtoSpec.txs inc.proto).map (·.seg)).filter (·.isSyn) := by
              rw [List.mem_filter]
              exact ⟨List.mem_map.mpr ⟨t, ht, rfl⟩, Bool.eq_true_of_not_eq_false hsyn⟩
            rw [hnil] at hmem; cases hmem
          exact hne hno_syns
        have hwp_app : ∀ (acc l1 l2 : List TcpProtoSpec.Event),
            TcpProtoSpec.withPrefixAux acc (l1 ++ l2) =
              TcpProtoSpec.withPrefixAux acc l1 ++ TcpProtoSpec.withPrefixAux (acc ++ l1) l2 := by
          intro acc l1 l2
          induction l1 generalizing acc with
          | nil => simp [TcpProtoSpec.withPrefixAux]
          | cons a rest ih' =>
            simp only [List.cons_append, TcpProtoSpec.withPrefixAux]
            rw [ih' (acc ++ [a]), List.append_assoc, List.singleton_append]
        have hsnd_init : ∀ (p : List TcpProtoSpec.Event),
            (∀ t ∈ TcpProtoSpec.txs p, t.seg.isSyn = false) →
            TcpProtoSpec.sndState inc.agreed p = TcpProtoSpec.SndState.init := by
          intro p
          induction p using List.reverseRecOn with
          | nil => intro _; rfl
          | append_singleton l e ih =>
            intro hs
            have hsnoc : TcpProtoSpec.sndState inc.agreed (l ++ [e]) =
                TcpProtoSpec.sndStep inc.agreed (TcpProtoSpec.sndState inc.agreed l) (l, e) := by
              unfold TcpProtoSpec.sndState TcpProtoSpec.withPrefix
              rw [hwp_app [] l [e], List.foldl_append]
              simp [TcpProtoSpec.withPrefixAux]
            rw [hsnoc]
            have ih' : TcpProtoSpec.sndState inc.agreed l = TcpProtoSpec.SndState.init :=
              ih (fun t ht => hs t (by
                unfold TcpProtoSpec.txs at ht ⊢; rw [List.filterMap_append]; exact List.mem_append_left _ ht))
            rw [ih']
            cases e with
            | sent tx =>
              have hnf : tx.seg.isSyn = false := hs tx (by
                unfold TcpProtoSpec.txs; rw [List.filterMap_append]; simp [TcpProtoSpec.Event.tx?])
              unfold TcpProtoSpec.sndStep; dsimp only
              split
              · rfl
              · simp [TcpProtoSpec.SndState.init, hnf]
            | received rx => unfold TcpProtoSpec.sndStep; simp [TcpProtoSpec.SndState.init]
            | _ => unfold TcpProtoSpec.sndStep; rfl
        have hsnd_full : TcpProtoSpec.sndState inc.agreed inc.proto = TcpProtoSpec.SndState.init :=
          hsnd_init inc.proto hsyn_nil
        -- Find the first FIN segment in `inc.proto`: `SendSequenceOk` forces `le32 0 fs = true`,
        -- contradicting `hfa : lt32 fs 0 = true`!
        have hfirst_fin : ∃ p tx suf, inc.proto = p ++ [.sent tx] ++ suf ∧
            TcpProtoSpec.ourFinSeq p = none ∧
            tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false ∧
            TcpProtoSpec.finSeqOf tx.seg = fs := by
          have haux : ∀ (l : List TcpProtoSpec.Event),
              TcpProtoSpec.ourFinSeq l = some fs →
              ∃ p tx suf, l = p ++ [.sent tx] ++ suf ∧
                TcpProtoSpec.ourFinSeq p = none ∧
                tx.seg.header.flags.fin = true ∧ tx.seg.header.flags.rst = false ∧
                TcpProtoSpec.finSeqOf tx.seg = fs := by
            intro l
            induction l with
            | nil => intro h; unfold TcpProtoSpec.ourFinSeq TcpProtoSpec.txs at h; cases h
            | cons e rest ih =>
              intro h
              cases e with
              | sent tx =>
                unfold TcpProtoSpec.ourFinSeq TcpProtoSpec.txs at h
                simp only [List.filterMap_cons, TcpProtoSpec.Event.tx?, List.find?_cons] at h
                by_cases hfr : (tx.seg.header.flags.fin && !tx.seg.header.flags.rst) = true
                · simp only [hfr, ↓reduceIte, Option.map_some] at h
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfr
                  exact ⟨[], tx, rest, rfl, rfl, hfr.1, hfr.2, Option.some.inj h⟩
                · have hfr' : (tx.seg.header.flags.fin && !tx.seg.header.flags.rst) = false :=
                    Bool.eq_false_iff.mpr hfr
                  simp only [hfr', Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨p, tx', suf, hrest, hnone, h1, h2, h3⟩ := ih h
                  refine ⟨.sent tx :: p, tx', suf, by rw [hrest]; rfl, ?_, h1, h2, h3⟩
                  unfold TcpProtoSpec.ourFinSeq TcpProtoSpec.txs at hnone ⊢
                  simp only [List.filterMap_cons, TcpProtoSpec.Event.tx?, List.find?_cons, hfr',
                    Bool.false_eq_true, ↓reduceIte]
                  exact hnone
              | _ =>
                unfold TcpProtoSpec.ourFinSeq TcpProtoSpec.txs at h
                simp only [List.filterMap_cons, TcpProtoSpec.Event.tx?] at h
                obtain ⟨p, tx', suf, hrest, hnone, h1, h2, h3⟩ := ih h
                refine ⟨_ :: p, tx', suf, by rw [hrest]; rfl, ?_, h1, h2, h3⟩
                unfold TcpProtoSpec.ourFinSeq TcpProtoSpec.txs at hnone ⊢
                simp only [List.filterMap_cons, TcpProtoSpec.Event.tx?]
                exact hnone
          exact haux inc.proto hfs
        obtain ⟨p, tx, suf, hproto_eq, hp_none, hfin_t, hrst_f, hfs_tx⟩ := hfirst_fin
        have hpe_mem : (p, TcpProtoSpec.Event.sent tx) ∈ TcpProtoSpec.withPrefix inc.proto := by
          rw [hproto_eq]
          unfold TcpProtoSpec.withPrefix
          have : p ++ [TcpProtoSpec.Event.sent tx] ++ suf = p ++ TcpProtoSpec.Event.sent tx :: suf := by
            simp [List.append_assoc]
          rw [this, hwp_app]
          simp [TcpProtoSpec.withPrefixAux]
        have hev_ok := hvalid.2.2.2.2.2.2.2.2.2.2 (p, .sent tx) (hproj_eq.symm ▸ hpe_mem)
        have hseq_ok : TcpProtoSpec.SendSequenceOk inc.agreed p tx.seg := hev_ok.2.2.2.2.2.2.2.1.1
        have hsnd_p : TcpProtoSpec.sndState inc.agreed p = TcpProtoSpec.SndState.init :=
          hsnd_init p (fun t ht => hsyn_nil t (by
            rw [hproto_eq]; unfold TcpProtoSpec.txs at ht ⊢
            rw [List.filterMap_append, List.filterMap_append]
            exact List.mem_append_left _ (List.mem_append_left _ ht)))
        unfold TcpProtoSpec.SendSequenceOk at hseq_ok
        rw [hsnd_p] at hseq_ok
        have hka_f : TcpProtoSpec.keepAliveForm TcpProtoSpec.SndState.init tx.seg = false := by
          unfold TcpProtoSpec.keepAliveForm TcpProtoSpec.SndState.init; rfl
        rw [hka_f] at hseq_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hseq_ok
        have hle_fs : TcpProtoSpec.le32 0 fs = true := by
          have hfin_seq := (hseq_ok hrst_f).2.2 hfin_t
          rw [hp_none, hfs_tx] at hfin_seq
          simpa [TcpProtoSpec.SndState.init] using hfin_seq
        have hlt_fs : TcpProtoSpec.lt32 fs 0 = true := by
          rw [hsnd_full] at hfa
          simpa [TcpProtoSpec.SndState.init] using hfa
        unfold TcpProtoSpec.le32 TcpProtoSpec.lt32 SerialArithmetic.classify
          SerialArithmetic.tcpBits SerialArithmetic.Valid SerialArithmetic.half at hle_fs hlt_fs
        have hhalf : SerialArithmetic.modulus 32 / 2 = 2147483648 := by decide
        have hmod : SerialArithmetic.modulus 32 = 4294967296 := by decide
        have hfs_lt : fs.toNat < 4294967296 := fs.toBitVec.isLt
        have h0_toNat : (0 : UInt32).toNat = 0 := rfl
        simp only [hhalf, hmod, h0_toNat, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hle_fs hlt_fs
        rcases hle_fs with h0 | hlt0
        · rw [← h0, h0_toNat] at hlt_fs; simp at hlt_fs
        · split at hlt0
          · split at hlt0
            · cases hlt0
            · split at hlt0
              · split at hlt_fs
                · split at hlt_fs
                  · cases hlt_fs
                  · split at hlt_fs
                    · omega
                    · split at hlt_fs <;> cases hlt_fs
                · cases hlt_fs
              · split at hlt0 <;> cases hlt0
          · cases hlt0
      have huna_eq := (hmatch.snd_sync hft hiss_lt_max).2.1
      have hmax_una_diff := h_mud
      have hts_le_max' : textStart row ≤ row.send.max.val := by
        unfold textStart; omega
      have hat_le_max : at'.val ≤ row.send.max.val := by omega
      have hdiff : at'.val - row.send.una.val ≤ 1073741826 := by omega
      rw [huna_eq, ← hfs_eq] at hfa
      unfold TcpProtoSpec.lt32 SerialArithmetic.classify SerialArithmetic.tcpBits
        SerialArithmetic.Valid SerialArithmetic.half at hfa
      simp only [UInt32.toNat_ofNat', decide_eq_true_eq] at hfa
      have hsum : at'.val = row.send.una.val + (at'.val - row.send.una.val) := by omega
      split at hfa
      · split at hfa
        · cases hfa
        · split at hfa
          · rename_i _ _ hcond
            have hhalf : SerialArithmetic.modulus 32 / 2 = 2147483648 := by decide
            rw [hhalf] at hcond
            omega
          · split at hfa <;> cases hfa
      · cases hfa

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
  have hiss_una : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val := fun hft =>
    (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1
  refine ⟨burstRowWf_of_rel hRel hslot, hRows.live_no_reset i row hslot,
    hNb.time_wait_only i row hslot, hNb.timers_wake_eq i row hslot,
    ⟨hde.1, hde.2.2.1, fun hi => ⟨by rw [(hde.2.2.2 hi).1, kaDeadline_eq_keepAliveDeadline'],
      by rw [(hde.2.2.2 hi).2, utDeadline_eq_userTimeoutDeadline' row hiss_una]⟩⟩,
    fun hft hns => ?_, fun htw => timeWait_buf_zero_of_rel hRel hslot htw⟩
  have hf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, _, hmatch, _⟩ := hf
  have hag := (hmatch.agreed_sync hft hns).1
  cases h1 : row.ends.network <;> cases h2 : row.agreed.stamps <;> rw [h1, h2] at hag <;> dsimp only at hag <;> omega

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
    le_trans hwf.burst.now_le hle⟩,
   hwf.live_no_reset, hwf.tw_only, hwf.wake_eq, hwf.idle_exact, hwf.send_mss_le, hwf.tw_buf_zero⟩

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

/-- Helper: after `alive.Conn.idle_due` returns `(false, self1)`, `self1.timers.idle` is strictly
greater than `now` (when `now < FAR`). -/
private theorem idle_due_false_gt {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row self1 : conn.Conn B E)
    (hnow_lt : now.val < seq.FAR.val)
    (hka_ms : row.state ≠ .TimeWait → row.keep_alive_ms = seq.FAR ∨ 1 ≤ row.keep_alive_ms.val)
    (hidle_off : row.idle = conn.Idle.Off → row.keep_alive_ms = seq.FAR)
    (_hrto : 1000 ≤ row.rtt.rto.val)
    (hie : IdleExact row)
    (h : alive.Conn.idle_due iR iM eR eM row now = ok (false, self1)) :
    now.val < self1.timers.idle.val ∧
    self1.state = row.state ∧
    self1.now = row.now ∧
    self1.owes = row.owes ∧
    self1.reset = row.reset ∧
    self1.send = row.send ∧
    self1.rtt = row.rtt ∧
    self1.rtt_config = row.rtt_config ∧
    self1.agreed = row.agreed ∧
    self1.timers.retransmit = row.timers.retransmit ∧
    self1.timers.ack = row.timers.ack ∧
    self1.timers.time_wait = row.timers.time_wait ∧
    self1.timers.persist = row.timers.persist ∧
    self1.reopen = row.reopen := by
  have harm_gt : ∀ (c1 c2 : conn.Conn B E),
      alive.Conn.arm_idle iR iM eR eM c1 = ok c2 →
      now.val < kaDeadline c1 → now.val < utDeadline c1 →
      c1.state = row.state → c1.now = row.now → c1.owes = row.owes → c1.reset = row.reset →
      c1.send = row.send → c1.rtt = row.rtt → c1.rtt_config = row.rtt_config → c1.agreed = row.agreed →
      c1.timers.retransmit = row.timers.retransmit → c1.timers.ack = row.timers.ack →
      c1.timers.time_wait = row.timers.time_wait → c1.timers.persist = row.timers.persist →
      c1.reopen = row.reopen →
      now.val < c2.timers.idle.val ∧ c2.state = row.state ∧ c2.now = row.now ∧
      c2.owes = row.owes ∧ c2.reset = row.reset ∧ c2.send = row.send ∧ c2.rtt = row.rtt ∧
      c2.rtt_config = row.rtt_config ∧ c2.agreed = row.agreed ∧
      c2.timers.retransmit = row.timers.retransmit ∧ c2.timers.ack = row.timers.ack ∧
      c2.timers.time_wait = row.timers.time_wait ∧ c2.timers.persist = row.timers.persist ∧
      c2.reopen = row.reopen := by
    intro c1 c2 harm hka_gt hut_gt hs hn ho hr hsn hrtt hrc hag htr hta htt htp hreo
    obtain ⟨a1, _, _, _, _, _, a7, _, _, _, _, _, _, _, a15, a16, a17⟩ := arm_idle_spec iR iM eR eM c1 c2 harm
    have hrest : c2.now = c1.now ∧ c2.owes = c1.owes ∧ c2.reset = c1.reset ∧ c2.rtt = c1.rtt ∧
        c2.rtt_config = c1.rtt_config ∧ c2.agreed = c1.agreed ∧
        c2.timers.retransmit = c1.timers.retransmit ∧ c2.timers.ack = c1.timers.ack ∧
        c2.timers.time_wait = c1.timers.time_wait ∧ c2.timers.persist = c1.timers.persist ∧
        c2.reopen = c1.reopen := by
      unfold alive.Conn.arm_idle at harm
      obtain ⟨⟨_, _⟩, _, harm⟩ := bind_ok_inv harm; simp only [uncurry_apply_pair] at harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨_, _, harm⟩ := bind_ok_inv harm
      obtain ⟨t, ht, harm⟩ := bind_ok_inv harm
      obtain rfl := ok_inj harm
      obtain ⟨ht_eq, _⟩ := timers_settle_wake _ t ht
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        by rw [ht_eq], by rw [ht_eq], by rw [ht_eq], by rw [ht_eq], rfl⟩
    refine ⟨by rw [a17.1]; exact lt_min hka_gt hut_gt,
      a1.trans hs, hrest.1.trans hn, hrest.2.1.trans ho, hrest.2.2.1.trans hr,
      a7.trans hsn, hrest.2.2.2.1.trans hrtt, hrest.2.2.2.2.1.trans hrc, hrest.2.2.2.2.2.1.trans hag,
      hrest.2.2.2.2.2.2.1.trans htr, hrest.2.2.2.2.2.2.2.1.trans hta,
      hrest.2.2.2.2.2.2.2.2.1.trans htt, hrest.2.2.2.2.2.2.2.2.2.1.trans htp,
      hrest.2.2.2.2.2.2.2.2.2.2.trans hreo⟩
  have hka_step_gt : ∀ (c0 c1 : conn.Conn B E) (b4 : Bool),
      seq.reached row.keep_alive_at now = ok b4 →
      (if b4 = true then alive.Conn.keep_alive_due iR iM eR eM c0 now else ok c0) = ok c1 →
      c0.state = row.state → c0.now = row.now → c0.owes = row.owes → c0.reset = row.reset →
      c0.send = row.send → c0.rtt = row.rtt → c0.rtt_config = row.rtt_config → c0.agreed = row.agreed →
      c0.timers = row.timers → c0.reopen = row.reopen →
      c0.keep_alive_ms = row.keep_alive_ms → c0.user_timeout_ms = row.user_timeout_ms →
      c0.keep_alive_from = row.keep_alive_from → c0.keep_alive_owed = row.keep_alive_owed →
      c0.probes_unanswered = row.probes_unanswered → c0.probe_answered = row.probe_answered →
      c0.last_heard = row.last_heard →
      now.val < kaDeadline c1 ∧
      c1.state = row.state ∧ c1.now = row.now ∧ c1.owes = row.owes ∧ c1.reset = row.reset ∧
      c1.send = row.send ∧ c1.rtt = row.rtt ∧ c1.rtt_config = row.rtt_config ∧ c1.agreed = row.agreed ∧
      c1.timers = row.timers ∧ c1.reopen = row.reopen ∧
      c1.keep_alive_ms = row.keep_alive_ms ∧ c1.user_timeout_ms = row.user_timeout_ms ∧
      c1.probes_unanswered = row.probes_unanswered ∧ c1.probe_answered = row.probe_answered ∧
      c1.last_heard = row.last_heard ∧ c1.outstanding_since = c0.outstanding_since ∧
      row.keep_alive_from.val ≤ c1.keep_alive_from.val := by
    intro c0 c1 b4 hb4 hc1 hs hn ho hr hsn hrtt hrc hag htm hreo hkm hum hkf hko hpu hpa hlh
    cases b4 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc1
      obtain rfl := ok_inj hc1
      have hgt_ka : now.val < row.keep_alive_at.val := by
        unfold seq.reached at hb4
        have hf := ok_inj hb4
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
        rcases hf with h1 | h2
        · omega
        · have hle : row.keep_alive_at.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
          omega
      have hka_gt_c0 : now.val < kaDeadline c0 := by
        have hkeq : kaDeadline c0 = kaDeadline row := by
          unfold kaDeadline; rw [hkm, hs, hsn, hko, hkf, hpu, hrtt]
        rw [hkeq]
        cases hi : row.idle with
        | Off =>
          unfold kaDeadline; simp [hidle_off hi, hnow_lt]
        | On => rw [← (hie.2.2 hi).1]; exact hgt_ka
      exact ⟨hka_gt_c0, hs, hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, by rw [hkf]⟩
    | true =>
      simp only [↓reduceIte] at hc1
      unfold alive.Conn.keep_alive_due at hc1
      obtain ⟨⟨s', _⟩, hss', hc1⟩ := bind_ok_inv hc1; simp only [uncurry_apply_pair] at hc1
      have hs'_e : s' = c0.state := by
        cases h1 : c0.state <;> rw [h1] at hss' <;> exact (Prod.mk.inj (ok_inj hss')).1.symm
      split at hc1
      · obtain rfl := ok_inj hc1
        refine ⟨by unfold kaDeadline; simp [hnow_lt],
          by rw [hs'_e, hs], hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, by rw [hkf]⟩
      · obtain rfl := ok_inj hc1
        have hka_gt : now.val < kaDeadline ({ c0 with state := s', keep_alive_from := now } : conn.Conn B E) := by
          by_cases htw : row.state = .TimeWait
          · unfold kaDeadline; dsimp only; rw [hs'_e, hs, htw]; simp [hnow_lt]
          · open Classical in
            have hcore : ∀ (el : Bool),
                now.val <
                  (if row.keep_alive_ms = seq.FAR ∨ el = false ∨ row.send.max ≠ row.send.una ∨
                      row.keep_alive_owed = conn.KeepAlive.Owed
                   then seq.FAR.val
                   else
                     if 0 < c0.probes_unanswered.val then
                       max (min (now.val + row.keep_alive_ms.val) seq.FAR.val)
                         (min (now.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
                     else min (now.val + row.keep_alive_ms.val) seq.FAR.val) := by
              intro el
              split
              · exact hnow_lt
              · rename_i hcond
                have hkm_ne : row.keep_alive_ms ≠ seq.FAR := fun h => hcond (Or.inl h)
                have hkm_pos : 1 ≤ row.keep_alive_ms.val := by
                  rcases hka_ms htw with h1 | h1
                  · exact absurd h1 hkm_ne
                  · exact h1
                split
                · exact lt_of_lt_of_le (lt_min (by omega) hnow_lt) (le_max_left _ _)
                · exact lt_min (by omega) hnow_lt
            unfold kaDeadline; dsimp only
            rw [hkm, hs'_e, hs, hsn, hko, hrtt]
            exact hcore _
        have hle_kf : row.keep_alive_from.val ≤ now.val := by
          unfold seq.reached at hb4
          have ht := ok_inj hb4
          simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, UScalar.lt_equiv] at ht
          cases hi : row.idle with
          | Off => rw [(hie.2.1 hi).1] at ht; exact absurd ht.2 (lt_irrefl _)
          | On =>
            have hke := (hie.2.2 hi).1
            unfold kaDeadline at hke
            dsimp only at hke
            open Classical in
            have hcore : ∀ (el : Bool),
                row.keep_alive_at.val =
                  (if row.keep_alive_ms = seq.FAR ∨ el = false ∨ row.send.max ≠ row.send.una ∨
                      row.keep_alive_owed = conn.KeepAlive.Owed
                   then seq.FAR.val
                   else
                     if 0 < row.probes_unanswered.val then
                       max (min (row.keep_alive_from.val + row.keep_alive_ms.val) seq.FAR.val)
                         (min (row.keep_alive_from.val + min row.rtt.rto.val seq.FAR.val) seq.FAR.val)
                     else min (row.keep_alive_from.val + row.keep_alive_ms.val) seq.FAR.val) →
                row.keep_alive_from.val ≤ now.val := by
              intro el hke'
              split at hke'
              · have := ht.2; omega
              · split at hke'
                · have h1 : min (row.keep_alive_from.val + row.keep_alive_ms.val) seq.FAR.val ≤ row.keep_alive_at.val := by
                    rw [hke']; exact Nat.le_max_left _ _
                  have := ht.1; omega
                · have := ht.1; omega
            exact hcore _ hke
        exact ⟨hka_gt, by rw [hs'_e, hs], hn, ho, hr, hsn, hrtt, hrc, hag, htm, hreo, hkm, hum, hpu, hpa, hlh, rfl, hle_kf⟩
  unfold alive.Conn.idle_due at h
  obtain ⟨b_pa, hb_pa, h⟩ := bind_ok_inv h
  have hb_pa_eq : b_pa = (match row.probe_answered with | .Yes => true | .No => false) := by
    cases h1 : row.probe_answered <;> rw [h1] at hb_pa <;> exact (ok_inj hb_pa).symm
  obtain ⟨⟨s, b1⟩, hss, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  have hs_eq : s = row.state := by
    cases h1 : row.state <;> rw [h1] at hss <;> exact (Prod.mk.inj (ok_inj hss)).1.symm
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
    have hgt : now.val < row.timers.idle.val := by
      unfold seq.reached at hb3
      have hf := ok_inj hb3
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
      rcases hf with h1 | h2
      · omega
      · have hle : row.timers.idle.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
        omega
    have hb2_f : b2 = false := by
      unfold seq.reached at hb2
      have hle_ut : row.timers.idle.val ≤ row.user_timeout_at.val := by rw [hie.1]; exact Nat.min_le_right _ _
      have h1 : ¬ (row.user_timeout_at.val ≤ now.val) := by omega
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
        have hka_p := hka_step_gt { row with state := s, outstanding_since := now } c1 b4 hb4 hc1
          hs_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have hut_gt : now.val < utDeadline c1 := by
          unfold utDeadline
          rw [hka_p.2.2.2.2.2.2.2.2.2.2.2.2.1, hka_p.2.1, hka_p.2.2.2.2.2.1, hka_p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hzw
          rw [hb_pa_eq] at hzw
          split
          · exact hnow_lt
          · cases hst : row.state with
            | Closed | Listen | TimeWait => exact hnow_lt
            | _ =>
              dsimp only
              split
              · exact hnow_lt
              · rename_i hno_zw
                exfalso; apply hno_zw
                refine ⟨hzw.1.1, ?_, hzw.2⟩
                cases hpa : row.probe_answered with
                | No => rw [hpa] at hzw; simp at hzw
                | Yes => rfl
        exact harm_gt c1 c2 hc2 hka_p.1 hut_gt hka_p.2.1 hka_p.2.2.1 hka_p.2.2.2.1 hka_p.2.2.2.2.1
          hka_p.2.2.2.2.2.1 hka_p.2.2.2.2.2.2.1 hka_p.2.2.2.2.2.2.2.1 hka_p.2.2.2.2.2.2.2.2.1
          (by rw [hka_p.2.2.2.2.2.2.2.2.2.1]) (by rw [hka_p.2.2.2.2.2.2.2.2.2.1])
          (by rw [hka_p.2.2.2.2.2.2.2.2.2.1]) (by rw [hka_p.2.2.2.2.2.2.2.2.2.1])
          hka_p.2.2.2.2.2.2.2.2.2.2.1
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
        hkm1, hum1, hpu1, hpa1, hlh1, hos1, hkf1⟩ := hka_step_gt { row with state := s } c1 b4 hb4 hc1
        hs_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      have hgt_ut_row : now.val < row.user_timeout_at.val := by
        unfold seq.reached at hb2
        have hf := ok_inj hb2
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UScalar.le_equiv, UScalar.lt_equiv] at hf
        rcases hf with h1 | h2
        · omega
        · have hle : row.user_timeout_at.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
          omega
      have hut_gt : now.val < utDeadline c1 := by
        have hut_ge_row : utDeadline row ≤ utDeadline c1 := by
          unfold utDeadline
          rw [hum1, hs1, hsn1, hpa1, hos1, hkm1, hpu1, hlh1, hrtt1]
          split
          · exact le_refl _
          · cases row.state with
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
        cases hi : row.idle with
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

/-- After `output.Conn.tick row now = ok row1`:
- `timers.ack` is always strictly `> now` unless `timers.ack = seq.FAR` (even at `now = seq.FAR`),
- when `now < seq.FAR`, all four non-persist timers (`retransmit`, `ack`, `time_wait`, `idle`) are
  strictly `> now`, AND either `now < timers.persist` or `row1` is an open-state row with
  `owes = true`, `reset = None`, and `unsent > 0`,
- plus `1000 ≤ row1.rtt.rto.val` (when `HasFourTuple`), `send_mss ≤ 1460` (when `HasFourTuple ∧ ≠ SynSent, TimeWait`),
  and `live_no_reset`. -/
private theorem tick_quiet_timers {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row1 : conn.Conn B E)
    (hwf : QuietRowWf lwE clk row) (hclk : clk.val ≤ now.val)
    (htick : output.Conn.tick iR iM eR eM row now = ok row1) :
    (row1.timers.ack ≠ seq.FAR → now.val < row1.timers.ack.val) ∧
    (now.val < seq.FAR.val →
      now.val < row1.timers.retransmit.val ∧
      now.val < row1.timers.ack.val ∧
      now.val < row1.timers.time_wait.val ∧
      now.val < row1.timers.idle.val ∧
      (now.val < row1.timers.persist.val ∨
        (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
          (row1.state = .Established ∨ row1.state = .FinWait1 ∨ row1.state = .FinWait2 ∨
            row1.state = .CloseWait ∨ row1.state = .Closing ∨ row1.state = .LastAck) ∧
          ∃ u, conn.Conn.unsent iR iM eR eM row1 = ok u ∧ 0 < u.val))) ∧
    (HasFourTuple row1.state → 1000 ≤ row1.rtt.rto.val) ∧
    (HasFourTuple row1.state → row1.state ≠ .SynSent → row1.state ≠ .TimeWait → row1.agreed.send_mss.val ≤ 1460) ∧
    (row1.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
    row1.timers.wake.val =
      min row1.timers.retransmit.val
        (min row1.timers.ack.val
          (min row1.timers.time_wait.val
            (min row1.timers.persist.val row1.timers.idle.val))) := by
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
  by_cases hft : HasFourTuple row.state
  swap
  · have hcl_or_li : row.state = .Closed ∨ row.state = .Listen := by
      cases hs : row.state <;> simp [HasFourTuple, hs] at hft ⊢
    have hwake_far : row.timers.wake = seq.FAR := by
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
    have hack_far : row.timers.ack = seq.FAR := by
      rw [hwake_far] at hweq
      have hle : row.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
      exact UScalar.eq_of_val_eq (by omega)
    refine ⟨fun hne => absurd hack_far hne, fun hlt => ?_,
      fun hft' => absurd hft' hft, fun hft' _ _ => absurd hft' hft, hwf_now.live_no_reset, hweq⟩
    rw [hwake_far] at hweq
    have hwg : now.val < min row.timers.retransmit.val (min row.timers.ack.val
        (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val))) := by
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
          ok { self2 with state := s, ack_owed := b4, timers := t }) = ok row1 →
      (row1.timers.ack ≠ seq.FAR → now.val < row1.timers.ack.val) ∧
      (now.val < seq.FAR.val →
        now.val < row1.timers.retransmit.val ∧
        now.val < row1.timers.ack.val ∧
        now.val < row1.timers.time_wait.val ∧
        now.val < row1.timers.idle.val ∧
        (now.val < row1.timers.persist.val ∨
          (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
            (row1.state = .Established ∨ row1.state = .FinWait1 ∨ row1.state = .FinWait2 ∨
              row1.state = .CloseWait ∨ row1.state = .Closing ∨ row1.state = .LastAck) ∧
            ∃ u, conn.Conn.unsent iR iM eR eM row1 = ok u ∧ 0 < u.val))) ∧
      (HasFourTuple row1.state → 1000 ≤ row1.rtt.rto.val) ∧
      (HasFourTuple row1.state → row1.state ≠ .SynSent → row1.state ≠ .TimeWait → row1.agreed.send_mss.val ≤ 1460) ∧
      (row1.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
      row1.timers.wake.val =
        min row1.timers.retransmit.val
          (min row1.timers.ack.val
            (min row1.timers.time_wait.val
              (min row1.timers.persist.val row1.timers.idle.val))) := by
    intro hb
    cases tw_due with
    | true =>
      simp only [↓reduceIte] at hb
      obtain ⟨rs, hrs, _, _⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
      unfold arrive.Conn.close_row at hb
      rw [hrs, bind_ok] at hb
      simp only [lift, bind_ok] at hb
      obtain ⟨⟨_, _⟩, _, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      obtain rfl := ok_inj hb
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
        have hs_b6 : s = self2.state ∧
            b6 = (match self2.state with | .SynSent | .SynReceived => true | _ => false) := by
          cases hst : self2.state <;> rw [hst] at hss <;>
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
            exact (hnot_reached self2.timers.ack hb3).1
        have hidle_basic : self1.state = row.state ∧ self1.now = i_now ∧ self1.owes = true ∧
            self1.reset = row.reset ∧ self1.send = row.send ∧ self1.rtt = row.rtt ∧
            self1.rtt_config = row.rtt_config ∧ self1.agreed = row.agreed ∧
            self1.timers.retransmit = row.timers.retransmit ∧ self1.timers.ack = row.timers.ack ∧
            self1.timers.time_wait = row.timers.time_wait ∧ self1.timers.persist = row.timers.persist ∧
            self1.reopen = row.reopen := by
          obtain ⟨_, hbr⟩ := hcl_f rfl
          rcases hbr with ⟨_, rfl⟩ | ⟨_, row_i, _, _, _, _, hdisj, hr'_eq, _, _, _, _⟩
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · subst hr'_eq
            rcases hdisj with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hs2_struct :
            (self2.timers = conn.Timers.NONE ∧ (self2.state = .Closed ∨ (self2.state = .Listen ∧ self2.reset = row.reset))) ∨
            (self2.state = .TimeWait ∧ self2.reset = row.reset ∧
             1000 ≤ self2.rtt.rto.val ∧
             self2.send.buffer.len = 0#usize ∧
             self2.timers.retransmit = seq.FAR ∧ self2.timers.ack = seq.FAR ∧
             self2.timers.persist = seq.FAR ∧ self2.timers.idle = seq.FAR ∧
             (now.val < seq.FAR.val → now.val < self2.timers.time_wait.val)) ∨
            (self2.state = row.state ∧ self2.owes = true ∧ self2.reset = row.reset ∧
             self2.now = i_now ∧ self2.agreed = row.agreed ∧ self2.send.buffer = row.send.buffer ∧
             1000 ≤ self2.rtt.rto.val ∧
             self2.timers.time_wait = row.timers.time_wait ∧
             self2.timers.idle = self1.timers.idle ∧
             (now.val < seq.FAR.val → now.val < self2.timers.retransmit.val)) := by
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself2
            obtain rfl := ok_inj hself2
            right; right
            exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
              hidle_basic.2.2.2.2.2.2.2.1, by rw [hidle_basic.2.2.2.2.1],
              by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
              hidle_basic.2.2.2.2.2.2.2.2.2.2.1, rfl,
              fun hlt => (hnot_reached self1.timers.retransmit hb2).2 hlt⟩
          | true =>
            simp only [↓reduceIte] at hself2
            split at hself2
            · unfold output.Conn.retransmit_timeout at hself2
              obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
              obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
              obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
              obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
              obtain ⟨⟨_, _, _⟩, _, hself2⟩ := bind_ok_inv hself2; simp only [uncurry_apply_pair] at hself2
              split at hself2
              · obtain ⟨⟨s_rt, b3_rt⟩, hsb_rt, hself2⟩ := bind_ok_inv hself2; simp only [uncurry_apply_pair] at hself2
                have hs_rt_eq : s_rt = self1.state ∧ (b3_rt = true ↔ self1.state = .SynReceived) := by
                  cases h1 : self1.state <;> rw [h1] at hsb_rt <;>
                    exact ⟨(Prod.mk.inj (ok_inj hsb_rt)).1.symm, by rw [← (Prod.mk.inj (ok_inj hsb_rt)).2]; simp⟩
                split at hself2
                · rename_i htw_c
                  have htw_and : row.state = .SynReceived ∧ row.reopen.from_tw = true ∧ row.reopen.saved.active = true := by
                    simp only [Bool.and_eq_true] at htw_c
                    rw [hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2] at htw_c
                    exact ⟨hidle_basic.1.symm.trans (hs_rt_eq.2.mp htw_c.1.1), htw_c.1.2, htw_c.2⟩
                  obtain ⟨_, _, _, hrto_sv⟩ := hwf_now.burst.reopen_tw htw_and.1 htw_and.2.1 htw_and.2.2
                  obtain ⟨_, _, _, r_tw, _, hrtw, _, _, hr_eq⟩ :=
                    TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM
                      { self1 with state := s_rt, retrans := { self1.retrans with r1_advised := _, negative_advice_owed := _ }, reports := _ }
                  rw [hrtw, bind_ok] at hself2
                  obtain ⟨b4_tw, hb4_tw, hself2⟩ := bind_ok_inv hself2
                  obtain ⟨b4_sp, hb4_sp, hb4_iff⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec iR iM eR eM r_tw now
                  rw [hb4_sp] at hb4_tw; obtain rfl := ok_inj hb4_tw
                  split at hself2
                  · obtain ⟨rs, hrs, _, _⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
                    unfold arrive.Conn.close_row at hself2
                    rw [hrs, bind_ok] at hself2
                    simp only [lift, bind_ok] at hself2
                    obtain ⟨⟨_, _⟩, _, hself2⟩ := bind_ok_inv hself2; simp only [uncurry_apply_pair] at hself2
                    obtain rfl := ok_inj hself2
                    exact Or.inl ⟨rfl, Or.inl rfl⟩
                  · rename_i hnot_due
                    obtain rfl := ok_inj hself2; subst hr_eq
                    right; left
                    refine ⟨rfl, hidle_basic.2.2.2.1,
                      by dsimp only; rw [hidle_basic.2.2.2.2.2.2.2.2.2.2.2.2]; exact hrto_sv,
                      rfl, by simp [conn.Timers.NONE], by simp [conn.Timers.NONE],
                      by simp [conn.Timers.NONE], by simp [conn.Timers.NONE], fun hnow_lt => ?_⟩
                    by_contra hle
                    apply hnot_due
                    rw [hb4_iff]
                    exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
                · obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
                  obtain ⟨⟨o_rt, _⟩, _, hself2⟩ := bind_ok_inv hself2; simp only [uncurry_apply_pair] at hself2
                  split at hself2
                  · obtain ⟨_, _, _, hla, hr_eq, _, _, _, _⟩ :=
                      TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM
                        { self1 with state := s_rt, opened := o_rt, retrans := { self1.retrans with r1_advised := _, negative_advice_owed := _ }, reports := _ }
                    rw [hla] at hself2; obtain rfl := ok_inj hself2; subst hr_eq
                    exact Or.inl ⟨rfl, Or.inr ⟨rfl, hidle_basic.2.2.2.1⟩⟩
                  · obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
                    obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
                    obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
                    obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
                    obtain ⟨rs, hrs, _, _⟩ := TcpLayerTopTimersTickRow.reopenState_none_total
                    unfold arrive.Conn.close_row at hself2
                    rw [hrs, bind_ok] at hself2
                    simp only [lift, bind_ok] at hself2
                    obtain ⟨⟨_, _⟩, _, hself2⟩ := bind_ok_inv hself2; simp only [uncurry_apply_pair] at hself2
                    obtain rfl := ok_inj hself2
                    exact Or.inl ⟨rfl, Or.inl rfl⟩
              · obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
                obtain ⟨⟨_, _⟩, _, hself2⟩ := bind_ok_inv hself2
                obtain ⟨⟨_, _⟩, _, hself2⟩ := bind_ok_inv hself2
                obtain ⟨⟨a_ag, _, _, _, _⟩, ha_ag, hself2⟩ := bind_ok_inv hself2; simp only [uncurry_apply_pair] at hself2
                have ha_ag_full : a_ag = self1.agreed := by
                  split at ha_ag
                  · obtain ⟨_, _, ha_ag⟩ := bind_ok_inv ha_ag
                    exact (Prod.mk.inj (ok_inj ha_ag)).1.symm
                  · obtain ⟨⟨e_ag, _⟩, he_ag, ha_ag⟩ := bind_ok_inv ha_ag; simp only [uncurry_apply_pair] at ha_ag
                    obtain ⟨⟨_, _⟩, _, ha_ag⟩ := bind_ok_inv ha_ag; simp only [uncurry_apply_pair] at ha_ag
                    obtain ⟨_, _, ha_ag⟩ := bind_ok_inv ha_ag
                    obtain ⟨⟨_, _⟩, _, ha_ag⟩ := bind_ok_inv ha_ag; simp only [uncurry_apply_pair] at ha_ag
                    have he_eq : e_ag = self1.agreed.ecn := by
                      cases h1 : self1.agreed.ecn <;> rw [h1] at he_ag <;> exact (Prod.mk.inj (ok_inj he_ag)).1.symm
                    have h1 := (Prod.mk.inj (ok_inj ha_ag)).1.symm
                    rw [h1, he_eq]
                have ha_ag_e : a_ag.send_mss = self1.agreed.send_mss :=
                  congrArg (fun x : conn.Agreed => x.send_mss) ha_ag_full
                obtain ⟨s_ref, href, hself2⟩ := bind_ok_inv hself2
                obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
                rw [hm] at href; obtain rfl := ok_inj href
                obtain ⟨t_rtt, ht_rtt, hself2⟩ := bind_ok_inv hself2
                obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
                obtain ⟨_, _, hself2⟩ := bind_ok_inv hself2
                obtain ⟨t1, ht1, hself2⟩ := bind_ok_inv hself2
                obtain ⟨rto_v, hrto_v, hself2⟩ := bind_ok_inv hself2
                simp only [lift, bind_ok] at hself2
                obtain rfl := ok_inj hself2
                have ht1_tw : t1.time_wait = self1.timers.time_wait ∧ t1.idle = self1.timers.idle := by
                  split at ht1 <;> (obtain rfl := ok_inj ht1; exact ⟨rfl, rfl⟩)
                have ht_ge : 1000 ≤ t_rtt.rto.val := by
                  have hsp := RttProofs.tcp_expire_spec self1.rtt_config self1.rtt (decide (self1.send.una = self1.send.iss))
                    (by rw [hidle_basic.2.2.2.2.2.2.1]; exact (hwf_now.burst.ft hft).2.2.2.2.2.2.2.1)
                    (by rw [hidle_basic.2.2.2.2.2.1]; exact (hwf_now.burst.ft hft).2.2.2.2.2.2.2.2.1)
                  rw [ht_rtt] at hsp
                  have hsp' : RttProofs.tcp t_rtt = RttSpec.FiniteTcp.expire
                      ⟨RttProofs.config self1.rtt_config, by rw [hidle_basic.2.2.2.2.2.2.1]; exact (hwf_now.burst.ft hft).2.2.2.2.2.2.2.1⟩
                      (RttProofs.tcp self1.rtt) (decide (self1.send.una = self1.send.iss)) := by simpa using hsp
                  rw [RttFacts.expire_eq] at hsp'
                  have hr_eq : t_rtt.rto.val = (RttProofs.tcp t_rtt).rto := rfl
                  rw [hr_eq, hsp']; dsimp only
                  have hmin_eq : (RttProofs.config self1.rtt_config).minimum = row.rtt_config.minimum.val := by
                    rw [hidle_basic.2.2.2.2.2.2.1]; rfl
                  have hclk_lim : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
                  have hvalid : (RttProofs.config self1.rtt_config).Valid := by
                    rw [hidle_basic.2.2.2.2.2.2.1]; exact (hwf_now.burst.ft hft).2.2.2.2.2.2.2.1
                  cases hcap : (RttProofs.config self1.rtt_config).maximum with
                  | none => simp only [hcap]; omega
                  | some cap =>
                    simp only [hcap]
                    have hle_cap : (RttProofs.config self1.rtt_config).minimum ≤ cap := by
                      have h2 := hvalid.2.2; simp [hcap] at h2; exact le_trans h2.1 h2.2.2
                    omega
                have hrto_pos : 0 < rto_v.val := by
                  obtain ⟨r_ms, hr_ms, hr_msv⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec iR iM eR eM _
                  rw [hr_ms] at hrto_v; obtain rfl := ok_inj hrto_v
                  rw [hr_msv, far_val]; dsimp only; omega
                right; right
                refine ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1,
                  hidle_basic.2.1, by dsimp only; rw [ha_ag_full, hidle_basic.2.2.2.2.2.2.2.1],
                  by rw [hidle_basic.2.2.2.2.1], ht_ge,
                  by rw [ht1_tw.1, hidle_basic.2.2.2.2.2.2.2.2.2.2.1], ht1_tw.2,
                  fun hnow_lt => ?_⟩
                rw [core.num.U64.saturating_add_val_eq]
                have hu64 : UScalar.max UScalarTy.U64 = seq.FAR.val := by rw [far_val]; scalar_tac
                rw [hu64]; omega
            · obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
              rw [hm] at hself2; obtain rfl := ok_inj hself2
              right; right
              exact ⟨hidle_basic.1, hidle_basic.2.2.1, hidle_basic.2.2.2.1, hidle_basic.2.1,
                hidle_basic.2.2.2.2.2.2.2.1, by rw [hidle_basic.2.2.2.2.1],
                by rw [hidle_basic.2.2.2.2.2.1]; exact hrto,
                hidle_basic.2.2.2.2.2.2.2.2.2.2.1, rfl, fun hlt => hlt⟩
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
              hnow_lt (hwf_now.burst.ka_ms_ok hft) (fun hi => (hwf_now.burst.idle_off_iff.1 hi).1) hrto hwf_now.idle_exact (by rw [hid_sp])
            have htw_gt : now.val < row.timers.time_wait.val := by
              by_cases htw_st : row.state = .TimeWait
              · unfold conn.Conn.time_wait_due at htw_due
                rw [htw_st] at htw_due; simp only [bind_ok, ↓reduceIte] at htw_due
                obtain ⟨b1_tw, hb1_tw, htw_due⟩ := bind_ok_inv htw_due
                cases b1_tw with
                | true => simp only [↓reduceIte] at htw_due; cases ok_inj htw_due
                | false => exact (hnot_reached row.timers.time_wait hb1_tw).2 hnow_lt
              · rw [(hwf_now.tw_only htw_st).1]; exact hnow_lt
            have hi1_gt : now.val < i1.val := by
              by_cases hfar : i1 = seq.FAR
              · rw [hfar]; exact hnow_lt
              · exact hack_gt hfar
            refine ⟨by rw [ht_eq]; exact hret_gt hnow_lt, by rw [ht_eq]; exact hi1_gt,
              by rw [ht_eq, htw2_eq]; exact htw_gt, by rw [ht_eq, hid2_eq]; exact hidle_p.1, ?_⟩
            by_cases hi3_gt : now.val < i3.val
            · left; rw [ht_eq]; exact hi3_gt
            · right
              have hb5_t : b5 = true := by
                cases b5 with
                | true => rfl
                | false =>
                  simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte] at hi3
                  obtain rfl := ok_inj hi3
                  exact absurd ((hnot_reached self2.timers.persist hb5).2 hnow_lt) hi3_gt
              have hcond_f : (((decide (i2 = 0#u64) || (self2.send.next != self2.send.una)) || b6)) = false := by
                cases hc : ((decide (i2 = 0#u64) || (self2.send.next != self2.send.una)) || b6) with
                | false => rfl
                | true =>
                  rw [hb5_t, hc] at hi3; simp at hi3; subst hi3; exact absurd hnow_lt hi3_gt
              have hi2_pos : 0 < i2.val := by
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hcond_f
                by_contra h0; apply hcond_f.1.1; apply UScalar.eq_of_val_eq
                have : (0#u64).val = 0 := rfl; omega
              have hb6_f : b6 = false := by
                simp only [Bool.or_eq_false_iff] at hcond_f; exact hcond_f.2
              have hne_tw : row.state ≠ .TimeWait := by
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
                cases hst : row.state <;> simp [HasFourTuple, hst] at hft hb6_f hne_tw ⊢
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
      have hw_gt := hnot_reached row.timers.wake hbw
      have hweq := hwf_now.wake_eq
      refine ⟨fun hne => ?_, fun hlt => ?_,
        fun _ => (hwf_now.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
        fun hft' hns' _ => hwf_now.send_mss_le hft' hns', hwf_now.live_no_reset, hweq⟩
      · by_cases hwf_far : row.timers.wake = seq.FAR
        · rw [hwf_far] at hweq
          have hle : row.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
          have heq : row.timers.ack.val = seq.FAR.val := by omega
          exact absurd (UScalar.eq_of_val_eq heq) hne
        · have h1 := hw_gt.1 hwf_far
          have h2 : row.timers.wake.val ≤ row.timers.ack.val := by
            rw [hweq]; exact le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
          exact Nat.lt_of_lt_of_le h1 h2
      · have hwg := hw_gt.2 hlt
        rw [hweq] at hwg
        simp only [Nat.lt_min] at hwg
        exact ⟨hwg.1, hwg.2.1, hwg.2.2.1, hwg.2.2.2.2, Or.inl hwg.2.2.2.1⟩

/-- When `row` is in an open state (`Established`..`LastAck`) and `unsent > 0`,
`output.Conn.plan` NEVER returns `Planned.Nothing` (it returns `Segment` or `Held`). -/
private theorem plan_ne_nothing_of_unsent_pos {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (u : U64)
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hu : conn.Conn.unsent iR iM eR eM row = ok u) (hu_pos : 0 < u.val)
    (hplan : output.Conn.plan iR iM eR eM row = ok output.Planned.Nothing) :
    False := by
  have hu_ne : u ≠ 0#u64 := by intro h0; rw [h0] at hu_pos; exact Nat.lt_irrefl 0 hu_pos
  have hu_gt : u > 0#u64 := hu_pos
  have hnew_ne : ∀ (c1 : conn.Conn B E),
      conn.Conn.unsent iR iM eR eM c1 = ok u →
      output.Conn.plan_new iR iM eR eM c1 = ok output.Planned.Nothing → False := by
    intro c1 hu1 h
    unfold output.Conn.plan_new at h
    rw [hu1, bind_ok] at h
    simp only [hu_ne, ↓reduceIte, lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_cold at h
      split at h
      · unfold output.Conn.plan_ecn_hold at h
        obtain ⟨m, _, h⟩ := bind_ok_inv h
        obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; simp only [lift, bind_ok] at h
            split at h <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · simp only [lift, bind_ok] at h; cases ok_inj h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
                simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h
                split at h
                · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
                · obtain ⟨o, _, h⟩ := bind_ok_inv h
                  cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · simp only [lift, bind_ok] at h; cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
              simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
              · obtain ⟨o, _, h⟩ := bind_ok_inv h
                cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
      · obtain ⟨m, _, h⟩ := bind_ok_inv h
        obtain ⟨ts_room, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨r, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
            simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
            · obtain ⟨o, _, h⟩ := bind_ok_inv h
              cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
        · obtain ⟨⟨s, r1, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h <;> (try simp only [lift, bind_ok] at h) <;> cases ok_inj h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; obtain ⟨_, _, h⟩ := bind_ok_inv h
              simp only [lift, bind_ok] at h; split at h <;> cases ok_inj h
            · obtain ⟨_, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
              · obtain ⟨o, _, h⟩ := bind_ok_inv h
                cases o with | some _ => cases ok_inj h | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> cases ok_inj h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h <;> cases ok_inj h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases ok_inj h
          · obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | some _ => cases ok_inj h
            | none => simp only [hu_gt, ↓reduceIte] at h; cases ok_inj h
  have hopen : output.Conn.plan_open iR iM eR eM row = ok output.Planned.Nothing := by
    unfold output.Conn.plan at hplan
    rcases hst with h | h | h | h | h | h <;> rw [h] at hplan <;> exact hplan
  unfold output.Conn.plan_open at hopen
  split at hopen
  · rename_i hni
    simp only [lift, bind_ok] at hopen
    obtain ⟨o, ho, hopen⟩ := bind_ok_inv hopen
    unfold output.Conn.plan_syn at ho
    split at ho
    · obtain rfl := ok_inj ho; unfold output.segment_or_nothing at hopen; cases ok_inj hopen
    · rename_i hne; exact absurd hni hne
  · obtain ⟨⟨r, _⟩, _, hopen⟩ := bind_ok_inv hopen; simp only [uncurry_apply_pair] at hopen
    split at hopen
    · exact hnew_ne { row with resend := r } hu hopen
    · unfold output.Conn.plan_owed at hopen
      obtain ⟨o, _, hopen⟩ := bind_ok_inv hopen
      cases o with
      | none => exact hnew_ne { row with resend := r } hu hopen
      | some _ =>
        obtain ⟨_, _, hopen⟩ := bind_ok_inv hopen
        split at hopen
        · obtain ⟨o1, _, hopen⟩ := bind_ok_inv hopen
          cases o1 <;> cases ok_inj hopen
        · cases ok_inj hopen

/-! ## 3. `offer_none_quiet` and `choose_len_none_quiet` -/

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem hold_quiet_timers {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (eff eff2 : U64) (row row' : conn.Conn B E)
    (heff : eff.val ≤ eff2.val)
    (hrto : 1000 ≤ row.rtt.rto.val)
    (hack_gt : row.timers.ack ≠ seq.FAR → eff.val < row.timers.ack.val)
    (h4_gt : eff.val < seq.FAR.val →
      eff.val < row.timers.retransmit.val ∧ eff.val < row.timers.ack.val ∧
      eff.val < row.timers.time_wait.val ∧ eff.val < row.timers.idle.val)
    (h : output.Conn.hold iR iM eR eM row eff2 = ok row') :
    row'.owes = row.owes ∧
    (eff.val < seq.FAR.val → eff.val < row'.timers.wake.val) ∧
    (row'.timers.ack ≠ seq.FAR → eff.val < row'.timers.ack.val) := by
  unfold output.Conn.hold at h
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨⟨s_st, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨t_pre, ht_pre, h⟩ := bind_ok_inv h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨ht_eq, ht_wake⟩ := timers_settle_wake t_pre t ht
  have hs1_p : self1.owes = row.owes ∧ self1.timers.retransmit = row.timers.retransmit ∧
      self1.timers.ack = row.timers.ack ∧ self1.timers.time_wait = row.timers.time_wait ∧
      self1.timers.idle = row.timers.idle ∧
      (eff.val < seq.FAR.val → eff.val < self1.timers.persist.val) := by
    unfold output.Conn.arm_persist at hs1
    split at hs1
    · obtain rfl := ok_inj hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => hlt⟩
    · obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      split at hs1
      · obtain rfl := ok_inj hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, fun hlt => hlt⟩
      · obtain ⟨b_ap, hb_ap, hs1⟩ := bind_ok_inv hs1
        split at hs1
        · obtain ⟨rto_v, hrto_v, hs1⟩ := bind_ok_inv hs1
          simp only [lift, bind_ok] at hs1
          obtain rfl := ok_inj hs1
          have hrto_pos : 0 < rto_v.val := by
            obtain ⟨r_ms, hr_ms, hr_msv⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec iR iM eR eM row
            rw [hr_ms] at hrto_v; obtain rfl := ok_inj hrto_v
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
          have hne_far : row.timers.persist ≠ seq.FAR := fun hf =>
            hnot_ap (by simp [hf])
          have hnot_r : ¬ (row.timers.persist.val ≤ eff2.val ∧ row.timers.persist.val < seq.FAR.val) := fun hr =>
            hnot_ap (by simp [hr])
          have hlt_far : row.timers.persist.val < seq.FAR.val := by
            have hb := TcpLayerTopTimersTickRow.u64_val_le_far row.timers.persist
            have hne_v : row.timers.persist.val ≠ seq.FAR.val := fun hv => hne_far (UScalar.eq_of_val_eq hv)
            omega
          omega
  have ht_pre_p : t_pre.retransmit = self1.timers.retransmit ∧ t_pre.ack = self1.timers.ack ∧
      t_pre.time_wait = self1.timers.time_wait ∧ t_pre.idle = self1.timers.idle ∧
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
  (row1.timers.ack ≠ seq.FAR → eff.val < row1.timers.ack.val) ∧
  (eff.val < seq.FAR.val →
    eff.val < row1.timers.retransmit.val ∧
    eff.val < row1.timers.ack.val ∧
    eff.val < row1.timers.time_wait.val ∧
    eff.val < row1.timers.idle.val ∧
    (eff.val < row1.timers.persist.val ∨
      (row1.owes = true ∧ row1.reset = conn.Reset.None ∧
        (row1.state = .Established ∨ row1.state = .FinWait1 ∨ row1.state = .FinWait2 ∨
          row1.state = .CloseWait ∨ row1.state = .Closing ∨ row1.state = .LastAck) ∧
        ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row1 = ok u ∧ 0 < u.val))) ∧
  (HasFourTuple row1.state → 1000 ≤ row1.rtt.rto.val) ∧
  (HasFourTuple row1.state → row1.state ≠ .SynSent → row1.state ≠ .TimeWait →
    row1.agreed.send_mss.val ≤ 1460) ∧
  (row1.state ≠ .Closed → row1.reset = conn.Reset.None) ∧
  row1.timers.wake.val =
    min row1.timers.retransmit.val
      (min row1.timers.ack.val
        (min row1.timers.time_wait.val
          (min row1.timers.persist.val row1.timers.idle.val)))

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
  have ht : row1.timers = conn.Timers.NONE := by rw [hrow1]
  have hs : row1.state = conn.State.Closed := by rw [hrow1]
  unfold TickedQuiet
  rw [ht, hs]
  refine ⟨fun hne => ?_, fun hlt => ?_, fun hft => by simp [HasFourTuple] at hft,
    fun hft => by simp [HasFourTuple] at hft, fun hne => (hne rfl).elim, by simp [conn.Timers.NONE]⟩
  · exact (hne (by simp [conn.Timers.NONE])).elim
  · simp only [conn.Timers.NONE]
    exact ⟨hlt, hlt, hlt, hlt, Or.inl hlt⟩

/-- `offerTail` returning `none` on a row that is quiet at `eff` (with nothing owed on the
host and room for it) leaves a row that owes nothing and is quiet past `eff`. -/
private theorem offerTail_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row1 : conn.Conn Bf Rn)
    (back0 : Option (conn.Conn Bf Rn) → Rw)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row1, back0))
    (heff_le : eff.val ≤ max s.clock.val now.val)
    (hq : TickedQuiet mem eff row1)
    (h : offerTail mem s at_ now row1 back0 = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row'.timers.wake.val) ∧
      (row'.timers.ack ≠ seq.FAR → eff.val < row'.timers.ack.val) := by
  obtain ⟨hack1, hwake1, hrto1, hmss1, _, hweq1⟩ := hq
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
        rw [step_clock_eq] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst)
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
          have h1 : s.clock.val < now.val := hlt
          exact le_trans heff_le (Nat.max_le.mpr ⟨by omega, le_refl _⟩)
        · rename_i hge; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hieff)
          have h1 : ¬ s.clock.val < now.val := hge
          exact le_trans heff_le (Nat.max_le.mpr ⟨le_refl _, by omega⟩)
      obtain ⟨⟨res, row3, b5_built⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      rw [hrow1_id] at hplan
      have hnone_plan : (res &&& 1#u8) = 0#u8 ∧ s1.rows = back0 (some row3) := by
        split at h
        · rename_i hr0; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact ⟨by rw [hr0]; decide, rfl⟩
        · split at h
          · simp only [lift, bind_ok] at h
            split at h
            · rename_i hb0; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact ⟨hb0, rfl⟩
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases (Prod.mk.inj (ok_inj h)).1
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases (Prod.mk.inj (ok_inj h)).1
      obtain ⟨hbit0, hs1_rows⟩ := hnone_plan
      obtain ⟨_, hread3⟩ := hRows.2.1 s.rows at_ row1 back0 hmut row3
      have hslot3 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row3) := by
        rw [hs1_rows, hread3 at_]; simp
      -- Analyze `plan_row` returning `(res, row3, _)` with `(res &&& 1#u8) = 0#u8`
      unfold plan_row at hplan
      obtain ⟨bsyn, hbsyn, hplan⟩ := bind_ok_inv hplan
      obtain ⟨row_p, hrow_p, hplan⟩ := bind_ok_inv hplan
      have hrp_f : row_p.state = row1.state ∧ row_p.now = row1.now ∧ row_p.timers = row1.timers ∧
          row_p.agreed = row1.agreed ∧ row_p.rtt = row1.rtt ∧ row_p.reset = row1.reset ∧
          (row1.state ≠ .SynSent → row1.state ≠ .SynReceived → row_p = row1) := by
        cases bsyn with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrow_p
          obtain rfl := ok_inj hrow_p
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
        | true =>
          simp only [↓reduceIte] at hrow_p
          have hsyn_st : row1.state = .SynSent ∨ row1.state = .SynReceived := by
            unfold user.Conn.syn_unsent at hbsyn
            obtain ⟨b0, _, hbsyn⟩ := bind_ok_inv hbsyn
            split at hbsyn
            · obtain ⟨b1, hb1, hbsyn⟩ := bind_ok_inv hbsyn
              cases hst : row1.state <;> rw [hst] at hb1 <;> obtain rfl := ok_inj hb1 <;>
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
          obtain ⟨r_seat, hr_seat, hrow_p⟩ := bind_ok_inv hrow_p
          obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
          obtain rfl := ok_inj hrow_p
          unfold user.Conn.seat_iss at hr_seat
          simp only [lift, bind_ok] at hr_seat
          obtain ⟨_, _, hr_seat⟩ := bind_ok_inv hr_seat
          split at hr_seat
          · obtain ⟨_, _, hr_seat⟩ := bind_ok_inv hr_seat
            obtain rfl := ok_inj hr_seat
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h1 h2 => by rcases hsyn_st with h | h <;> contradiction⟩
          · obtain rfl := ok_inj hr_seat
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun h1 h2 => by rcases hsyn_st with h | h <;> contradiction⟩
      have hor1_ne : ∀ fl : U8, ((fl ||| 1#u8) &&& 1#u8) ≠ 0#u8 := by
        intro fl h0
        have hb := congrArg (fun x : U8 => x.bv[0]) h0
        simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or] at hb
        have h10 : (1#u8).bv[0] = true := by decide
        have h00 : (0#u8).bv[0] = false := by decide
        rw [h10, h00] at hb; simp at hb
      obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
      cases p with
      | Segment pl =>
        dsimp only at hplan
        have hbuild_absurd : ∀ (c_b : conn.Conn Bf Rn) (i_now_p : U64) (fl_in : U8),
            (do
              let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst { c_b with now := i_now_p } pl
              match o with
              | none => ok (fl_in, { c_b with now := i_now_p }, s.built)
              | some b1 => ok (fl_in ||| 1#u8, { c_b with now := i_now_p }, b1)) = ok (res, row3, b5_built) →
            False := by
          intro c_b i_now_p fl_in hdo
          obtain ⟨o_b, ho_b, hdo⟩ := bind_ok_inv hdo
          cases o_b with
          | some _ =>
            obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hdo)
            exact hor1_ne fl_in hbit0
          | none =>
            have htxt : pl.text.val ≤ 1460 := plan_text_le_1460 _ _ _ _ row_p pl
              (fun hft hns hntw => by
                rw [hrp_f.2.2.2.1]
                exact hmss1 (hrp_f.1 ▸ hft) (hrp_f.1 ▸ hns) (hrp_f.1 ▸ hntw)) hp
            exact build_some_of_text_le _ _ _ _ { c_b with now := i_now_p } pl htxt ho_b
        split at hplan
        · simp only [lift, bind_ok] at hplan
          split at hplan
          · obtain ⟨⟨allow, row2⟩, hcr, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
            obtain ⟨fl0, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨fl1, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨al', r2', hcr', hcr_f, hcr_t⟩ :=
              TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec _ _ _ _ row_p eff2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
            cases allow with
            | true =>
              simp only [↓reduceIte] at hplan
              obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
              exact False.elim (hbuild_absurd row2 i_now_p fl1 hplan)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hplan
              have hr2_timers : row2.timers = row_p.timers := by
                obtain ⟨_, _, _, _, _, rfl⟩ := hcr_f rfl; rfl
              obtain ⟨b_p, hb_p, hplan⟩ := bind_ok_inv hplan
              cases b_p with
              | true =>
                simp only [↓reduceIte] at hplan
                obtain ⟨t_p, ht_p, hplan⟩ := bind_ok_inv hplan
                have hr3_eq : row3 = { row2 with owes := false, timers := t_p } :=
                  (Prod.mk.inj (Prod.mk.inj (ok_inj hplan)).2).1.symm
                obtain ⟨htp_eq, htp_wake⟩ := timers_settle_wake _ t_p ht_p
                refine ⟨row3, hslot3, by rw [hr3_eq], fun hlt => ?_, fun hne => ?_⟩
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
                simp only [Bool.false_eq_true, ↓reduceIte] at hplan
                have hr3_eq : row3 = { row2 with owes := false } :=
                  (Prod.mk.inj (Prod.mk.inj (ok_inj hplan)).2).1.symm
                have hpers_gt : eff.val < seq.FAR.val → eff.val < row2.timers.persist.val := by
                  intro hlt
                  unfold seq.reached at hb_p
                  have hf := ok_inj hb_p
                  have hle := TcpLayerTopTimersTickRow.u64_val_le_far row2.timers.persist
                  by_cases h1 : row2.timers.persist.val ≤ eff2.val
                  · by_cases h2 : row2.timers.persist.val < seq.FAR.val
                    · simp [UScalar.le_equiv, UScalar.lt_equiv, h1, h2] at hf
                    · omega
                  · omega
                refine ⟨row3, hslot3, by rw [hr3_eq], fun hlt => ?_, fun hne => ?_⟩
                · obtain ⟨h1, h2, h3, h4, _⟩ := hwake1 hlt
                  have h5 := hpers_gt hlt
                  rw [hr3_eq]; dsimp only; rw [hr2_timers, hrp_f.2.2.1, hweq1]
                  rw [hr2_timers, hrp_f.2.2.1] at h5
                  omega
                · rw [hr3_eq] at hne ⊢; dsimp only at hne ⊢
                  rw [hr2_timers, hrp_f.2.2.1] at hne ⊢
                  exact hack1 hne
          · obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
            exact False.elim (hbuild_absurd row_p i_now_p 0#u8 hplan)
        · simp only [lift, bind_ok] at hplan
          obtain ⟨i_now_p, _, hplan⟩ := bind_ok_inv hplan
          exact False.elim (hbuild_absurd row_p i_now_p 0#u8 hplan)
      | Held =>
        obtain ⟨row_h, hhold, hplan⟩ := bind_ok_inv hplan
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
        have hft_p : HasFourTuple row_p.state := by
          by_contra hn
          have hcl_li : row_p.state = .Closed ∨ row_p.state = .Listen := by
            cases hs : row_p.state <;> simp [HasFourTuple, hs] at hn ⊢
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
        refine ⟨row3, hslot3, hhp.1, fun hlt => by exact hhp.2.1 hlt,
          fun hne => by exact hhp.2.2 hne⟩
      | Nothing =>
        obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan)
        have hwake_not_pers : eff.val < seq.FAR.val → eff.val < row_p.timers.wake.val := by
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
            exact plan_ne_nothing_of_unsent_pos
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              row1 u hopen_st hu hu_pos hp
        refine ⟨{ row_p with owes := false }, hslot3, rfl,
          fun hlt => by dsimp only; exact hwake_not_pers hlt,
          fun hne => by dsimp only at hne ⊢; rw [hrp_f.2.2.1] at hne ⊢; exact hack1 hne⟩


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
    (hnotdef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hwf : QuietRowWf lwE s0.clock row)
    (heff : s0.clock.val ≤ eff.val)
    (hnow : now.val ≤ eff.val)
    (h : Tcp.offer_after_tick mem s0 at_ now eff = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row'.timers.wake.val) ∧
      (row'.timers.ack ≠ seq.FAR → eff.val < row'.timers.ack.val) := by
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
  have hto := (TcpLayerTopTimersBurstRows.tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hnotdef htk).1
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
    (hnotdef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hwf : QuietRowWf lwE s.clock row)
    (h : Tcp.offer mem s at_ now = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (max s.clock.val now.val < seq.FAR.val → max s.clock.val now.val < row'.timers.wake.val) ∧
      (row'.timers.ack ≠ seq.FAR → max s.clock.val now.val < row'.timers.ack.val) := by
  let eff := effNow s now
  have heff_v : eff.val = max s.clock.val now.val := by rw [effNow_val, Nat.max_comm]
  suffices hsuf : ∃ row', mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row'.timers.wake.val) ∧
      (row'.timers.ack ≠ seq.FAR → eff.val < row'.timers.ack.val) by
    obtain ⟨row', h1, h2, h3, h4⟩ := hsuf
    exact ⟨row', h1, h2, fun hlt => by rw [← heff_v]; exact h3 (heff_v ▸ hlt),
      fun hne => by rw [← heff_v]; exact h4 hne⟩
  unfold Tcp.offer at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  by_cases hwfar : row.timers.wake < seq.FAR
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff1, heff1, h⟩ := bind_ok_inv h
    have heff1_eq : eff1 = eff := by
      apply UScalar.eq_of_val_eq; rw [heff_v]
      split at heff1
      · rename_i hlt; obtain rfl := ok_inj heff1; have : now.val < s.clock.val := hlt; omega
      · rename_i hge; obtain rfl := ok_inj heff1; have : ¬ now.val < s.clock.val := hge; omega
    subst heff1_eq
    by_cases hle : row.timers.wake <= eff
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      exact offer_after_tick_none_quiet mem hRows lwE ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff row howed hcap
        (by change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ = _
            rw [hread0 at_]; simp)
        hnotdef hwf (by rw [heff_v]; exact Nat.le_max_left _ _) (by rw [heff_v]; exact Nat.le_max_right _ _) h
    · simp only [hle, ↓reduceIte] at h
      have hw_gt : eff.val < row.timers.wake.val := by
        have : ¬ row.timers.wake.val ≤ eff.val := hle; omega
      have hweq := hwf.wake_eq
      exact offerTail_none_quiet mem hRows s s1 at_ now eff row back0 howed hcap hmut0 (le_of_eq heff_v)
        ⟨fun _ => by omega, fun _ => ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩,
          fun hft => (hwf.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
          fun hft hns _ => hwf.send_mss_le hft hns, hwf.live_no_reset, hweq⟩ h
  · simp only [hwfar, ↓reduceIte] at h
    have hw_far : row.timers.wake.val = seq.FAR.val := by
      have hle : row.timers.wake.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
      have : ¬ row.timers.wake.val < seq.FAR.val := hwfar
      omega
    have hweq := hwf.wake_eq
    have hack_far : row.timers.ack = seq.FAR := by
      have hle : row.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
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
    (h : offerTail mem s at_ now row back0 = ok (none, s1)) :
    s1.owed = s.owed := by
  unfold offerTail at h
  split at h
  · obtain ⟨⟨_, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
      · split at h
        · simp only [lift, bind_ok] at h
          split at h
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases (Prod.mk.inj (ok_inj h)).1
        · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      unfold Tcp.offer_reset at h
      obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
      dsimp only at h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
      · obtain ⟨⟨_, s_st⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        have hst_o : s_st.owed = s.owed := by
          rw [step_clock_eq] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst); unfold stepped; split <;> rfl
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
    (h : Tcp.offer_after_tick mem s0 at_ now eff = ok (none, s1)) :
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
    (h : Tcp.offer mem s at_ now = ok (none, s1)) :
    s1.owed = s.owed := by
  unfold Tcp.offer at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); rfl
  | some row =>
    by_cases hwfar : row.timers.wake < seq.FAR
    · simp only [hwfar, ↓reduceIte] at h
      obtain ⟨eff, _, h⟩ := bind_ok_inv h
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        exact offer_after_tick_none_owed mem hRows ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff h
      · simp only [hle, ↓reduceIte] at h
        exact offerTail_none_owed mem hRows s s1 at_ now row back0 h
    · simp only [hwfar, ↓reduceIte] at h
      exact offerTail_none_owed mem hRows s s1 at_ now row back0 h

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
    (hdef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : offerTail mem s at_ now row back0 = ok (none, s1)) :
    (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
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
        rw [step_clock_eq] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst)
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
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨res, row3, _⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hnone_p : (res &&& 1#u8) = 0#u8 ∧ s1.rows = back0 (some row3) := by
        split at h
        · rename_i hr0; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact ⟨by rw [hr0]; decide, rfl⟩
        · split at h
          · simp only [lift, bind_ok] at h
            split at h
            · rename_i hb0; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h); exact ⟨hb0, rfl⟩
            · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases (Prod.mk.inj (ok_inj h)).1
          · obtain ⟨_, _, h⟩ := bind_ok_inv h; cases (Prod.mk.inj (ok_inj h)).1
      obtain ⟨hbit0, hs1_rows⟩ := hnone_p
      obtain ⟨_, hread3⟩ := hRows.2.1 s.rows at_ row back0 hmut row3
      rw [hs1_rows, hread3 at_] at hrow'; simp at hrow'; subst hrow'
      have hcm3 : (row3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        unfold plan_row at hplan
        obtain ⟨bsyn, _, hplan⟩ := bind_ok_inv hplan
        obtain ⟨row_p, hrow_p, hplan⟩ := bind_ok_inv hplan
        have hcmp : row_p.cold_mask = row.cold_mask := by
          split at hrow_p
          · unfold seat_syn_iss at hrow_p
            obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
            obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
            obtain ⟨r_seat, hr_seat, hrow_p⟩ := bind_ok_inv hrow_p
            obtain ⟨_, _, hrow_p⟩ := bind_ok_inv hrow_p
            obtain rfl := ok_inj hrow_p
            unfold user.Conn.seat_iss at hr_seat
            simp only [lift, bind_ok] at hr_seat
            obtain ⟨_, _, hr_seat⟩ := bind_ok_inv hr_seat
            split at hr_seat
            · obtain ⟨_, _, hr_seat⟩ := bind_ok_inv hr_seat; obtain rfl := ok_inj hr_seat; rfl
            · obtain rfl := ok_inj hr_seat; rfl
          · obtain rfl := ok_inj hrow_p; rfl
        have hor1_ne : ∀ fl : U8, ((fl ||| 1#u8) &&& 1#u8) ≠ 0#u8 := by
          intro fl h0
          have hb := congrArg (fun x : U8 => x.bv[0]) h0
          simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or] at hb
          have h10 : (1#u8).bv[0] = true := by decide
          have h00 : (0#u8).bv[0] = false := by decide
          rw [h10, h00] at hb; simp at hb
        obtain ⟨p, _, hplan⟩ := bind_ok_inv hplan
        cases p with
        | Segment _ =>
          dsimp only at hplan
          split at hplan
          · simp only [lift, bind_ok] at hplan
            split at hplan
            · obtain ⟨⟨allow, row2⟩, hcr, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
              obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
              obtain ⟨fl1, _, hplan⟩ := bind_ok_inv hplan
              have hdef2 : (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row_p.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
                unfold arrive.Conn.check_retrans_r1_r2 at hcr
                obtain ⟨⟨_, _⟩, _, hcr⟩ := bind_ok_inv hcr; simp only [uncurry_apply_pair] at hcr
                split at hcr
                · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcr); rfl
                · obtain ⟨_, _, hcr⟩ := bind_ok_inv hcr
                  split at hcr
                  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcr); rfl
                  · obtain ⟨_, _, hcr⟩ := bind_ok_inv hcr
                    obtain ⟨_, _, hcr⟩ := bind_ok_inv hcr
                    split at hcr
                    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcr); rfl
                    · split at hcr
                      · obtain ⟨⟨_, _⟩, _, hcr⟩ := bind_ok_inv hcr; simp only [uncurry_apply_pair] at hcr
                        obtain ⟨s_ref, href, hcr⟩ := bind_ok_inv hcr
                        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcr)
                        exact (TcpLayerTopTimersBurstRows.refresh_cold_mask_spec _ _ _ _ _ _ href).2
                      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcr); rfl
              cases allow with
              | true =>
                simp only [↓reduceIte] at hplan
                obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
                obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
                cases o with
                | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); rw [hdef2, hcmp]
                | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact False.elim (hor1_ne fl1 hbit0)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hplan
                obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
                split at hplan
                · obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
                  obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); rw [hdef2, hcmp]
                · obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); rw [hdef2, hcmp]
            · obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
              obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
              cases o with
              | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); rw [hcmp]
              | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact False.elim (hor1_ne 0#u8 hbit0)
          · obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
            obtain ⟨o, _, hplan⟩ := bind_ok_inv hplan
            cases o with
            | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); rw [hcmp]
            | some _ => simp only [lift, bind_ok] at hplan; obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact False.elim (hor1_ne 0#u8 hbit0)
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
          have hap_cm : s_ap.cold_mask = row_p.cold_mask := by
            unfold output.Conn.arm_persist at hap
            split at hap
            · obtain rfl := ok_inj hap; rfl
            · obtain ⟨_, _, hap⟩ := bind_ok_inv hap
              split at hap
              · obtain rfl := ok_inj hap; rfl
              · obtain ⟨_, _, hap⟩ := bind_ok_inv hap
                split at hap
                · obtain ⟨_, _, hap⟩ := bind_ok_inv hap; simp only [lift, bind_ok] at hap
                  obtain rfl := ok_inj hap; rfl
                · obtain rfl := ok_inj hap; rfl
          rw [hap_cm, hcmp]
        | Nothing => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hplan); rw [hcmp]
      rw [hcm3]; exact hdef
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
    (hdef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : Tcp.offer_after_tick mem s0 at_ now eff = ok (none, s1)) :
    (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s0.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  obtain ⟨⟨⟨reported, advised, relisten⟩, row1⟩, htk, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hres, hrow1⟩ :=
    TcpLayerTopTimersBurstRows.tick_if_not_deferred_deferred _ _ _ _ eff row row1 _ hdef htk
  obtain ⟨rfl, rfl, rfl⟩ : reported = false ∧ advised = false ∧ relisten = false := by
    simp only [Prod.mk.injEq] at hres; exact hres
  obtain ⟨⟨t, b⟩, ht, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have htb : t = back0 (some row) := by
    rw [← hrow1]; split at ht <;> exact (Prod.mk.inj (ok_inj ht)).1.symm
  subst htb
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
  simp only [Bool.false_eq_true, ↓reduceIte] at hself1
  have hs1 := ok_inj hself1
  have hrows1 : self1.rows = back0 (some row) := by rw [← hs1]
  obtain ⟨_, hread1⟩ := hRows.2.1 s0.rows at_ row back0 hmut0 row
  obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
  rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
  have hat1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row self1.rows at_ = ok (some row) := by
    rw [hrows1, hread1 at_]; simp
  rw [hat1] at hrow2; obtain rfl := ok_inj hrow2
  exact offerTail_none_preserves_deferred mem hRows self1 s1 at_ now row row' back2
    (by rw [← hs1]; exact howed) (fun sl hsl => hcap sl (by rw [← hs1] at hsl; exact hsl))
    hmut2 hrow' hdef h

/-- If a row at `at_` has `COLD_DEFERRED` set before `Tcp.offer` returns `none` (with `owed_len = 0`
and `0 < cap`), then the resulting row at `at_` STILL has `COLD_DEFERRED` set. -/
private theorem offer_none_preserves_deferred
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row row' : conn.Conn Bf Rn)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hrow' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row'))
    (hdef : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (h : Tcp.offer mem s at_ now = ok (none, s1)) :
    (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  unfold Tcp.offer at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  by_cases hwfar : row.timers.wake < seq.FAR
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff, _, h⟩ := bind_ok_inv h
    by_cases hle : row.timers.wake <= eff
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
      Tcp.choose_len_loop0 mem s now count at_ seen = ok (none, s1) →
      ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j = ok (some row) →
        ((row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
         ∀ r0, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r0) →
           (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
        row.owes = false ∧
        (max s.clock.val now.val < seq.FAR.val → max s.clock.val now.val < row.timers.wake.val) ∧
        (row.timers.ack ≠ seq.FAR → max s.clock.val now.val < row.timers.ack.val) := by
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
        have hloop' : Tcp.choose_len_loop0 mem s2 now count nextAt seen1 = ok (none, s1) := by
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
                Tcp.choose_len_loop0 mem sa now count a0 s0 = ok (none, sb) →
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
                    have hl' : Tcp.choose_len_loop0 mem sc now count na s0' = ok (none, sb) := by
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
            rw [hmut0, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hoff)
            rw [hRows.2.2.2 s.rows j _ hmut0, hrow0] at hrow1; cases ok_inj hrow1
          | some r0 =>
            have hwf0 := huv j r0 hj (by unfold cycDist; simp; omega) hrow0
            have hnd0 : (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
              rcases hnd_row with hnd_f | hnd_i
              · by_contra hne
                exact offer_none_preserves_deferred mem hRows s s2 j now r0 row howed hcap hrow0 hrow1 hne hoff hnd_f
              · exact hnd_i r0 hrow0
            obtain ⟨row', hrow', how', hw', ha'⟩ := offer_none_quiet mem hRows lwE s s2 j now r0 howed hcap hrow0 hnd0 hwf0 hoff
            rw [hrow'] at hrow1; obtain rfl := Option.some.inj (ok_inj hrow1)
            exact ⟨how', hw', ha'⟩
        · have hne_v : j.val ≠ at_.val := fun hv => hjeq (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j.val (hat hlt) hj hne_v hnv
          have hnd_next : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
              ∀ r0, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = ok (some r0) →
                (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
            rcases hnd_row with h1 | h2
            · exact Or.inl h1
            · exact Or.inr fun r0 hr0 => h2 r0 (by rw [← hother2 j hjeq]; exact hr0)
          have hih := ih s2 s1 now count nextAt seen1 (by omega) hcnt2' (fun _ => hnext_lt)
            (howed2.trans howed) hcap2 huv2 hloop' j row hj (by omega) hrow1 hnd_next
          have hmax_eq : max s2.clock.val now.val = max s.clock.val now.val := by omega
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
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
      Tcp.choose_len_loop1 mem s now count at_ seen = ok (none, s1) →
      ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j = ok (some row) →
        row.owes = false ∧
        (max s.clock.val now.val < seq.FAR.val → max s.clock.val now.val < row.timers.wake.val) ∧
        (row.timers.ack ≠ seq.FAR → max s.clock.val now.val < row.timers.ack.val) := by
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
        have hloop' : Tcp.choose_len_loop1 mem s2 now count nextAt seen1 = ok (none, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        have hnd2 : ∀ j' r', j'.val < count.val → cycDist count.val nextAt.val j'.val < count.val - seen1.val →
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j' = ok (some r') →
            (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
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
                Tcp.choose_len_loop1 mem sa now count a0 s0 = ok (none, sb) →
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
                    have hl' : Tcp.choose_len_loop1 mem sc now count na s0' = ok (none, sb) := by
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
          have hmax_eq : max s2.clock.val now.val = max s.clock.val now.val := by omega
          rw [hmax_eq] at hih
          exact hih
    · omega

private theorem walkRow_preserves_quiet_wf
    {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst}
    (clk : U64) (b : Bool) (r : conn.Conn Bf Rn) (hwf : QuietRowWf lwE clk r) :
    QuietRowWf lwE clk (TcpLayerTopTimersDeferred.walkRow b r) := by
  unfold TcpLayerTopTimersDeferred.walkRow
  split
  · unfold TcpLayerTopTimersDeferred.clrRow
    split
    · refine ⟨?_, hwf.live_no_reset, hwf.tw_only, hwf.wake_eq, hwf.idle_exact, hwf.send_mss_le, hwf.tw_buf_zero⟩
      refine ⟨hwf.burst.ka_ms_ok, hwf.burst.ut_ms_ok, hwf.burst.idle_off_iff, hwf.burst.idle_off_ka,
        hwf.burst.closed_wake, hwf.burst.listen_wake, hwf.burst.reopen_tw, hwf.burst.idle_exact, fun hft => ?_, hwf.burst.now_le⟩
      obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf.burst.ft hft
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
      rw [UScalar.val_and r.cold_mask conn.COLD_TX] at hv
      rw [hv]; exact a1 hct
    · exact hwf
  · exact hwf

private theorem walkRow_clears_deferred (r : conn.Conn Bf Rn) :
    ((TcpLayerTopTimersDeferred.walkRow true r).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
  simp only [↓reduceIte]
  split
  · have hbit : ((r.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).bv = 0#8 := by
      apply BitVec.eq_of_getElem_eq; intro k hk
      simp only [UScalar.bv_and, UScalar.bv_not, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases (conn.COLD_DEFERRED.bv[k]'hk) <;> simp
    have hv := congrArg BitVec.toNat hbit
    change ((r.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).val = 0 at hv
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
      (max s.clock.val now.val < seq.FAR.val → max s.clock.val now.val < row.timers.wake.val) ∧
      (row.timers.ack ≠ seq.FAR → max s.clock.val now.val < row.timers.ack.val) := by
  obtain ⟨cs, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hprep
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
      (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    intro hzero i r hi hr
    by_cases hcl_st : r.state = .Closed
    · exact ((hRows.slot_wf i r ⟨count, hcnt, hi, hr⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcl_st).2.2
    · by_contra hne
      exact hRel.host_queue.deferred_rows_sync ⟨i, r, ⟨count, hcnt, hi, hr⟩, hcl_st, hne⟩ hzero
  intro j row hslot hnotdef
  obtain ⟨n', hn', hj', hrow'⟩ := hslot
  unfold Tcp.choose_len at hcl
  split at hcl
  · -- `s.owed_len > 0 ∨ s.deferred_mask ≠ 0`
    rw [step_clock_eq, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    let eff := effNow s now
    let s_st := stepped s now
    have hclk_st : s_st.clock = eff := stepped_clock s now
    have heff_v : eff.val = max s.clock.val now.val := by rw [effNow_val, Nat.max_comm]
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
          (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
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
      have hnd_row : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
          ∀ r0, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s2.rows j = ok (some r0) →
            (r0.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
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
      have hmax2 : max s2.clock.val now.val = max s.clock.val now.val := by rw [hclk2, heff_v]; omega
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
  have hmax_lt : max s.clock.val now.val < seq.FAR.val := by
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
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hprep
  obtain ⟨_, _, _, hnone⟩ := choose_len_facts mem laws.rows s s' now none count hcnt hcl
  obtain ⟨hclk'_le, _, hdef_clk', _, _⟩ := hnone rfl
  have hrclk : (tcpHostForm config.receive_bytes key).clock l now = max s.clock.val now.val := by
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

#print axioms build_some_of_plan
#print axioms prepare_none_quiet
#print axioms progress_clause4_quiet
#print axioms prepare_none_onTime
#print axioms prepare_none_not_due

end TcpLayerTopTimersQuiet
