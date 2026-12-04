import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Effect.Tcp.StepClock
/-! # Phase 4: `.Reset` fallback continuations of `Layer.prepare` (`timerResetColdFallback`)

Supplies the reset fallback continuation for `TcpLayerTopAssemblyDischarges`.
whenever `(tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')` selects
`s'.prepared = .Reset` (including when `s` started with `s.owed_len = 0` and a
row's `Tcp.offer_reset` queued a pending reset, or when `DEFERRED_OWED` was
active at `effNow s now` and `Tcp.choose_rows_cold` fell back to the owed reset
queue), `s'` has `0 < s'.owed_len.val`, `s'.clock = effNow s now`,
`s'.deferred_mask ≠ 0#u8 → s'.deferred_at = effNow s' now`, and `hd` was built
from `s'.owed[s'.owed_start]` with `hd.len = owedHdrLen head`. Feeding those
exact readback facts into `TcpLayerTopTimersProgressWrap.prepare_selected_reset`
discharges the payload bound and all three `Layer` continuations (`emit`,
`unsent`, `deferred`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersReset (owedHdrLen)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopTimersColdReset

private theorem fixed_len_add_12 :
    fictionet_proto_tcp.segment.FIXED_LEN + 12#usize = ok 32#usize := by
  have h20 : fictionet_proto_tcp.segment.FIXED_LEN.val = 20 := by
    unfold fictionet_proto_tcp.segment.FIXED_LEN
    rfl
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec
    (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize) (by rw [h20]; scalar_tac))
  rw [hz]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  have h12 : (12#usize).val = 12 := rfl
  have h32 : (32#usize).val = 32 := rfl
  omega

private theorem effNow_of_le {M Bf Rn Rw Ow : Type}
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (hle : now.val ≤ s.clock.val) :
    effNow s now = s.clock :=
  TcpLayerStepClock.effNow_of_le s now (Nat.le_trans (TcpLayerStepClock.callTime_le now) hle)

private theorem effNow_sandwich {M Bf Rn Rw Ow : Type}
    (cur next : Tcp M Bf Rn Rw Ow) (now : U64)
    (hlo : cur.clock.val ≤ next.clock.val)
    (hhi : next.clock.val ≤ max cur.clock.val (callTime now)) :
    effNow next now = effNow cur now := by
  apply UScalar.eq_of_val_eq
  rw [effNow_val, effNow_val]
  omega

private theorem maybe_clear_deferred_readback {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (eff : U64) (n : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hmcd : Tcp.maybe_clear_deferred mem s eff = ok s1) :
    s1.clock = s.clock ∧
    s1.owed_len = s.owed_len ∧
    (s1.deferred_mask ≠ 0#u8 → s1.deferred_at = eff) ∧
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows = ok n := by
  unfold Tcp.maybe_clear_deferred at hmcd
  by_cases hne : (s.deferred_at != eff) = true
  · simp only [hne, ↓reduceIte] at hmcd
    obtain ⟨t', ht', hc', _⟩ :=
      TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s (fun _ => ⟨n, hcnt⟩)
    rw [ht'] at hmcd
    obtain rfl := ok_inj hmcd
    exact ⟨rfl, rfl, fun h0 => absurd rfl h0, hc'.trans hcnt⟩
  · have hne_f : (s.deferred_at != eff) = false := Bool.eq_false_iff.mpr hne
    simp only [hne_f, Bool.false_eq_true, ↓reduceIte] at hmcd
    obtain rfl := ok_inj hmcd
    have heq : s.deferred_at = eff := by
      by_contra hdiff
      exact hne (bne_iff_ne.mpr hdiff)
    exact ⟨rfl, rfl, fun _ => heq, hcnt⟩

private theorem owe_with_ts_reset_some {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s2 : Tcp M Bf Rn Rw Ow} (ends : conn.Ends) (sq : U32) (tos : U8)
    (hop : Option U8) (ts_p : Bool) (ts_v ts_e : U32)
    (hroom : ¬ (s.owed_len >= Slice.len ((owedLaw laws).view s.owed)))
    (h : Tcp.owe_with_ts mem s ends (.Reset sq) tos hop ts_p ts_v ts_e = ok s2) :
    0 < s2.owed_len.val ∧
    s2.clock = s.clock ∧
    s2.deferred_mask = s.deferred_mask ∧
    s2.deferred_at = s.deferred_at := by
  obtain ⟨_, hm0, _⟩ := (owedLaw laws).as_mut s.owed
  unfold Tcp.owe_with_ts at h
  obtain ⟨⟨places, _⟩, hm, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [hm0] at hm
  obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hm)
  simp only [hroom, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  have hiv : i.val = s.owed_len.val + 1 := add_ok s.owed_len 1#usize i hi
  exact ⟨by dsimp only; omega, rfl, rfl, rfl⟩

private theorem offer_reset_some_readback {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    {s s1 : Tcp M Bf Rn Rw Ow} (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s1)) :
    0 < s1.owed_len.val ∧
    s1.clock = effNow s now ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    ∃ head,
      Slice.index_usize ((owedLaw laws).view s1.owed) s1.owed_start = ok head ∧
      len = owedHdrLen head := by
  unfold Tcp.offer_reset at h
  rw [(owedLaw laws).as_ref, bind_ok] at h
  dsimp only at h
  by_cases hge : s.owed_len >= Slice.len ((owedLaw laws).view s.owed)
  · simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  · simp only [hge, ↓reduceIte, TcpLayerStepClock.step_clock_clockAt, bind_ok, uncurry_apply_pair] at h
    let s0 := stepped s now
    have hs0_clk : s0.clock = effNow s now := stepped_clock s now
    have hs0_owed : (stepped s now).owed = s.owed := by unfold stepped; split <;> rfl
    have hs0_len : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    have hs0_dm : s0.deferred_mask = s.deferred_mask := by unfold s0 stepped; split <;> rfl
    have hs0_da : s0.deferred_at = s.deferred_at := by unfold s0 stepped; split <;> rfl
    obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases o0 with
    | none => cases (Prod.mk.inj (ok_inj h)).1
    | some row =>
      cases hr : row.reset with
      | None =>
        simp only [hr] at h
        cases (Prod.mk.inj (ok_inj h)).1
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        simp only [hr] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨self2, hself2, h⟩ := bind_ok_inv h
        obtain ⟨hpos2, hclk2, hdm2, hda2⟩ :=
          owe_with_ts_reset_some mem laws ends sq tos hop ts_p ts_v ts_e
            (by dsimp only; rw [hs0_len, hs0_owed]; exact hge) hself2
        rw [(owedLaw laws).as_ref, bind_ok] at h
        obtain ⟨head, headAt, h⟩ := bind_ok_inv h
        cases hts : head.ts_present with
        | false =>
          simp only [hts, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain rfl := (Option.some.inj hlen).symm
          exact ⟨hpos2, hclk2.trans hs0_clk, hdm2.trans hs0_dm, hda2.trans hs0_da,
            head, headAt, by simp [owedHdrLen, hts]⟩
        | true =>
          simp only [hts, ↓reduceIte, fixed_len_add_12, bind_ok] at h
          obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain rfl := (Option.some.inj hlen).symm
          exact ⟨hpos2, hclk2.trans hs0_clk, hdm2.trans hs0_dm, hda2.trans hs0_da,
            head, headAt, by simp [owedHdrLen, hts]⟩

private theorem offer_tail_reset_readback {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (h : TcpLayerTopTimersProgress.offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (some len, s1))
    (hreset : s1.prepared = .Reset) :
    0 < s1.owed_len.val ∧
    s1.clock = effNow s now ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    ∃ head,
      Slice.index_usize ((owedLaw laws).view s1.owed) s1.owed_start = ok head ∧
      len = owedHdrLen head := by
  unfold TcpLayerTopTimersProgress.offerTail at h
  cases howes : row.owes with
  | false =>
    simp only [howes, Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | true =>
    simp only [howes, ↓reduceIte] at h
    obtain ⟨⟨_, b1⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · cases (Prod.mk.inj (ok_inj h)).1
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        cases hreset
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hpos, hclk, hdm, hda, head⟩ := offer_reset_some_readback mem laws at_ now len h
      exact ⟨hpos, by simpa [effNow] using hclk, hdm, hda, head⟩

private theorem offer_some_reset_readback {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s1))
    (hreset : s1.prepared = .Reset) :
    0 < s1.owed_len.val ∧
    s1.clock = effNow s now ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    ∃ head,
      Slice.index_usize ((owedLaw laws).view s1.owed) s1.owed_start = ok head ∧
      len = owedHdrLen head := by
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, _, hmut0⟩ := laws.rows.1 s.rows at_
  rw [hmut0, bind_ok] at h
  simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heff_eq : eff = effNow s now := by
        apply UScalar.eq_of_val_eq
        rw [effNow_val]
        split at heff
        · rename_i hlt
          obtain rfl := ok_inj heff
          have : (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now
          omega
        · rename_i hge
          obtain rfl := ok_inj heff
          have : ¬ ((TcpLayerStepClock.clockAt now).val < s.clock.val) := hge
          have := TcpLayerStepClock.clockAt_val now
          omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        unfold Tcp.offer_after_tick at h
        obtain ⟨_, hread0⟩ := laws.rows.2.1 s.rows at_ row back0 hmut0 row
        have hat0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (some row)) at_ =
            ok (some row) := by
          rw [hread0 at_]
          simp
        obtain ⟨_, _, hrow_a, hmut_a⟩ := laws.rows.1 (back0 (some row)) at_
        rw [hmut_a, bind_ok] at h
        simp only [uncurry_apply_pair] at h
        rw [hat0] at hrow_a
        obtain rfl := ok_inj hrow_a
        obtain ⟨⟨⟨_, _, _⟩, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
        have hself1_fields :
            self1.clock = eff ∧ self1.deferred_mask = s.deferred_mask ∧
              self1.deferred_at = s.deferred_at := by
          split at hself1
          · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
            simp only [uncurry_apply_pair] at hself1
            obtain rfl := ok_inj hself1
            obtain ⟨hs2, _, _, _⟩ :=
              TcpLayerTopTimersProgress.settle_listen_facts mem laws.rows _ self2 at_ _ hset
            rw [hs2]
            exact ⟨rfl, rfl, rfl⟩
          · obtain rfl := ok_inj hself1
            exact ⟨rfl, rfl, rfl⟩
        obtain ⟨o1, back1, _, hmut1⟩ := laws.rows.1 self1.rows at_
        rw [hmut1, bind_ok] at h
        simp only [uncurry_apply_pair] at h
        cases o1 with
        | none => cases (Prod.mk.inj (ok_inj h)).1
        | some r1 =>
          obtain ⟨hpos, hclk, hdm, hda, head⟩ :=
            offer_tail_reset_readback mem laws self1 s1 at_ now len r1 back1 h hreset
          have heff_self1 : effNow self1 now = effNow s now := by
            rw [TcpLayerStepClock.effNow_of_le self1 now (by
              rw [hself1_fields.1, heff_eq, effNow_val]
              exact Nat.le_max_left _ _)]
            exact hself1_fields.1.trans heff_eq
          exact ⟨hpos, hclk.trans heff_self1, hdm.trans hself1_fields.2.1,
            hda.trans hself1_fields.2.2, head⟩
      · simp only [hle, ↓reduceIte] at h
        exact offer_tail_reset_readback mem laws s s1 at_ now len row back0 h hreset
    · simp only [hwf] at h
      exact offer_tail_reset_readback mem laws s s1 at_ now len row back0 h hreset

private theorem choose_rows_cold_loop_none_readback {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (cur s3 : Tcp M Bf Rn Rw Ow) (eff : U64) (count at_ seen : Usize),
      count.val - seen.val ≤ fuel →
      cur.clock = eff →
      eff.val < seq.FAR.val →
      0 < cur.owed_len.val →
      Tcp.choose_rows_cold_loop mem cur eff count at_ seen = ok (none, s3) →
      0 < s3.owed_len.val ∧
      s3.clock = eff ∧
      s3.deferred_mask = cur.deferred_mask ∧
      s3.deferred_at = cur.deferred_at := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur s3 eff count at_ seen hfuel hclk hfar hpos hloop
    rw [Tcp.choose_rows_cold_loop] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
    exact ⟨hpos, hclk, rfl, rfl⟩
  | succ fuel ih =>
    intro cur s3 eff count at_ seen hfuel hclk hfar hpos hloop
    rw [Tcp.choose_rows_cold_loop] at hloop
    have hfix : TcpLayerStepClock.clockAt eff = eff := by
      have hmax : U64.max = 18446744073709551615 := U64.max_eq
      have hf : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
      exact TcpLayerStepClock.clockAt_of_lt _ (by omega)
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop
      simp only [uncurry_apply_pair] at hloop
      rw [← hfix] at hoff
      cases o0 with
      | none =>
        obtain ⟨hclk_lo, hclk_hi, how2, hdm2, hda2, _, _, _, _⟩ :=
          TcpLayerTopTimersProgress.offer_none_facts mem laws.rows cur s2 at_ eff hoff
        have := TcpLayerStepClock.callTime_le eff
        have hs2_clk : s2.clock = eff :=
          UScalar.eq_of_val_eq (by rw [hclk] at hclk_lo hclk_hi; omega)
        have hs2_pos : 0 < s2.owed_len.val := by rw [how2]; exact hpos
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
        split at hloop
        · obtain ⟨hp3, hc3, hdm3, hda3⟩ :=
            ih s2 s3 eff count 0#usize seen1 (by omega) hs2_clk hfar hs2_pos hloop
          exact ⟨hp3, hc3, hdm3.trans hdm2, hda3.trans hda2⟩
        · obtain ⟨hp3, hc3, hdm3, hda3⟩ :=
            ih s2 s3 eff count at1 seen1 (by omega) hs2_clk hfar hs2_pos hloop
          exact ⟨hp3, hc3, hdm3.trans hdm2, hda3.trans hda2⟩
      | some len =>
        obtain ⟨_, _, hprep2⟩ :=
          TcpLayerTopTimersProgress.offer_some_facts mem laws.rows cur s2 at_ (TcpLayerStepClock.clockAt eff) len hoff
        cases hp : s2.prepared with
        | Nothing =>
          rcases hprep2 with hres | ⟨hrow, _⟩
          · rw [hp] at hres; cases hres
          · rw [hp] at hrow; cases hrow
        | Row ridx =>
          simp only [hp] at hloop
          cases (Prod.mk.inj (ok_inj hloop)).1
        | Reset =>
          simp only [hp] at hloop
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          obtain ⟨hpos2, hclk2, hdm2, hda2, _⟩ :=
            offer_some_reset_readback mem laws cur s2 at_ eff len hoff hp
          have heff_cur : effNow cur eff = eff :=
            (effNow_of_le cur eff (by rw [hclk])).trans hclk
          exact ⟨hpos2, hclk2.trans heff_cur, hdm2, hda2⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      exact ⟨hpos, hclk, rfl, rfl⟩

private theorem choose_len_loop0_reset_readback {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) :
    ∀ (fuel : Nat) (cur s' : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize) (len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem cur (TcpLayerStepClock.clockAt now) count at_ seen = ok (some len, s') →
      s'.prepared = .Reset →
      0 < s'.owed_len.val ∧
      s'.clock = effNow cur now ∧
      s'.deferred_mask = cur.deferred_mask ∧
      s'.deferred_at = cur.deferred_at ∧
      ∃ head,
        Slice.index_usize ((owedLaw laws).view s'.owed) s'.owed_start = ok head ∧
        len = owedHdrLen head := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur s' now count at_ seen len hfuel hloop _
    rw [Tcp.choose_len_loop0] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    cases (Prod.mk.inj (ok_inj hloop)).1
  | succ fuel ih =>
    intro cur s' now count at_ seen len hfuel hloop hreset
    rw [Tcp.choose_len_loop0] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s1⟩, hoff, hloop⟩ := bind_ok_inv hloop
      simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | some len0 =>
        obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        obtain rfl := Option.some.inj hlen
        exact offer_some_reset_readback mem laws cur s1 at_ now len0 hoff hreset
      | none =>
        obtain ⟨hclk_lo, hclk_hi, _, hdm1, hda1, _, _, _, _⟩ :=
          TcpLayerTopTimersProgress.offer_none_facts mem laws.rows cur s1 at_ now hoff
        have heff1 : effNow s1 now = effNow cur now :=
          effNow_sandwich cur s1 now hclk_lo hclk_hi
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
        split at hloop
        · obtain ⟨hpos', hclk', hdm', hda', head⟩ :=
            ih s1 s' now count 0#usize seen1 len (by omega) hloop hreset
          exact ⟨hpos', hclk'.trans heff1, hdm'.trans hdm1, hda'.trans hda1, head⟩
        · obtain ⟨hpos', hclk', hdm', hda', head⟩ :=
            ih s1 s' now count at1 seen1 len (by omega) hloop hreset
          exact ⟨hpos', hclk'.trans heff1, hdm'.trans hdm1, hda'.trans hda1, head⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      cases (Prod.mk.inj (ok_inj hloop)).1

/-- Complete readback when `Tcp.choose_len` selects `s'.prepared = .Reset`. -/
theorem choose_len_reset_facts {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (len count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hcl : Tcp.choose_len mem s now = ok (some len, s'))
    (hreset : s'.prepared = .Reset) :
    0 < s'.owed_len.val ∧
    (s'.deferred_mask ≠ 0#u8 → s'.deferred_at = effNow s' now) ∧
    ∃ head,
      Slice.index_usize ((owedLaw laws).view s'.owed) s'.owed_start = ok head ∧
      len = owedHdrLen head := by
  unfold Tcp.choose_len at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl
    simp only [uncurry_apply_pair] at hcl
    let eff := effNow s now
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have hst_owed : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_fields :
        s2.clock = eff ∧ s2.owed_len = s.owed_len ∧
        (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = eff) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s2.rows = ok count := by
      by_cases hdm : ((stepped s now).deferred_mask != 0#u8) = true
      · simp only [hdm, ↓reduceIte] at hs2
        obtain ⟨h1, h2, h3, h4⟩ :=
          maybe_clear_deferred_readback mem laws (stepped s now) s2 eff count
            (by rw [hst_rows]; exact hcnt) hs2
        exact ⟨h1.trans (stepped_clock s now), h2.trans hst_owed, h3, h4⟩
      · have hdm_f : ((stepped s now).deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
        simp only [hdm_f, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain rfl := ok_inj hs2
        have hdm0 : (stepped s now).deferred_mask = 0#u8 := by
          by_contra hne
          exact hdm (bne_iff_ne.mpr hne)
        exact ⟨stepped_clock s now, hst_owed, fun hne => absurd hdm0 hne,
          by rw [hst_rows]; exact hcnt⟩
    by_cases how2 : s2.owed_len > 0#usize
    · simp only [how2, ↓reduceIte] at hcl
      simp only [lift, bind_ok] at hcl
      have hpos2 : 0 < s2.owed_len.val := how2
      by_cases hdowed : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true
      · simp only [hdowed, ↓reduceIte] at hcl
        obtain ⟨⟨o3, s3⟩, hc3, hcl⟩ := bind_ok_inv hcl
        simp only [uncurry_apply_pair] at hcl
        cases o3 with
        | some _ =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          cases hreset
        | none =>
          unfold Tcp.choose_rows_cold at hc3
          obtain ⟨cnt3, _, hc3⟩ := bind_ok_inv hc3
          obtain ⟨at3, _, hc3⟩ := bind_ok_inv hc3
          obtain ⟨hpos3, hclk3, hdm3, hda3⟩ :=
            choose_rows_cold_loop_none_readback mem laws cnt3.val s2 s3 eff cnt3 at3 0#usize
              (Nat.le_refl _) hs2_fields.1 (TcpLayerStepClock.effNow_lt_far s now hfar) hpos2 hc3
          rw [(owedLaw laws).as_ref, bind_ok] at hcl
          obtain ⟨head, headAt, hcl⟩ := bind_ok_inv hcl
          have hdef3 : ∀ (sx : Tcp M Bf Rn Rw Ow),
              sx.clock = s3.clock → sx.deferred_mask = s3.deferred_mask →
              sx.deferred_at = s3.deferred_at →
              sx.deferred_mask ≠ 0#u8 → sx.deferred_at = effNow sx now := by
            intro sx hcs hms has hne
            have hda_eff : sx.deferred_at = eff :=
              has.trans (hda3.trans (hs2_fields.2.2.1 (hdm3 ▸ hms ▸ hne)))
            have heff_sx : effNow sx now = eff := by
              rw [TcpLayerStepClock.effNow_of_le sx now (by
                rw [hcs, hclk3]; dsimp only [eff]; rw [effNow_val]; exact Nat.le_max_left _ _)]
              exact hcs.trans hclk3
            exact hda_eff.trans heff_sx.symm
          cases hts : head.ts_present with
          | false =>
            simp only [hts, Bool.false_eq_true, ↓reduceIte] at hcl
            obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            obtain rfl := (Option.some.inj hlen).symm
            exact ⟨hpos3, hdef3 _ rfl rfl rfl, head, headAt, by simp [owedHdrLen, hts]⟩
          | true =>
            simp only [hts, ↓reduceIte, fixed_len_add_12, bind_ok] at hcl
            obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            obtain rfl := (Option.some.inj hlen).symm
            exact ⟨hpos3, hdef3 _ rfl rfl rfl, head, headAt, by simp [owedHdrLen, hts]⟩
      · have hdowed_f : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hdowed
        simp only [hdowed_f, Bool.false_eq_true, ↓reduceIte] at hcl
        rw [(owedLaw laws).as_ref, bind_ok] at hcl
        obtain ⟨head, headAt, hcl⟩ := bind_ok_inv hcl
        have hdef2 : ∀ (sx : Tcp M Bf Rn Rw Ow),
            sx.clock = s2.clock → sx.deferred_mask = s2.deferred_mask →
            sx.deferred_at = s2.deferred_at →
            sx.deferred_mask ≠ 0#u8 → sx.deferred_at = effNow sx now := by
          intro sx hcs hms has hne
          have hda_eff : sx.deferred_at = eff :=
            has.trans (hs2_fields.2.2.1 (hms ▸ hne))
          have heff_sx : effNow sx now = eff := by
            rw [TcpLayerStepClock.effNow_of_le sx now (by
              rw [hcs, hs2_fields.1]; dsimp only [eff]; rw [effNow_val]; exact Nat.le_max_left _ _)]
            exact hcs.trans hs2_fields.1
          exact hda_eff.trans heff_sx.symm
        cases hts : head.ts_present with
        | false =>
          simp only [hts, Bool.false_eq_true, ↓reduceIte] at hcl
          obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          obtain rfl := (Option.some.inj hlen).symm
          exact ⟨hpos2, hdef2 _ rfl rfl rfl, head, headAt, by simp [owedHdrLen, hts]⟩
        | true =>
          simp only [hts, ↓reduceIte, fixed_len_add_12, bind_ok] at hcl
          obtain ⟨hlen, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          obtain rfl := (Option.some.inj hlen).symm
          exact ⟨hpos2, hdef2 _ rfl rfl rfl, head, headAt, by simp [owedHdrLen, hts]⟩
    · simp only [how2, ↓reduceIte] at hcl
      obtain ⟨cnt2, _, hcl⟩ := bind_ok_inv hcl
      obtain ⟨at2, _, hcl⟩ := bind_ok_inv hcl
      obtain ⟨hpos', hclk', hdm', hda', head⟩ :=
        choose_len_loop0_reset_readback mem laws cnt2.val s2 s' now cnt2 at2 0#usize len
          (Nat.le_refl _) hcl hreset
      have heff_s2 : effNow s2 now = eff := by
        rw [TcpLayerStepClock.effNow_of_le s2 now (by
          rw [hs2_fields.1]; dsimp only [eff]; rw [effNow_val]; exact Nat.le_max_left _ _)]
        exact hs2_fields.1
      have hclk_eff : s'.clock = eff := hclk'.trans heff_s2
      refine ⟨hpos', fun hne => ?_, head⟩
      have hda_eff : s'.deferred_at = eff := hda'.trans (hs2_fields.2.2.1 (hdm' ▸ hne))
      have heff_s' : effNow s' now = eff := by
        rw [TcpLayerStepClock.effNow_of_le s' now (by
          rw [hclk_eff]; dsimp only [eff]; rw [effNow_val]; exact Nat.le_max_left _ _)]
        exact hclk_eff
      exact hda_eff.trans heff_s'.symm
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcl
    have hdm0 : s.deferred_mask = 0#u8 := by
      by_contra hne
      have : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true := by
        rw [bne_iff_ne.mpr hne, Bool.or_true]
      exact hcond this
    obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
    obtain ⟨at_, _, hcl⟩ := bind_ok_inv hcl
    rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 mem s now cnt at_ 0#usize] at hcl
    obtain ⟨hpos', _, hdm', _, head⟩ :=
      choose_len_loop0_reset_readback mem laws cnt.val s s' now cnt at_ 0#usize len
        (Nat.le_refl _) hcl hreset
    exact ⟨hpos', fun hne => absurd (hdm'.trans hdm0) hne, head⟩

/-- Provides the reset fallback continuation for `TcpLayerTopAssemblyDischarges`. -/
theorem timerResetColdFallback_live {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    TcpTopRel mem laws config key s l h →
    (s.owed_len = 0#usize ∨
      ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
        s.deferred_at = TcpLayerStepClock.effNow s now)) →
    m.LayerInst.prepare s now = ok (some hd, s') →
    s'.prepared = .Reset →
    TcpTopRel mem laws config key s' (l ++ es) h →
    hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.unit hd.requested out'.val)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      TcpTopRel mem laws config key s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
    (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
      TcpTopRel mem laws config key s'' (l ++ es ++ es') h ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) := by
  intro m r rel _ run hreset kept
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have hprep :
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
        ok (some hd, s') := run
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep
  simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      simp only [hp] at hprep
      cases (Prod.mk.inj (ok_inj hprep)).1
    | Row at_ =>
      simp only [hp] at hprep
      obtain ⟨o_row, _, hprep⟩ := bind_ok_inv hprep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some _ =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨_, _⟩, _, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, hs'⟩ := Prod.mk.inj (ok_inj hprep)
        rw [← hs'] at hreset
        cases hreset
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      obtain ⟨hpos, hdef, head, headAt, lenEq⟩ :=
        choose_len_reset_facts mem laws s s1 now len count counted rel.clock_inv.clock_lt_far hcl hreset
      obtain ⟨hd', run', limit, emit, unsent, deferred⟩ :=
        TcpLayerTopTimersProgressWrap.prepare_selected_reset mem now len hcl kept hreset
          hpos hdef head headAt lenEq
      obtain ⟨hhd, _⟩ := Prod.mk.inj (ok_inj (run.symm.trans run'))
      obtain rfl := Option.some.inj hhd
      exact ⟨limit, emit, unsent, deferred⟩

#print axioms choose_len_reset_facts
#print axioms timerResetColdFallback_live

end TcpLayerTopTimersColdReset
