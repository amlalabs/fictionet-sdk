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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Wake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val max64_val sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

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

theorem fill_sack_bound {B E : Type}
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

theorem data_mss_cold_le {B E : Type}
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

theorem data_mss_le {B E : Type}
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

theorem fits_le_mss {B E : Type}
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

theorem sendable_unsent_le_mss {B E : Type}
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

theorem sendable_pick_le_mss {B E : Type}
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

theorem plan_ack_text_zero {B E : Type}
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

theorem plan_syn_text_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (fl : U8) (pl : output.Plan)
    (h : output.Conn.plan_syn iR iM eR eM c fl = ok (some pl)) :
    pl.text.val = 0 := by
  unfold output.Conn.plan_syn at h
  split at h
  · obtain rfl := Option.some.inj (ok_inj h); rfl
  · exact plan_ack_text_zero iR iM eR eM c pl h

theorem plan_again_text_eq {B E : Type}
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

/-! ## 2. `QuietRowWf`, `tick_quiet_timers`, and `offer_none_quiet` -/

/-- Exact idle-deadline invariant matching `NotBeforeInv.idle_deadlines_exact`. -/
def IdleExact {B E : Type} (row : conn.Conn B E) : Prop :=
  row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
  (row.incarnation.idle = conn.Idle.Off →
    row.incarnation.keep_alive_at = seq.FAR ∧ row.incarnation.user_timeout_at = seq.FAR ∧ row.incarnation.keep_alive_owed = conn.KeepAlive.No) ∧
  (row.incarnation.idle = conn.Idle.On →
    row.incarnation.keep_alive_at.val = kaDeadline row ∧ row.incarnation.user_timeout_at.val = utDeadline row)

/-- Helper: `conn.Timers.settle` computes `wake = min(retransmit, ack, time_wait, persist, idle)`. -/
theorem timers_settle_wake (t t' : conn.Timers)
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
structure QuietKeepAliveStep {B E : Type} (row before after : conn.Conn B E)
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

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## 3. `offer_none_quiet` and `choose_len_none_quiet` -/

theorem hold_quiet_timers {B E : Type}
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
def TickedQuiet (eff : U64) (row1 : conn.Conn Bf Rn) : Prop :=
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
theorem closed_tickedQuiet (eff : U64) (r r' : conn.Conn Bf Rn)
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

theorem idle_plan_frame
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

theorem idle_retry_frame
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

theorem cycDist_step_q (count at_ at1 j0 : Nat)
    (hat : at_ < count) (hj0 : j0 < count) (hne : j0 ≠ at_)
    (hat1 : at1 = if at_ + 1 = count then 0 else at_ + 1) :
    at1 < count ∧ cycDist count at1 j0 + 1 = cycDist count at_ j0 := by
  unfold cycDist; split at hat1 <;> (subst hat1; split <;> split <;> omega)

/-- `offerTail` returning `none` leaves the owed queue as it was.
-/
private theorem offerTail_none_owed
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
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
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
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
theorem offer_none_owed
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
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

def PlanRowRetains (after row : conn.Conn Bf Rn) (code : U8) : Prop :=
  after.incarnation.ecn = row.incarnation.ecn ∧
    after.incarnation.cold_mask = row.incarnation.cold_mask ∧
    (code ≠ PLAN_AGAIN → user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false →
      after.incarnation.congestion = row.incarnation.congestion)

theorem walkRow_clears_deferred (r : conn.Conn Bf Rn) :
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

end QuietHost

/-- `¬ r.Due (l ++ es) (r.clock l now)` for `tcpHostForm` (whose `Due` is `False`). -/
theorem prepare_none_not_due {config : memory.Config} {key : Std.Array U8 32#usize}
    (l es : List (CallsEv Msg)) (now : U64) :
    ¬ (tcpHostForm config.receive_bytes key).Due (l ++ es)
      ((tcpHostForm config.receive_bytes key).clock l now) :=
  fun h => h

#print axioms prepare_none_not_due

end TcpLayerTopTimersQuiet
