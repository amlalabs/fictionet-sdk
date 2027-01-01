import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Output.SackBlocksCap
import TcpLayer.Effect.Output.Fits
import TcpLayer.Effect.Output.SendableUnsent
import TcpLayer.Effect.Output.FinGoes
import TcpLayer.Effect.Output.TsByteRoom
import TcpLayer.Effect.Output.StampHeld
import TcpLayer.Effect.Output.SendableCounted
import TcpLayer.Effect.Output.PlanNewText
import TcpLayer.Effect.Output.PlanAgain
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Assemble.LostEdge
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Congestion.InitialWindowSegments
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportLoop
import TcpLayer.Effect.Conn.Unsent
import TcpLayer.Effect.Conn.IcmpReportNone
import TcpLayer.Effect.Conn.RefreshHasReport
import TcpLayer.Effect.Conn.TakeReport

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)
open TcpLayerTopTimersTickRow (seq_sub0_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersPlan

/-! # Phase 4: row planning totality, ACK non-emptiness, and `Takes.pull` facts

Pure row-level properties shared by `wake_step`, `progress_step`, and `prepare_step`:
* `planOf_total`: under `RowsInv.slot_wf` (plus the `plan_lost` `cwnd` overflow bound
  pending the 1-line `saturating_add` fix in `output.rs:519`), `output.Conn.plan`
  never fails on any well-formed row.
* `ack_owed_plan_not_nothing`: whenever a non-`Closed`/`Listen`/`SynSent` row has
  `row.incarnation.ack_owed = true`, `planOf mem row = ok p` implies `p ≠ .Nothing`.
* `pull_ne_taken`: `Tcp`'s `Takes.pull` never returns `Pulled.Taken` (discharging
  `progress_step` clause 1 vacuously).
* `pull_clock_le`: `Tcp`'s `Takes.pull` never decreases `s.clock` (discharging
  `progress_step` clause 2).
* `pull_nothing_no_pending`: if `Takes.pull s now = ok (.Nothing, s')` under
  `HostQueueInv`, then every slot in `s` has `row.reports.pending = false`.
-/

/-! ## `seq` total helpers -/

theorem sub0_exists (a b : U64) : ∃ v, seq.sub0 a b = ok v ∧ v.val = a.val - b.val := by
  exact seq_sub0_spec a b

theorem min64_exists (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val := by
  simp only [TcpEffect.min64_eq, TcpEffect.lesser]
  by_cases h : a.val < b.val
  · have h' : a < b := h
    refine ⟨a, by simp [h'], by omega⟩
  · have h' : ¬ (a < b) := h
    refine ⟨b, by simp [h'], by omega⟩

theorem max64_exists (a b : U64) : ∃ v, seq.max64 a b = ok v ∧ v.val = max a.val b.val := by
  simp only [TcpEffect.max64_eq, TcpEffect.greater]
  by_cases h : a.val < b.val
  · have h' : a < b := h
    refine ⟨b, by simp [h'], by omega⟩
  · have h' : ¬ (a < b) := h
    refine ⟨a, by simp [h'], by omega⟩


theorem uscalar_u64_max : UScalar.max .U64 = 18446744073709551615 := by
  scalar_tac

theorem u64_max_val : U64.max = 18446744073709551615 := by
  scalar_tac

theorem usize_max_le_u64_max : Usize.max ≤ U64.max := by
  rw [Usize.max_def, u64_max_val]
  cases System.Platform.numBits_eq with
  | inl e => simp [Usize.numBits, e]
  | inr e => simp [Usize.numBits, e]

section PlanTotal

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem plan_ack_total (row : conn.Conn B E) :
    ∃ o, output.Conn.plan_ack iR iM eR eM row = ok o ∧
      (row.incarnation.ack_owed = true →
        row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen → row.incarnation.state ≠ .SynSent →
        ∃ p, o = some p) := by
  by_cases go : row.incarnation.ack_owed = true ∧ ¬ TcpEffect.BeforeSync row.incarnation.state
  · exact ⟨_, (TcpEffect.plan_ack_effect _ _ _ _ _ _).mpr (.owed go.1 go.2), fun _ _ _ _ => ⟨_, rfl⟩⟩
  · refine ⟨none, (TcpEffect.plan_ack_effect _ _ _ _ _ _).mpr (.quiet fun owed => ?_),
      fun owed closed listen synSent => ?_⟩
    · exact Classical.byContradiction fun synced => go ⟨owed, synced⟩
    · exact absurd ⟨owed, by simp [TcpEffect.BeforeSync, closed, listen, synSent]⟩ go

theorem plan_syn_total (row : conn.Conn B E) (flags : U8) :
    ∃ o, output.Conn.plan_syn iR iM eR eM row flags = ok o := by
  by_cases h : row.incarnation.send.next = row.incarnation.send.iss
  · exact ⟨_, TcpEffect.plan_syn_at_iss iR iM eR eM flags h⟩
  · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM row
    exact ⟨o, (TcpEffect.plan_syn_effect iR iM eR eM row flags o).mpr (.ack h ho)⟩

theorem seg_or_nothing_total (o : Option output.Plan) :
    ∃ p, output.segment_or_nothing o = ok p :=
  ⟨_, TcpEffect.segment_or_nothing_eq o⟩

theorem plan_syn_received_total (row : conn.Conn B E) :
    ∃ p, output.Conn.plan_syn_received iR iM eR eM row = ok p := by
  by_cases h : row.incarnation.send.next = row.incarnation.send.iss
  · obtain ⟨o, ho⟩ := plan_syn_total iR iM eR eM row (arrive.SYN ||| arrive.ACK)
    exact ⟨_, (TcpEffect.plan_syn_received_effect iR iM eR eM row _).mpr
      (.syn h ho (TcpEffect.segment_or_nothing_eq o))⟩
  · by_cases fin : row.incarnation.send.fin = .Queued ∧ row.send_buffer.len = 0#usize ∧
        TcpEffect.finFits row row.incarnation.send.next = true
    · exact ⟨_, (TcpEffect.plan_syn_received_effect iR iM eR eM row _).mpr
        (.fin h fin.1 fin.2.1 fin.2.2)⟩
    · obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM row
      exact ⟨_, (TcpEffect.plan_syn_received_effect iR iM eR eM row _).mpr
        (.ack h (fun q e => Bool.eq_false_iff.mpr fun fits => fin ⟨q, e, fits⟩) ho (TcpEffect.segment_or_nothing_eq o))⟩

theorem unsent_total (row : conn.Conn B E) :
    ∃ u, conn.Conn.unsent iR iM eR eM row = ok u ∧
      u.val = row.send_buffer.len.val - (row.incarnation.send.next.val - row.incarnation.send.una.val) := by
  exact ⟨_, conn.Conn.unsent_eq iR iM eR eM row, TcpEffect.unsent_val _⟩

theorem sack_blocks_cap_total (row : conn.Conn B E) (has_text : Bool) :
    ∃ k, output.Conn.sack_blocks_cap iR iM eR eM row has_text = ok k ∧ k.val ≤ 4 :=
  ⟨TcpEffect.sackBlocksCapValue row has_text,
    TcpEffect.sack_blocks_cap_eq iR iM eR eM row has_text,
    TcpEffect.sackBlocksCapValue_le4 row has_text⟩

theorem fits_total (row : conn.Conn B E) (u mss : U64)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max) :
    ∃ v, output.Conn.fits iR iM eR eM row u mss = ok v := by
  obtain ⟨w, hw, hwv⟩ := TcpEffect.min64_exists row.incarnation.send.window row.incarnation.congestion.cwnd
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.una) (y := w) (by omega))
  obtain ⟨rm, hrm, _⟩ := sub0_exists i row.incarnation.send.next
  obtain ⟨i1, hi1, _⟩ := TcpEffect.min64_exists rm u
  obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists i1 mss
  exact ⟨v, (TcpEffect.fits_effect iR iM eR eM row u mss v).mpr (.mk hw hi hrm hi1 hv)⟩

/-- With nothing in flight, `sendable_unsent` answers for text that fits the window. -/
theorem sendable_unsent_of_flat {row : conn.Conn B E} {u mss : U64}
    (flat : row.incarnation.send.next = row.incarnation.send.una) (fits : u.val ≤ row.incarnation.send.window.val) :
    ∃ v, output.Conn.sendable_unsent iR iM eR eM row u mss = ok v := by
  have fast : TcpEffect.sendableFastGuard row u = true := by
    unfold TcpEffect.sendableFastGuard
    rw [decide_eq_true flat, decide_eq_true ((UScalar.le_equiv _ _).mpr fits)]
    rfl
  obtain ⟨i, hi, _⟩ := TcpEffect.min64_exists row.incarnation.congestion.cwnd u
  obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists i mss
  exact ⟨v, (TcpEffect.sendable_unsent_effect iR iM eR eM row u mss v).mpr (.fast fast hi hv)⟩

theorem sendable_unsent_total (row : conn.Conn B E) (u mss : U64)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, output.Conn.sendable_unsent iR iM eR eM row u mss = ok v := by
  by_cases hfast : TcpEffect.sendableFastGuard row u = true
  · obtain ⟨i, hi, _⟩ := TcpEffect.min64_exists row.incarnation.congestion.cwnd u
    obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists i mss
    exact ⟨v, (TcpEffect.sendable_unsent_effect iR iM eR eM row u mss v).mpr (.fast hfast hi hv)⟩
  · have hnot_fast : TcpEffect.sendableFastGuard row u = false := Bool.eq_false_iff.mpr hfast
    have hm_u64 := uscalar_u64_max
    have hu64 := u64_max_val
    have opens : (TcpEffect.sendOpen row).val ≤
        max row.incarnation.send.window.val row.incarnation.send.taken.val := by
      unfold TcpEffect.sendOpen
      split
      · exact Nat.le_max_right _ _
      · exact Nat.le_max_left _ _
    obtain ⟨w, hw, hwv⟩ := TcpEffect.min64_exists (TcpEffect.sendOpen row) row.incarnation.congestion.cwnd
    obtain ⟨i, hi, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.una) (y := w) (by omega))
    obtain ⟨us, hus, _⟩ := sub0_exists i row.incarnation.send.next
    obtain ⟨bt, hbt, hbtv⟩ := TcpEffect.min64_exists u us
    have hmul_b : (2#u64).val * bt.val ≤ UScalar.max .U64 := by
      change 2 * bt.val ≤ UScalar.max .U64; omega
    obtain ⟨i1, hi1, _⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := bt) hmul_b)
    by_cases hallow : TcpEffect.sendableAllowGuard row u mss us bt i1 = true
    · obtain ⟨fits, hfits, _⟩ := TcpEffect.min64_exists bt mss
      obtain ⟨left, hleft, _⟩ := sub0_exists row.incarnation.send.edge row.incarnation.send.next
      obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists fits left
      exact ⟨v, (TcpEffect.sendable_unsent_effect iR iM eR eM row u mss v).mpr
        (.allowed hnot_fast hw hi hus hbt hi1 hallow hfits hleft hv)⟩
    · exact ⟨0#u64, (TcpEffect.sendable_unsent_effect iR iM eR eM row u mss 0#u64).mpr
        (.held hnot_fast hw hi hus hbt hi1 (Bool.eq_false_iff.mpr hallow))⟩

theorem fin_goes_total (row : conn.Conn B E) (text unsent : U64) :
    ∃ b, output.Conn.fin_goes iR iM eR eM row text unsent = ok b :=
  ⟨TcpEffect.finGoesValue row text unsent, TcpEffect.fin_goes_eq iR iM eR eM row text unsent⟩

theorem ts_byte_room_total (row : conn.Conn B E) :
    ∃ r, output.Conn.ts_byte_room iR iM eR eM row = ok r := by
  cases hst : row.incarnation.agreed.stamps with
  | Off => exact ⟨seq.FAR, (TcpEffect.ts_byte_room_effect iR iM eR eM row seq.FAR).mpr (.stamps_off hst)⟩
  | On =>
    obtain ⟨v, hv, _⟩ := sub0_exists 2147483647#u64 (TcpEffect.tsByteUsed row)
    exact ⟨v, (TcpEffect.ts_byte_room_effect iR iM eR eM row v).mpr (.stamps_on hst hv)⟩

theorem stamp_held_total (row : conn.Conn B E) (p : output.Plan) :
    ∃ b, output.Conn.stamp_held iR iM eR eM row p = ok b := by
  obtain ⟨r, hr⟩ := ts_byte_room_total iR iM eR eM row
  exact ⟨_, (TcpEffect.stamp_held_effect iR iM eR eM row p _).mpr (.mk hr)⟩

theorem sendable_counted_total (row : conn.Conn B E) (u mss : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, output.Conn.sendable_counted iR iM eR eM row u mss = ok v := by
  obtain ⟨t, ht⟩ := sendable_unsent_total iR iM eR eM row u mss hwin hu2
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  obtain ⟨iss1, hiss1, _⟩ := ok_of_spec (UScalar.add_spec (x := row.incarnation.send.iss) (y := 1#u64) (by
    change row.incarnation.send.iss.val + 1 ≤ UScalar.max .U64; omega))
  have hseg : ∃ segments, (if TcpEffect.sendableSingleIwSeg row then ok 1#u64
      else congestion.initial_window_segments row.incarnation.congestion.mss) = ok segments := by
    by_cases hs : TcpEffect.sendableSingleIwSeg row = true
    · exact ⟨1#u64, by simp [hs]⟩
    · have hsf : TcpEffect.sendableSingleIwSeg row = false := Bool.eq_false_iff.mpr hs
      refine ⟨TcpEffect.Congestion.initialWindowSegments row.incarnation.congestion.mss, ?_⟩
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, TcpEffect.Congestion.initial_window_segments_eq]
  obtain ⟨segments, hsegments⟩ := hseg
  by_cases hcap : TcpEffect.sendableIwCapGuard row iss1 segments = true
  · obtain ⟨rem, hrem, _⟩ := sub0_exists row.incarnation.send.max row.incarnation.send.next
    obtain ⟨v, hv, _⟩ := TcpEffect.min64_exists t rem
    exact ⟨v, (TcpEffect.sendable_counted_effect iR iM eR eM row u mss v).mpr
      (.capped ht hsegments hiss1 hcap hrem hv)⟩
  · exact ⟨t, (TcpEffect.sendable_counted_effect iR iM eR eM row u mss t).mpr
      (.uncapped ht hsegments hiss1 (Bool.eq_false_iff.mpr hcap))⟩

theorem sendable_pick_total (row : conn.Conn B E) (counted : Bool) (u mss : U64)
    (hiss : row.incarnation.send.iss.val < U64.max)
    (hwin : row.incarnation.send.una.val +
      max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max)
    (hu2 : 2 * u.val ≤ U64.max) :
    ∃ v, (if counted then output.Conn.sendable_counted iR iM eR eM row u mss
      else output.Conn.sendable_unsent iR iM eR eM row u mss) = ok v := by
  split
  · exact sendable_counted_total iR iM eR eM row u mss hiss hwin hu2
  · exact sendable_unsent_total iR iM eR eM row u mss hwin hu2

theorem plan_new_text_total (r0 : conn.Conn B E) (u text : U64)
    (hwin : r0.incarnation.send.una.val +
      max r0.incarnation.send.window.val r0.incarnation.send.taken.val ≤ U64.max)
    (hnext : 1 ≤ r0.incarnation.send.next.val) :
    ∃ p, output.Conn.plan_new_text iR iM eR eM r0 u text = ok p := by
  obtain ⟨fin, hfin⟩ := fin_goes_total iR iM eR eM r0 text u
  by_cases hseg : (decide (text > 0#u64) || fin) = true
  · exact ⟨_, (TcpEffect.plan_new_text_effect iR iM eR eM r0 u text _).mpr (.segment hfin hseg)⟩
  · have hno_seg : (decide (text > 0#u64) || fin) = false := Bool.eq_false_iff.mpr hseg
    obtain ⟨b, hb⟩ := TcpLayerTier1.reached_ok r0.incarnation.timers.persist r0.now
    have rest : TcpEffect.PlanNewTextNoPersist iR iM eR eM r0 u b →
        ∃ p, output.Conn.plan_new_text iR iM eR eM r0 u text = ok p := by
      intro hno_per
      by_cases hka : TcpEffect.planNewTextKeepAliveGuard r0 = true
      · obtain ⟨s1, hs1, _⟩ := ok_of_spec (UScalar.sub_spec (x := r0.incarnation.send.next) (y := 1#u64) (by scalar_tac))
        exact ⟨_, (TcpEffect.plan_new_text_effect iR iM eR eM r0 u text _).mpr
          (.keep_alive hfin hno_seg hb hno_per hka hs1)⟩
      · have hno_ka : TcpEffect.planNewTextKeepAliveGuard r0 = false := Bool.eq_false_iff.mpr hka
        obtain ⟨o, ho, _⟩ := plan_ack_total iR iM eR eM r0
        cases o with
        | some p =>
          exact ⟨_, (TcpEffect.plan_new_text_effect iR iM eR eM r0 u text _).mpr
            (.ack hfin hno_seg hb hno_per hno_ka ho)⟩
        | none =>
          exact ⟨_, (TcpEffect.plan_new_text_effect iR iM eR eM r0 u text _).mpr
            (.no_ack hfin hno_seg hb hno_per hno_ka ho)⟩
    by_cases hper : TcpEffect.planNewTextPersistGuard r0 b = true
    · obtain ⟨ft, hft⟩ := fits_total iR iM eR eM r0 u r0.incarnation.agreed.send_mss hwin
      by_cases hpos : ft > 0#u64
      · exact ⟨_, (TcpEffect.plan_new_text_effect iR iM eR eM r0 u text _).mpr
          (.persist hfin hno_seg hb hper hft hpos)⟩
      · have hz : ft = 0#u64 := by
          apply UScalar.eq_of_val_eq
          have : ¬ 0 < ft.val := hpos
          show ft.val = 0
          omega
        subst hz
        exact rest (Or.inr hft)
    · exact rest (Or.inl (Bool.eq_false_iff.mpr hper))

def planNoResendBody (r0 : conn.Conn B E) (u : U64) : Result output.Planned := do
  let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
  let i1 ← lift (i ||| conn.COLD_LIMITED)
  let i2 ← lift (r0.incarnation.cold_mask &&& i1)
  if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM r0 u
  else
    let (a, text) ←
      if u > 0#u64 then
        do let text1 ← output.Conn.sendable_unsent iR iM eR eM r0 u r0.incarnation.agreed.send_mss
           ok (r0.incarnation.agreed, text1)
      else ok (r0.incarnation.agreed, 0#u64)
    output.Conn.plan_new_text iR iM eR eM { r0 with incarnation.agreed := a } u text

theorem lost_edge_loop_run_total (rows : Slice assemble.Run) (len : Usize) (mss dropped : U64)
    (lo hi : Nat)
    (hRuns : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (hmss : mss.val ≤ 65535)
    (hspan : hi - lo ≤ 1073741826) :
    ∀ (fuel : Nat) (above_bytes above_runs : U64) (i : Usize),
      i.val ≤ fuel → i.val ≤ len.val →
      (∀ j (hj : j < len.val), j = i.val →
        above_bytes.val + (rows.val[j]'(Nat.lt_of_lt_of_le hj hRuns.le_len)).start.val ≤ hi) →
      (i.val = len.val → above_bytes.val = 0) → above_runs.val < 3 →
      ∃ e, TcpEffect.LostEdgeLoopRun rows mss dropped (above_bytes, above_runs, i) e ∧
        e.val ≤ hi := by
  intro fuel
  induction fuel with
  | zero =>
    intro ab ar i hfuel _ _ _ _
    have hi0 : ¬ (i > 0#usize) := fun h => by have : 0 < i.val := h; omega
    exact ⟨0#u64, .done (.none hi0), Nat.zero_le _⟩
  | succ fuel ih =>
    intro ab ar i hfuel hile hab hab0 har
    have hm_u64 := uscalar_u64_max
    by_cases hpos : 0 < i.val
    · have hpos' : i > 0#usize := hpos
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi1v' : i1.val = i.val - 1 := by simpa using hi1v.1
      have hi1_lt_len : i1.val < len.val := by omega
      have hi1_lt_rows : i1.val < rows.val.length := Nat.lt_of_lt_of_le hi1_lt_len hRuns.le_len
      have hidx : Slice.index_usize rows i1 = ok (rows.val[i1.val]'hi1_lt_rows) := by
        simp [Slice.index_usize, hi1_lt_rows]
      set run := rows.val[i1.val]'hi1_lt_rows
      have hrb := hRuns.bounds i1.val hi1_lt_len
      have hrb1 : lo ≤ run.start.val := hrb.1
      have hrb2 : run.start.val < run.«end».val := hrb.2.1
      have hrb3 : run.«end».val ≤ hi := hrb.2.2
      have habEnd : ab.val + run.«end».val ≤ hi := by
        by_cases hil : i.val < len.val
        · have hap : run.«end».val < (rows.val[i1.val + 1]'(by
              have := hRuns.le_len; omega)).start.val := hRuns.apart i1.val (by omega)
          have hnext := hab (i1.val + 1) (by omega) (by omega)
          omega
        · have := hab0 (by omega)
          omega
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := run.«end») (y := run.start) (by omega))
      have hi2v' : i2.val = run.«end».val - run.start.val := by simpa using hi2v.1
      have hab_b : ab.val + i2.val ≤ UScalar.max .U64 := by rw [hm_u64]; omega
      obtain ⟨ab1, hab1, hab1v⟩ := ok_of_spec (UScalar.add_spec (x := ab) (y := i2) hab_b)
      have hab1v' : ab1.val = ab.val + i2.val := by simpa using hab1v
      have runCount : ∃ ar1, TcpEffect.LostEdgeCount dropped ar run ar1 := by
        by_cases kept : run.start ≥ dropped
        · have har_b : ar.val + (1#u64).val ≤ UScalar.max .U64 := by
            rw [hm_u64]; change ar.val + 1 ≤ 18446744073709551615; omega
          obtain ⟨ar1, added, _⟩ := ok_of_spec (UScalar.add_spec (x := ar) (y := 1#u64) har_b)
          exact ⟨ar1, .counted kept added⟩
        · exact ⟨ar, .skipped kept⟩
      obtain ⟨ar1, hcount⟩ := runCount
      by_cases h3 : ar1.val ≥ 3
      · have h3' : ar1 ≥ 3#u64 := h3
        exact ⟨run.start, .done (.byRuns hpos' hi1 hidx hi2 hab1 hcount h3'), by omega⟩
      · have h3' : ¬ (ar1 ≥ 3#u64) := h3
        have hmul_b : (2#u64).val * mss.val ≤ UScalar.max .U64 := by
          rw [hm_u64]; change 2 * mss.val ≤ 18446744073709551615; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) hmul_b)
        by_cases hgt : (mss > 0#u64) ∧ (ab1 > i3)
        · exact ⟨run.start, .done (.byBytes hpos' hi1 hidx hi2 hab1 hcount h3' hi3 hgt), by omega⟩
        · obtain ⟨e, he, heli⟩ := ih ab1 ar1 i1 (by omega) (by omega)
            (fun j hj hji => by
              subst hji
              show ab1.val + run.start.val ≤ hi
              omega)
            (fun _ => by omega) (by omega)
          exact ⟨e, .step (.mk hpos' hi1 hidx hi2 hab1 hcount h3' hi3 hgt) he, heli⟩
    · have hpos' : ¬ (i > 0#usize) := hpos
      exact ⟨0#u64, .done (.none hpos'), Nat.zero_le _⟩

private theorem first_hole_loop_run_total (rows : Slice assemble.Run) (len : Usize) (mx : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∀ (fuel : Nat) (cur : U64) (i : Usize),
      len.val - i.val ≤ fuel → cur.val < mx.val →
      ∃ hs he, TcpEffect.FirstHoleLoopRun rows len mx (cur, i) (hs, he) ∧
        hs.val ≤ he.val ∧ he.val ≤ mx.val ∧ (hs.val < he.val → cur.val ≤ hs.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur i hfuel hlt
    have hge : ¬ (i < len) := fun h => by have : i.val < len.val := h; omega
    exact ⟨cur, mx, .done (.past hge), by omega, le_refl _, fun _ => le_refl _⟩
  | succ fuel ih =>
    intro cur i hfuel hlt
    by_cases hilt : i.val < len.val
    · have hilt' : i < len := hilt
      have hi_rows : i.val < rows.val.length := Nat.lt_of_lt_of_le hilt hlen
      have hidx : Slice.index_usize rows i = ok (rows.val[i.val]'hi_rows) := by
        simp [Slice.index_usize, hi_rows]
      set run := rows.val[i.val]'hi_rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi1v' : i1.val = i.val + 1 := by simpa using hi1v
      by_cases h1 : run.«end».val ≤ cur.val
      · have h1' : run.«end» ≤ cur := h1
        obtain ⟨hs, he, heq, hle, hmx, hcur⟩ := ih cur i1 (by omega) hlt
        exact ⟨hs, he, .step (.skip hilt' hidx h1' hi1) heq, hle, hmx, hcur⟩
      · have h1' : ¬ (run.«end» ≤ cur) := h1
        by_cases h2 : cur.val < run.start.val
        · have h2' : run.start > cur := h2
          obtain ⟨m1, hm1, hm1v⟩ := TcpEffect.min64_exists run.start mx
          exact ⟨cur, m1, .done (.gap hilt' hidx h1' h2' hm1), by omega, by omega, fun _ => le_refl _⟩
        · have h2' : ¬ (run.start > cur) := h2
          by_cases h3 : mx.val ≤ run.«end».val
          · have h3' : run.«end» ≥ mx := h3
            exact ⟨mx, mx, .done (.covered hilt' hidx h1' h2' h3'), le_refl _, le_refl _,
              fun h => by omega⟩
          · have h3' : ¬ (run.«end» ≥ mx) := h3
            obtain ⟨hs, he, heq, hle, hmx, hcur⟩ := ih run.«end» i1 (by omega) (by omega)
            exact ⟨hs, he, .step (.advance hilt' hidx h1' h2' h3' hi1) heq,
              hle, hmx, fun hlt2 => by have := hcur hlt2; omega⟩
    · have hge : ¬ (i < len) := hilt
      exact ⟨cur, mx, .done (.past hge), by omega, le_refl _, fun _ => le_refl _⟩

theorem first_hole_total (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (frm mx : U64)
    (hlen : r.len.val ≤ (lwE.view r.rows).length) :
    ∃ hs he, assemble.Runs.first_hole eR eM r frm mx = ok (hs, he) ∧
      (hs.val < he.val → frm.val ≤ hs.val ∧ he.val ≤ mx.val) := by
  by_cases hge : mx.val ≤ frm.val
  · have hge' : frm ≥ mx := hge
    have hf := (TcpEffect.first_hole_effect (lwE.view r.rows) r.len frm mx (frm, frm)).mpr (.empty hge')
    exact ⟨frm, frm, (TcpEffect.runs_first_hole_effect eR eM r frm mx (frm, frm)).mpr
      (.mk (lwE.as_ref r.rows) hf), fun h => by omega⟩
  · have hge' : ¬ (frm ≥ mx) := hge
    obtain ⟨hs, he, hrun, _, hmx, hcur⟩ :=
      first_hole_loop_run_total (lwE.view r.rows) r.len mx hlen r.len.val frm 0#usize
        (by simp) (by omega)
    have hf := (TcpEffect.first_hole_effect (lwE.view r.rows) r.len frm mx (hs, he)).mpr
      (.scan hge' hrun)
    exact ⟨hs, he, (TcpEffect.runs_first_hole_effect eR eM r frm mx (hs, he)).mpr
      (.mk (lwE.as_ref r.rows) hf), fun h => ⟨hcur h, hmx⟩⟩

theorem plan_again_total_with_text (row : conn.Conn B E) (start text : U64)
    (hsum : start.val + text.val ≤ U64.max) :
    ∃ p, output.Conn.plan_again iR iM eR eM row start text = ok p ∧ p.text = text := by
  have hm_u64 := uscalar_u64_max
  have hu64 := u64_max_val
  obtain ⟨s, hs, _⟩ := ok_of_spec (UScalar.add_spec (x := start) (y := text) (by omega))
  cases hsf : row.incarnation.send.fin with
  | None | Queued =>
    exact ⟨_, (TcpEffect.plan_again_effect iR iM eR eM row start text _).mpr
      (.not_sent (fun _ hf => by rw [hsf] at hf; cases hf) hs), rfl⟩
  | Sent finAt =>
    exact ⟨_, (TcpEffect.plan_again_effect iR iM eR eM row start text _).mpr
      (.sent hsf hs), rfl⟩

end PlanTotal

section AckNotNothing

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem plan_new_text_ack_owed (r0 : conn.Conn B E) (u text : U64) (p : output.Planned)
    (hb : output.Conn.plan_new_text iR iM eR eM r0 u text = ok p)
    (ha0 : r0.incarnation.ack_owed = true)
    (h10 : r0.incarnation.state ≠ .Closed) (h20 : r0.incarnation.state ≠ .Listen) (h30 : r0.incarnation.state ≠ .SynSent) :
    ∃ pl, p = output.Planned.Segment pl := by
  obtain ⟨o', ho', hsome⟩ := plan_ack_total iR iM eR eM r0
  obtain ⟨p', hp'⟩ := hsome ha0 h10 h20 h30
  match (TcpEffect.plan_new_text_effect iR iM eR eM r0 u text p).mp hb with
  | .segment .. => exact ⟨_, rfl⟩
  | .persist .. => exact ⟨_, rfl⟩
  | .keep_alive .. => exact ⟨_, rfl⟩
  | .ack .. => exact ⟨_, rfl⟩
  | .no_ack (ack_none := ha) .. =>
    rw [ha] at ho'
    have hnone := ok_inj ho'
    rw [hp'] at hnone
    cases hnone

end AckNotNothing

section PullFacts

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## `Takes.pull` facts (`progress_step` clauses 1 & 2 and `CleanAt` report draining) -/

private theorem pull_report_loop_ne_taken :
    ∀ (fuel : Nat) (t : Rw) (b : Bool) (count at_ : Usize) (t' : Rw) (b' : Bool),
      count.val - at_.val ≤ fuel →
      Tcp.pull_report_loop mem t b count at_ = ok (.Taken, t', b') → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro t b count at_ t' b' hfuel h
    have hge : ¬ (at_ < count) := fun hlt => by have : at_.val < count.val := hlt; omega
    rw [TcpEffect.Tcp.pull_report_loop_eq] at h
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | succ fuel ih =>
    intro t b count at_ t' b' hfuel h
    rw [TcpEffect.Tcp.pull_report_loop_eq] at h
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      simp only [hlt', ↓reduceIte] at h
      obtain ⟨⟨o, back⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        exact ih (back none) b count at1 t' b' (by omega) h
      | some row =>
        cases hp : row.reports.pending with
        | true =>
          simp only [hp, ↓reduceIte] at h
          obtain ⟨⟨o1, c⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none =>
            obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
            have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
            exact ih (back (some c)) b count at1 t' b' (by omega) h
          | some rep =>
            obtain ⟨tr, _, h⟩ := bind_ok_inv h
            cases (Prod.mk.inj (ok_inj h)).1
        | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
          have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
          exact ih (back (some row)) b count at1 t' b' (by omega) h
    · have hge : ¬ (at_ < count) := hlt
      simp only [hge, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

/-- `Tcp`'s `Takes.pull` never returns `Pulled.Taken`. -/
theorem pull_ne_taken
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (h : (tcpTakes mem).pull s now = ok (.Taken, s')) : False := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull mem s now = ok (.Taken, s') at h
  rw [TcpLayerTopClosePull.takes_pull_spec] at h
  split at h
  · change Tcp.pull_report mem (stepped s now) = _ at h
    rw [TcpEffect.Tcp.pull_report_eq] at h
    obtain ⟨count, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨p, t', b'⟩, hloop, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hp : p = .Taken := (Prod.mk.inj (ok_inj h)).1
    subst hp
    exact pull_report_loop_ne_taken mem count.val _ _ count 0#usize t' b' (by simp) hloop
  · cases (Prod.mk.inj (ok_inj h)).1

/-- `Tcp`'s `Takes.pull` never decreases `s.clock`. -/
theorem pull_clock_le {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {p}
    (h : (tcpTakes mem).pull s now = ok (p, s')) : s.clock.val ≤ s'.clock.val := by
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull mem s now = ok (p, s') at h
  rw [TcpLayerTopClosePull.takes_pull_spec] at h
  split at h
  · change Tcp.pull_report mem (stepped s now) = _ at h
    rw [TcpEffect.Tcp.pull_report_eq] at h
    obtain ⟨count, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨p1, t', b'⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hs' : s' = { stepped s now with rows := t', reports_owed := b' } :=
      (Prod.mk.inj (ok_inj h)).2.symm
    rw [hs']
    change s.clock.val ≤ (stepped s now).clock.val
    rw [stepped_clock, effNow_val]
    exact Nat.le_max_right _ _
  · rw [← (Prod.mk.inj (ok_inj h)).2]
    exact (TcpLayerTopClosePull.quietClock_between s now).1

theorem take_report_some_of_pending {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (c : conn.Conn B E)
    (hp : row.reports.pending = true)
    (hne : rowPendingReports row ≠ [])
    (ht : conn.Conn.take_report iR iM eR eM row = ok (none, c)) : False := by
  cases (conn.Conn.take_report_effect iR iM eR eM row none c).mp ht with
  | idle next =>
    simp only [reportNext, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
    cases hc : row.reports.close <;> simp only [hc] at next <;>
      (try split_ifs at next) <;> cases next
  | clearPending next =>
    simp only [reportNext, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at next
    cases hc : row.reports.close <;> simp only [hc] at next <;>
      (try split_ifs at next) <;> simp_all [rowPendingReports]

end PullFacts
end TcpLayerTopTimersPlan
