import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Plan.PlanFirstTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

section PrepareRowOrigin

variable {M Bf Rn Rw Ow : Type}

private theorem offer_reset_not_row {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer_reset mem s at_ (TcpLayerStepClock.clockAt now) = ok (some len, s1)) (ridx : Usize) :
    s1.prepared ≠ Prepared.Row ridx := by
  have hp := (TcpLayerTopTimersProgress.offer_reset_facts mem hRows s s1 at_ now (some len) h).2.2.2.1 len rfl
  rw [hp]
  intro hc; cases hc

private theorem offer_row_origin {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at0 at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at0 (TcpLayerStepClock.clockAt now) = ok (some len, s1))
    (hsel : s1.prepared = Prepared.Row at_) :
    at0 = at_ ∧ callTime now ≤ s1.clock.val ∧
      ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
        flags = 1#u8 ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) ∧
        s1.clock.val ≤ row.now.val ∧
        PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags := by
  have tailOrigin (base : Tcp M Bf Rn Rw Ow) (r_in : conn.Conn Bf Rn)
      (back : Option (conn.Conn Bf Rn) → Rw)
      (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut base.rows at0 = ok (some r_in, back))
      (htail : (if r_in.owes then do
        let (r, b) ← match r_in.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (r_in.reset, false)
        if b then
          let (i, eff1) ← if TcpLayerStepClock.clockAt now > base.clock then ok (TcpLayerStepClock.clockAt now, TcpLayerStepClock.clockAt now) else ok (base.clock, base.clock)
          let (planned, c, b1) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { r_in with reset := r } base.key base.built eff1
          let (b2, c2, planned1) ←
            if planned = PLAN_AGAIN then do
              let (planned2, c3, b3) ← plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst c base.key b1 eff1
              ok (b3, c3, planned2)
            else ok (b1, c, planned)
          if planned1 != 1#u8 then
            ok (none, { base with rows := back (some c2), built := b2, clock := i })
          else
            let i2 ← output.Built.length b2
            ok (some i2, { base with rows := back (some c2), prepared := Prepared.Row at0, built := b2, clock := i })
        else
          Tcp.offer_reset mem { base with rows := back (some { r_in with reset := r }) } at0 (TcpLayerStepClock.clockAt now)
      else ok (none, { base with rows := back (some r_in) })) = ok (some len, s1)) :
      at0 = at_ ∧ callTime now ≤ s1.clock.val ∧
        ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
          flags = 1#u8 ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) ∧
          s1.clock.val ≤ row.now.val ∧
          PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags := by
    split at htail
    · obtain ⟨⟨r, b⟩, _, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at htail
        exact absurd hsel (offer_reset_not_row hRows _ s1 at0 now len htail at_)
      | true =>
        simp only [↓reduceIte] at htail
        obtain ⟨⟨i_clk, eff1⟩, hclk, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
        have hclk_eq : i_clk = eff1 ∧ callTime now ≤ i_clk.val := by
          split at hclk
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hclk)
            exact ⟨rfl, Nat.le_of_eq (TcpLayerStepClock.clockAt_val now).symm⟩
          · rename_i hng
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hclk)
            have : ¬ base.clock.val < (TcpLayerStepClock.clockAt now).val := hng; have := TcpLayerStepClock.clockAt_val now
            exact ⟨rfl, by omega⟩
        obtain ⟨⟨planned, c, b1⟩, hpr1, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
        obtain ⟨⟨b2, c2, planned1⟩, hpr_step, htail⟩ := bind_ok_inv htail; simp only [uncurry_apply_pair] at htail
        have runs : PreparedPlanRuns mem { r_in with reset := r } c2 base.key base.built b2 eff1 planned1 := by
          split at hpr_step
          · rename_i again
            obtain ⟨⟨planned2, c3, b3⟩, hpr2, hpr_step⟩ := bind_ok_inv hpr_step
            simp only [uncurry_apply_pair] at hpr_step
            obtain ⟨rfl, hp_eq⟩ := Prod.mk.inj (ok_inj hpr_step)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            exact Or.inr ⟨c, b1, by rwa [← again], hpr2⟩
          · obtain ⟨rfl, hp_eq⟩ := Prod.mk.inj (ok_inj hpr_step)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            exact Or.inl hpr1
        obtain ⟨r0, built0, hpr⟩ := runs.last_run
        split at htail
        · cases (Prod.mk.inj (ok_inj htail)).1
        · rename_i hnot_ne1
          have hpl1 : planned1 = 1#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hnot_ne1)
          obtain ⟨_, _, htail⟩ := bind_ok_inv htail
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj htail)
          have hat_eq : at0 = at_ := Prepared.Row.inj hsel
          subst at0
          obtain ⟨_, hread⟩ := hRows.2.1 base.rows at_ r_in back hmut c2
          have hrow_c : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some c2)) at_ = ok (some c2) := by
            rw [hread at_]; simp
          have hres := TcpLayerTopTimersEmitRow.plan_row_result
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            r0 c2 base.key built0 b2 eff1 planned1 hpr
          rcases hres.2 with h0 | ⟨_, hle_now⟩ | hpa
          · rw [hpl1] at h0; exact absurd h0 (by decide)
          · refine ⟨rfl, hclk_eq.2, { r_in with reset := r }, c2, base.built, planned1, hpl1,
              hrow_c, ?_, ?_⟩
            · rw [← hclk_eq.1] at hle_now; exact hle_now
            · change PreparedPlanRuns mem { r_in with reset := r } c2 base.key base.built b2 i_clk planned1
              rw [hclk_eq.1]; exact runs
          · rw [hpl1] at hpa; rewrite [PLAN_AGAIN_eq] at hpa; exact absurd hpa (by decide)
    · cases (Prod.mk.inj (ok_inj htail)).1
  simp only [TcpEffect.Tcp.offer_eq] at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨⟨o, back⟩, hmut, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  cases o with
  | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    simp only at h
    by_cases active : TcpLayerTier1.offerWakeActive row = true <;>
      simp only [active, ↓reduceIte] at h
    · obtain ⟨eff, _, h⟩ := bind_ok_inv h
      split at h
      · simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
        obtain ⟨⟨o0, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        cases o0 with
        | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
        | some _ =>
          simp only at h
          obtain ⟨⟨⟨_, _⟩, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨⟨written, rep⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          obtain ⟨adv, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨o1, back1⟩, hmut1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
          cases o1 with
          | none => simp only at h; cases (Prod.mk.inj (ok_inj h)).1
          | some row2 =>
            simp only at h
            exact tailOrigin
              { s with rows := written, reports_owed := rep, advice_owed := adv, clock := eff }
              row2 back1 hmut1 h
      · exact tailOrigin s row back hmut h
    · exact tailOrigin s row back hmut h

theorem choose_rows_cold_loop_origin {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at0 seen = ok (some (at_, len), s1) →
      s1.prepared = Prepared.Row at_ ∧ callTime now ≤ s1.clock.val ∧
        ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
          flags = 1#u8 ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) ∧
          s1.clock.val ≤ row.now.val ∧
          PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h => by
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h => by
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;>
          exact choose_rows_cold_loop_origin hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h
      | some l0 =>
        cases hp : self1.prepared with
        | Nothing => simp only [hp] at h; cases (Prod.mk.inj (ok_inj h)).1
        | Reset => simp only [hp] at h; cases (Prod.mk.inj (ok_inj h)).1
        | Row ridx =>
          simp only [hp] at h
          obtain ⟨hpair, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
          obtain ⟨_, hclk, horig⟩ := offer_row_origin hRows s self1 at0 ridx now l0 hof hp
          exact ⟨hp, hclk, horig⟩
    · simp only [hlt, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

theorem choose_len_loop0_origin {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      callTime now ≤ s1.clock.val ∧
        ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
          flags = 1#u8 ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) ∧
          s1.clock.val ≤ row.now.val ∧
          PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h, _ => by
    rw [TcpEffect.Tcp.choose_len_loop0_eq] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h, hsel => by
    rw [TcpEffect.Tcp.choose_len_loop0_eq] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;>
          exact choose_len_loop0_origin hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h hsel
      | some l0 =>
        obtain ⟨hlo, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain rfl := Option.some.inj hlo
        obtain ⟨_, hclk, horig⟩ := offer_row_origin hRows s self1 at0 at_ now l0 hof hsel
        exact ⟨hclk, horig⟩
    · simp only [hlt, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

theorem choose_len_loop1_origin {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at0 seen at_ len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at0 seen = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      callTime now ≤ s1.clock.val ∧
        ∃ (r0 row : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
          flags = 1#u8 ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row) ∧
          s1.clock.val ≤ row.now.val ∧
          PreparedPlanRuns mem r0 row s1.key built0 s1.built s1.clock flags
  | 0, s, s1, now, count, at0, seen, _, _, hfuel, h, _ => by
    rw [TcpEffect.Tcp.choose_len_loop1_eq] at h
    have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | fuel + 1, s, s1, now, count, at0, seen, at_, len, hfuel, h, hsel => by
    rw [TcpEffect.Tcp.choose_len_loop1_eq] at h
    by_cases hlt : seen < count
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨⟨o, self1⟩, hof, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases o with
      | none =>
        obtain ⟨seen1, hseen1, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have hseen_v : seen1.val = seen.val + 1 := add_ok seen 1#usize seen1 hseen1
        have hlt_v : seen.val < count.val := hlt
        split at h <;>
          exact choose_len_loop1_origin hRows fuel self1 s1 now count _ seen1 at_ len (by omega) h hsel
      | some l0 =>
        obtain ⟨hlo, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain rfl := Option.some.inj hlo
        obtain ⟨_, hclk, horig⟩ := offer_row_origin hRows s self1 at0 at_ now l0 hof hsel
        exact ⟨hclk, horig⟩
    · simp only [hlt, ↓reduceIte] at h
      cases (Prod.mk.inj (ok_inj h)).1

end PrepareRowOrigin

section WriteSentEmitTotal

theorem finish_write_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (b : output.Built) (out s2 : Slice U8)
    (back : Slice U8 → Slice U8) (text : Usize) (sum : fictionet_codec.checksum.Internet)
    (hwf : RingWf lwB c.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val)
    (htot_le : b.header.val + text.val ≤ 65535)
    (hs2l : s2.length = b.header.val)
    (hhdr_ge : 20 ≤ b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hsum : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes c.ends.network (b.header.val + text.val) ++ s2.val)) :
    ∃ out', (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text bR bM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out') ∧ out'.length = out.length := by
  have hs2vl : s2.val.length = b.header.val := hs2l
  have hovl : out.val.length = b.header.val + text.val := hol
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega)]
  have husize_max : 65535 + 8 ≤ Usize.max := by
    rw [Usize.max_def]
    rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  have hmid : ∃ out1 sum1 s4_bytes,
      (if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text bR bM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)) = ok (out1, sum1) ∧
      out1.val = s2.val ++ s4_bytes ∧
      s4_bytes.length = text.val ∧
      sum1 = s4_bytes.foldl CodecMeaning.ibyte sum := by
    by_cases hgt : text > 0#usize
    · simp only [hgt, ↓reduceIte, lift, bind_ok]
      have htpos : 0 < b.plan.text.val := by have : 0 < text.val := hgt; omega
      obtain ⟨huna_le, hseq_end, _⟩ := hspan htpos
      obtain ⟨i5, hi5, hi5v⟩ := TcpLayerTopTimersPlan.sub0_exists b.plan.seq c.incarnation.send.una
      rw [hi5, bind_ok]
      obtain ⟨⟨s4, back1⟩, hs4, hs4v, _, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by
            show b.header.val ≤ (back s2).val.length
            rw [hout1_base, List.length_append]; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs4, bind_ok]
      simp only [uncurry_apply_pair]
      have hs4_len : s4.length = text.val := by
        show s4.val.length = text.val
        rw [hs4v, hout1_base, List.drop_left' hs2vl, List.length_drop, hovl]; omega
      have hoff_val : (UScalar.cast .Usize i5).val = b.plan.seq.val - c.incarnation.send.una.val := by
        rw [UScalar.cast_val_eq, hi5v]
        apply Nat.mod_eq_of_lt
        have hlt_b : b.plan.seq.val - c.incarnation.send.una.val ≤ c.send_buffer.len.val := by omega
        exact Nat.lt_of_le_of_lt hlt_b c.send_buffer.len.hBounds
      obtain ⟨sum1, s6, hct, hs6l, hsum1⟩ :=
        TcpLayerTopDataRing.copy_text_total eR eM lwB c sum (UScalar.cast .Usize i5) s4
          hwf (by rw [hoff_val, hs4_len, htv]; omega) (by rw [hs4_len]; omega)
      rw [hct, bind_ok]
      simp only [uncurry_apply_pair]
      have hs6vl : s6.val.length = text.val := hs6l.trans hs4_len
      have hfit1 : b.header.val + s6.val.length ≤ (s2.val ++ out.val.drop b.header.val).length := by
        rw [List.length_append, List.length_drop, hs2vl, hs6vl, hovl]; omega
      have hfit2 : (s2.val ++ out.val.drop b.header.val).length ≤ b.header.val + s6.val.length := by
        rw [List.length_append, List.length_drop, hs2vl, hs6vl, hovl]; omega
      have hout_s6 : (back1 s6).val = s2.val ++ s6.val := by
        rw [hback1, hout1_base, CodecMeaning.setSlice_eq _ _ _ hfit1,
          List.take_left' hs2vl, List.drop_eq_nil_of_le hfit2, List.append_nil]
      exact ⟨back1 s6, sum1, s6.val, rfl, hout_s6, hs6vl, hsum1⟩
    · simp only [hgt, ↓reduceIte]
      have ht0 : text.val = 0 := by have : ¬ 0 < text.val := hgt; omega
      have hdrop0 : out.val.drop b.header.val = [] := List.drop_eq_nil_of_le (by omega)
      exact ⟨back s2, sum, [], rfl, by rw [hout1_base, hdrop0], ht0.symm, rfl⟩
  obtain ⟨out1, sum1, s4_bytes, hmid_eq, hout1_val, hs4_len, hsum1⟩ := hmid
  rw [hmid_eq, bind_ok]; simp only [uncurry_apply_pair]
  obtain ⟨⟨s5, back2⟩, hs5, hs5v, _, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout1_val, List.length_append]; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5, bind_ok]
  simp only [uncurry_apply_pair]
  have hs5_eq : s5 = s2 := by
    apply Slice.ext
    rw [hs5v, hout1_val, List.slice]
    simp only [List.drop_zero, Nat.sub_zero]
    exact List.take_left' hs2vl
  rw [hs5_eq]
  have hh3 := CodecMeaning.holds_foldl s4_bytes _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, _⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have h16_fits : (16#usize : Usize).val + 2 ≤ s2.length := by
    change 16 + 2 ≤ s2.length; omega
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum h16_fits)
  have hseal_len : sealed.val.length = b.header.val := by
    rw [hseal_val, TcpSegmentRfc.wr_length _ _ _ (by simpa [Wire.beBytes] using h16_fits)]
    exact hs2vl
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal
    rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hseal_eq, bind_ok]
  refine ⟨back2 sealed, rfl, ?_⟩
  show (back2 sealed).val.length = out.val.length
  have hout_fin : (back2 sealed).val = sealed.val ++ s4_bytes := by
    rw [hback2, hout1_val]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min sealed.val.length (s2.val.length + s4_bytes.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2vl]
  rw [hout_fin, List.length_append, hseal_len, hs4_len]
  exact hol.symm

/-- `output.Conn.resend_waits` is unconditionally total on any row meeting `SackBoardInv` and
standard send/MSS bounds. -/
theorem resend_waits_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (pl : output.Plan)
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826) :
    ∃ w : Bool, output.Conn.resend_waits bR bM eR eM row pl = ok w := by
  have planTotal : ∃ plan, output.Conn.plan_resend bR bM eR eM row = ok plan := by
    unfold output.Conn.plan_resend
    cases kind : row.incarnation.resend <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] <;>
      rw [conn_resend_id row _ kind.symm]
    · exact TcpLayerTopTimersPlan.plan_first_total bR bM eR eM lwE row hsack hmax_lt huna_le
    · exact TcpLayerTopTimersPlan.plan_first_total bR bM eR eM lwE row hsack hmax_lt huna_le
    · exact TcpLayerTopTimersPlan.plan_lost_total bR bM eR eM lwE row hsack hmss hmax_lt hspan
  have fallback (state : conn.State) (recovery : congestion.Recovery) (resend : conn.Resend)
      (stateEq : state = row.incarnation.state) (recoveryEq : recovery = row.incarnation.congestion.recovery)
      (resendEq : resend = row.incarnation.resend) (stamps : row.incarnation.agreed.stamps = .On) :
      ∃ ready : Bool, (do
        let planned ← output.Conn.plan_resend bR bM eR eM
          { row with
            incarnation.state := state
            incarnation.resend := resend
            incarnation.agreed.stamps := .On
            incarnation.congestion.recovery := recovery }
        match planned with
        | none => ok false
        | some repair => if repair.text > 0#u64 then ok true else ok false : Result Bool) = ok ready := by
    subst state
    subst resend
    have same := conn_stamps_rec_id row .On recovery stamps.symm recoveryEq
    obtain ⟨planned, run⟩ := planTotal
    rw [same, run, bind_ok]
    cases planned with
    | none => exact ⟨false, rfl⟩
    | some plan =>
      by_cases positive : plan.text > 0#u64
      · exact ⟨true, by simp [positive]⟩
      · exact ⟨false, by simp [positive]⟩
  unfold output.Conn.resend_waits
  split
  · exact ⟨false, rfl⟩
  · split
    · exact ⟨false, rfl⟩
    · split
      · cases state : row.incarnation.state <;>
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        all_goals
          first
          | exact ⟨false, rfl⟩
          | (cases recovery : row.incarnation.congestion.recovery <;>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte])
        all_goals
          first
          | (cases stamps : row.incarnation.agreed.stamps <;>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
             · exact ⟨false, rfl⟩
             · exact fallback _ _ _ state.symm recovery.symm rfl stamps)
          | (cases resend : row.incarnation.resend <;>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
             all_goals
               first
               | exact ⟨true, rfl⟩
               | (cases stamps : row.incarnation.agreed.stamps <;>
                   simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                  · exact ⟨false, rfl⟩
                  · exact fallback _ _ _ state.symm recovery.symm resend.symm stamps))
      · exact ⟨false, rfl⟩

local macro "sent_core_rfl" : tactic =>
  `(tactic| refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl,
     fun _ => rfl⟩)

theorem SentCorePreserved.trans {B E : Type} {a b c : conn.Conn B E}
    (h1 : SentCorePreserved a b) (h2 : SentCorePreserved b c) : SentCorePreserved a c where
  generation_eq := h2.generation_eq.trans h1.generation_eq
  ends_eq := h2.ends_eq.trans h1.ends_eq
  bound_eq := h2.bound_eq.trans h1.bound_eq
  reset_eq := h2.reset_eq.trans h1.reset_eq
  reports_eq := h2.reports_eq.trans h1.reports_eq
  now_eq := h2.now_eq.trans h1.now_eq
  settings_eq := h2.settings_eq.trans h1.settings_eq
  send_buffer_eq := h2.send_buffer_eq.trans h1.send_buffer_eq
  recv_buffer_eq := h2.recv_buffer_eq.trans h1.recv_buffer_eq
  early_eq := h2.early_eq.trans h1.early_eq
  sacked_eq := h2.sacked_eq.trans h1.sacked_eq
  agreed_eq := h2.agreed_eq.trans h1.agreed_eq
  opened_eq := h2.opened_eq.trans h1.opened_eq
  isn_eq := h2.isn_eq.trans h1.isn_eq
  rtt_eq := h2.rtt_eq.trans h1.rtt_eq
  rtt_config_eq := h2.rtt_config_eq.trans h1.rtt_config_eq
  tx_base_sum_eq := h2.tx_base_sum_eq.trans h1.tx_base_sum_eq
  tx_max_len_eq := h2.tx_max_len_eq.trans h1.tx_max_len_eq
  ts_recent_eq := h2.ts_recent_eq.trans h1.ts_recent_eq
  has_rx_ack_window_eq := h2.has_rx_ack_window_eq.trans h1.has_rx_ack_window_eq
  last_rx_ack_window_eq := h2.last_rx_ack_window_eq.trans h1.last_rx_ack_window_eq
  last_heard_eq := h2.last_heard_eq.trans h1.last_heard_eq
  soft_error_eq := h2.soft_error_eq.trans h1.soft_error_eq
  challenge_eq := h2.challenge_eq.trans h1.challenge_eq
  recv_cold_eq := h2.recv_cold_eq.trans h1.recv_cold_eq
  tw_at_far_eq := h2.tw_at_far_eq.trans h1.tw_at_far_eq
  time_wait_eq := h2.time_wait_eq.trans h1.time_wait_eq
  idle_eq := h2.idle_eq.trans h1.idle_eq
  ecn_enabled_eq := h2.ecn_enabled_eq.trans h1.ecn_enabled_eq
  ecn_hold_eq := h2.ecn_hold_eq.trans h1.ecn_hold_eq
  send_iss_eq := h2.send_iss_eq.trans h1.send_iss_eq
  send_una_eq := h2.send_una_eq.trans h1.send_una_eq
  send_window_eq := h2.send_window_eq.trans h1.send_window_eq
  send_wl1_eq := h2.send_wl1_eq.trans h1.send_wl1_eq
  send_wl2_eq := h2.send_wl2_eq.trans h1.send_wl2_eq
  send_max_window_eq := h2.send_max_window_eq.trans h1.send_max_window_eq
  recv_next_eq := h2.recv_next_eq.trans h1.recv_next_eq
  recv_irs_eq := h2.recv_irs_eq.trans h1.recv_irs_eq
  recv_fin_eq := h2.recv_fin_eq.trans h1.recv_fin_eq
  recv_urgent_eq := h2.recv_urgent_eq.trans h1.recv_urgent_eq
  send_cold_urgent_eq := h2.send_cold_urgent_eq.trans h1.send_cold_urgent_eq
  send_cold_urgent_active_eq := h2.send_cold_urgent_active_eq.trans h1.send_cold_urgent_active_eq
  send_cold_active_ts_offer_eq :=
    h2.send_cold_active_ts_offer_eq.trans h1.send_cold_active_ts_offer_eq
  deferred_bit_eq := h2.deferred_bit_eq.trans h1.deferred_bit_eq
  neg_advice_eq := h2.neg_advice_eq.trans h1.neg_advice_eq
  send_cold_crossing_eq := h2.send_cold_crossing_eq.trans h1.send_cold_crossing_eq
  repair_eq := h2.repair_eq.trans h1.repair_eq
  cubic_eq := h2.cubic_eq.trans h1.cubic_eq
  isn_chosen_at_eq := h2.isn_chosen_at_eq.trans h1.isn_chosen_at_eq
  fresh_back := fun hs => by
    have hb : b.incarnation.state = .SynSent ∨ b.incarnation.state = .SynReceived := by
      rcases h2.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
      · rw [← e]; exact hs
      all_goals (rw [e] at hs; rcases hs with hs | hs <;> cases hs)
    exact (h2.fresh_back hs).trans (h1.fresh_back hb)
  state_step := by
    rcases h1.state_step with e1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · rcases h2.state_step with e2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inl (e2.trans e1)
      · exact Or.inr (Or.inl ⟨e1.symm.trans h2a, h2b⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e1.symm.trans h2a, h2b⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨e1.symm.trans h2a, h2b⟩))
    · rcases h2.state_step with e2 | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · exact Or.inr (Or.inl ⟨h1a, e2.trans h1b⟩)
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
    · rcases h2.state_step with e2 | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h1a, e2.trans h1b⟩))
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
    · rcases h2.state_step with e2 | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h1a, e2.trans h1b⟩))
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a
      · cases h1b.symm.trans h2a

/-- Every `Part` outside `emitChangedParts` is preserved across `SentCorePreserved`. -/
theorem SentCorePreserved.same_untouched {B E : Type} {c c1 : conn.Conn B E}
    (h : SentCorePreserved c c1) (p : Part) (hp : p ∉ emitChangedParts) :
    p.Same c c1 := by
  cases p with
  | state | reopenFromTw | ecnState | sendNext | sendMax | sendFin | recvEdge | recvUnack
  | sendColdTs | sendColdLoss | lastAckSent | ackOwed | timersAck | retransState
  | timersRetransmit | congestion | probesUnanswered | keepAliveFrom | keepAliveOwed
  | probeAnswered | outstandingSince | karn | probeAt | resend =>
    exact absurd (by decide) hp
  | ends => exact h.ends_eq
  | bound => exact h.bound_eq
  | now => simp only [Part.Same]; rw [h.now_eq]
  | opened => exact h.opened_eq
  | agreed => exact h.agreed_eq
  | offerTs =>
    simp only [Part.Same, TcpLayerUser.connSynTimestampOffer]
    have h1 : c1.send_cold.active_ts_offer = c.send_cold.active_ts_offer := h.send_cold_active_ts_offer_eq
    have h2 : c1.offer_timestamps = c.offer_timestamps := congrArg conn.Settings.offer_timestamps h.settings_eq
    rw [h1, h2]
  | ecnEnabled => exact h.ecn_enabled_eq
  | repair => exact h.repair_eq
  | cubic => exact h.cubic_eq
  | sendIss => exact h.send_iss_eq
  | sendUna => exact h.send_una_eq
  | sendWindow => exact h.send_window_eq
  | sendWl => exact ⟨h.send_wl1_eq, h.send_wl2_eq⟩
  | sendMaxWindow => exact h.send_max_window_eq
  | sendBuffer => exact h.send_buffer_eq
  | recvNext => exact h.recv_next_eq
  | recvIrs => exact h.recv_irs_eq
  | recvFin => exact h.recv_fin_eq
  | recvBuffer => exact h.recv_buffer_eq
  | recvEarly => exact h.early_eq
  | recvUrgent => exact h.recv_urgent_eq
  | recvColdUrgent =>
    exact ⟨congrArg conn.RecvCold.urgent_signaled h.recv_cold_eq,
      congrArg conn.RecvCold.consumed h.recv_cold_eq⟩
  | recvColdFin => exact congrArg conn.RecvCold.early_fin h.recv_cold_eq
  | recvColdTs => exact congrArg conn.RecvCold.ts_recent_at h.recv_cold_eq
  | recvColdLast => exact congrArg conn.RecvCold.early_last h.recv_cold_eq
  | sendColdUrgent => exact ⟨h.send_cold_urgent_eq, h.send_cold_urgent_active_eq⟩
  | rxAckWindow => exact ⟨h.has_rx_ack_window_eq, h.last_rx_ack_window_eq⟩
  | tsRecent => exact h.ts_recent_eq
  | nagle => exact congrArg conn.Settings.nagle h.settings_eq
  | ccAlgorithm => exact congrArg conn.Settings.algorithm h.settings_eq
  | retransLimits => exact congrArg conn.Settings.r2_ms h.settings_eq
  | userTimeoutMs => exact congrArg conn.Settings.user_timeout_ms h.settings_eq
  | keepAliveMs => exact congrArg conn.Settings.keep_alive_ms h.settings_eq
  | reportsEnabled => exact congrArg conn.Settings.reports h.settings_eq
  | tos => exact congrArg conn.Settings.tos h.settings_eq
  | hopLimit => exact congrArg conn.Settings.hop_limit h.settings_eq
  | crossing => exact h.send_cold_crossing_eq
  | idle => exact h.idle_eq
  | lastHeard => exact h.last_heard_eq
  | rtt => exact h.rtt_eq
  | settingsRead =>
    exact ⟨congrArg conn.Settings.offer_timestamps h.settings_eq,
      congrArg conn.Settings.challenge_limit h.settings_eq,
      congrArg conn.Settings.challenge_interval_ms h.settings_eq⟩

end WriteSentEmitTotal

section HostBurstAndAssembly

/-- `Kept` preservation across `emitCallsEvs`, appending `[.down (.unit rq octets)]` to `h`. -/
theorem kept_append_emit_burst {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {nm : Nat} {pair : Lookup.Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {aux : List TimerAuxEntry} {cs' : Nat → List (Inc Msg)}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {octets : List U8}
    (hKept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (haux : ∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced)
    (hxt : tx.t = t)
    (hR' : HostReads (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ emitCallsEvs nm pair t tx more aux)) cs')
    (hrd : tcpReading.down (.unit rq octets)
      (.conn pair.localSocket.address pair.remoteSocket.address
        (.segment tx.bytes tx.ect tx.dontFragment more)))
    (howed : ∃ ost', owedState (l ++ emitCallsEvs nm pair t tx more aux) = some ost')
    (hprs : ∃ prs', pendingReports (l ++ emitCallsEvs nm pair t tx more aux) = some prs')
    (hnd : NonDecreasing (l ++ emitCallsEvs nm pair t tx more aux)) :
    Kept (tcpHostForm receiveBytes key) tcpReading
      (l ++ emitCallsEvs nm pair t tx more aux) (h ++ [.down (.unit rq octets)]) := by
  obtain ⟨hb_nil, ha_nil, hu_nil, hd_one, _, _, _, _⟩ :=
    emitCallsEvs_projections nm pair t tx more aux haux hxt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨cs', hR'⟩, howed, hprs, hnd, ?_,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
    apply unmatchedIcmpOk_append hKept.allowed.2.2.2.2.1
    intro event memEv t0 fb eq
    rw [eq] at memEv
    unfold emitCallsEvs at memEv
    obtain ⟨_, _, hcontra⟩ := List.mem_map.mp memEv
    cases hcontra
  · change (l ++ emitCallsEvs nm pair t tx more aux).flatMap CallsEv.below =
      tookBelow tcpReading [] (h ++ [.down (.unit rq octets)])
    rw [List.flatMap_append, hb_nil, List.append_nil, tookBelow_append]
    change l.flatMap CallsEv.below = tookBelow tcpReading [] h ++ ([] ++ [])
    rw [List.append_nil, List.append_nil]
    exact hKept.below
  · change (l ++ emitCallsEvs nm pair t tx more aux).flatMap CallsEv.above =
      tookAbove tcpReading [] (h ++ [.down (.unit rq octets)])
    rw [List.flatMap_append, ha_nil, List.append_nil, tookAbove_append]
    change l.flatMap CallsEv.above = tookAbove tcpReading [] h ++ ([] ++ [])
    rw [List.append_nil, List.append_nil]
    exact hKept.above
  · change List.Forall₂ tcpReading.up (ups (h ++ [.down (.unit rq octets)]))
      ((l ++ emitCallsEvs nm pair t tx more aux).flatMap CallsEv.up)
    rw [ups_append, List.flatMap_append, hu_nil, List.append_nil]
    have hu_down : ups ([.down (.unit rq octets)] : List LayerEv) = [] := rfl
    rw [hu_down, List.append_nil]
    exact hKept.up
  · change List.Forall₂ tcpReading.down (downs (h ++ [.down (.unit rq octets)]))
      ((l ++ emitCallsEvs nm pair t tx more aux).flatMap CallsEv.down)
    rw [downs_append, List.flatMap_append, hd_one]
    simp only [downs_cons, asDown_down, Option.toList_some, List.singleton_append, List.append_nil]
    exact forall2_append hKept.down (List.Forall₂.cons hrd List.Forall₂.nil)

theorem pair_mem_stateOf_tcbs_of_fourTuple {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (init : List (Inc Msg)) (aw : Option (Lookup.Awaits Address))
    (hrm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state) :
    inc.pair ∈ (stateOf (init ++ [inc]) (TcpLayerTopRecoverable.total init + inc.own.length) aw).tcbs := by
  unfold stateOf
  rw [TcpLayerTopRecoverable.current_last inc init]
  dsimp only
  have hlog : inc.carried ++ inc.own = inc.log := rfl
  have hpr : proj (entries (inc.carried ++ inc.own)) = inc.proto := rfl
  rw [hpr, hrm.not_ended]
  by_cases hph : phase inc.agreed inc.proto = .start
  · have hst : row.state = .SynSent := by
      have h1 : rowPhase row = .start := hrm.phase_eq.symm.trans hph
      unfold rowPhase at h1
      cases hst : row.state with
      | SynSent => rfl
      | Closed => simp [HasFourTuple, hst] at hft
      | Listen => simp [HasFourTuple, hst] at hft
      | _ => rw [hst] at h1; simp at h1
    have hnl : listens inc.log = false := (hrm.live_sync hft).2 hst
    have hlive := (hrm.live_sync hft).1
    have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
    have hany : (entries inc.log).any Entry.openCall = true := by
      unfold connectionLive at hlive
      simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive
      exact hlive.1
    have hao := activeOpen_of_open_not_listens_local inc.log hany hnl
    rw [hlog]
    simp [hph, hnl, hao]
  · simp [hph]

end HostBurstAndAssembly

#print axioms resend_waits_total
#print axioms kept_append_emit_burst
end TcpLayerTopTimersRowEmit
