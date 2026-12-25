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
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferFreshRecords
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.OfferNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneQuiet
import TcpLayer.Lemmas.Timers.Quiet.ColdWalkNoneQuiet
import TcpLayer.Lemmas.Timers.Wake.PlanClosed
import TcpLayer.Lemmas.Timers.Quiet.TickQuietTimers
import TcpLayer.Lemmas.Timers.Quiet.UnvisitedQuietWfStep
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake TcpLayerTopTimersChosen
open TcpLayerStepClock
  TcpLayerTopTimersWakeStep TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersReset TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section QuietHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Every slot in the unvisited window `cycDist count at_ j < chooseLenRem count start at_` whose final row
a tick is due for, or whose first row has `COLD_DEFERRED = 0`, is quiet after `choose_len_loop0` returns `none`. -/
private theorem choose_len_loop0_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize),
      start.val < count.val → at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      s.owed_len = 0#usize →
      (∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length) →
      (∀ j row, j.val < count.val →
        cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        QuietRowWf lwE s.clock row) →
      TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (none, s1) →
      ∀ j row, j.val < count.val →
        cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j = ok (some row) →
        (TcpEffect.TickRuns row (effNow s now) ∨
         ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r0) →
           (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
        row.owes = false ∧
        (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
        (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count start at_ hs ha hfuel _ _ _ _ _ j row _ hdist _ _
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | succ k ih =>
    intro s s1 now count start at_ hs ha hfuel hcnt howed hcap huv hloop j row hj hdist hrow1 hnd_row
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hs ha] at hloop
    obtain ⟨⟨o1, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
    cases o1 with
    | some len => cases (Prod.mk.inj (ok_inj hloop)).1
    | none =>
      obtain ⟨hclk2_ge, hclk2_le, howed2, _, _, _, hcnt2, hother2, _⟩ := offer_none_facts mem hRows s s2 at_ now hoff
      have hcnt2' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count := hcnt2.trans hcnt
      have hcap2 : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok sl → 0 < sl.length := by
        have howed_eq : s2.owed = s.owed := offer_none_owed mem hRows s s2 at_ now hoff
        rw [howed_eq]; exact hcap
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      obtain ⟨nextAt, hnextAt, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := by simpa using add_ok at_ 1#usize at1 hat1
      obtain ⟨hnext_lt, -, hdone_iff, hrem_step, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hnextAt
      have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
        split at hnextAt
        · rename_i heq
          have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
          rw [← ok_inj hnextAt]; simp [h1]
        · rename_i hne1
          have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
          rw [← ok_inj hnextAt]; simp [h1, hat1v]
      have finish_at : j = at_ →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some row) →
          row.owes = false ∧
          (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
          (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
        intro hjeq hrow2
        subst hjeq
        obtain ⟨o0, _, hrow0, hmut0⟩ := hRows.1 s.rows j
        cases o0 with
        | none =>
          exfalso
          simp only [TcpEffect.Tcp.offer_eq] at hoff
          rw [hmut0, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hoff)
          rw [hRows.2.2.2 s.rows j _ hmut0, hrow0] at hrow2; cases ok_inj hrow2
        | some r0 =>
          have hrem_pos := TcpEffect.Tcp.chooseLenRem_pos hs ha
          have hwf0 := huv j r0 hj (by unfold cycDist; simp; omega) hrow0
          have hnd0 : TcpEffect.TickRuns r0 (effNow s now) := by
            rcases hnd_row with hnd_f | hnd_i
            · by_contra hne
              exact offer_none_preserves_deferred mem hRows s s2 j now r0 row hrow0 hrow2 hne hoff hnd_f
            · exact Or.inl (hnd_i r0 hrow0)
          obtain ⟨row', hrow', how', hw', ha'⟩ := offer_none_quiet mem hRows lwE s s2 j now r0 hrow0 hnd0 hwf0 hoff
          rw [hrow'] at hrow2; obtain rfl := Option.some.inj (ok_inj hrow2)
          -- With no reply owed and a place in the ring, no abort reset waits.
          have how'' : row'.owes = false := how'.resolve_right (fun ⟨_, _, sl, hsl, hlen⟩ => by
            have hpos := hcap sl hsl
            have h0 : (0#usize).val = 0 := rfl
            rw [howed, h0] at hlen
            omega)
          exact ⟨how'', hw', ha'⟩
      by_cases hdone : nextAt = start
      · simp only [hdone, ↓reduceIte] at hloop
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        have hrem1 : TcpEffect.Tcp.chooseLenRem count start at_ = 1 := hdone_iff.mp hdone
        have hj_eq : j = at_ := UScalar.eq_of_val_eq (by unfold cycDist at hdist; split at hdist <;> omega)
        exact finish_at hj_eq hrow1
      · simp only [hdone, ↓reduceIte] at hloop
        have hrem_next := hrem_step hdone
        by_cases hjeq : j = at_
        · have hrow_same : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j := by
            have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
              subst hjeq; unfold cycDist; rw [hnv]; split <;> (split <;> omega)
            have hrem_le : TcpEffect.Tcp.chooseLenRem count start nextAt ≤ cycDist count.val nextAt.val j.val := by
              have := TcpEffect.Tcp.chooseLenRem_add_seen hs ha
              omega
            have huntouched : ∀ (f : Nat) (sa sb : Tcp M Bf Rn Rw Ow) (a0 : Usize),
                a0.val < count.val →
                TcpEffect.Tcp.chooseLenRem count start a0 ≤ f →
                TcpEffect.Tcp.chooseLenRem count start a0 ≤ cycDist count.val a0.val j.val →
                TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) sa count start a0 = ok (none, sb) →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sb.rows j =
                  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sa.rows j := by
              intro f
              induction f with
              | zero =>
                intro sa sb a0 ha0 hf _ _
                have := TcpEffect.Tcp.chooseLenRem_pos hs ha0
                omega
              | succ m ihm =>
                intro sa sb a0 ha0 hf hcd' hl
                rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hs ha0] at hl
                obtain ⟨⟨om, sc⟩, hofm, hl⟩ := bind_ok_inv hl; simp only [uncurry_apply_pair] at hl
                cases om with
                | some _ => cases (Prod.mk.inj (ok_inj hl)).1
                | none =>
                  obtain ⟨_, _, _, _, _, _, _, hothm, _⟩ := offer_none_facts mem hRows sa sc a0 now hofm
                  have hrem_pos_m := TcpEffect.Tcp.chooseLenRem_pos hs ha0
                  have hne_m : j ≠ a0 := by
                    intro he; subst he; unfold cycDist at hcd'; simp at hcd'; omega
                  have hne_mv : j.val ≠ a0.val := fun hv => hne_m (UScalar.eq_of_val_eq hv)
                  obtain ⟨a0', ha0', hl⟩ := bind_ok_inv hl
                  obtain ⟨na, hna, hl⟩ := bind_ok_inv hl
                  have ha0'v : a0'.val = a0.val + 1 := by simpa using add_ok a0 1#usize a0' ha0'
                  obtain ⟨hna_lt, -, -, hrem_m, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha0 ha0'v hna
                  have hnav : na.val = if a0.val + 1 = count.val then 0 else a0.val + 1 := by
                    split at hna
                    · rename_i he
                      have : a0.val + 1 = count.val := by have := congrArg UScalar.val he; omega
                      rw [← ok_inj hna]; simp [this]
                    · rename_i hn
                      have : a0.val + 1 ≠ count.val := fun he => hn (UScalar.eq_of_val_eq (by omega))
                      rw [← ok_inj hna]; simp [this, ha0'v]
                  have ⟨_, hds_m⟩ := cycDist_step_q count.val a0.val na.val j.val ha0 hj hne_mv hnav
                  by_cases hdm : na = start
                  · simp only [hdm, ↓reduceIte] at hl
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl)
                    exact hothm j hne_m
                  · simp only [hdm, ↓reduceIte] at hl
                    have := hrem_m hdm
                    exact (ihm sc sb na hna_lt (by omega) (by omega) hl).trans (hothm j hne_m)
            exact huntouched (TcpEffect.Tcp.chooseLenRem count start nextAt) s2 s1 nextAt
              hnext_lt (le_refl _) hrem_le hloop
          rw [hrow_same] at hrow1
          exact finish_at hjeq hrow1
        · have huv2 : ∀ j' r', j'.val < count.val →
              cycDist count.val nextAt.val j'.val < TcpEffect.Tcp.chooseLenRem count start nextAt →
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j' = ok (some r') →
              QuietRowWf lwE s2.clock r' := by
            intro j' r' hj' hd' hr'
            have hne' : j' ≠ at_ := by
              intro heq; subst heq
              have hcd : cycDist count.val nextAt.val j'.val = count.val - 1 := by
                unfold cycDist; rw [hnv]; split <;> (split <;> omega)
              have := TcpEffect.Tcp.chooseLenRem_add_seen hs ha
              omega
            rw [hother2 j' hne'] at hr'
            have hne_v : j'.val ≠ at_.val := fun hv => hne' (UScalar.eq_of_val_eq hv)
            have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j'.val ha hj' hne_v hnv
            exact quietRowWf_mono (huv j' r' hj' (by omega) hr') hclk2_ge
          have hne_v : j.val ≠ at_.val := fun hv => hjeq (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j.val ha hj hne_v hnv
          have hnd_next : TcpEffect.TickRuns row (effNow s2 now) ∨
              ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some r0) →
                (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
            rcases hnd_row with h1 | h2
            · refine Or.inl ?_
              rwa [show effNow s2 now = effNow s now from
                UScalar.eq_of_val_eq (by rw [effNow_val, effNow_val]; omega)]
            · exact Or.inr fun r0 hr0 => h2 r0 (by rw [← hother2 j hjeq]; exact hr0)
          have hih := ih s2 s1 now count start nextAt hs hnext_lt (by omega) hcnt2'
            (howed2.trans howed) hcap2 huv2 hloop j row hj (by omega) hrow1 hnd_next
          have hmax_eq : max s2.clock.val (callTime now) = max s.clock.val (callTime now) := by omega
          rw [hmax_eq] at hih
          exact hih

private theorem choose_len_loop1_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize)
    (hs : start.val < count.val) (ha : at_.val < count.val)
    (hfuel : TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (huv : ∀ j row, j.val < count.val →
      cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      QuietRowWf lwE s.clock row)
    (hnd : ∀ j row, j.val < count.val →
      cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hloop : TcpEffect.Tcp.chooseLenWalk₁ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (none, s1)) :
    ∀ j row, j.val < count.val →
      cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count start at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j = ok (some row) →
      row.owes = false ∧
      (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
      (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
  rw [choose_len_loop1_eq_loop0 mem s now count start at_ hs ha] at hloop
  intro j row hj hdist hrow1
  exact choose_len_loop0_none_quiet mem hRows lwE fuel s s1 now count start at_ hs ha hfuel hcnt
    howed hcap huv hloop j row hj hdist hrow1 (Or.inr fun r0 hr0 => hnd j r0 hj hdist hr0)

/-- Master post-`none` quietness theorem for `Layer.prepare`:
when `prepare s now = ok (none, s')` from a `TcpTopRel` state `s`, every row in `s'` that is not
deferred, or whose user timeout is reached (so that a tick is due), owes nothing (`owes = false`)
or owes only its abort reset (`reset ≠ None`), which waits for a free place of the owed ring
behind the deferred head; its
`timers.wake > max s.clock now` (when `< FAR`), and `timers.ack ≠ FAR → timers.ack > max s.clock now`. -/
theorem prepare_none_quiet_of_tick {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row →
      (isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row → TcpEffect.TickRuns row (effNow s now)) →
      (row.owes = false ∨
        (row.reset ≠ conn.Reset.None ∧ row.incarnation.state = .Closed ∧ 0 < s'.owed_len.val ∧
          (s'.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧ FullRing mem s')) ∧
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
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r) →
      QuietRowWf (runsLaw laws) s.clock r :=
    fun i r hi hr => quietRowWf_of_rel hRel ⟨count, hcnt, hi, hr⟩
  have hnd_of_zero : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 →
      ∀ i r, i.val < count.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r) →
      (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    intro hzero i r hi hr
    by_cases hcl_st : r.incarnation.state = .Closed
    · exact ((hRows.slot_wf i r ⟨count, hcnt, hi, hr⟩).closed hcl_st).2.2
    · by_contra hne
      exact hRel.host_queue.deferred_rows_sync ⟨i, r, ⟨count, hcnt, hi, hr⟩, hcl_st, hne⟩ hzero
  intro j row hslot hticks
  obtain ⟨n', hn', hj', hrow'⟩ := hslot
  simp only [TcpEffect.Tcp.choose_len_eq] at hcl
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
    have hcnt_st : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_st.rows = ok count := by rw [hst_rows]; exact hcnt
    have hwf_st : ∀ i r, i.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_st.rows i = ok (some r) →
        QuietRowWf (runsLaw laws) s_st.clock r := by
      intro i r hi hr; rw [hst_rows] at hr
      exact quietRowWf_mono (hwf_all i r hi hr) (by rw [hclk_st, heff_v]; omega)
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    -- `s2` has `s2.owed_len = 0` (else `choose_len` returns `some`, contradicting `none`!)
    have hs2_props : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count ∧
        s2.clock = eff ∧ s2.owed = s.owed ∧
        (∀ i r, i.val < count.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some r) →
          QuietRowWf (runsLaw laws) s2.clock r) ∧
        (s2.deferred_mask = 0#u8 → ∀ i r, i.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some r) →
          (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
        (s2.deferred_mask ≠ 0#u8 → s2 = s_st) := by
      split at hs2
      · simp only [TcpEffect.Tcp.maybe_clear_deferred_eq] at hs2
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
    · -- `s2.owed_len > 0` returns `some`, unless the head reply waits below the ceiling.
      rename_i hpos2
      simp only [lift, bind_ok] at hcl
      split at hcl
      · rename_i hbit
        obtain ⟨⟨o3, s3⟩, hcold, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        cases o3 with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · -- The deferred head waits; the cold walk offered every row and answered nothing
            -- (`ColdWalkNoneQuiet`).
            obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            have hEfar : (effNow s now).val < seq.FAR.val :=
              TcpLayerStepClock.effNow_lt_far s now hRel.clock_inv.clock_lt_far
            have hcold0 := hcold
            simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hcold0
            rw [hcnt2, bind_ok] at hcold0
            obtain ⟨at0, hat0, hcold0⟩ := bind_ok_inv hcold0
            have hat0_lt : 0 < count.val → at0.val < count.val := by
              intro hpos
              split at hat0
              · rename_i hlt; obtain rfl := ok_inj hat0; exact hlt
              · obtain rfl := ok_inj hat0; exact hpos
            have hcold' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt (effNow s now)) count at0
                0#usize = ok (none, s3) := by
              have hmax : U64.max = 18446744073709551615 := U64.max_eq
              have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
              rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hcold0
            have heffE : effNow s2 (effNow s now) = effNow s now :=
              (TcpLayerStepClock.effNow_of_le s2 (effNow s now)
                (by rw [hclk2]; exact TcpLayerStepClock.callTime_le _)).trans hclk2
            obtain ⟨_, hcnt3, _⟩ := choose_rows_cold_loop_facts mem laws.rows count.val s2 s3 (effNow s now)
              count at0 0#usize none (by simp) hcold'
            have hframe : TcpLayerColdWalk.OfferFrame (TcpLayerStepClock.clockAt (effNow s now)) s2 s3 :=
              (TcpLayerColdWalk.keeps mem
                (fun t => TcpLayerColdWalk.OfferFrame (TcpLayerStepClock.clockAt (effNow s now)) s2 t)
                (TcpLayerStepClock.clockAt (effNow s now)) count
                (fun t at' o t' ht hoff => ht.trans (TcpLayerColdWalk.offer_frame mem t at' _ o t' hoff))
                (fun t ht => ht.nothing) count.val s2 s3 at0 0#usize none (by simp)
                (TcpLayerColdWalk.OfferFrame.refl _ s2) hcold').1
            obtain ⟨_, _, hquiet⟩ := cold_walk_none_quiet mem laws.rows (runsLaw laws) (effNow s now)
              count.val s2 s3 count at0 0#usize (by simp) (fun h0 => hat0_lt (by omega))
              (by rw [heffE]; exact hEfar) hcnt2 (fun j r hj _ hr => hwf2 j r hj hr) hcold'
            have hcnt'_eq : n' = count := by
              change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s3.rows = ok n' at hn'
              rw [hcnt3.trans hcnt2] at hn'; exact (ok_inj hn').symm
            have hj_lt : j.val < count.val := by rw [← hcnt'_eq]; exact hj'
            have hdm'_eq : s3.deferred_mask = s2.deferred_mask := hframe.mask
            have hnd_row : TcpEffect.TickRuns row (effNow s2 (effNow s now)) ∨
                ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some r0) →
                  (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
              by_cases hdm_r : ((s3.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
              · left; rw [heffE]
                by_cases clear : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
                · exact Or.inl clear
                · exact hticks ⟨hdm_r, clear⟩
              · right
                have hdm_r0 : (s2.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
                  rw [← hdm'_eq]; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hdm_r)
                by_cases hdm2 : s2.deferred_mask = 0#u8
                · exact fun r0 hr0 => hnd2_z hdm2 j r0 hj_lt hr0
                · have hs2_eq := hnd2_nz hdm2
                  intro r0 hr0; rw [hs2_eq, hst_rows] at hr0
                  rw [hs2_eq, hst_dm] at hdm_r0
                  exact hnd_of_zero hdm_r0 j r0 hj_lt hr0
            have hdist : cycDist count.val at0.val j.val < count.val - (0#usize).val := by
              have hat0' := hat0_lt (by omega)
              have h0 : (0#usize : Usize).val = 0 := rfl
              rw [h0]; unfold cycDist; split <;> omega
            have hq := hquiet j row hj_lt hdist hrow' hnd_row
            rw [heffE] at hq
            obtain ⟨hq1, hq2, hq3⟩ := hq
            have hEv : (effNow s now).val = max s.clock.val (callTime now) := by
              rw [effNow_val, Nat.max_comm]
            rw [hEv] at hq2 hq3
            refine ⟨?_, hq2, hq3⟩
            rcases hq1 with h1 | ⟨hres, hcl0, hfull⟩
            · exact Or.inl h1
            · refine Or.inr ⟨hres, hcl0, ?_, ?_, hfull⟩
              · show 0 < s3.owed_len.val
                have hge := hframe.owed_ge
                have hp2 : (0#usize : Usize).val < s2.owed_len.val := hpos2
                have h0 : (0#usize : Usize).val = 0 := rfl
                omega
              · show (s3.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8
                rw [hdm'_eq]; exact bne_iff_ne.mp hbit
          · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
        | some _ => cases (Prod.mk.inj (ok_inj hcl)).1
      · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
    · rename_i howed2_not_pos
      have howed2 : s2.owed_len = 0#usize := by
        apply UScalar.eq_of_val_eq
        have : ¬ (0#usize).val < s2.owed_len.val := howed2_not_pos
        have : (0#usize).val = 0 := rfl; omega
      obtain ⟨c2, hc2, hcl⟩ := bind_ok_inv hcl
      rw [hcnt2] at hc2; obtain rfl := ok_inj hc2
      split at hcl
      · rename_i hpos
        obtain ⟨at_, hat_, hcl⟩ := bind_ok_inv hcl
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
        have hf0 := choose_len_loop0_facts mem laws.rows count.val s2 s' now count at_ at_ none
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl
        have hcnt'_eq : n' = count := by rw [hf0.2.1.trans hcnt2] at hn'; exact (ok_inj hn').symm
        have hj_lt : j.val < count.val := by rw [← hcnt'_eq]; exact hj'
        have hdm'_eq : s'.deferred_mask = s2.deferred_mask := (hf0.2.2.2 rfl).2.2.1
        have hnd_row : TcpEffect.TickRuns row (effNow s2 now) ∨
            ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some r0) →
              (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
          by_cases hdm_r : ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
          · left
            rw [show effNow s2 now = effNow s now from
              (TcpLayerStepClock.effNow_of_le s2 now (by rw [hclk2, heff_v]; exact Nat.le_max_right _ _)).trans hclk2]
            by_cases clear : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
            · exact Or.inl clear
            · exact hticks ⟨hdm_r, clear⟩
          · right
            have hdm_r0 : (s2.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
              rw [← hdm'_eq]; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hdm_r)
            by_cases hdm2 : s2.deferred_mask = 0#u8
            · exact fun r0 hr0 => hnd2_z hdm2 j r0 hj_lt hr0
            · have hs2_eq := hnd2_nz hdm2
              intro r0 hr0; rw [hs2_eq, hst_rows] at hr0
              rw [hs2_eq, hst_dm] at hdm_r0
              exact hnd_of_zero hdm_r0 j r0 hj_lt hr0
        have hdist_j : cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count at_ at_ := by
          rw [TcpEffect.Tcp.chooseLenRem_self hslt]
          unfold cycDist; split <;> omega
        have hres := choose_len_loop0_none_quiet mem laws.rows (runsLaw laws) count.val s2 s' now count at_ at_
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcnt2 howed2 (by rw [how2]; exact hcap)
          (fun i r hi _ hr => hwf2 i r hi hr) hcl j row hj_lt hdist_j hrow' hnd_row
        have hmax2 : max s2.clock.val (callTime now) = max s.clock.val (callTime now) := by rw [hclk2, heff_v]; omega
        rw [hmax2] at hres
        exact ⟨Or.inl hres.1, hres.2⟩
      · rename_i hnpos
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
        have hzero : ¬ (0 < count.val) := hnpos
        have hcnt'_eq : n' = count := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok n' at hn'
          rw [hcnt2] at hn'; exact (ok_inj hn').symm
        rw [hcnt'_eq] at hj'
        omega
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
    split at hcl
    · rename_i hpos
      obtain ⟨at_, hat_, hcl⟩ := bind_ok_inv hcl
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
      have hcnt'_eq : n' = count := by
        have hf := choose_len_loop1_facts mem laws.rows count.val s s' now count at_ at_ none
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl
        rw [hf.2.1.trans hcnt] at hn'; exact (ok_inj hn').symm
      have hj_lt : j.val < count.val := by rw [← hcnt'_eq]; exact hj'
      have hdist_j : cycDist count.val at_.val j.val < TcpEffect.Tcp.chooseLenRem count at_ at_ := by
        rw [TcpEffect.Tcp.chooseLenRem_self hslt]
        unfold cycDist; split <;> omega
      have hres := choose_len_loop1_none_quiet mem laws.rows (runsLaw laws) count.val s s' now count at_ at_
        hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcnt howed0 hcap
        (fun i r hi _ hr => hwf_all i r hi hr) (fun i r hi _ hr => hnd_of_zero hdm_r0 i r hi hr)
        hcl j row hj_lt hdist_j hrow'
      exact ⟨Or.inl hres.1, hres.2⟩
    · rename_i hnpos
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
      have hzero : ¬ (0 < count.val) := hnpos
      have hcnt'_eq : n' = count := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n' at hn'
        rw [hcnt] at hn'; exact (ok_inj hn').symm
      rw [hcnt'_eq] at hj'
      omega

/-- `prepare_none_quiet_of_tick` of a row that is not deferred. -/
theorem prepare_none_quiet {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (j : Usize) (row : conn.Conn Bf Rn) (slot : SlotSome mem s' j row)
    (notDeferred : ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row) :
    (row.owes = false ∨
      (row.reset ≠ conn.Reset.None ∧ row.incarnation.state = .Closed ∧ 0 < s'.owed_len.val ∧
        (s'.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧ FullRing mem s')) ∧
    (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
    (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) :=
  prepare_none_quiet_of_tick mem now hRel hprep j row slot fun deferred => absurd deferred notDeferred

end QuietHost

/-! ## 4. Clause 4 (`progress_clause4_quiet`) and `o = none` `OnTime` / `¬ Due` -/

variable {M Bf Rn Rw Ow : Type}

/-- Discharges `hquiet` of `progress_clause4_advance` completely from `prepare_none_quiet`. -/
theorem progress_clause4_quiet {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hclk_lt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now < U64.max / 2)
    (hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, planOf mem row = ok p)
    (hcalm : ∀ (j : Usize) (row : conn.Conn Bf Rn), SlotSome mem s' j row →
      s'.clock.val < row.incarnation.user_timeout_at.val) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    r.clock l now < w.val ∧
      ∀ o'' s3, (tcpTakes mem).LayerInst.prepare s' w = ok (o'', s3) →
        o''.isSome = true ∨ rank s3 < rank s' := by
  have hmax_lt : max s.clock.val (callTime now) < seq.FAR.val := by
    unfold Machines.Rfc.clock at hclk_lt
    rw [← hRel.clock_inv.clock_eq] at hclk_lt
    rw [seq.FAR_val]
    have : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
    omega
  exact progress_clause4_advance now w hRel hprep hwake hw_ne hclk_lt hplan_s' hcalm
    (fun j row p hslot hnd hp => by
      obtain ⟨how, hw, _⟩ := prepare_none_quiet mem now hRel hprep j row hslot hnd
      refine ⟨?_, hw hmax_lt⟩
      rcases how with how | ⟨hres, hcl, _, hm, hfull⟩
      · exact Or.inl fun hhot => by have h1 := hhot.1; rw [how] at h1; cases h1
      · -- A CLOSED row whose abort reset waits on the full ring behind the held head reply:
        -- it plans nothing.
        by_cases ho : row.owes = true
        · have hpn : p = output.Planned.Nothing := by
            have hpc := TcpLayerTopTimersWake.planOf_closed mem hcl
            rw [hp] at hpc; exact ok_inj hpc
          exact Or.inr ⟨ho, hres, hpn, hm, hfull⟩
        · exact Or.inl fun hhot => ho hhot.1)

#print axioms prepare_none_quiet
#print axioms progress_clause4_quiet
end TcpLayerTopTimersQuiet
