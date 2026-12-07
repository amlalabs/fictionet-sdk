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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.TxIpFields
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Conn.TxTos

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow step_clock_eq effNow_val)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgressWrap

section OwedPrepare

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! # Phase 4: `progress_step` Wrapper and `owes_prepare_of_owed_pos`

Exports:
* `choose_len_none_owed_zero`: `Tcp.choose_len mem s now = ok (none, s') → s.owed_len = 0#usize`.
* `prepare_owed_reset_spec`: on the queued-reset branch (`0 < s.owed_len.val`, `DEFERRED_OWED`
  not blocking), what `Layer.prepare` answers and the host it leaves.
* `prepare_owed_reset_step`: the `prepare_step` field of `Phase4Timers` on that branch, with
  its `emit`, `unsent` and `deferred` continuations.
* `owes_prepare_of_owed_pos_no_def_owed`: unconditional `OwesPrepare (tcpTakes mem) s now`
  whenever `0 < s.owed_len.val` and either `(s.deferred_mask &&& DEFERRED_OWED) = 0#u8` or
  `s.deferred_at ≠ effNow s now` (used by Phase 3).
* `owes_prepare_of_owed_pos_of_prepare_total`: unconditional `OwesPrepare (tcpTakes mem) s now`
  whenever `0 < s.owed_len.val` and `Layer.prepare` is total at `(s, now)`.
-/

/-- If `Tcp.choose_len` returns `none`, then `s.owed_len = 0#usize` already held before the call. -/
theorem choose_len_none_owed_zero
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hcl : Tcp.choose_len mem s now = ok (none, s')) :
    s.owed_len = 0#usize := by
  simp only [TcpEffect.Tcp.choose_len_eq] at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_owed : s2.owed_len = s.owed_len := by
      have hst_owed : (TcpLayerStepClock.stepped s now).owed_len = s.owed_len := by
        unfold TcpLayerStepClock.stepped; split <;> rfl
      have hst_rows : (TcpLayerStepClock.stepped s now).rows = s.rows := by
        unfold TcpLayerStepClock.stepped; split <;> rfl
      split at hs2
      · simp only [TcpEffect.Tcp.maybe_clear_deferred_eq] at hs2
        split at hs2
        · obtain ⟨t', ht', _, _⟩ := clear_deferred_spec mem hRows _ (fun _ => ⟨count, by rw [hst_rows]; exact hcnt⟩)
          rw [ht'] at hs2; obtain rfl := ok_inj hs2; exact hst_owed
        · obtain rfl := ok_inj hs2; exact hst_owed
      · obtain rfl := ok_inj hs2; exact hst_owed
    by_cases how : s2.owed_len.val > 0
    · exfalso
      have how' : s2.owed_len > 0#usize := how
      simp only [how', ↓reduceIte, lift, bind_ok] at hcl
      split at hcl
      · obtain ⟨⟨o3, s3⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        cases o3 with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
          · cases (Prod.mk.inj (ok_inj hcl)).1
        | some p => cases (Prod.mk.inj (ok_inj hcl)).1
      · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        split at hcl
        · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
        · cases (Prod.mk.inj (ok_inj hcl)).1
    · exact UScalar.eq_of_val_eq (by rw [← hs2_owed]; change s2.owed_len.val = 0; omega)
  · have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hcond
    have h1 : decide (s.owed_len > 0#usize) = false := (Bool.or_eq_false_iff.mp hcond_f).1
    rw [decide_eq_false_iff_not] at h1
    have : ¬ (0 < s.owed_len.val) := h1
    exact UScalar.eq_of_val_eq (by change s.owed_len.val = 0; omega)

/-- Two reads of the owed queue's head agree when the queue and its start agree. -/
theorem owed_head_congr {a b : Slice Owed} {i j : Usize} (hab : a = b) (hij : i = j)
    (p : i.val < a.val.length) (q : j.val < b.val.length) :
    a.val[i.val]'p = b.val[j.val]'q := by
  subst hab; subst hij; rfl

/-- Whenever `0 < s.owed_len.val` in a `TcpTopRel` state and `Layer.prepare` is total at
`(s, now)`, `OwesPrepare (tcpTakes mem) s now` holds unconditionally (including when
`DEFERRED_OWED` is set). -/
theorem owes_prepare_of_owed_pos_of_prepare_total
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hpos : 0 < s.owed_len.val)
    (htotal : ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s')) :
    Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  obtain ⟨o, s', hprep⟩ := htotal
  cases o with
  | some hd => exact ⟨hd, s', hprep⟩
  | none =>
    exfalso
    obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
    obtain ⟨count, hcnt, _⟩ := hRows.count_ok
    have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
    have h0 := choose_len_none_owed_zero mem laws.rows s s' now count hcnt hcl
    have hv : s.owed_len.val = 0 := congrArg UScalar.val h0
    omega

theorem obs_replace_rows_trans {a b c : Tcp M Bf Rn Rw Ow}
    (first : TcpObsEq mem a b) (second : TcpObsEq mem b c) : TcpObsEq mem a c := by
  refine ⟨?_, first.2.1.trans second.2.1, fun j => (first.2.2 j).trans (second.2.2 j)⟩
  have step := congrArg (fun t : Tcp M Bf Rn Rw Ow =>
    ({ t with rows := c.rows } : Tcp M Bf Rn Rw Ow)) first.1
  change { a with rows := c.rows } = { b with rows := c.rows } at step
  exact step.trans second.1

theorem same_row_writeback_obs (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (write : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back)) :
    TcpObsEq mem { s with rows := back (some row) } s := by
  obtain ⟨sameCount, sameRead⟩ := laws.rows.2.1 s.rows i row back write row
  refine ⟨rfl, sameCount, fun j => ?_⟩
  change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
  rw [sameRead]
  split
  · rename_i same
    rw [same, read]
  · rfl

/-- At the current clock, an offer from a deferred due row owing no output
does not change the row table observations or the host fields. -/
theorem offer_deferred_due_quiet
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (i : Usize) (now : U64)
    (row : conn.Conn Bf Rn)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (sameClock : effNow s now = s.clock)
    (due : row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true)
    (deferred : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (quiet : row.owes = false) :
    ∃ after, Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (none, after) ∧ TcpObsEq mem after s := by
  have borrow {current : Tcp M Bf Rn Rw Ow}
      (present : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row current.rows i = ok (some row)) :
      ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut current.rows i =
        ok (some row, back) := by
    obtain ⟨found, back, actual, write⟩ := laws.rows.1 current.rows i
    rw [present] at actual
    obtain rfl := ok_inj actual
    exact ⟨back, write⟩
  obtain ⟨firstBack, firstWrite⟩ := borrow read
  have firstObs := same_row_writeback_obs mem laws read firstWrite
  have firstRead := (firstObs.2.2 i).trans read
  obtain ⟨tickBack, tickWrite⟩ := borrow firstRead
  have tickObs := same_row_writeback_obs mem laws firstRead tickWrite
  have tickRead := (tickObs.2.2 i).trans firstRead
  obtain ⟨planBack, planWrite⟩ := borrow tickRead
  have planObs := same_row_writeback_obs mem laws tickRead planWrite
  refine ⟨_, ?_, obs_replace_rows_trans mem planObs (obs_replace_rows_trans mem tickObs firstObs)⟩
  rw [TcpLayerTopTimersProgress.offer_of_active_wake mem now firstWrite due.1 due.2,
    TcpLayerTopTimersProgress.offer_after_tick_of_deferred_row mem tickWrite deferred planWrite, sameClock]
  simp only [TcpLayerTopTimersProgress.offerTail, quiet, Bool.false_eq_true, ↓reduceIte]

#print axioms offer_deferred_due_quiet

theorem offer_reset_full_spec (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (now : U64)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed)) :
    Tcp.offer_reset mem s i (TcpLayerStepClock.clockAt now) = ok (none, s) := by
  simp only [TcpEffect.Tcp.offer_reset_eq]
  rw [(owedLaw laws).as_ref, bind_ok]
  have enough : s.owed_len ≥ Slice.len ((owedLaw laws).view s.owed) := by
    rw [full]
  simp only [enough, ↓reduceIte]

/-- A quiet offer keeps the same rows, including a deferred due row at the
current clock and a row-local reset blocked by the full host queue. -/
private theorem offer_quiet_full_spec (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (now : U64)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (quiet : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (effNow s now = s.clock ∧ row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    ∃ after, Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (none, after) ∧ TcpObsEq mem after s := by
  obtain ⟨o, back, read, write⟩ := laws.rows.1 s.rows i
  cases o with
  | none =>
    refine ⟨s, ?_, TcpObsEq.refl mem s⟩
    simp only [TcpEffect.Tcp.offer_eq]
    simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read]
    rw [write, bind_ok, uncurry_apply_pair, laws.rows.2.2.2 s.rows i back write]
  | some row =>
    rcases quiet row read with ⟨wake, owed⟩ | ⟨clock, due, finite, deferred, noOutput⟩
    · let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
      refine ⟨after, ?_, same_row_writeback_obs mem laws read write⟩
      rw [TcpLayerTopTimersProgress.offer_of_not_due mem now write
        (fun finite => Nat.lt_of_not_ge fun reached => wake ⟨reached, finite⟩)]
      unfold TcpLayerTopTimersProgress.offerTail
      cases owes : row.owes
      · simp only [owes, Bool.false_eq_true, ↓reduceIte, after]
      · have reset := owed.resolve_left (by simp [owes])
        cases shape : row.reset with
        | None => exact (reset shape).elim
        | Owed ends sequence tos hop present value echo =>
          simp only [owes, shape, ↓reduceIte, bind_ok, uncurry_apply_pair,
            Bool.false_eq_true]
          have eta : ({ row with
              owes := true
              reset := .Owed ends sequence tos hop present value echo } :
              conn.Conn Bf Rn) = row := by rw [← shape, ← owes]
          rw [eta]
          exact offer_reset_full_spec mem laws after i now full
    · exact offer_deferred_due_quiet mem laws s i now row read clock ⟨due, finite⟩ deferred noOutput

/-- Both scans visit the same slots until an offer succeeds or the table
is exhausted. The ordinary scan keeps a reset selection, while the cold
scan returns only row selections and leaves the owed reset to its caller. -/
theorem choose_len_loop_and_rows_cold_of_offer
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (Admits : Option (Usize × Usize) → Prop)
    (ready : Ready none s) (noSelection : Admits none)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i now = ok (offered, next) ∧ Ready offered next ∧
        ∀ len row, offered = some len → next.prepared = .Row row → Admits (some (row, len))) :
    ∃ length choice after,
      (if count > 0#usize then
        let first := if s.turn < count then s.turn else 0#usize
        Tcp.choose_len_loop0 mem now s count first first
      else ok (none, { s with prepared := .Nothing })) =
        ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
      Tcp.choose_rows_cold mem s now = ok (choice, after) ∧ Ready length after ∧ Admits choice := by
  by_cases hpos : count > 0#usize
  · let first := if s.turn < count then s.turn else 0#usize
    have hfirst_lt : first.val < count.val := by
      have hpos' : 0 < count.val := hpos
      unfold first
      split
      · rename_i hlt; exact hlt
      · exact hpos'
    have loop (fuel : Nat) :
        ∀ (current : Tcp M Bf Rn Rw Ow) (i seen : Usize),
          Ready none current → i.val < count.val →
          TcpEffect.Tcp.chooseLenRem count first i ≤ fuel →
          TcpEffect.Tcp.chooseLenSeen count first i = seen.val →
          ∃ length choice after,
            Tcp.choose_len_loop0 mem now current count first i =
              ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
            Tcp.choose_rows_cold_loop mem current now count i seen = ok (choice, after) ∧
            Ready length after ∧ Admits choice := by
      induction fuel with
      | zero =>
        intro current i seen _ hi bound _
        have := TcpEffect.Tcp.chooseLenRem_pos hfirst_lt hi
        omega
      | succ fuel ih =>
        intro current i seen sound hi bound hseen
        have hadd_rem := TcpEffect.Tcp.chooseLenRem_add_seen hfirst_lt hi
        have hrem_pos := TcpEffect.Tcp.chooseLenRem_pos hfirst_lt hi
        have inside : seen < count := by change seen.val < count.val; omega
        have iInside : i < count := hi
        obtain ⟨offered, middle, read, middleReady, allowed⟩ := offer current i sound iInside
        rw [TcpEffect.Tcp.choose_len_loop0_eq, TcpEffect.Tcp.choose_rows_cold_loop_eq]
        simp only [inside, ↓reduceIte, read, bind_ok, uncurry_apply_pair]
        cases offered with
        | some len =>
          cases prepared : middle.prepared with
          | Nothing => exact ⟨some len, none, middle, rfl, rfl, middleReady, noSelection⟩
          | Reset => exact ⟨some len, none, middle, rfl, rfl, middleReady, noSelection⟩
          | Row row => exact ⟨some len, some (row, len), middle, rfl, rfl, middleReady, allowed len row rfl prepared⟩
        | none =>
          have hSeen : seen.val + (1#usize).val ≤ Usize.max := by scalar_tac
          have hIndex : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
          obtain ⟨nextSeen, stepSeen, nextSeenVal⟩ := ok_of_spec
            (Usize.add_spec (x := seen) (y := 1#usize) hSeen)
          obtain ⟨nextIndex, stepIndex, nextIndexVal⟩ := ok_of_spec
            (Usize.add_spec (x := i) (y := 1#usize) hIndex)
          have hni : nextIndex.val = i.val + 1 := by simpa using nextIndexVal
          have hns : nextSeen.val = seen.val + 1 := by simpa using nextSeenVal
          let next := if nextIndex = count then 0#usize else nextIndex
          have hnext_eq : (if nextIndex = count then ok 0#usize else ok nextIndex) = ok next := by
            dsimp [next]; split <;> rfl
          obtain ⟨hnext_lt, -, hdone_iff, hrem_step, hseen_step⟩ :=
            TcpEffect.Tcp.chooseLenStep_next hfirst_lt hi hni hnext_eq
          by_cases hdone : next = first
          · have hrem1 : TcpEffect.Tcp.chooseLenRem count first i = 1 := hdone_iff.mp hdone
            have hns_ge : ¬ (nextSeen < count) := by change ¬ nextSeen.val < count.val; omega
            refine ⟨none, none, middle, ?_, ?_, middleReady, noSelection⟩
            · simp only [stepIndex, bind_ok, hnext_eq, hdone, ↓reduceIte,
                Option.isSome_none, Bool.false_eq_true]
            · simp only [stepSeen, stepIndex, bind_ok]
              split <;> (rw [TcpEffect.Tcp.choose_rows_cold_loop_eq]; simp only [hns_ge, ↓reduceIte])
          · have hrem_next := hrem_step hdone
            have hseen_next := hseen_step hdone
            obtain ⟨length, choice, after, warm, cold, kept, admissible⟩ :=
              ih middle next nextSeen middleReady hnext_lt (by omega) (by omega)
            refine ⟨length, choice, after, ?_, ?_, kept, admissible⟩
            · simp only [stepIndex, bind_ok, hnext_eq, hdone, ↓reduceIte]
              exact warm
            · simp only [stepSeen, stepIndex, bind_ok]
              unfold next at cold
              split <;> rename_i wrapped <;> simpa only [wrapped, ↓reduceIte] using cold
    obtain ⟨length, choice, after, warm, run, kept, admitted⟩ :=
      loop count.val s first 0#usize ready hfirst_lt
        (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hfirst_lt))
        (by rw [TcpEffect.Tcp.chooseLenSeen_self]; rfl)
    refine ⟨length, choice, after, ?_, ?_, kept, admitted⟩
    · simp only [hpos, ↓reduceIte]; exact warm
    · simp only [TcpEffect.Tcp.choose_rows_cold_eq]
      rw [counted, bind_ok]
      unfold first at run
      split <;> rename_i turn <;> simpa only [bind_ok, turn, ↓reduceIte] using run
  · have hzero : ¬ ((0#usize : Usize) < count) := hpos
    refine ⟨none, none, s, ?_, ?_, ready, noSelection⟩
    · simp only [hpos, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
    · simp only [TcpEffect.Tcp.choose_rows_cold_eq, counted, bind_ok]
      split <;> (simp only [bind_ok]; rw [TcpEffect.Tcp.choose_rows_cold_loop_eq]; simp only [hzero, ↓reduceIte])

#print axioms choose_len_loop_and_rows_cold_of_offer

/-- Complete the native cold scan from a verified offer at each visited slot. -/
theorem choose_rows_cold_of_offer
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (Ready : Tcp M Bf Rn Rw Ow → Prop) (Admits : Option (Usize × Usize) → Prop)
    (ready : Ready s) (noSelection : Admits none)
    (offer : ∀ current i, Ready current → i < count →
      ∃ offered next, Tcp.offer mem current i now = ok (offered, next) ∧ Ready next ∧
        ∀ len row, offered = some len → next.prepared = .Row row → Admits (some (row, len))) :
    ∃ choice after, Tcp.choose_rows_cold mem s now = ok (choice, after) ∧ Ready after ∧ Admits choice := by
  obtain ⟨_, choice, after, _, run, kept, admitted⟩ :=
    choose_len_loop_and_rows_cold_of_offer mem s now count counted (fun _ state => Ready state) Admits ready noSelection offer
  exact ⟨choice, after, run, kept, admitted⟩

#print axioms choose_rows_cold_of_offer

/-- With no queued output and no deferrals, successful offers at every
visited slot complete the ordinary length selection. -/
theorem choose_len_of_row_offers_when_empty
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : Ready none s)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (offered, next) ∧ Ready offered next) :
    ∃ length after, Tcp.choose_len mem s now =
      ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
      Ready length after := by
  obtain ⟨length, _, after, warm, _, kept, _⟩ :=
    choose_len_loop_and_rows_cold_of_offer mem s (TcpLayerStepClock.clockAt now) count counted Ready (fun _ => True)
      ready trivial (by
        intro current i sound bound
        obtain ⟨length, next, actual, nextReady⟩ := offer current i sound bound
        exact ⟨length, next, actual, nextReady, fun _ _ _ _ => trivial⟩)
  refine ⟨length, after, ?_, kept⟩
  simp only [TcpEffect.Tcp.choose_len_eq]
  rw [TcpLayerStepClock.clock_at_eq, bind_ok]
  have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
    simp [empty, clear]
  simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, counted, bind_ok]
  by_cases hpos : count > 0#usize
  · simp only [hpos, ↓reduceIte] at warm ⊢
    have start : (if s.turn < count then ok s.turn else ok 0#usize) =
        ok (if s.turn < count then s.turn else 0#usize) := by
      split <;> rfl
    have hslt : (if s.turn < count then s.turn else 0#usize).val < count.val :=
      TcpEffect.Tcp.chooseLenStart_lt hpos start
    rw [start, bind_ok, TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 _ _ _ _ _ _ hslt hslt]
    exact warm
  · simp only [hpos, ↓reduceIte] at warm ⊢
    exact warm

#print axioms choose_len_of_row_offers_when_empty

/-- An empty owed queue reaches the ordinary row scan after the actual
clock step and deferred-row clear, if any. -/
theorem choose_len_of_row_offers_empty_queue
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : Ready none s)
    (clockedReady : Ready none (TcpLayerStepClock.stepped s now))
    (clearedReady : ∀ next, Tcp.clear_deferred mem (TcpLayerStepClock.stepped s now) = ok next →
      Ready none next)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (offered, next) ∧ Ready offered next) :
    ∃ length after, Tcp.choose_len mem s now =
      ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
      Ready length after := by
  by_cases mask : s.deferred_mask = 0#u8
  · exact choose_len_of_row_offers_when_empty mem s now count counted empty mask Ready ready offer
  let clocked := TcpLayerStepClock.stepped s now
  have clockedEq : clocked = { s with clock := effNow s now } := by
    unfold clocked TcpLayerStepClock.stepped effNow
    split <;> rfl
  have clockedMask : (clocked.deferred_mask != 0#u8) = true := by
    rw [clockedEq]
    exact bne_iff_ne.mpr mask
  have clockedEmpty : clocked.owed_len = 0#usize := by rw [clockedEq]; exact empty
  have clockedCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok count := by
    rw [clockedEq]
    exact counted
  have startup :
      ∃ next, Tcp.maybe_clear_deferred mem clocked (effNow s now) = ok next ∧
        next.owed_len = 0#usize ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows = ok count ∧ Ready none next := by
    simp only [TcpEffect.Tcp.maybe_clear_deferred_eq]
    by_cases same : clocked.deferred_at = effNow s now
    · refine ⟨clocked, ?_, clockedEmpty, clockedCount, clockedReady⟩
      simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨table, cleared, sameCount, _⟩ :=
        clear_deferred_spec mem laws.rows clocked (fun _ => ⟨count, clockedCount⟩)
      refine ⟨TcpLayerTopTimersDeferred.cleared clocked table, ?_, clockedEmpty,
        sameCount.trans clockedCount, clearedReady _ cleared⟩
      have different : (clocked.deferred_at != effNow s now) = true := bne_iff_ne.mpr same
      simp only [different, ↓reduceIte, cleared]
  obtain ⟨start, started, startEmpty, startCount, startReady⟩ := startup
  obtain ⟨length, _, after, warm, _, kept, _⟩ :=
    choose_len_loop_and_rows_cold_of_offer mem start (TcpLayerStepClock.clockAt now) count startCount Ready
      (fun _ => True)
      startReady trivial (by
        intro current i sound bound
        obtain ⟨length, next, actual, nextReady⟩ := offer current i sound bound
        exact ⟨length, next, actual, nextReady, fun _ _ _ _ => trivial⟩)
  refine ⟨length, after, ?_, kept⟩
  have skipQueue : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true := by
    simp only [empty, lt_irrefl, decide_false, Bool.false_or, bne_iff_ne.mpr mask]
  have hstartNotPos : ¬ (start.owed_len > 0#usize) := by rw [startEmpty]; decide
  dsimp only [clocked] at clockedMask started
  simp only [TcpEffect.Tcp.choose_len_eq]
  rw [TcpLayerStepClock.clock_at_eq, bind_ok]
  simp only [skipQueue, ↓reduceIte, TcpLayerStepClock.step_clock_clockAt, bind_ok, uncurry_apply_pair, clockedMask, started,
    hstartNotPos, startCount]
  by_cases hpos : count > 0#usize
  · simp only [hpos, ↓reduceIte] at warm ⊢
    have first : (if start.turn < count then ok start.turn else ok 0#usize) =
        ok (if start.turn < count then start.turn else 0#usize) := by
      split <;> rfl
    rw [first, bind_ok]
    exact warm
  · simp only [hpos, ↓reduceIte] at warm ⊢
    exact warm

#print axioms choose_len_of_row_offers_empty_queue

/-- The cold fallback scan completes without changing observed rows when
every slot is quiet and all its pending resets are blocked by the full queue. -/
theorem choose_rows_cold_quiet_full_spec (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (quiet : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (effNow s now = s.clock ∧ row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    ∃ after, Tcp.choose_rows_cold mem s (TcpLayerStepClock.clockAt now) = ok (none, after) ∧ TcpObsEq mem after s := by
  obtain ⟨choice, after, run, obs, noChoice⟩ :=
    choose_rows_cold_of_offer mem s (TcpLayerStepClock.clockAt now) count counted
    (fun current => TcpObsEq mem current s) (fun choice => choice = none) (TcpObsEq.refl mem s) rfl (by
      intro current i obs _
      have sameClock := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.clock) obs.1
      change current.clock = s.clock at sameClock
      have sameOwed := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.owed) obs.1
      change current.owed = s.owed at sameOwed
      have sameLen := congrArg (fun t : Tcp M Bf Rn Rw Ow => t.owed_len) obs.1
      change current.owed_len = s.owed_len at sameLen
      have sameEff : effNow current now = effNow s now := by
        unfold effNow
        rw [sameClock]
      obtain ⟨middle, offered, step⟩ :=
        offer_quiet_full_spec mem laws current i now (by rw [sameOwed, sameLen]; exact full)
          (fun row read => by rw [sameEff, sameClock]; exact quiet i row ((obs.2.2 i).symm.trans read))
      exact ⟨none, middle, offered, obs_replace_rows_trans mem step obs, fun _ _ impossible => by cases impossible⟩)
  subst choice
  exact ⟨after, run, obs⟩

#print axioms choose_rows_cold_quiet_full_spec

/-- The public header reads the actual chosen row and its selected output. -/
theorem prepare_selected_row
    {s chosen : Tcp M Bf Rn Rw Ow} {now : U64} {len i : Usize} {row : conn.Conn Bf Rn}
    (choice : Tcp.choose_len mem s now = ok (some len, chosen))
    (slot : chosen.prepared = .Row i)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row chosen.rows i = ok (some row)) :
    ∃ hd, (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen) ∧ hd.len = len := by
  obtain ⟨tos, ipFields⟩ : ∃ tos, tx_ip_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row chosen.built.plan = ok (tos, row.hop_limit) := by
    simp only [TcpEffect.tx_ip_fields_eq, conn.Conn.tx_tos_eq]
    cases mode : row.incarnation.agreed.ecn with
    | Off => simp only [bind_ok, mode, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl⟩
    | On =>
      simp only [mode, lift, bind_ok, ↓reduceIte]
      split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
  let cold := (row.cold_mask &&& conn.COLD_TX) != 0#u8
  let requestTos := if cold then tos else 0#u8
  let requestHop := if cold then row.hop_limit else none
  obtain ⟨payload, length⟩ := TcpLayerHost.length_ok len
  obtain ⟨request, send⟩ :
      ∃ request, send_of_with row.ends.network len requestTos requestHop = ok request := by
    simp only [TcpEffect.send_of_with_eq]
    cases row.ends.network <;>
      (simp only [TcpLayerTopTimersEmitRow.addresses_of_spec, bind_ok, length]
       exact ⟨_, rfl⟩)
  have same : ({ chosen with prepared := .Row i } : Tcp M Bf Rn Rw Ow) = chosen := by
    rw [← slot]
  refine ⟨{ len := len, requested := request, least := 0#usize }, ?_, rfl⟩
  show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
  simp only [TcpEffect.Tcp.layer_prepare_eq]
  rw [choice, bind_ok]
  simp only [uncurry_apply_pair, slot, read, bind_ok, lift]
  by_cases active : cold = true
  · have active' : ((row.cold_mask &&& conn.COLD_TX) != 0#u8) = true := active
    have actual : send_of_with row.ends.network len tos row.hop_limit = ok request :=
      by simpa only [requestTos, requestHop, active, ↓reduceIte] using send
    simp only [active', ↓reduceIte, ipFields, bind_ok, uncurry_apply_pair, actual]
    rw [same]
  · have inactive : ((row.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
      Bool.eq_false_iff.mpr active
    have actual : send_of_with row.ends.network len 0#u8 none = ok request :=
      by simpa only [requestTos, requestHop, cold, inactive, Bool.false_eq_true, ↓reduceIte] using send
    simp only [inactive, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, actual]
    rw [same]

#print axioms prepare_selected_row

/-- A concrete length selection is enough to produce the public header.
The real selection identifies either the owed-queue head or an occupied
row, and the corresponding header read completes in both cases. -/
theorem prepare_some_of_choose_len
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s chosen : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (len : Usize) (rel : TcpTopRel mem laws config key s l h)
    (choice : Tcp.choose_len mem s now = ok (some len, chosen)) :
    ∃ hd, (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen) ∧ hd.len = len := by
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  obtain ⟨_, _, selected, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows
    s chosen now (some len) count counted rel.clock_inv.clock_lt_far choice
  have oweQueue : TcpLayerQueue.HostOk (owedLaw laws) chosen :=
    TcpLayerQueue.choose_len_queue (owedLaw laws) s now (some len) chosen
      ⟨rel.clock_inv.owed_start_lt, rel.clock_inv.owed_len_le⟩ choice
  rcases selected len rfl with reset | ⟨i, row, slot, read⟩
  · obtain ⟨head, atHead, _⟩ := ok_of_spec
      (Slice.index_usize_spec ((owedLaw laws).view chosen.owed) chosen.owed_start oweQueue.1)
    obtain ⟨request, send⟩ := TcpLayerHost.send_of_owed_ok head len
    refine ⟨{ len := len, requested := request, least := 0#usize }, ?_, rfl⟩
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    simp only [TcpEffect.Tcp.layer_prepare_eq]
    rw [choice, bind_ok]
    simp only [uncurry_apply_pair, reset, (owedLaw laws).as_ref, bind_ok, atHead, send]
  · exact prepare_selected_row mem choice slot read

#print axioms prepare_some_of_choose_len

/-- Successful row offers complete public prepare with an empty reset
queue after any deferred-row clear. When no offer is selected, prepare clears the
prepared slot and returns no header. -/
theorem prepare_of_row_offers_when_empty
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : Ready none s)
    (clockedReady : Ready none (TcpLayerStepClock.stepped s now))
    (clearedReady : ∀ next, Tcp.clear_deferred mem (TcpLayerStepClock.stepped s now) = ok next →
      Ready none next)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (offered, next) ∧ Ready offered next) :
    ∃ header after, (tcpTakes mem).LayerInst.prepare s now =
      ok (header, if header.isSome then after else { after with prepared := .Nothing }) ∧
      Ready (header.map (fun hd => hd.len)) after := by
  obtain ⟨length, after, chosen, kept⟩ :=
    choose_len_of_row_offers_empty_queue mem laws s now count counted empty Ready ready
      clockedReady clearedReady offer
  cases length with
  | none =>
    refine ⟨none, after, ?_, kept⟩
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    simp only [TcpEffect.Tcp.layer_prepare_eq]
    rw [chosen, bind_ok]
    rfl
  | some len =>
    obtain ⟨header, prepared, size⟩ := prepare_some_of_choose_len mem now len rel chosen
    refine ⟨some header, after, prepared, ?_⟩
    simpa only [Option.map_some, size] using kept

#print axioms prepare_of_row_offers_when_empty

theorem cold_scan_of_full_queue_on_quiet_rows
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (quiet : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    let clocked := TcpLayerStepClock.stepped s now
    ∃ after, Tcp.choose_rows_cold mem clocked (effNow s now) = ok (none, after) ∧
      TcpObsEq mem after clocked := by
  let clocked := TcpLayerStepClock.stepped s now
  have clockedEq : clocked = { s with clock := effNow s now } := by
    unfold clocked TcpLayerStepClock.stepped effNow
    split <;> rfl
  have fixed : TcpLayerStepClock.clockAt (effNow s now) = effNow s now := by
    have hlt := TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far
    have hmax : U64.max = 18446744073709551615 := U64.max_eq
    have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    exact TcpLayerStepClock.clockAt_of_lt _ (by omega)
  have clockedEff : effNow clocked (effNow s now) = effNow s now := by
    change (if TcpLayerStepClock.clockAt (effNow s now) > clocked.clock then
      TcpLayerStepClock.clockAt (effNow s now) else clocked.clock) = effNow s now
    rw [fixed, show clocked.clock = effNow s now from TcpLayerStepClock.stepped_clock s now]
    split <;> rfl
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have spec := choose_rows_cold_quiet_full_spec mem laws clocked (effNow s now) count
    (by rw [clockedEq]; exact counted) (by rw [clockedEq]; exact full)
    (fun i row read => by
      rw [clockedEff, TcpLayerStepClock.stepped_clock s now]
      rw [clockedEq] at read
      exact (quiet i row read).imp id (fun due => ⟨rfl, due⟩))
  rw [fixed] at spec
  exact spec

end OwedPrepare

#print axioms choose_len_none_owed_zero
#print axioms owes_prepare_of_owed_pos_of_prepare_total
end TcpLayerTopTimersProgressWrap
