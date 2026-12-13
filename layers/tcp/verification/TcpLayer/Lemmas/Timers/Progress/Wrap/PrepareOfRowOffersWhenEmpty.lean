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
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgressWrap

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section OwedPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! # Phase 4: `progress_step` Wrapper and `owes_prepare_of_owed_pos`

Exports:
* `prepare_owed_reset_spec`: on the queued-reset branch (`0 < s.owed_len.val`, `DEFERRED_OWED`
  not blocking), what `Layer.prepare` answers and the host it leaves.
* `prepare_owed_reset_step`: the `prepare_step` field of `Phase4Timers` on that branch, with
  its `emit`, `unsent` and `deferred` continuations.
* `owes_prepare_of_owed_pos_no_def_owed`: unconditional `OwesPrepare (tcpTakes mem) s now`
  whenever `0 < s.owed_len.val` and either `(s.deferred_mask &&& DEFERRED_OWED) = 0#u8` or
  `s.deferred_at ≠ effNow s now` (used by Phase 3).
-/

/-- Two reads of the owed queue's head agree when the queue and its start agree. -/
theorem owed_head_congr {a b : Slice Owed} {i j : Usize} (hab : a = b) (hij : i = j)
    (p : i.val < a.val.length) (q : j.val < b.val.length) :
    a.val[i.val]'p = b.val[j.val]'q := by
  subst hab; subst hij; rfl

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

/-- The ordinary scan visits the slots from the turn until an offer
answers or the table is exhausted; an answered offer, a row's segment or a
reset it moved, is the scan's answer. -/
theorem choose_len_loop0_of_offer
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : Ready none s)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i now = ok (offered, next) ∧ Ready offered next) :
    ∃ length after,
      (if count > 0#usize then
        let first := if s.turn < count then s.turn else 0#usize
        TcpEffect.Tcp.chooseLenWalk₀ mem now s count first first
      else ok (none, { s with prepared := .Nothing })) =
        ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
      Ready length after := by
  by_cases hpos : count > 0#usize
  · let first := if s.turn < count then s.turn else 0#usize
    have hfirst_lt : first.val < count.val := by
      have hpos' : 0 < count.val := hpos
      unfold first
      split
      · rename_i hlt; exact hlt
      · exact hpos'
    have loop (fuel : Nat) :
        ∀ (current : Tcp M Bf Rn Rw Ow) (i : Usize),
          Ready none current → i.val < count.val →
          TcpEffect.Tcp.chooseLenRem count first i ≤ fuel →
          ∃ length after,
            TcpEffect.Tcp.chooseLenWalk₀ mem now current count first i =
              ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
            Ready length after := by
      induction fuel with
      | zero =>
        intro current i _ hi bound
        have := TcpEffect.Tcp.chooseLenRem_pos hfirst_lt hi
        omega
      | succ fuel ih =>
        intro current i sound hi bound
        have hrem_pos := TcpEffect.Tcp.chooseLenRem_pos hfirst_lt hi
        have iInside : i < count := hi
        obtain ⟨offered, middle, read, middleReady⟩ := offer current i sound iInside
        rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hfirst_lt hi]
        simp only [read, bind_ok, uncurry_apply_pair]
        cases offered with
        | some len => exact ⟨some len, middle, rfl, middleReady⟩
        | none =>
          have hIndex : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
          obtain ⟨nextIndex, stepIndex, nextIndexVal⟩ := ok_of_spec
            (Usize.add_spec (x := i) (y := 1#usize) hIndex)
          have hni : nextIndex.val = i.val + 1 := by simpa using nextIndexVal
          let next := if nextIndex = count then 0#usize else nextIndex
          have hnext_eq : (if nextIndex = count then ok 0#usize else ok nextIndex) = ok next := by
            dsimp [next]; split <;> rfl
          obtain ⟨hnext_lt, -, hdone_iff, hrem_step, -⟩ :=
            TcpEffect.Tcp.chooseLenStep_next hfirst_lt hi hni hnext_eq
          by_cases hdone : next = first
          · refine ⟨none, middle, ?_, middleReady⟩
            simp only [stepIndex, bind_ok, hnext_eq, hdone, ↓reduceIte,
              Option.isSome_none, Bool.false_eq_true]
          · have hrem_next := hrem_step hdone
            obtain ⟨length, after, warm, kept⟩ :=
              ih middle next middleReady hnext_lt (by omega)
            refine ⟨length, after, ?_, kept⟩
            simp only [stepIndex, bind_ok, hnext_eq, hdone, ↓reduceIte]
            exact warm
    obtain ⟨length, after, warm, kept⟩ :=
      loop count.val s first ready hfirst_lt
        (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hfirst_lt))
    refine ⟨length, after, ?_, kept⟩
    simp only [hpos, ↓reduceIte]; exact warm
  · refine ⟨none, s, ?_, ready⟩
    simp only [hpos, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]

#print axioms choose_len_loop0_of_offer

/-- Complete the native cold scan from a verified offer at each visited
slot. When an offer moved the row's abort reset onto the owed ring
(`prepared = Reset`), the walk clears `prepared` and offers the row once
more, so that clear must keep `Ready`. -/
theorem choose_rows_cold_of_offer
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (Ready : Tcp M Bf Rn Rw Ow → Prop) (Admits : Option (Usize × Usize) → Prop)
    (ready : Ready s) (noSelection : Admits none)
    (offer : ∀ current i, Ready current → i < count →
      ∃ offered next, Tcp.offer mem current i now = ok (offered, next) ∧ Ready next ∧
        (∀ len, offered = some len → next.prepared = .Reset →
          Ready { next with prepared := .Nothing }) ∧
        ∀ len row, offered = some len → next.prepared = .Row row → Admits (some (row, len))) :
    ∃ choice after, Tcp.choose_rows_cold mem s now = ok (choice, after) ∧ Ready after ∧ Admits choice := by
  have loop : ∀ (fuel : Nat) (current : Tcp M Bf Rn Rw Ow) (i seen : Usize),
      count.val - seen.val ≤ fuel → (seen.val < count.val → i.val < count.val) → Ready current →
      ∃ choice after, Tcp.choose_rows_cold_loop mem current now count i seen = ok (choice, after) ∧
        Ready after ∧ Admits choice := by
    intro fuel
    induction fuel with
    | zero =>
      intro current i seen hfuel _ sound
      have hge : ¬ (seen < count) := fun hlt => by have : seen.val < count.val := hlt; omega
      refine ⟨none, current, ?_, sound, noSelection⟩
      rw [TcpEffect.Tcp.choose_rows_cold_loop_eq]
      simp only [hge, ↓reduceIte]
    | succ fuel ih =>
      intro current i seen hfuel hat sound
      by_cases hlt : seen.val < count.val
      · have inside : seen < count := hlt
        have hi : i < count := hat hlt
        have hSeen : seen.val + (1#usize).val ≤ Usize.max := by scalar_tac
        have hIndex : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
        obtain ⟨nextSeen, stepSeen, nextSeenVal⟩ := ok_of_spec
          (Usize.add_spec (x := seen) (y := 1#usize) hSeen)
        obtain ⟨nextIndex, stepIndex, nextIndexVal⟩ := ok_of_spec
          (Usize.add_spec (x := i) (y := 1#usize) hIndex)
        have hni : nextIndex.val = i.val + 1 := by simpa using nextIndexVal
        have hns : nextSeen.val = seen.val + 1 := by simpa using nextSeenVal
        have hiv : i.val < count.val := hi
        have move : ∀ t, Ready t → ∃ choice after,
            (if nextIndex = count then Tcp.choose_rows_cold_loop mem t now count 0#usize nextSeen
              else Tcp.choose_rows_cold_loop mem t now count nextIndex nextSeen) =
              ok (choice, after) ∧ Ready after ∧ Admits choice := by
          intro t ht
          split
          · have h0 : (0#usize : Usize).val = 0 := rfl
            exact ih t 0#usize nextSeen (by omega) (fun _ => by omega) ht
          · rename_i hne
            have hne' : nextIndex.val ≠ count.val := fun he => hne (UScalar.eq_of_val_eq he)
            exact ih t nextIndex nextSeen (by omega) (fun _ => by omega) ht
        obtain ⟨o1, s1, h1, r1, rst1, adm1⟩ := offer current i sound hi
        rw [TcpEffect.Tcp.choose_rows_cold_loop_eq]
        simp only [inside, ↓reduceIte, h1, bind_ok, uncurry_apply_pair]
        cases o1 with
        | none =>
          simp only [stepSeen, stepIndex, bind_ok]
          exact move s1 r1
        | some len =>
          cases p1 : s1.prepared with
          | Nothing => exact ⟨none, s1, rfl, r1, noSelection⟩
          | Row row => exact ⟨some (row, len), s1, rfl, r1, adm1 len row rfl p1⟩
          | Reset =>
            obtain ⟨o2, s2, h2, r2, rst2, adm2⟩ := offer _ i (rst1 len rfl p1) hi
            simp only [h2, bind_ok, uncurry_apply_pair]
            cases o2 with
            | none =>
              simp only [stepSeen, stepIndex, bind_ok]
              exact move s2 r2
            | some len1 =>
              cases p2 : s2.prepared with
              | Nothing =>
                simp only [stepSeen, stepIndex, bind_ok]
                exact move s2 r2
              | Reset =>
                simp only [stepSeen, stepIndex, bind_ok]
                exact move _ (rst2 len1 rfl p2)
              | Row row => exact ⟨some (row, len1), s2, rfl, r2, adm2 len1 row rfl p2⟩
      · have hge : ¬ (seen < count) := hlt
        refine ⟨none, current, ?_, sound, noSelection⟩
        rw [TcpEffect.Tcp.choose_rows_cold_loop_eq]
        simp only [hge, ↓reduceIte]
  simp only [TcpEffect.Tcp.choose_rows_cold_eq]
  rw [counted, bind_ok]
  have h0 : (0#usize : Usize).val = 0 := rfl
  by_cases ht : s.turn < count
  · simp only [ht, ↓reduceIte, bind_ok]
    exact loop count.val s s.turn 0#usize (by omega) (fun _ => ht) ready
  · simp only [ht, ↓reduceIte, bind_ok]
    exact loop count.val s 0#usize 0#usize (by omega) (fun h => by omega) ready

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
  obtain ⟨length, after, warm, kept⟩ :=
    choose_len_loop0_of_offer mem s (TcpLayerStepClock.clockAt now) count Ready ready offer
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
  obtain ⟨length, after, warm, kept⟩ :=
    choose_len_loop0_of_offer mem start (TcpLayerStepClock.clockAt now) count Ready startReady offer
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
      exact ⟨none, middle, offered, obs_replace_rows_trans mem step obs,
        (fun _ impossible => by cases impossible), fun _ _ impossible => by cases impossible⟩)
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
    (now : U64) (len : Usize) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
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
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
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
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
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

end TcpLayerTopTimersProgressWrap
