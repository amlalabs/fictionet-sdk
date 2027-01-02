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
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts
import TcpLayer.Effect.Tcp.OwedAt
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
* `owes_prepare_of_owed_pos_no_def_owed`: unconditional `OwesPrepare (tcpTakes mem) s now`
  whenever `0 < s.owed_len.val` and either `(s.deferred_mask &&& DEFERRED_OWED) = 0#u8` or
  `s.deferred_at ≠ effNow s now` (used by Phase 3).
-/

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
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (reply : Bool) (count : Usize)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (Ready : Tcp M Bf Rn Rw Ow → Prop) (Admits : Option (Usize × Usize) → Prop)
    (ready : Ready s) (noSelection : Admits none)
    (asks : ∀ current i, Ready current → ∃ waits, Tcp.row_waits mem current i = ok waits)
    (offer : ∀ current i, Ready current → i < count →
      ∃ offered next, Tcp.offer mem current i now = ok (offered, next) ∧ Ready next ∧
        (∀ len, offered = some len → next.prepared = .Reset →
          Ready { next with prepared := .Nothing }) ∧
        ∀ len row, offered = some len → next.prepared = .Row row → Admits (some (row, len))) :
    ∃ choice after, Tcp.choose_rows_cold mem s now reply = ok (choice, after) ∧ Ready after ∧ Admits choice := by
  have loop : ∀ (fuel : Nat) (current : Tcp M Bf Rn Rw Ow) (i seen : Usize),
      count.val - seen.val ≤ fuel → (seen.val < count.val → i.val < count.val) → Ready current →
      ∃ choice after, Tcp.choose_rows_cold_loop mem current now reply count i seen = ok (choice, after) ∧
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
            TcpEffect.Tcp.coldNext mem t now reply count i seen = ok (choice, after) ∧
              Ready after ∧ Admits choice := by
          intro t ht
          rw [TcpEffect.Tcp.coldNext, stepSeen, bind_ok, stepIndex, bind_ok]
          split
          · have h0 : (0#usize : Usize).val = 0 := rfl
            exact ih t 0#usize nextSeen (by omega) (fun _ => by omega) ht
          · rename_i hne
            have hne' : nextIndex.val ≠ count.val := fun he => hne (UScalar.eq_of_val_eq he)
            exact ih t nextIndex nextSeen (by omega) (fun _ => by omega) ht
        obtain ⟨waits, asked⟩ : ∃ waits, (if reply then Tcp.row_waits mem current i else ok false) = ok waits := by
          cases reply with
          | false => exact ⟨false, rfl⟩
          | true => exact asks current i sound
        rw [TcpEffect.Tcp.choose_rows_cold_loop_eq, ite_eq_left inside, asked, bind_ok]
        cases waits with
        | true => exact move current sound
        | false =>
          obtain ⟨o1, s1, h1, r1, rst1, adm1⟩ := offer current i sound hi
          simp only [Bool.false_eq_true, ↓reduceIte, TcpEffect.Tcp.coldOffer, h1, bind_ok, uncurry_apply_pair]
          cases o1 with
          | none =>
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
                exact move s2 r2
              | some len1 =>
                cases p2 : s2.prepared with
                | Nothing =>
                  exact move s2 r2
                | Reset =>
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
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : s.deferred_mask = 0#u8 → Ready none s)
    (clockedReady : s.deferred_at = effNow s now → Ready none (TcpLayerStepClock.stepped s now))
    (clearedReady : ∀ next, Tcp.clear_deferred mem (TcpLayerStepClock.stepped s now) = ok next →
      Ready none next)
    (offer : ∀ current i, Ready none current → i < count →
      ∃ offered next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (offered, next) ∧ Ready offered next) :
    ∃ length after, Tcp.choose_len mem s now =
      ok (length, if length.isSome then after else { after with prepared := .Nothing }) ∧
      Ready length after := by
  by_cases mask : s.deferred_mask = 0#u8
  · exact choose_len_of_row_offers_when_empty mem s now count counted empty mask Ready (ready mask) offer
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
    · refine ⟨clocked, ?_, clockedEmpty, clockedCount,
        clockedReady ((congrArg Tcp.deferred_at clockedEq).symm.trans same)⟩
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
  refine ⟨{ len := len, requested := request, least := 0#usize }, ?_, rfl⟩
  show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = _
  refine (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.row choice slot read ?_ send)
  by_cases active : cold = true
  · refine (ite_eq_left active).trans ?_
    simpa only [requestTos, requestHop, ite_eq_left active] using ipFields
  · refine (ite_eq_right active).trans ?_
    simp only [requestTos, requestHop, ite_eq_right active]

#print axioms prepare_selected_row

/-- A chosen length is enough for the public header: of the chosen owed reply, or of the
chosen row's segment. -/
theorem prepare_some_of_choose_len
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s chosen : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (len : Usize) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (choice : Tcp.choose_len mem s now = ok (some len, chosen)) :
    ∃ hd, (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen) ∧ hd.len = len := by
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  obtain ⟨_, _, selected, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows
    s chosen now (some len) count counted rel.clock_inv.clock_lt_far choice
  rcases selected len rfl with reset | ⟨i, row, slot, read⟩
  · have ring := rel.clock_inv.owed_ring
    obtain ⟨-, -, reply, first, -⟩ := TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws
      counted ring (fun waits => (rel.host_queue.deferred_owed_imp waits).1) choice reset
    obtain ⟨request, send⟩ := TcpLayerHost.send_of_owed_ok reply len
    exact ⟨_, (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.reset choice reset
      (TcpEffect.Tcp.owed_at_chosen
        (TcpLayerQueue.choose_len_queue (owedLaw laws) s now _ chosen ring choice) first) send), rfl⟩
  · exact prepare_selected_row mem choice slot read

#print axioms prepare_some_of_choose_len

/-- Successful row offers complete public prepare with an empty reset
queue after any deferred-row clear. When no offer is selected, prepare clears the
prepared slot and returns no header. -/
theorem prepare_of_row_offers_when_empty
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Ready : Option Usize → Tcp M Bf Rn Rw Ow → Prop) (ready : s.deferred_mask = 0#u8 → Ready none s)
    (clockedReady : s.deferred_at = effNow s now → Ready none (TcpLayerStepClock.stepped s now))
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
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = _
    exact (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet chosen)
  | some len =>
    obtain ⟨header, prepared, size⟩ := prepare_some_of_choose_len mem now len rel chosen
    refine ⟨some header, after, prepared, ?_⟩
    simpa only [Option.map_some, size] using kept

#print axioms prepare_of_row_offers_when_empty

end OwedPrepare

end TcpLayerTopTimersProgressWrap
