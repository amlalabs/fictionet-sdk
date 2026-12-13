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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.ColdWalk.Keeps
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerHostWalks (walk)
open TcpLayerTopTimersWake (Hot planOf MinIn earliest_loop_spec)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersPlan (pull_ne_taken pull_clock_le)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersTickSlot (ActiveAt deviceMtu SlotInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgress

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section WalkFacts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Existing hold timer facts carried through the actual no-output offer writer. -/
theorem offer_tail_held_timers_spec
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (seats : Bool)
    (owes : initial.owes = true) (noReset : initial.reset = conn.Reset.None)
    (syn : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial = ok seats)
    (selected : (if seats then seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key (effNow s now) else ok initial) = ok row)
    (planned : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Held)
    (previousFloor : row.timers.persist ≠ seq.FAR →
      ∃ armedAt, armedAt ≤ (effNow s now).val ∧
        min (armedAt + 1) seq.FAR.val ≤ row.timers.persist.val)
    (retransmitFloor : row.ecn.timer_hold = true → row.timers.retransmit ≠ seq.FAR →
      ∃ armedAt, armedAt ≤ (effNow s now).val ∧
        min (armedAt + 1) seq.FAR.val ≤ row.timers.retransmit.val)
    (rtoPositive : 1 ≤ row.rtt.rto.val)
    (cursor : row.send.una.val ≤ row.send.next.val ∧ row.send.next.val ≤ row.send.max.val) :
    ∃ persist wake : U64,
      output.Conn.hold mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } (effNow s now) =
        ok { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } ∧
      wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min persist.val row.timers.idle.val))) ∧
      (persist ≠ seq.FAR → ∃ armedAt, armedAt ≤ (effNow s now).val ∧
        min (armedAt + 1) seq.FAR.val ≤ persist.val) ∧
      (row.send.max = row.send.una ∧
        0 < row.send_buffer.len.val - (row.send.next.val - row.send.una.val) ∧
        ¬ TcpLayerTopTimersEmitRow.EcnHoldBlocksPersist row →
        persist ≠ seq.FAR ∨ (row.ecn.timer_hold = true ∧ row.timers.retransmit = seq.FAR) ∨
          seq.FAR.val ≤ (effNow s now).val + max 1000 row.rtt.rto.val) ∧
      offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back = ok (none,
        { s with
          rows := back (some { row with
            owes := false,
            incarnation.timers := { row.timers with persist := persist, wake := wake } }),
          clock := effNow s now }) ∧
      (persist ≠ seq.FAR → row.send.max ≠ row.send.una →
        row.agreed.stamps = .On ∧
        persist = core.num.U64.saturating_add (effNow s now) 1#u64 ∧
        ∃ room, output.Conn.ts_byte_room mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } = ok room ∧
          (room = 0#u64 ∨ room < row.agreed.send_mss)) ∧
      PersistWake (effNow s now)
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } ∧
      (∀ (lwB : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst)
        {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg},
        RowMatchesInc deviceMtu lwB lwE l nm row inc →
        RowMatchesInc deviceMtu lwB lwE l nm
          { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } inc) := by
  obtain ⟨persist, wake, holding, settled, floor, armed, timestamp⟩ :=
    TcpLayerTopTimersEmitRow.hold_spec_with_timestamp_wake mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } (effNow s now)
      previousFloor retransmitFloor rtoPositive
  refine ⟨persist, wake, holding, settled, floor, armed,
    offer_tail_held_spec mem s at_ now initial row back seats owes noReset syn selected planned holding,
    timestamp, ?_, ?_⟩
  · intro finite
    by_cases una : row.send.next = row.send.una
    · exact Or.inl una
    · have flight : row.send.max ≠ row.send.una := fun same => una (UScalar.eq_of_val_eq (by
        have := congrArg UScalar.val same; omega))
      obtain ⟨stamps, retry, _⟩ := timestamp finite flight
      refine Or.inr ⟨stamps, ?_⟩
      change persist.val ≤ (effNow s now).val + 1
      rw [retry, TcpLayerTopTimersTickRow.u64_sat_add_val]
      exact Nat.min_le_left _ _
  · intro lwB lwE l nm inc matched
    exact row_matches_planner_writeback mem matched false row.resend row.now persist wake (Nat.le_refl _)
      (.inl rfl)

#print axioms offer_tail_held_timers_spec

/-- Structural facts for `Tcp.offer` returning `none`: clock is monotonic and bounded by
`max s.clock now`, host metadata and other rows are untouched, and if `at_` holds a row
whose wake timer is `< FAR` and `≤ max s.clock now`, the clock advances to `max s.clock now`. -/
theorem offer_none_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max s.clock.val (callTime now) ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    s1.turn = s.turn ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    (∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      row.timers.wake.val < seq.FAR.val →
      row.timers.wake.val ≤ max s.clock.val (callTime now) →
      max s.clock.val (callTime now) ≤ s1.clock.val) := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    have hbn : back0 none = s.rows := hRows.2.2.2 s.rows at_ back0 hmut0
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hs⟩; subst hs
    refine ⟨le_refl _, Nat.le_max_left _ _, rfl, rfl, rfl, rfl,
      by rw [hbn], fun j _ => by rw [hbn],
      fun row hrow => by rw [hrow0] at hrow; cases ok_inj hrow⟩
  | some row =>
    have hrow_eq : ∀ row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row') →
        row' = row := fun row' hrow' => by
      rw [hrow0] at hrow'; exact (Option.some.inj (ok_inj hrow')).symm
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heffv : eff.val = max s.clock.val (callTime now) := by
        split at heff
        · rename_i hlt; obtain rfl := ok_inj heff; have : (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now; omega
        · rename_i hlt; obtain rfl := ok_inj heff; have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now; omega
      by_cases hle : row.timers.wake.val ≤ eff.val
      · have hle' : row.timers.wake <= eff := hle
        simp only [hle', ↓reduceIte] at h
        obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        have hpres : ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            (back0 (some row)) at_ = ok (some r) := ⟨row, by rw [hread0 at_]; simp⟩
        obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH⟩ :=
          offer_after_tick_none_facts mem hRows _ s1 at_ now eff hpres h
        refine ⟨by omega, by omega, hC, hD, hE, hF, hG.trans hc0, fun j hj => ?_,
          fun _ _ _ _ => by omega⟩
        rw [hH j hj]
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
        rw [hread0 j]; simp [hj]
      · have hle' : ¬ (row.timers.wake <= eff) := hle
        simp only [hle', ↓reduceIte] at h
        obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH, _⟩ :=
          offer_tail_none mem hRows s s1 at_ now row back0 hmut0 h
        refine ⟨hA, hB, hC, hD, hE, hF, hG, hH, fun row' hrow' _ h2 => ?_⟩
        obtain rfl := hrow_eq row' hrow'
        omega
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH, _⟩ :=
        offer_tail_none mem hRows s s1 at_ now row back0 hmut0 h
      refine ⟨hA, hB, hC, hD, hE, hF, hG, hH, fun row' hrow' h1 _ => ?_⟩
      obtain rfl := hrow_eq row' hrow'
      exact (hwf (TcpLayerTier1.offerWakeActive_of_finite h1)).elim

/-- Structural facts for `Tcp.choose_rows_cold_loop`. -/
theorem choose_rows_cold_loop_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (o : Option (Usize × Usize)),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (o, s1) →
      s.clock.val ≤ s1.clock.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ p, o = some p → ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows p.1 = ok (some row)) := by
  intro fuel s s1 now count at_ seen o hfuel hloop
  obtain ⟨⟨hclk, hcnt⟩, hans⟩ := TcpLayerColdWalk.keeps mem
    (fun t => s.clock.val ≤ t.clock.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (TcpLayerStepClock.clockAt now) count
    (fun t at' o t' ht hoff => by
      cases o with
      | none =>
        obtain ⟨hclk2, _, _, _, _, _, hcnt2, _, _⟩ := offer_none_facts mem hRows t t' at' now hoff
        exact ⟨le_trans ht.1 hclk2, hcnt2.trans ht.2⟩
      | some len =>
        obtain ⟨hclk2, hcnt2, _⟩ := offer_some_facts mem hRows t t' at' _ len hoff
        exact ⟨le_trans ht.1 hclk2, hcnt2.trans ht.2⟩)
    (fun _ ht => ht) fuel s s1 at_ seen o hfuel ⟨le_refl _, rfl⟩ hloop
  refine ⟨hclk, hcnt, fun p hp => ?_⟩
  obtain ⟨hprep, s0, at0, -, -, hoff⟩ := hans p.1 p.2 hp
  obtain ⟨_, _, hprep2⟩ := offer_some_facts mem hRows s0 s1 at0 _ p.2 hoff
  rcases hprep2 with hres | ⟨hrow_eq, row, hrow⟩
  · rw [hprep] at hres; cases hres
  · rw [hprep] at hrow_eq; cases hrow_eq; exact ⟨row, hrow⟩

/-- Complete structural + cyclic wake-hit specification for `TcpEffect.Tcp.chooseLenWalk₀`. -/
theorem choose_len_loop0_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize) (o : Option Usize),
      start.val < count.val → at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel →
      TcpEffect.Tcp.chooseLenWalk₀ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (o, s') →
      s.clock.val ≤ s'.clock.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ len, o = some len →
        s'.prepared = Prepared.Reset ∨
        ∃ ridx row, s'.prepared = Prepared.Row ridx ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows ridx = ok (some row)) ∧
      (o = none →
        s'.clock.val ≤ max s.clock.val (callTime now) ∧
        s'.owed_len = s.owed_len ∧
        s'.deferred_mask = s.deferred_mask ∧
        s'.deferred_at = s.deferred_at ∧
        (∀ j0 row0, j0.val < count.val →
          cycDist count.val at_.val j0.val < TcpEffect.Tcp.chooseLenRem count start at_ →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j0 = ok (some row0) →
          row0.timers.wake.val < seq.FAR.val →
          row0.timers.wake.val ≤ max s.clock.val (callTime now) →
          max s.clock.val (callTime now) ≤ s'.clock.val)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s' now count start at_ o hs ha hfuel _
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | succ fuel ih =>
    intro s s' now count start at_ o hs ha hfuel hloop
    rw [TcpEffect.Tcp.choose_len_loop0_eq _ _ _ _ _ _ hs ha] at hloop
    obtain ⟨⟨o0, s1⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
    cases o0 with
    | some len =>
      rcases Prod.mk.inj (ok_inj hloop) with ⟨ho, hs'⟩; subst ho; subst hs'
      obtain ⟨hclk1, hcnt1, hprep1⟩ := offer_some_facts mem hRows s s1 at_ (TcpLayerStepClock.clockAt now) len hoff
      refine ⟨hclk1, hcnt1, fun _ _ => ?_, fun hc => by cases hc⟩
      rcases hprep1 with hres | ⟨hrow_eq, row, hrow⟩
      · exact Or.inl hres
      · exact Or.inr ⟨at_, row, hrow_eq, hrow⟩
    | none =>
      obtain ⟨hclk1, hclk1_le, how1, hdm1, hda1, _, hcnt1, hother1, hhit1⟩ :=
        offer_none_facts mem hRows s s1 at_ now hoff
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := by
        have := add_ok at_ 1#usize at1 hat1; simpa using this
      obtain ⟨nextAt, hnextAt, hloop⟩ := bind_ok_inv hloop
      obtain ⟨hnext_lt, -, hdone_iff, hrem_step, -⟩ :=
        TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hnextAt
      by_cases hdone : nextAt = start
      · simp only [hdone, ↓reduceIte] at hloop
        rcases Prod.mk.inj (ok_inj hloop) with ⟨ho, hs'⟩; subst ho; subst hs'
        have hrem1 : TcpEffect.Tcp.chooseLenRem count start at_ = 1 := hdone_iff.mp hdone
        refine ⟨hclk1, hcnt1, (fun _ hc => by cases hc), fun _ => ?_⟩
        refine ⟨hclk1_le, how1, hdm1, hda1, fun j0 row0 hj0 hdist hrow0 hwf hwk => ?_⟩
        have hj : j0.val = at_.val := by
          unfold cycDist at hdist
          split at hdist <;> omega
        have hjeq : j0 = at_ := UScalar.eq_of_val_eq hj
        subst hjeq
        exact hhit1 row0 hrow0 hwf hwk
      · simp only [hdone, ↓reduceIte] at hloop
        have hrem_next := hrem_step hdone
        obtain ⟨hclk2, hcnt2, hsome2, hnone2⟩ :=
          ih s1 s' now count start nextAt o hs hnext_lt (by omega) hloop
        have hmax_eq : max s1.clock.val (callTime now) = max s.clock.val (callTime now) := by omega
        refine ⟨le_trans hclk1 hclk2, hcnt2.trans hcnt1, hsome2, fun ho => ?_⟩
        obtain ⟨hclk2_le, how2, hdm2, hda2, hhit2⟩ := hnone2 ho
        refine ⟨by omega, how2.trans how1, hdm2.trans hdm1, hda2.trans hda1, ?_⟩
        intro j0 row0 hj0 hdist hrow0 hwf hwk
        by_cases hj : j0.val = at_.val
        · have hjeq : j0 = at_ := UScalar.eq_of_val_eq hj
          subst hjeq
          have := hhit1 row0 hrow0 hwf hwk
          omega
        · have hne : j0 ≠ at_ := fun heq => hj (congrArg UScalar.val heq)
          have hnextv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
            split at hnextAt
            · rename_i heq
              have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
              rw [← ok_inj hnextAt]; simp [h1]
            · rename_i hne1
              have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
              rw [← ok_inj hnextAt]; simp [h1, hat1v]
          obtain ⟨_, hdist_step⟩ := cycDist_step count.val at_.val nextAt.val j0.val
            ha hj0 hj hnextv
          have hrow0' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j0 = ok (some row0) := by
            rw [hother1 j0 hne]; exact hrow0
          have := hhit2 j0 row0 hj0 (by omega) hrow0' hwf (by omega)
          omega

/-- Complete structural + cyclic wake-hit specification for `TcpEffect.Tcp.chooseLenWalk₁`. -/
theorem choose_len_loop1_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ : Usize) (o : Option Usize),
      start.val < count.val → at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel →
      TcpEffect.Tcp.chooseLenWalk₁ mem (TcpLayerStepClock.clockAt now) s count start at_ = ok (o, s') →
      s.clock.val ≤ s'.clock.val ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      (∀ len, o = some len →
        s'.prepared = Prepared.Reset ∨
        ∃ ridx row, s'.prepared = Prepared.Row ridx ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows ridx = ok (some row)) ∧
      (o = none →
        s'.clock.val ≤ max s.clock.val (callTime now) ∧
        s'.owed_len = s.owed_len ∧
        s'.deferred_mask = s.deferred_mask ∧
        s'.deferred_at = s.deferred_at ∧
        (∀ j0 row0, j0.val < count.val →
          cycDist count.val at_.val j0.val < TcpEffect.Tcp.chooseLenRem count start at_ →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j0 = ok (some row0) →
          row0.timers.wake.val < seq.FAR.val →
          row0.timers.wake.val ≤ max s.clock.val (callTime now) →
          max s.clock.val (callTime now) ≤ s'.clock.val)) := by
  intro fuel s final now count start at_ o hs ha remaining run
  rw [choose_len_loop1_eq_loop0 mem s now count start at_ hs ha] at run
  exact choose_len_loop0_facts mem hRows fuel s final now count start at_ o hs ha remaining run

#print axioms choose_len_loop1_facts

/-- Complete structural facts for `Tcp.choose_len`. -/
theorem choose_len_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (o : Option Usize) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hcl : Tcp.choose_len mem s now = ok (o, s')) :
    s.clock.val ≤ s'.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok count ∧
    (∀ len, o = some len →
      s'.prepared = Prepared.Reset ∨
      ∃ ridx row, s'.prepared = Prepared.Row ridx ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows ridx = ok (some row)) ∧
    (o = none →
      s'.clock.val ≤ max s.clock.val (callTime now) ∧
      (s'.owed_len = 0#usize ∨
        (0 < s'.owed_len.val ∧ (s'.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s'.clock.val < seq.FAR.val - 1)) ∧
      (s'.deferred_mask ≠ 0#u8 →
        s'.clock.val = max s.clock.val (callTime now) ∧ s'.deferred_at = s'.clock) ∧
      (s.deferred_mask ≠ 0#u8 → s'.clock.val = max s.clock.val (callTime now)) ∧
      (s.owed_len = 0#usize → s.deferred_mask = 0#u8 →
        ∀ j0 row0, j0.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j0 = ok (some row0) →
          row0.timers.wake.val < seq.FAR.val →
          row0.timers.wake.val ≤ max s.clock.val (callTime now) →
          max s.clock.val (callTime now) ≤ s'.clock.val)) := by
  simp only [TcpEffect.Tcp.choose_len_eq] at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    have hst_clk : (stepped s now).clock.val = max (callTime now) s.clock.val := by
      rw [stepped_clock, effNow_val]
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have hst_owed : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    have hst_dm : (stepped s now).deferred_mask = s.deferred_mask := by unfold stepped; split <;> rfl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_fields : s2.clock = effNow s now ∧ s2.owed_len = s.owed_len ∧
        (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = effNow s now) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count := by
      by_cases hdm : ((stepped s now).deferred_mask != 0#u8) = true
      · simp only [hdm, ↓reduceIte] at hs2
        obtain ⟨h1, h2, h3, h4⟩ := maybe_clear_deferred_fields mem hRows (stepped s now) s2
          (effNow s now) count (by rw [hst_rows]; exact hcnt) hs2
        exact ⟨h1.trans (stepped_clock s now), h2.trans hst_owed, fun hn => (h3 hn).1, h4⟩
      · have hdm_f : ((stepped s now).deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
        simp only [hdm_f, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain rfl := ok_inj hs2
        have hdm0 : (stepped s now).deferred_mask = 0#u8 := by
          have : ¬ ((stepped s now).deferred_mask ≠ 0#u8) := fun h => hdm (bne_iff_ne.mpr h)
          exact Classical.not_not.mp this
        exact ⟨stepped_clock s now, hst_owed, fun hn => absurd hdm0 hn, by rw [hst_rows]; exact hcnt⟩
    obtain ⟨hs2_clk, hs2_owed, hs2_da, hs2_cnt⟩ := hs2_fields
    have hs2_clkv : s2.clock.val = max (callTime now) s.clock.val := by rw [hs2_clk, effNow_val]
    by_cases how : s2.owed_len.val > 0
    · have how' : s2.owed_len > 0#usize := how
      simp only [how', ↓reduceIte] at hcl
      simp only [lift, bind_ok] at hcl
      by_cases hdo : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true
      · simp only [hdo, ↓reduceIte] at hcl
        obtain ⟨⟨oc, s3⟩, hcold, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hcold
        rw [hs2_cnt, bind_ok] at hcold
        obtain ⟨at0, _, hcold⟩ := bind_ok_inv hcold
        obtain ⟨hclk3, hcnt3, hp3⟩ := choose_rows_cold_loop_facts mem hRows count.val s2 s3
          (effNow s now) count at0 0#usize oc (by simp)
          (by
            have hlt := TcpLayerStepClock.effNow_lt_far s now hfar
            have hmax : U64.max = 18446744073709551615 := U64.max_eq
            have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
            rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hcold)
        cases oc with
        | none =>
          obtain ⟨i1, hi1, hcl⟩ := bind_ok_inv hcl
          have hi1v := (TcpLayerArrive.sub_ok _ _ _ hi1).2
          split at hcl
          · rename_i hbelow
            have hbelow' : (effNow s now).val < seq.FAR.val - 1 := by
              have : (effNow s now).val < i1.val := hbelow
              simp at hi1v; omega
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            obtain ⟨F, -⟩ := TcpLayerColdWalk.keeps mem
              (TcpLayerColdWalk.OfferFrame (effNow s now) s2) (effNow s now) count
              (fun t at' o t' ht hoff => ht.trans (TcpLayerColdWalk.offer_frame mem t at' _ o t' hoff))
              (fun _ ht => ht.nothing) count.val s2 s3 at0 0#usize none (by simp)
              (TcpLayerColdWalk.OfferFrame.refl _ _) hcold
            have hclk3v : s3.clock.val = max (callTime now) s.clock.val := by
              have h1 := F.clock_ge; have h2 := F.clock_le
              rw [hs2_clkv, effNow_val] at h2; rw [hs2_clkv] at h1; omega
            have hclk3 : s3.clock = effNow s now := UScalar.eq_of_val_eq (by rw [effNow_val]; exact hclk3v)
            have hdo' : (s2.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 := bne_iff_ne.mp hdo
            have hdm2 : s2.deferred_mask ≠ 0#u8 := fun h0 => hdo' (by
              rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
              change (0 &&& DEFERRED_OWED.val) = 0; simp)
            refine ⟨?_, ?_, ?_, ?_⟩
            · dsimp only; omega
            · dsimp only; rw [hcnt3, hs2_cnt]
            · intro _ hc; cases hc
            · intro _
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · dsimp only; omega
              · refine Or.inr ⟨?_, ?_, ?_⟩
                · dsimp only; have := F.owed_ge; omega
                · dsimp only; rw [F.mask]; exact hdo'
                · dsimp only; rw [hclk3]; exact hbelow'
              · intro _
                refine ⟨?_, ?_⟩
                · dsimp only; omega
                · dsimp only; rw [F.at_eq, hs2_da hdm2, hclk3]
              · intro _; dsimp only; omega
              · intro how0 _
                exfalso; rw [hs2_owed, how0] at how; simp at how
          · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            exact ⟨by change s.clock.val ≤ s3.clock.val; omega,
              by rw [hcnt3, hs2_cnt], fun _ _ => Or.inl rfl, fun hc => by cases hc⟩
        | some p =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          obtain ⟨row, hrow⟩ := hp3 p rfl
          exact ⟨by change s.clock.val ≤ s3.clock.val; omega,
            by rw [hcnt3, hs2_cnt],
            fun _ _ => Or.inr ⟨p.1, row, rfl, hrow⟩, (fun hc => by cases hc)⟩
      · have hdo_f : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = false := Bool.eq_false_iff.mpr hdo
        simp only [hdo_f, Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
        exact ⟨by change s.clock.val ≤ s2.clock.val; omega, hs2_cnt,
          fun _ _ => Or.inl rfl, fun hc => by cases hc⟩
    · have how' : ¬ (s2.owed_len > 0#usize) := how
      have hs2_owed0 : s2.owed_len = 0#usize := UScalar.eq_of_val_eq (by change s2.owed_len.val = 0; omega)
      simp only [how', ↓reduceIte, hs2_cnt, bind_ok] at hcl
      by_cases hpos : count > 0#usize
      · simp only [hpos, ↓reduceIte] at hcl
        obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
        obtain ⟨hclk3, hcnt3, hsome3, hnone3⟩ := choose_len_loop0_facts mem hRows count.val s2 s'
          now count at0 at0 o hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl
        refine ⟨by omega, hcnt3.trans hs2_cnt, hsome3, fun ho => ?_⟩
        obtain ⟨hclk3_le, how3, hdm3, hda3, _⟩ := hnone3 ho
        have hclk_eq : s'.clock.val = max s.clock.val (callTime now) := by omega
        have hclk_u64 : s'.clock = effNow s now := UScalar.eq_of_val_eq (by rw [effNow_val]; omega)
        refine ⟨by omega, Or.inl (how3.trans hs2_owed0), fun hdm_ne => ⟨hclk_eq, ?_⟩,
          fun _ => hclk_eq, fun how0 hdm0 => ?_⟩
        · rw [hda3, hs2_da (by rw [← hdm3]; exact hdm_ne), ← hclk_u64]
        · exfalso
          simp only [how0, hdm0, bne_self_eq_false, Bool.or_false, decide_eq_true_eq] at hcond
          have : (0#usize).val < (0#usize).val := hcond
          omega
      · simp only [hpos, ↓reduceIte] at hcl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
        have hclk_eq : s2.clock.val = max s.clock.val (callTime now) := by omega
        refine ⟨by dsimp only; omega, hs2_cnt, (fun _ hc => by cases hc), fun _ => ?_⟩
        refine ⟨by dsimp only; omega, Or.inl hs2_owed0, fun hdm_ne => ⟨hclk_eq, ?_⟩, fun _ => hclk_eq, fun how0 hdm0 => ?_⟩
        · rw [hs2_da hdm_ne, ← hs2_clk]
        · exfalso
          simp only [how0, hdm0, bne_self_eq_false, Bool.or_false, decide_eq_true_eq] at hcond
          have : (0#usize).val < (0#usize).val := hcond
          omega
  · have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok] at hcl
    have how0 : s.owed_len = 0#usize := by
      have h1 : decide (s.owed_len > 0#usize) = false := (Bool.or_eq_false_iff.mp hcond_f).1
      rw [decide_eq_false_iff_not] at h1
      have : ¬ (0 < s.owed_len.val) := h1
      exact UScalar.eq_of_val_eq (by change s.owed_len.val = 0; omega)
    have hdm0 : s.deferred_mask = 0#u8 := by
      have h2 : (s.deferred_mask != 0#u8) = false := (Bool.or_eq_false_iff.mp hcond_f).2
      have : ¬ (s.deferred_mask ≠ 0#u8) := fun h => by rw [bne_iff_ne.mpr h] at h2; cases h2
      exact Classical.not_not.mp this
    by_cases hpos : count > 0#usize
    · simp only [hpos, ↓reduceIte] at hcl
      obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
      obtain ⟨hclk1, hcnt1, hsome1, hnone1⟩ := choose_len_loop1_facts mem hRows count.val s s'
        now count at0 at0 o hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl
      refine ⟨hclk1, hcnt1.trans hcnt, hsome1, fun ho => ?_⟩
      obtain ⟨hclk1_le, how1, hdm1, _, hhit1⟩ := hnone1 ho
      refine ⟨hclk1_le, Or.inl (how1.trans how0), fun hne => absurd (hdm1.trans hdm0) hne,
        fun hne => absurd hdm0 hne, fun _ _ j0 row0 hj0 hrow0 hwf hwk => ?_⟩
      have hdist_lt : cycDist count.val at0.val j0.val < TcpEffect.Tcp.chooseLenRem count at0 at0 := by
        rw [TcpEffect.Tcp.chooseLenRem_self hslt]
        unfold cycDist
        split <;> omega
      exact hhit1 j0 row0 hj0 hdist_lt hrow0 hwf hwk
    · simp only [hpos, ↓reduceIte] at hcl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hcl)
      have hzero : ¬ (0 < count.val) := hpos
      refine ⟨le_refl _, hcnt, (fun _ hc => by cases hc), fun _ => ?_⟩
      exact ⟨Nat.le_max_left _ _, Or.inl how0, fun hne => absurd hdm0 hne, fun hne => absurd hdm0 hne,
        fun _ _ j0 _ hj0 => by omega⟩

/-- `Layer.prepare` returning `none` always comes from `Tcp.choose_len` returning `none`. -/
theorem prepare_none_inv
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    Tcp.choose_len mem s now = ok (none, s') := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (none, s') at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
    exact hcl
  | some len =>
    obtain ⟨_, _, hsome, _⟩ := choose_len_facts mem hRows s s1 now (some len) count hcnt hfar hcl
    rcases hsome len rfl with hres | ⟨ridx, row, hrow_p, hrow⟩
    · simp only [hres] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      cases (Prod.mk.inj (ok_inj hprep)).1
    · simp only [hrow_p, hrow, bind_ok] at hprep
      simp only [lift, bind_ok] at hprep
      obtain ⟨⟨_, _, _⟩, _, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      cases (Prod.mk.inj (ok_inj hprep)).1

/-- `Layer.prepare` never decreases `s.clock`. -/
theorem prepare_clock_le
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)))
    (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hfar : s.clock.val < seq.FAR.val)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (o, s')) :
    s.clock.val ≤ s'.clock.val := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (o, s') at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o_len, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  obtain ⟨hclk1, _, _, _⟩ := choose_len_facts mem hRows s s1 now o_len count hcnt hfar hcl
  cases o_len with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      simp only [hp] at hprep; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1
    | Row ridx =>
      simp only [hp] at hprep
      obtain ⟨o1, _, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1
      | some row =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨_, _, _⟩, _, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep); exact hclk1

end WalkFacts

section Clauses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Clause 3 of `progress_step`: `Layer.prepare` returning `none` never increases `rank`. -/
theorem progress_clause3 {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    rank s' ≤ rank s := by
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hle := prepare_clock_le mem laws.rows s s' now none count hcnt
    hRel.clock_inv.clock_lt_far hprep
  unfold rank; omega

#print axioms progress_clause3
end Clauses
end TcpLayerTopTimersProgress
