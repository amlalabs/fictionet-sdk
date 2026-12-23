import TcpLayer.Lemmas.NoHangs.Deferred.WorkLe
import TcpLayer.Lemmas.NoHangs.Deferred.Ticking
import TcpLayer.Lemmas.NoHangs.Deferred.SilentParts
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts
import TcpLayer.Lemmas.NoHangs.Deferred.ResetFresh

/-! # `deferred` lowers the work from the prepared state

`deferred_move_work_lt`: from the state `prepare` left, when the segment it
offered is a row's or a reset with the time the move runs at below the
clock's ceiling (so not already deferred, `prepare_reset_fresh_at`), `deferred` lowers
`retryBurst`, or keeps it from rising and lowers `tailHead`:

* the owed head's deferral sets `DEFERRED_OWED`: `owedLive` falls 1 → 0;
* a row not marked before is not CLOSED (it offered a segment of its own,
  `prepare_row_deferred_facts`) and the mark leaves of its `tickingCount`, a
  level of `retryBurst`, only its idle timer;
* a row marked before owed again (`prepare_row_deferred_facts`) and owes no
  more: `coldOwes` falls by one.

The mark is set at the clock the move runs at: when the clock moves on,
`retryBurst` falls; otherwise the deferral is not behind the clock (`L5`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerTopTimersChosen (deferRow)
open TcpLayerStepClock (effNow effNow_val stepped stepped_eq)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Marking rows deferred keeps the head's deferral bit. -/
theorem owed_bit_or_rows_eq (m : U8) :
    ((m ||| DEFERRED_ROWS).val &&& DEFERRED_OWED.val) = (m.val &&& DEFERRED_OWED.val) := by
  have hor : ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED) = (m &&& DEFERRED_OWED) := by
    apply UScalar.eq_of_val_eq
    have h1 : (DEFERRED_ROWS.bv &&& DEFERRED_OWED.bv) = 0#8 := by
      rewrite [DEFERRED_ROWS_eq, DEFERRED_OWED_eq]; decide
    have hbv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED).bv = (m &&& DEFERRED_OWED).bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi1 := congrArg (fun x : BitVec 8 => x[i]) h1
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hi1 ⊢
      cases hm : m.bv[i] <;> cases hd : DEFERRED_ROWS.bv[i] <;>
        cases ht : DEFERRED_OWED.bv[i] <;> simp [hd, ht] at hi1 ⊢
    exact congrArg BitVec.toNat hbv
  rw [← UScalar.val_and, hor, UScalar.val_and]

/-- A deferral set at the clock is not behind it. -/
theorem L5_of_at_clock {t : Tcp M Bf Rn Rw Ow} (h : t.deferred_at = t.clock) : L5 t = 0 := by
  unfold L5
  rw [h]
  simp

/-- The head deferred: `owedLive` is 0. -/
theorem owedLive_of_owed_bit {t : Tcp M Bf Rn Rw Ow} (h : (t.deferred_mask.val &&& DEFERRED_OWED.val) ≠ 0) :
    owedLive mem t = 0 := by
  have hn : ¬ ((t.deferred_mask.val &&& DEFERRED_OWED.val) = 0 ∧ 0 < L2 mem t) := fun hc => h hc.1
  unfold owedLive
  rw [ite_eq_right hn]

theorem deferred_move_work_lt {s s₁ s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (hmove : (tcpTakes mem).LayerInst.deferred s₁ now = ok s')
    (below : s₁.prepared = .Reset → (effNow s₁ now).val < seq.FAR.val - 1) :
    retryBurst mem s' < retryBurst mem s₁ ∨
      (retryBurst mem s' ≤ retryBurst mem s₁ ∧ tailHead mem s' < tailHead mem s₁) := by
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  obtain ⟨_, _, chosen, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s₁ now
    (some len) count hcnt rel.clock_inv.clock_lt_far hcl
  change Tcp.deferred_chosen mem s₁ now = ok s' at hmove
  have hE : s₁.clock.val ≤ (effNow s₁ now).val := by rw [effNow_val]; omega
  rcases chosen len rfl with hreset | ⟨ridx, _, hp, _⟩
  · -- The owed head reset, not already deferred: `owedLive` falls.
    obtain ⟨hpos, _, _⟩ := TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws s s₁ now len
      count hcnt hcl hreset
    have fresh := prepare_reset_fresh_at rel hprep hreset (below hreset)
    rw [TcpLayerTopTimersChosen.deferred_chosen_reset mem s₁ now hreset (below hreset), stepped_eq,
      ok.injEq] at hmove
    have hs'clk : s'.clock = effNow s₁ now := by rw [← hmove]
    have hs'at : s'.deferred_at = effNow s₁ now := by rw [← hmove]
    have hs'mask : s'.deferred_mask = s₁.deferred_mask ||| DEFERRED_OWED := by rw [← hmove]
    have hs'rows : s'.rows = s₁.rows := by rw [← hmove]
    have hs'owed : s'.owed_len = s₁.owed_len := by rw [← hmove]
    by_cases hgt : s₁.clock.val < (effNow s₁ now).val
    · exact Or.inl (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hs'clk]; exact hgt)))
    · right
      have hce : s'.clock = s₁.clock := hs'clk.trans (UScalar.eq_of_val_eq (by omega))
      refine ⟨?_, ?_⟩
      · have h5 : L5 s' ≤ L5 s₁ := by
          rw [L5_of_at_clock (hs'at.trans hs'clk.symm)]; exact Nat.zero_le _
        have previous := burst_le_of_eq_or_lt mem hce h5 (by unfold L4; rw [hs'rows])
          (by unfold L3; rw [hs'rows, hce]) (by unfold L2; rw [hs'rows, hs'owed])
          (by unfold L1; rw [hs'rows])
        exact retryBurst_le mem previous (by unfold mssBudget; rw [hs'rows])
          (by unfold repairBudget; rw [hs'rows])
      · have h0 : owedLive mem s' = 0 :=
          owedLive_of_owed_bit (by rw [hs'mask]; exact owed_bit_or _)
        have h1 : owedLive mem s₁ = 1 := by
          have hz : (s₁.deferred_mask.val &&& DEFERRED_OWED.val) = 0 := by
            rw [← UScalar.val_and, fresh]; rfl
          have hl : 0 < L2 mem s₁ := by unfold L2; omega
          unfold owedLive
          rw [ite_eq_left ⟨hz, hl⟩]
        have hc := coldOwes_le mem s₁
        have hc' : coldOwes mem s' = coldOwes mem s₁ := by unfold coldOwes; rw [hs'rows]
        unfold tailHead
        rw [h0, h1, hc']
        omega
  · -- A row's segment.
    obtain ⟨_, c, ⟨n, hcnt1, hlt, hc⟩, hlive, _, _, howes⟩ :=
      TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts rel.toRel hprep hp
    obtain ⟨armed, arm, armFields⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c s₁.built.plan (effNow s₁ now)
    obtain ⟨t', turn', hdef_eq, hcnt', _, hread⟩ :=
      TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows s₁ now ridx c armed n hp hcnt1 hlt hc arm
    rw [hdef_eq, stepped_eq, ok.injEq] at hmove
    have hs'clk : s'.clock = effNow s₁ now := by rw [← hmove]
    have hs'at : s'.deferred_at = effNow s₁ now := by rw [← hmove]
    have hs'mask : s'.deferred_mask = s₁.deferred_mask ||| DEFERRED_ROWS := by rw [← hmove]
    have hs'rows : s'.rows = t' := by rw [← hmove]
    have hs'owed : s'.owed_len = s₁.owed_len := by rw [← hmove]
    have hcnt's : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n := by
      rw [hs'rows]; exact hcnt'
    have hread_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows ridx =
        ok (some (deferRow armed)) := by rw [hs'rows, hread]; simp
    have hother : ∀ j, j ≠ ridx → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows j := fun j hj => by
      rw [hs'rows, hread]; simp [hj]
    by_cases hgt : s₁.clock.val < (effNow s₁ now).val
    · exact Or.inl (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hs'clk]; exact hgt)))
    · have hce : s'.clock = s₁.clock := hs'clk.trans (UScalar.eq_of_val_eq (by omega))
      have hsame : probeAnsBit (deferRow armed) = probeAnsBit c ∧
          resetBit (deferRow armed) = resetBit c ∧
          rowSendProgress (deferRow armed) = rowSendProgress c ∧
          rowMssBudget (deferRow armed) = rowMssBudget c ∧
          TcpLayerFlight.flightRetryWork (deferRow armed).flight = TcpLayerFlight.flightRetryWork c.flight ∧
          (deferRow armed).owes = false ∧
          (deferRow armed).incarnation.cold_mask = c.incarnation.cold_mask ||| conn.COLD_DEFERRED ∧
          (deferRow armed).incarnation.timers.idle = c.incarnation.timers.idle := by
        rcases armFields with rfl | ⟨_, _, _, _, rfl, _, _⟩ <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨hp4, hr2, hs1, hmss, hwork, hdo, hdm, hidle⟩ := hsame
      have hmarked : coldBit (deferRow armed) ≠ 0 := by
        unfold coldBit; rw [hdm]; exact cold_bit_or _
      have h0 : tickingCount s₁.clock (deferRow armed) = timerReached c.incarnation.timers.idle s₁.clock := by
        rw [tickingCount_marked _ hmarked, hidle]
      have h5 : L5 s' ≤ L5 s₁ := by
        rw [L5_of_at_clock (hs'at.trans hs'clk.symm)]; exact Nat.zero_le _
      have howed : s'.owed_len.val ≤ s₁.owed_len.val := by rw [hs'owed]
      by_cases hcold : coldBit c = 0
      · -- Not marked before: its `tickingCount` falls to its idle timer.
        left
        have h1 := tickingCount_pos s₁.clock hcold hlive
        have hlt' : rowBurstLt s₁.clock c (deferRow armed) := Or.inr ⟨hp4, Or.inl (by omega)⟩
        exact retryBurst_lt_of_burst mem (burst_lt_of_row_update mem hce h5 howed hcnt1 hcnt's
          hlt hc hread_at hother hlt')
      · -- Marked before: it owes no more.
        right
        have hc0 := tickingCount_marked s₁.clock hcold
        have hle : rowBurstLe s₁.clock c (deferRow armed) :=
          Or.inr ⟨hp4, Or.inr ⟨by omega, Or.inr ⟨hr2, le_of_eq hs1⟩⟩⟩
        refine ⟨?_, ?_⟩
        · have previous := burst_le_of_row_update mem hce h5 howed hcnt1 hcnt's hlt hc hread_at
            hother hle
          have mss := mssBudget_update mem hcnt1 hcnt's hlt hc hread_at hother
          have work := sumRows_update mem s₁.rows s'.rows (fun row => TcpLayerFlight.flightRetryWork row.flight)
            n ridx c (deferRow armed) hcnt1 hcnt's hlt hc hread_at hother
          exact retryBurst_le mem previous (by omega) (by unfold repairBudget; omega)
        · have hL2 := sumRows_update mem s₁.rows s'.rows resetBit n ridx c (deferRow armed) hcnt1 hcnt's
            hlt hc hread_at hother
          have e2 : L2 mem s' = L2 mem s₁ := by
            unfold L2; rw [hs'owed]; omega
          have hlive' : owedLive mem s' = owedLive mem s₁ := by
            unfold owedLive
            rw [e2, hs'mask, owed_bit_or_rows_eq]
          have hco := sumRows_update mem s₁.rows s'.rows coldOwesBit n ridx c (deferRow armed) hcnt1
            hcnt's hlt hc hread_at hother
          have hb1 : coldOwesBit c = 1 := by
            have : (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ c.owes = true :=
              ⟨hcold, howes⟩
            unfold coldOwesBit
            rw [ite_eq_left this]
          have hb0 : coldOwesBit (deferRow armed) = 0 := by
            have : ¬ (((deferRow armed).incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
                (deferRow armed).owes = true) := fun hc => by rw [hdo] at hc; cases hc.2
            unfold coldOwesBit
            rw [ite_eq_right this]
          unfold tailHead coldOwes
          rw [hlive']
          omega

end TcpLayerNoHangs
