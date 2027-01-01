import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.NoHangs.Deferred.MarkedIdle
import TcpLayer.Lemmas.NoHangs.Deferred.WorkLe
import TcpLayer.Lemmas.NoHangs.Deferred.Ticking
import TcpLayer.Lemmas.Timers.Burst.Sent.Bits
import TcpLayer.Lemmas.NoHangs.Deferred.SilentParts
import TcpLayer.Lemmas.NoHangs.Deferred.PrepareChosen
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Lemmas.NoHangs.Deferred.ResetChosen

/-! # `deferred` lowers the work from the prepared state

`deferred_move_work_lt`: from the state `prepare` left, when the segment it
offered is a row's or a reset with the time the move runs at below the
clock's ceiling, `deferred` lowers
`retryBurst`, or keeps it from rising and lowers `tailHead`:

* a reset's deferral passes it over: `owedLive` falls by one;
* a row not marked before is not CLOSED (it offered a segment of its own,
  `prepare_row_deferred_facts`) and the mark leaves of its `tickingCount`, a
  level of `retryBurst`, only its idle timer and its probes of a closed window;
* a row marked before owed again (`prepare_row_deferred_facts`) and owes no
  more: `coldOwes` falls by one.

The segment may first have been marked as waiting for an IPv6 link address
(`waiting_for_v6`): the work does not read that mark.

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
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- A deferral set at the clock is not behind it. -/
theorem L5_of_at_clock {t : Tcp M Bf Rn Rw Ow} (h : t.deferred_at = t.clock) : L5 t = 0 := by
  unfold L5
  rw [h]
  simp

theorem deferred_move_work_lt {s s₁ marked s' : Tcp M Bf Rn Rw Ow}
    {l es : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (waits : marked = s₁ ∨ ∃ token, (tcpTakes mem).LayerInst.waiting_for_v6 s₁ token = ok marked)
    (hmove : (tcpTakes mem).LayerInst.deferred marked now = ok s')
    (below : s₁.prepared = .Reset → (effNow s₁ now).val < seq.FAR.val - 1) :
    WorkLt mem s' s₁ := by
  obtain ⟨len, hcl⟩ := prepare_choose_len hprep
  obtain ⟨_, _, hRows, _, _⟩ := rel.toRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  obtain ⟨_, _, chosen, _⟩ := TcpLayerTopTimersProgress.choose_len_facts mem laws.rows s s₁ now
    (some len) count hcnt rel.clock_inv.clock_lt_far hcl
  change Tcp.deferred_chosen mem marked now = ok s' at hmove
  have hE : s₁.clock.val ≤ (effNow s₁ now).val := by rw [effNow_val]; omega
  rcases chosen len rfl with hreset | ⟨ridx, _, hp, _⟩
  · -- An owed reset: `owedLive` falls.
    have owed := prepare_reset_owed rel hprep hreset
    have same : marked = s₁ := waits.elim id fun ⟨token, run⟩ =>
      Library.ok_inj (run.symm.trans (TcpEffect.waiting_v6_reset mem hreset token))
    obtain ⟨hs'clk, hs'at, hs'rows, hs'owed, passed⟩ :=
      deferred_reset_fields hreset (below hreset) owed (same ▸ hmove)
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
      · have fewer : owedLive mem s' < owedLive mem s₁ := by
          unfold owedLive L2
          rw [hs'rows, hs'owed, passed]
          omega
        have few := coldOwes_le mem s₁
        have cold : coldOwes mem s' = coldOwes mem s₁ := by unfold coldOwes; rw [hs'rows]
        have := Nat.mul_le_mul_right (Usize.max + 1) (Nat.succ_le_of_lt fewer)
        rw [Nat.succ_mul] at this
        unfold tailHead
        omega
  · -- A row's segment.
    obtain ⟨_, c, ⟨n, hcnt1, hlt, hc⟩, hlive, _, _, howes⟩ :=
      TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts rel.toRel hprep hp
    obtain ⟨rows, token, waited, rowsCount, rowsRead⟩ : ∃ rows token, marked = { s₁ with rows := rows } ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok n ∧
        ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows j =
          if j = ridx then ok (some { c with incarnation.wait_v6 := token })
          else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows j := by
      rcases waits with same | ⟨token, run⟩
      · refine ⟨s₁.rows, c.incarnation.wait_v6, same, hcnt1, fun j => ?_⟩
        by_cases here : j = ridx
        · rw [ite_eq_left here, here]; exact hc
        · rw [ite_eq_right here]
      · obtain ⟨next, wrote, shape, count, read⟩ := TcpEffect.waiting_v6_row mem laws.rows s₁ token hp hc
        exact ⟨next.rows, token, (Library.ok_inj (run.symm.trans wrote)).trans shape, count.trans hcnt1, read⟩
    subst waited
    obtain ⟨armed, arm, armFields⟩ := TcpEffect.arm_deferred_first_cases
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { c with incarnation.wait_v6 := token } s₁.built.plan (effNow s₁ now)
    obtain ⟨t', turn', hdef_eq, hcnt', _, hread⟩ :=
      TcpLayerTopTimersChosen.deferred_chosen_row mem laws.rows { s₁ with rows := rows } now ridx _ armed n
        hp rowsCount hlt ((rowsRead ridx).trans (ite_eq_left rfl)) arm
    rw [hdef_eq, stepped_eq, ok.injEq] at hmove
    have hs'clk : s'.clock = effNow s₁ now := (congrArg (·.clock) hmove).symm
    have hs'at : s'.deferred_at = effNow s₁ now := (congrArg (·.deferred_at) hmove).symm
    have hs'mask : s'.deferred_mask = s₁.deferred_mask ||| DEFERRED_ROWS :=
      (congrArg (·.deferred_mask) hmove).symm
    have hs'rows : s'.rows = t' := (congrArg (·.rows) hmove).symm
    have hs'owed : s'.owed_len = s₁.owed_len := (congrArg (·.owed_len) hmove).symm
    have hcnt's : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows = ok n := by
      rw [hs'rows]; exact hcnt'
    have hread_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows ridx =
        ok (some (deferRow armed)) := by rw [hs'rows, hread]; simp
    have hother : ∀ j, j ≠ ridx → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₁.rows j := fun j hj => by
      rw [hs'rows, hread, ite_eq_right hj]; exact (rowsRead j).trans (ite_eq_right hj)
    by_cases hgt : s₁.clock.val < (effNow s₁ now).val
    · exact Or.inl (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hs'clk]; exact hgt)))
    · have hce : s'.clock = s₁.clock := hs'clk.trans (UScalar.eq_of_val_eq (by omega))
      have hsame : probeAnsBit (deferRow armed) = probeAnsBit c ∧
          resetBit (deferRow armed) = resetBit c ∧
          rowSendProgress (deferRow armed) = rowSendProgress c ∧
          rowMssBudget (deferRow armed) = rowMssBudget c ∧
          TcpLayerFlight.flightRetryWork (deferRow armed).flight = TcpLayerFlight.flightRetryWork c.flight ∧
          (deferRow armed).owes = false ∧
          (deferRow armed).incarnation.cold_mask = c.incarnation.cold_mask ||| conn.COLD_DEFERRED := by
        rcases armFields with rfl | ⟨_, rfl⟩ <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨hp4, hr2, hs1, hmss, hwork, hdo, hdm⟩ := hsame
      have hmarked : coldBit (deferRow armed) ≠ 0 := by
        unfold coldBit; rw [hdm]; exact cold_bit_or _
      have h0 := tickingCount_marked s₁.clock hmarked
      have shape : ArmedOf (effNow s₁ now) { c with incarnation.wait_v6 := token } armed := .of_run arm
      have slot₁ : SlotSome mem s₁ ridx c := ⟨n, hcnt1, hlt, hc⟩
      obtain ⟨_, _, hRows₁, hNb₁, _⟩ := nextRel.toRel.witness
      have timers := TcpLayerRowTimers.RowTimers.of_inv hNb₁ slot₁
      have inputs := TcpLayerRowTimers.TimerInputs.of_slot hRows₁ slot₁
      have hidle : (c.incarnation.state = .SynReceived ∧ coldBit c = 0 ∧
            c.incarnation.send.next.val ≤ c.incarnation.send.una.val) ∨
          c.incarnation.timers.idle.val ≤ (deferRow armed).incarnation.timers.idle.val ∨
          (effNow s₁ now).val < (deferRow armed).incarnation.timers.idle.val :=
        deferRow_idle (c := { c with incarnation.wait_v6 := token })
          ⟨timers.1, timers.2, timers.3, timers.4⟩
          ⟨inputs.1, inputs.2, inputs.3⟩
          (TcpLayerStepClock.effNow_lt_far s₁ now nextRel.clock_inv.clock_lt_far) shape
      have probes : probeWork s₁.clock (deferRow armed) ≤ probeWork s₁.clock c := by
        by_cases four : HasFourTuple c.incarnation.state
        · exact deferRow_probeWork_le (c := { c with incarnation.wait_v6 := token }) shape ((hRows₁.slot_wf ridx c slot₁).connected four).una_since
        · have kept : (deferRow armed).incarnation.state = c.incarnation.state := by
            rcases armFields with rfl | ⟨_, rfl⟩ <;> rfl
          exact le_of_eq_of_le (probeWork_of_no_tuple (kept ▸ four)) (Nat.zero_le _)
      have h5 : L5 s' ≤ L5 s₁ := by
        rw [L5_of_at_clock (hs'at.trans hs'clk.symm)]; exact Nat.zero_le _
      have howed : s'.owed_len.val ≤ s₁.owed_len.val := by rw [hs'owed]
      by_cases hcold : coldBit c = 0
      · -- Not marked before: its `tickingCount` falls to its idle timer and its probes.
        left
        have falls : tickingCount s₁.clock (deferRow armed) < tickingCount s₁.clock c := by
          rcases hidle with ⟨syn, _, back⟩ | later | future
          · have h1 := tickingCount_syn_received s₁.clock hcold syn back
            have h2 := timerReached_le (deferRow armed).incarnation.timers.idle s₁.clock
            omega
          · have h1 := tickingCount_pos s₁.clock hcold hlive
            have h2 := TcpLayerTopTimersBurst.timerReached_later later s₁.clock
            omega
          · have h1 := tickingCount_pos s₁.clock hcold hlive
            have hclk : s₁.clock.val = (effNow s₁ now).val := by rw [← hce, hs'clk]
            have hzero : timerReached (deferRow armed).incarnation.timers.idle s₁.clock = 0 := by
              unfold timerReached
              split <;> omega
            omega
        have hlt' : rowBurstLt s₁.clock c (deferRow armed) := Or.inr ⟨hp4, Or.inl falls⟩
        exact retryBurst_lt_of_burst mem (burst_lt_of_row_update mem hce h5 howed hcnt1 hcnt's
          hlt hc hread_at hother hlt')
      · -- Marked before: it owes no more.
        right
        have hc0 := tickingCount_marked s₁.clock hcold
        have h2 : timerReached (deferRow armed).incarnation.timers.idle s₁.clock ≤
            timerReached c.incarnation.timers.idle s₁.clock := by
          rcases hidle.resolve_left (fun h => hcold h.2.1) with later | future
          · exact TcpLayerTopTimersBurst.timerReached_later later s₁.clock
          · have hclk : s₁.clock.val = (effNow s₁ now).val := by rw [← hce, hs'clk]
            have hzero : timerReached (deferRow armed).incarnation.timers.idle s₁.clock = 0 := by
              unfold timerReached
              split <;> omega
            rw [hzero]
            exact Nat.zero_le _
        have hle : rowBurstLe s₁.clock c (deferRow armed) :=
          Or.inr ⟨hp4, (Nat.lt_or_eq_of_le ((h0.trans_le (Nat.add_le_add h2 probes)).trans_eq hc0.symm)).imp id
            fun same => ⟨same, Or.inr ⟨hr2, le_of_eq hs1⟩⟩⟩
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
          have same : TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s₁ :=
            TcpEffect.chosenOwed_congr (by rw [hs'mask]; exact TcpEffect.owed_bit_rows _)
              (congrArg (·.owed_behind) hmove).symm
          have hlive' : owedLive mem s' = owedLive mem s₁ := by unfold owedLive; rw [e2, same]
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
