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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Quiet.OfferAfterTickNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.UnvisitedQuietWfStep
import TcpLayer.Effect.Tcp.OfferReset
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake TcpLayerTopTimersChosen
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

private theorem timeWait_sent_of_rel
    {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) (htw : row.incarnation.state = .TimeWait) :
    row.send_buffer.len = 0#usize ∧
      ∃ at_, row.incarnation.send.fin = .Sent at_ ∧ at_.val < row.incarnation.send.una.val := by
  obtain ⟨cs, reads, rows, notBefore, _⟩ := hRel.witness
  have fourTuple : HasFourTuple row.incarnation.state := by rw [htw]; trivial
  have facts := (rows.slot_wf i row hslot).connected fourTuple
  obtain ⟨inc, last, matched, _⟩ := facts.matched
  have active : ActiveRowInc deviceMtu mem laws s cs l i row inc := by
    refine ⟨hslot, ?_, last, matched⟩
    change row.incarnation.state ≠ .Closed
    rw [htw]
    intro closed
    cases closed
  obtain ⟨_, _, empty, _, _, _, _, _, at_, sent, _, acked⟩ :=
    TcpLayerTopCloseArriveCommon.timeWait_send_facts reads rows notBefore active htw
  exact ⟨empty, at_, sent, acked⟩

/-- The device MSS is at most 65495 octets for a device MTU of 0 or one a link carries. -/
theorem deviceMss_le_of_range (network : fictionet_proto_tcp.segment.Network) {mtu : U32}
    (range : mtu = 0#u32 ∨ (68 ≤ mtu.val ∧ mtu.val ≤ 65535)) :
    (TcpEffect.deviceMss network mtu).val ≤ 65495 := by
  have bound : mtu.val ≤ 65535 := by
    rcases range with zero | inside
    · rw [zero]; decide
    · exact inside.2
  rw [TcpEffect.deviceMss_val]
  unfold TcpEffect.deviceMssNat
  cases network <;> dsimp only <;> split <;> omega

theorem quietRowWf_of_rel {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (hslot : SlotSome mem s i row) :
    QuietRowWf (runsLaw laws) s.clock row := by
  obtain ⟨cs, _, hRows, hNb, _⟩ := hRel.witness
  have hde := hNb.idle_deadlines_exact i row hslot
  have hwf := hRows.slot_wf i row hslot
  have hiss_una : HasFourTuple row.incarnation.state → row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := fun hft =>
    (hwf.connected hft).iss_le_una
  refine ⟨burstRowWf_of_rel hRel hslot, hRows.live_no_reset i row hslot,
    hNb.time_wait_only i row hslot, hNb.timers_wake_eq i row hslot,
    ⟨hde.1, hde.2.2.1, fun hi => ⟨by rw [(hde.2.2.2.1 hi).1, kaDeadline_eq_keepAliveDeadline],
      by rw [(hde.2.2.2.1 hi).2, utDeadline_eq_userTimeoutDeadline row hiss_una]⟩⟩,
    fun hft => ?_, fun htw => timeWait_sent_of_rel hRel hslot htw, ?_, ?_, fun syn => ?_⟩
  · -- `device_mss_sync`: the send MSS and the Timestamps option fit the device MSS, at most
    -- 65495 octets for a device MTU in the relation's range.
    obtain ⟨_, _, matched, _⟩ := (hwf.connected hft).matched
    have fits : row.incarnation.agreed.send_mss.val +
        (match row.incarnation.agreed.stamps with | .On => 12 | .Off => 0) ≤
        (TcpEffect.deviceMss row.incarnation.ends.network deviceMtu).val :=
      matched.device_mss_sync hft
    have dm := deviceMss_le_of_range row.incarnation.ends.network hRel.clock_inv.device_mtu_range
    cases hs : row.incarnation.agreed.stamps <;> simp only [hs] at fits ⊢ <;> omega
  · intro hft
    have facts := hwf.connected hft
    have span := facts.send_room
    have cap := facts.rto_max
    have congestion := facts.congestion_wf
    exact ⟨(span_of_room span), congestion.1, (hNb.rtt_min_floor i row hslot).2, cap⟩
  · by_cases four : HasFourTuple row.incarnation.state
    · refine .of_four four (hRows.syn_una_iss_sync i row hslot four).1 fun timeWait => ?_
      obtain ⟨empty, _, sent, acked⟩ := timeWait_sent_of_rel hRel hslot timeWait
      exact not_waits empty (TcpLayerTopTimersWaits.finUnsent_acked sent acked (hwf.connected four).una_le_next)
    · cases state : row.incarnation.state with
      | Closed =>
        obtain ⟨same, -, unmarked⟩ := hwf.closed state
        refine ⟨fun _ ready none => ?_, fun live => absurd state live⟩
        rw [none] at same
        exact ready.elim (fun owes => Bool.noConfusion (same.symm.trans owes)) (absurd unmarked)
      | Listen =>
        exact .of_idle (by rw [state]; nofun) (not_waits (hwf.unconnected_empty.listen state)
          (TcpEffect.finUnsent_none row ((hRows.pre_sync_clean i row hslot).2.1 state).1))
      | _ => rw [state] at four; exact absurd trivial four
  · exact (hRows.syn_una_iss_sync i row hslot
      (by change HasFourTuple row.incarnation.state; rcases syn with state | state <;> rw [state] <;> trivial)).1 syn

section QuietHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `offerTail` returning `none` on a row that is quiet at `eff` leaves a row that is
quiet past `eff` and owes nothing, or still owes its abort reset: a CLOSED row whose reset
waits because the owed ring of `s` has no free place. -/
theorem offerTail_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row1 : conn.Conn Bf Rn)
    (back0 : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row1, back0))
    (heff_le : eff.val < seq.FAR.val → eff.val ≤ max s.clock.val (callTime now))
    (hq : TickedQuiet mem eff row1)
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row1 back0 = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row') ∧
      (row'.owes = false ∨
        (row'.reset ≠ conn.Reset.None ∧ row'.incarnation.state = .Closed ∧
          ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl ∧
            sl.length ≤ s.owed_len.val)) ∧
      (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
      (eff.val < seq.FAR.val → row'.incarnation.timers.ack ≠ seq.FAR → eff.val < row'.incarnation.timers.ack.val) := by
  have ⟨hack1, hwake1, _, _, hlnr1, hweq1, _⟩ := hq
  unfold offerTail at h
  obtain ⟨_, hread_fn⟩ := hRows.2.1 s.rows at_ row1 back0 hmut row1
  cases howes1 : row1.owes with
  | false =>
    simp only [howes1, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨row1, by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) at_ = _; rw [hread_fn at_]; simp,
      Or.inl howes1, fun hlt => ?_, hack1⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hwake1 hlt
    rcases h5 with hp_gt | hpers
    · rw [hweq1]; omega
    · rw [howes1] at hpers; cases hpers.1
  | true =>
    simp only [howes1, ↓reduceIte] at h
    obtain ⟨⟨r_rst, b1_rst⟩, hrst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrst_eq : r_rst = row1.reset ∧ b1_rst = (match row1.reset with | .None => true | .Owed .. => false) := by
      cases hr : row1.reset <;> rw [hr] at hrst <;>
        exact ⟨(Prod.mk.inj (ok_inj hrst)).1.symm, (Prod.mk.inj (ok_inj hrst)).2.symm⟩
    cases b1_rst with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [TcpEffect.Tcp.offer_reset_eq] at h
      obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
      have hreset : row1.reset ≠ conn.Reset.None := by
        intro hn
        have h2 := hrst_eq.2
        simp [hn] at h2
      by_cases hnot_ge : s.owed_len >= Slice.len sl
      · -- The ring has no free place: the reset waits, the row is written back as it was.
        simp only [hnot_ge, ↓reduceIte] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        have hrow1_id : ({ row1 with owes := true, reset := r_rst } : conn.Conn Bf Rn) = row1 := by
          rw [← howes1, hrst_eq.1]
        have hclosed : row1.incarnation.state = .Closed := by
          by_contra hne; exact hreset (hlnr1 hne)
        have hlen : sl.length ≤ s.owed_len.val := by
          have h' : (Slice.len sl).val ≤ s.owed_len.val := hnot_ge
          rwa [Slice.len_val] at h'
        refine ⟨row1, ?_, Or.inr ⟨hreset, hclosed, sl, hsl, hlen⟩, fun hlt => ?_, hack1⟩
        · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            (back0 (some { row1 with owes := true, reset := r_rst })) at_ = _
          rw [hrow1_id, hread_fn at_]; simp
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hwake1 hlt
          rcases h5 with hp_gt | hpers
          · rw [hweq1]; omega
          · exact absurd hpers.2.1 hreset
      exfalso
      simp only [hnot_ge, ↓reduceIte] at h
      obtain ⟨⟨_, s_st⟩, hst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hst_rows : s_st.rows = back0 (some { row1 with owes := true, reset := r_rst }) := by
        rw [TcpLayerStepClock.step_clock_clockAt] at hst; obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hst)
        unfold stepped; split <;> rfl
      obtain ⟨o_r, back_r, hrow_r, hmut_r⟩ := hRows.1 s_st.rows at_
      rw [hmut_r, bind_ok] at h; simp only [uncurry_apply_pair] at h
      have hor_eq : o_r = some { row1 with owes := true, reset := r_rst } := by
        obtain ⟨_, hread_r⟩ := hRows.2.1 s.rows at_ row1 back0 hmut { row1 with owes := true, reset := r_rst }
        rw [hst_rows, hread_r at_] at hrow_r; simp at hrow_r; exact hrow_r.symm
      rw [hor_eq] at h
      cases hr : row1.reset with
      | None => rw [hr] at hrst_eq; cases hrst_eq.2
      | Owed ends sq tos hop ts_p ts_v ts_e =>
        have hr_r : r_rst = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e := hrst_eq.1.trans hr
        simp only [hr_r] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o1, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
    | true =>
      simp only [↓reduceIte] at h
      have hrow1_id : ({ row1 with owes := true, reset := r_rst } : conn.Conn Bf Rn) = row1 := by
        rw [← howes1, hrst_eq.1]
      obtain ⟨⟨i_clk, eff2⟩, hieff, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have heff2_ge : eff.val < seq.FAR.val → eff.val ≤ eff2.val := by
        intro early
        have heff_le := heff_le early
        split at hieff
        · rename_i hlt; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hieff)
          have h1 : s.clock.val < (TcpLayerStepClock.clockAt now).val := hlt; have := TcpLayerStepClock.clockAt_val now
          exact le_trans heff_le (Nat.max_le.mpr ⟨by omega, by omega⟩)
        · rename_i hge; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hieff)
          have h1 : ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val := hge; have := TcpLayerStepClock.clockAt_val now
          exact le_trans heff_le (Nat.max_le.mpr ⟨le_refl _, by omega⟩)
      obtain ⟨⟨res, row3, b5_built⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      rw [hrow1_id] at hplan
      have unreset : row1.reset = .None := by
        cases hr : row1.reset with
        | None => rfl
        | Owed => rw [hr] at hrst_eq; cases hrst_eq.2
      obtain ⟨⟨built4, row4, flags⟩, replanned, h⟩ := bind_ok_inv h
      change (if res = PLAN_AGAIN then do
        let (code, next, built) ←
          plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s.key b5_built eff2
        ok (built, next, code)
      else ok (b5_built, row3, res)) = ok (built4, row4, flags) at replanned
      simp only [uncurry_apply_pair] at h
      have noFrame : flags ≠ 1#u8 := by
        intro ready
        simp only [ready, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
      have notReady : (flags != 1#u8) = true := by simp [noFrame]
      simp only [notReady, ↓reduceIte] at h
      have hs1_rows : s1.rows = back0 (some row4) := by
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        rfl
      obtain ⟨_, hread4⟩ := hRows.2.1 s.rows at_ row1 back0 hmut row4
      have hslot4 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row4) := by
        rw [hs1_rows, hread4 at_]; simp
      suffices hq4 : row4.owes = false ∧
          (eff.val < seq.FAR.val → eff.val < row4.incarnation.timers.wake.val) ∧
          (eff.val < seq.FAR.val → row4.incarnation.timers.ack ≠ seq.FAR → eff.val < row4.incarnation.timers.ack.val) by
        exact ⟨row4, hslot4, Or.inl hq4.1, hq4.2.1, hq4.2.2⟩
      by_cases again : res = PLAN_AGAIN
      · rw [ite_eq_left again] at replanned
        obtain ⟨⟨_, _, _⟩, second, replanned⟩ := bind_ok_inv replanned
        simp only [uncurry_apply_pair] at replanned
        have ⟨builtEq, pairEq⟩ := Prod.mk.inj (ok_inj replanned)
        have ⟨rowEq, flagsEq⟩ := Prod.mk.inj pairEq
        rw [builtEq, rowEq, flagsEq] at second
        rw [again] at hplan
        obtain ⟨limit, window, mssEq, _, cap, _, quiet⟩ :=
          plan_row_retry_facts mem eff eff2 row1 row3 s.key s.built b5_built hplan
        rcases (TcpLayerTopTimersEmitRow.plan_row_result _ _ _ _ row3 row4 s.key b5_built
          built4 eff2 flags second).2 with zero | ⟨one, _⟩ | retry
        · obtain ⟨quiet3, owes3, unreset3⟩ := quiet hq howes1 unreset
          exact plan_row_zero_quiet mem eff eff2 row3 row4 s.key b5_built
            built4 flags heff2_ge quiet3 owes3 unreset3 zero second
        · exact (noFrame one).elim
        · rw [retry] at second
          obtain ⟨limit', window', _, _, cap', reduced, _⟩ :=
            plan_row_retry_facts mem eff eff2 row3 row4 s.key b5_built built4 second
          -- The second planner cannot lower cwnd below the same restart window.
          rw [mssEq, window] at window'
          have limitEq := ok_inj window'
          rw [limitEq] at cap
          exact False.elim (by omega)
      · rw [ite_eq_right again] at replanned
        have ⟨builtEq, pairEq⟩ := Prod.mk.inj (ok_inj replanned)
        have ⟨rowEq, flagsEq⟩ := Prod.mk.inj pairEq
        rw [builtEq, rowEq, flagsEq] at hplan
        rcases (TcpLayerTopTimersEmitRow.plan_row_result _ _ _ _ row1 row4 s.key s.built
          built4 eff2 flags hplan).2 with zero | ⟨one, _⟩ | retry
        · exact plan_row_zero_quiet mem eff eff2 row1 row4 s.key s.built
            built4 flags heff2_ge hq howes1 unreset zero hplan
        · exact (noFrame one).elim
        · exact (again (flagsEq.trans retry)).elim

end QuietHost
end TcpLayerTopTimersQuiet
