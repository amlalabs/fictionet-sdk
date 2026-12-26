import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sent
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Scoreboard

/-! # The native run of `unsent_chosen` on a chosen row

`Tcp::unsent_chosen` with `Prepared::Row at_` and the clock already at the
call's time: the chosen row is read, `Conn::sent` and the refusal after it
are run on it, it is written back, the turn moves past it (back to 0 past the
last row) and nothing stays chosen. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

variable {M Bf Rn Rw Ow : Type}

/-- `unsent_chosen` clears the chosen row's resolution waiter before
recording its segment and the refusal. -/
theorem unsent_chosen_row (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow}
    {now : U64} {at_ : Usize} {x after : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {cnt next : Usize}
    (selected : s.prepared = .Row at_)
    (clockAt : Machines.callTime now ≤ s.clock.val)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some x, back))
    (rowNow : x.now = s.clock)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { x with incarnation := { x.incarnation with wait_v6 := 0#u128 } } s.built s.clock = ok after)
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      (back (some (TcpLayerTopTimersBurst.unsentAfterSent
        (TcpLayerTopTimersBurst.planOccupies s.built.plan) after))) = ok cnt)
    (hnext : at_ + 1#usize = ok next) :
    Tcp.unsent_chosen mem s now = ok { s with
      rows := back (some (TcpLayerTopTimersBurst.unsentAfterSent
        (TcpLayerTopTimersBurst.planOccupies s.built.plan) after)),
      turn := if next < cnt then next else 0#usize, prepared := .Nothing } := by
  simp only [TcpEffect.Tcp.unsent_chosen_eq]
  rw [TcpLayerStepClock.step_clock_of_le mem s now clockAt, bind_ok]
  simp only [uncurry_apply_pair]
  change (match s.prepared with | _ => _) = _
  rw [selected]
  simp only [hmut, bind_ok, uncurry_apply_pair]
  have unchangedClock : (if s.clock > x.now then ok s.clock else ok x.now) = ok x.now := by
    rw [rowNow]
    simp only [lt_irrefl, ↓reduceIte]
  rw [unchangedClock, bind_ok, hsent]
  simp only [TcpLayerTopTimersBurst.refused_after_sent_eq, hnext, bind_ok]
  rw [hcount, bind_ok]
  split <;> rfl

/-- The send commit preserves the local IPv6 soft error and the report
slot marked by the terminal refusal. -/
theorem sent_ok_resolution_failed (mem : memory.Memory M Bf Rn Rw Ow)
    {row after : conn.Conn Bf Rn} {built : output.Built} {now : U64}
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built now = ok after)
    (reports : after.reports = row.reports) (setting : after.settings.reports = row.settings.reports) :
    output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.failedResolutionRow row) built now =
        ok (TcpEffect.failedResolutionRow after) := by
  let fields : TcpLayerSentFrame.SendFields := {
    waitToken := some 0#u64
    softError := some fictionet_interface_datagrams.IcmpMessage.ADDRESS_UNREACHABLE6
    reports := some (TcpEffect.failedResolutionRow row).reports
    markChanged := true }
  have same : (TcpEffect.failedResolutionRow row).reports = (TcpEffect.failedResolutionRow after).reports := by
    simp only [TcpEffect.failedResolutionRow, reports, setting]
  have changed := TcpLayerSentFrame.ok_of_sim
    (TcpLayerSentFrame.sent_fields mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst fields row built now) sent
  change output.Conn.sent _ _ _ _ (TcpEffect.failedResolutionRow row) built now = ok
    { TcpEffect.failedResolutionRow after with reports := (TcpEffect.failedResolutionRow row).reports }
    at changed
  rw [same] at changed
  exact changed

/-- The terminal refused SEND writes back the ordinary refused segment
with its waiter cleared and its local soft error and report marked. -/
theorem unsent_unreachable_row (mem : memory.Memory M Bf Rn Rw Ow)
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : Tcp M Bf Rn Rw Ow} {now : U64} {at_ cnt next : Usize} {row after : conn.Conn Bf Rn}
    (selected : s.prepared = .Row at_)
    (clockAt : Machines.callTime now ≤ s.clock.val)
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ =
      ok (some row))
    (rowNow : row.now = s.clock)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok cnt)
    (increment : at_ + 1#usize = ok next)
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built s.clock = ok after)
    (reports : after.reports = row.reports) (setting : after.settings.reports = row.settings.reports) :
    let final := TcpEffect.failedResolutionRow
      (TcpLayerTopTimersBurst.unsentAfterSent (TcpLayerTopTimersBurst.planOccupies s.built.plan) after)
    ∃ out,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now
        .AddressUnreachable6 = ok out ∧
      out = { s with
        rows := out.rows
        reports_owed := s.reports_owed || (TcpEffect.failedResolutionRow row).reports.pending
        turn := if next < cnt then next else 0#usize
        prepared := .Nothing } ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count out.rows = ok cnt ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row out.rows j =
        if j = at_ then ok (some final)
        else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  intro final
  obtain ⟨old, back, read, edit⟩ := rows.1 s.rows at_
  have same := Library.ok_inj (read.symm.trans rowAt)
  subst old
  let marked := TcpEffect.failedResolutionRow row
  let middle : Tcp M Bf Rn Rw Ow := { s with
    rows := back (some marked)
    reports_owed := s.reports_owed || marked.reports.pending }
  obtain ⟨midCount, midRows⟩ := rows.2.1 s.rows at_ row back edit marked
  obtain ⟨someMarked, put, readMarked, editMarked⟩ := rows.1 middle.rows at_
  rw [show middle.rows = back (some marked) from rfl, midRows, ite_eq_left rfl] at readMarked
  have hasMarked := Library.ok_inj readMarked
  subst someMarked
  have putRefl := rows.2.1 middle.rows at_ marked put editMarked final
  have nativeSent := sent_ok_resolution_failed mem sent reports setting
  have sameRow : TcpLayerTopTimersBurst.unsentAfterSent (TcpLayerTopTimersBurst.planOccupies s.built.plan)
      (TcpEffect.failedResolutionRow after) = final := rfl
  have afterCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      (put (some (TcpLayerTopTimersBurst.unsentAfterSent
        (TcpLayerTopTimersBurst.planOccupies middle.built.plan) (TcpEffect.failedResolutionRow after)))) =
        ok cnt := by
    rw [show middle.built = s.built from rfl, sameRow, putRefl.1, midCount, count]
  have run := unsent_chosen_row mem (s := middle) (now := now) selected clockAt editMarked
    rowNow nativeSent afterCount increment
  rw [show middle.built = s.built from rfl, sameRow] at run
  refine ⟨_, (TcpEffect.Tcp.layer_unsent_unreachable_row mem s now selected edit).trans run, rfl,
    putRefl.1.trans (midCount.trans count), fun j => ?_⟩
  rw [putRefl.2]
  by_cases here : j = at_
  · simp [here]
  · simpa only [ite_eq_right here] using midRows j

#print axioms sent_ok_resolution_failed
#print axioms unsent_unreachable_row

end TcpLayerTopAssemblyDischarges
