import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.PullReport
import TcpLayer.Effect.Tcp.PullReportAt
import TcpLayer.Effect.Tcp.SetDeviceMtu
import TcpLayer.Effect.Tcp.TooLargeChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteResetFrame
import TcpLayer.Lemmas.Queue.TakeOwedRows
import TcpLayer.Lemmas.Timers.Burst.Host.SegmentLimitFrame
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Generation
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Top.Join.Learned
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Top.Join.ResolutionPrepare
import TcpLayer.Top.Join.RowsKeptResolution

/-! # What a poll asks of TCP keeps the generation of every row, and whether it is released

`RowsNumbered mem before after`: every place holds a row after the step exactly when it held one
before, in the same generation and released if it was. Each lemma is of a run that returned, on lawful
storage: it asks no invariant of the host, so the stack can use it for any host it holds. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}

/-- Every row has the generation it had, and is released if it was. -/
abbrev RowsNumbered (mem : memory.Memory M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  RowsRel mem fun _ old row => row.generation = old.generation ∧ row.orphaned = old.orphaned

theorem RowsKept.numbered (kept : RowsKept mem before after) : RowsNumbered mem before after :=
  kept.mono fun _ _ _ same => ⟨same.generation, same.orphaned⟩

theorem RowsNumbered.of_rows (same : after.rows = before.rows) : RowsNumbered mem before after :=
  (RowsKept.of_rows same).numbered

theorem RowsNumbered.refl (s : Tcp M Bf Rn Rw Ow) : RowsNumbered mem s s := .of_rows rfl

theorem RowsNumbered.trans {a b c : Tcp M Bf Rn Rw Ow} (first : RowsNumbered mem a b)
    (second : RowsNumbered mem b c) : RowsNumbered mem a c :=
  first.comp second fun _ _ _ _ early late => ⟨late.1.trans early.1, late.2.trans early.2⟩

theorem RowsNumbered.of_write (laws : TcpStorageLaws mem) {at_ : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some old, back))
    (written : after.rows = back (some row)) (same : row.generation = old.generation ∧ row.orphaned = old.orphaned) :
    RowsNumbered mem before after :=
  RowsRel.of_write laws select written (fun _ _ => ⟨rfl, rfl⟩) same

theorem RowsNumbered.of_step_clock {asked now : U64} (run : Tcp.step_clock mem before asked = ok (now, after)) :
    RowsNumbered mem before after :=
  ((RowsKept.refl before).of_step_clock run).numbered

theorem RowsNumbered.of_arrive (laws : TcpStorageLaws mem) {now : U64} {b answer}
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) : RowsNumbered mem before after :=
  ((RowsKept.refl before).of_arrive (laws := laws) run).numbered

theorem RowsNumbered.of_prepare (laws : TcpStorageLaws mem) {now : U64} {header}
    (run : (tcpTakes mem).LayerInst.prepare before now = ok (header, after)) : RowsNumbered mem before after :=
  ((RowsKept.refl before).of_prepare (laws := laws) run).numbered

theorem RowsNumbered.of_unblocked (laws : TcpStorageLaws mem)
    (run : (tcpTakes mem).LayerInst.unblocked before = ok after) : RowsNumbered mem before after := by
  have whole := run
  rw [TcpLayerTopTimersDeferred.unblocked_spec] at run
  split at run
  · rw [TcpEffect.Tcp.clear_deferred_eq] at run
    simp only [lift, bind_ok] at run
    split at run
    · obtain ⟨count, counted, _⟩ := Library.bind_ok_inv run
      exact ((RowsKept.refl before).of_unblocked laws counted whole).numbered
    · obtain rfl := Library.ok_inj run
      exact .of_rows rfl
  · obtain rfl := Library.ok_inj run
    exact .refl _

theorem RowsNumbered.of_failed (laws : TcpStorageLaws mem) {now token : U64}
    (run : (tcpTakes mem).LayerInst.failed_v6 before now token = ok after) : RowsNumbered mem before after := by
  by_cases zero : token = 0#u64
  · subst zero
    obtain rfl := Library.ok_inj ((TcpEffect.failed_v6_zero mem before now).symm.trans run)
    exact .refl _
  · obtain ⟨_, counted⟩ := TcpEffect.failed_v6_count mem (now := now) zero run
    exact (RowsRel.of_failed laws counted run).mono fun _ _ _ same => ⟨same.1.generation, same.1.orphaned⟩

theorem RowsNumbered.of_pull (laws : TcpStorageLaws mem) {now : U64} {up}
    (run : (tcpTakes mem).pull before now = ok (up, after)) : RowsNumbered mem before after := by
  have spec := TcpLayerTopClosePull.takes_pull_spec mem before now
  change (tcpTakes mem).pull before now = _ at spec
  cases owed : before.reports_owed with
  | false =>
    rw [run, owed] at spec
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj spec
    exact .refl _
  | true =>
    have counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n := by
      rw [run, ite_eq_left owed, TcpEffect.Tcp.pull_report_eq] at spec
      obtain ⟨count, counted, _⟩ := Library.bind_ok_inv spec.symm
      refine ⟨count, ?_⟩
      split at counted <;> exact counted
    obtain ⟨_, counted⟩ := counted
    exact ((RowsKept.refl before).of_pull laws counted run).numbered

/-! ## The segment chosen last: sent, put off or refused -/

theorem RowsNumbered.of_unsent_chosen (laws : TcpStorageLaws mem) {now : U64}
    (run : Tcp.unsent_chosen mem before now = ok after) : RowsNumbered mem before after := by
  rw [TcpEffect.Tcp.unsent_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  refine (RowsNumbered.of_step_clock clock).trans ?_
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact .refl _
  · obtain ⟨⟨_, _⟩, taken, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    have rows := TcpLayerTopTimersBurst.take_owed_rows mem _ taken
    exact .of_rows rows
  · obtain ⟨⟨slot, back⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨table, write, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have rows : after.rows = table := by split at run <;> (obtain rfl := Library.ok_inj run; rfl)
    cases slot with
    | none =>
      obtain rfl := Library.ok_inj write
      exact (RowsKept.of_vacant laws select rows).numbered
    | some row =>
      obtain ⟨_, _, write⟩ := Library.bind_ok_inv write
      obtain ⟨_, sent, write⟩ := Library.bind_ok_inv write
      obtain ⟨_, refused, write⟩ := Library.bind_ok_inv write
      obtain rfl := Library.ok_inj write
      rw [TcpLayerTopTimersBurst.refused_after_sent_eq] at refused
      obtain rfl := Library.ok_inj refused
      have same := TcpLayerSentFrame.sent_keeps_number sent
      refine .of_write laws select rows ?_
      unfold TcpLayerTopTimersBurst.unsentAfterSent
      exact same

theorem RowsNumbered.of_emit (laws : TcpStorageLaws mem) {now : U64} {out out' : Slice U8}
    (run : (tcpTakes mem).LayerInst.emit before now out = ok (after, out')) : RowsNumbered mem before after := by
  change Tcp.write_chosen mem before now out = ok (after, out') at run
  rw [TcpEffect.Tcp.write_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  refine (RowsNumbered.of_step_clock clock).trans ?_
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    exact .refl _
  · obtain ⟨⟨_, _⟩, reset, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    obtain ⟨_, _, taken, shape⟩ := TcpEffect.write_reset_frame reset
    have rows := TcpLayerTopTimersBurst.take_owed_rows mem _ taken
    rcases shape with rfl | rfl <;> exact .of_rows rows
  · obtain ⟨⟨slot, back⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨table, _⟩, write, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have rows : after.rows = table := by split at run <;> (obtain ⟨rfl, _⟩ := Library.ok_pair_inj run; rfl)
    cases slot with
    | none =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
      exact (RowsKept.of_vacant laws select rows).numbered
    | some row =>
      obtain ⟨⟨_, _⟩, _, write⟩ := Library.bind_ok_inv write
      simp only [uncurry_apply_pair] at write
      split at write
      · obtain ⟨_, _, write⟩ := Library.bind_ok_inv write
        obtain ⟨_, sent, write⟩ := Library.bind_ok_inv write
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
        have same := TcpLayerSentFrame.sent_keeps_number sent
        exact .of_write laws select rows same
      · obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
        exact (RowsKept.of_same_back laws select rows).numbered

theorem RowsNumbered.of_deferred (laws : TcpStorageLaws mem) {now : U64}
    (run : (tcpTakes mem).LayerInst.deferred before now = ok after) : RowsNumbered mem before after := by
  change Tcp.deferred_chosen mem before now = ok after at run
  rw [TcpEffect.Tcp.deferred_chosen_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  refine (RowsNumbered.of_step_clock clock).trans ?_
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact .refl _
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      exact .of_rows rfl
    · obtain ⟨⟨_, _⟩, taken, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have rows := TcpLayerTopTimersBurst.take_owed_rows mem _ taken
      exact .of_rows rows
  · obtain ⟨⟨slot, back⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨table, _⟩, write, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have rows : after.rows = table := by split at run <;> (obtain rfl := Library.ok_inj run; rfl)
    cases slot with
    | none =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
      exact (RowsKept.of_vacant laws select rows).numbered
    | some row =>
      obtain ⟨_, armed, write⟩ := Library.bind_ok_inv write
      obtain ⟨_, _, write⟩ := Library.bind_ok_inv write
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
      obtain ⟨_, again, shape⟩ := TcpLayerTopTimersChosen.arm_deferred_first_fields _ _ _ _ row _ _
      obtain rfl := Library.ok_inj (again.symm.trans armed)
      refine .of_write laws select rows ?_
      rcases shape with rfl | ⟨_, _, _, _, rfl, _⟩ <;> exact ⟨rfl, rfl⟩

theorem RowsNumbered.of_unsent (laws : TcpStorageLaws mem) {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : (tcpTakes mem).LayerInst.unsent before now why = ok after) : RowsNumbered mem before after := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem before now why = _ at run
  rw [TcpEffect.Tcp.layer_unsent_eq] at run
  cases why with
  | Arguments | NoRoute | LocalNetwork => exact .of_unsent_chosen laws run
  | AddressUnreachable6 =>
    obtain ⟨⟨table, _, _⟩, marked, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    refine RowsNumbered.trans ?_ (.of_unsent_chosen laws run)
    split at marked
    · obtain ⟨rfl, _⟩ := Library.ok_pair_inj marked
      exact .of_rows rfl
    · obtain ⟨rfl, _⟩ := Library.ok_pair_inj marked
      exact .of_rows rfl
    · obtain ⟨⟨slot, back⟩, select, marked⟩ := Library.bind_ok_inv marked
      simp only [uncurry_apply_pair] at marked
      obtain ⟨⟨_, _⟩, write, marked⟩ := Library.bind_ok_inv marked
      simp only [uncurry_apply_pair] at marked
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj marked
      cases slot with
      | none =>
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
        exact (RowsKept.of_vacant laws select rfl).numbered
      | some row =>
        obtain ⟨_, failed, write⟩ := Library.bind_ok_inv write
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj write
        rw [TcpEffect.conn_resolution_failed_v6_eq] at failed
        obtain rfl := Library.ok_inj failed
        exact .of_write laws select rfl ⟨rfl, rfl⟩
  | TooLarge limit =>
    dsimp only at run
    rw [TcpEffect.Tcp.too_large_chosen_eq] at run
    split at run
    · exact .of_unsent_chosen laws run
    · exact .of_unsent_chosen laws run
    · obtain ⟨⟨slot, back⟩, select, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases slot with
      | none => exact ((RowsKept.of_vacant laws select rfl).numbered).trans (.of_unsent_chosen laws run)
      | some row =>
        obtain ⟨limited, cut, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, _, _, shaped, _⟩ := TcpLayerTopTimersBurst.segment_limit_written cut
        have same : limited.generation = row.generation ∧ limited.orphaned = row.orphaned := by
          rw [shaped]; exact ⟨rfl, rfl⟩
        split at run
        · obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
          obtain rfl := Library.ok_inj run
          exact (RowsNumbered.of_write laws select rfl same).trans (.of_step_clock clock)
        · exact (RowsNumbered.of_write laws select rfl same).trans (.of_unsent_chosen laws run)

theorem RowsNumbered.of_waiting (laws : TcpStorageLaws mem) {token : U64}
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 before token = ok after) : RowsNumbered mem before after := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem before token = _ at run
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at run
  split at run
  · obtain rfl := Library.ok_inj run
    exact .refl _
  · obtain rfl := Library.ok_inj run
    exact .refl _
  · obtain ⟨⟨slot, back⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases slot with
    | none =>
      obtain rfl := Library.ok_inj run
      exact (RowsKept.of_vacant laws select rfl).numbered
    | some row =>
      obtain rfl := Library.ok_inj run
      exact .of_write laws select rfl ⟨rfl, rfl⟩

theorem RowsNumbered.of_learned {lesson} (run : (tcpLearns mem).learned before = ok (lesson, after)) :
    RowsNumbered mem before after := by
  rw [learned_eq] at run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  exact .of_rows rfl

theorem RowsNumbered.of_device_mtu {mtu : U32} (run : Tcp.set_device_mtu mem before mtu = ok after) :
    RowsNumbered mem before after := by
  rw [TcpEffect.Tcp.set_device_mtu_eq] at run
  obtain rfl := Library.ok_inj run
  exact .of_rows rfl

end TcpLayerTopJoin
