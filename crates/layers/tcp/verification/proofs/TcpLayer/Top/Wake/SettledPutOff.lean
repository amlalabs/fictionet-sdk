import TcpLayer.Lemmas.NoHangs.ChosenClock
import TcpLayer.Lemmas.NoHangs.Unsent.PrepareRowQuiet
import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Lemmas.Timers.Settled.Chosen
import TcpLayer.Top.Calls.PreparedSteps
import TcpLayer.Top.Join.DeferredRow
import TcpLayer.Top.Wake.SettledRows

/-! # A segment that is put off leaves its connection settled

And once every connection is settled, the put-off starts no timer. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpProtoSpec.HostForm
open TcpLayerSettled TcpLayerStepClock TcpLayerTopInv TcpLayerTopJoin TcpLayerTopTimersRowEmit
open TcpLayerTopRowsInvPlusPrepare (deferredSteps deferredRowSteps deferredSteps_row)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s chosen next : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {now at_ : U64} {places : Usize} {passed : Nat} {hd : fictionet_core.layer.Header Rd}

local notation "iR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "iM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

/-- The time of a call on a host of the relation comes before the last one of the clock. -/
theorem SettledUpTo.below (held : SettledUpTo mem now at_ places passed s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) : at_.val < seq.FAR.val :=
  have ⟨_, _, inv, _⟩ := rel
  held.time ▸ effNow_lt_far s now inv.toRel.clock_inv.clock_lt_far

theorem SettledUpTo.prepare (held : SettledUpTo mem now at_ places passed s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {answer : Option (fictionet_core.layer.Header Rd)}
    (offered : (tcpTakes mem).LayerInst.prepare s now = ok (answer, next)) :
    SettledUpTo mem now at_ places passed next := by
  obtain rfl := held.time
  have steps := settled_steps (mem := mem) (held.below rel)
  have ⟨rows, time⟩ := steps.prepare (laws := laws) (.of_rows (fun _ => steps.refl) rfl) offered
  exact held.of_rows time rows

/-- With nothing left to send, every connection is settled. -/
theorem SettledUpTo.idle (held : SettledUpTo mem now at_ places passed s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (offered : (tcpTakes mem).LayerInst.prepare s now = ok (none, next)) (all : Nat) :
    SettledUpTo mem now at_ places all next := by
  have after := held.prepare rel offered
  have below := held.below rel
  obtain ⟨_, ⟨_, _, inv', _⟩, -⟩ := rel.prepare_steps offered
  obtain ⟨_, _, inv, _⟩ := rel
  refine { after with rows := fun i row slot _ => ?_ }
  by_cases clear : Unmarked row
  swap
  · exact after.rows i row slot (absurd · clear)
  obtain ⟨owes, wake, -⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet mem now inv.toRel offered i row slot fun put => put.2 clear
  rw [Nat.max_comm, ← effNow_val, held.time] at wake
  rcases owes with owes | ⟨-, closed, -⟩
  · exact .inl ⟨⟨owes, clear, wake below⟩, (wake below).trans_le (wake_le inv'.toRel slot).1⟩
  · exact settled_of_closed inv'.toRel slot below closed

/-- What `prepare` chose: an owed reset, or a segment of a connection. -/
private inductive Chose (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (now : U64)
    (hd : fictionet_core.layer.Header Rd) (chosen : Tcp M Bf Rn Rw Ow) : Prop
  | reset (selected : chosen.prepared = .Reset)
  | row {i row l h} (rel : TcpTopRel mem laws config key cookieKey deviceMtu chosen l h)
      (chose : ChosenRow mem chosen i hd row) (run : LastRun mem chosen row) (time : effNow chosen now = chosen.clock)
      (quiet : Unmarked row → chosen.clock.val < row.incarnation.timers.retransmit.val)

private theorem TcpRel.chose (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (offered : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen)) :
    Chose mem laws config key cookieKey deviceMtu now hd chosen := by
  obtain ⟨_, _, inv, _⟩ := rel
  obtain ⟨_, _, _, again, after⟩ := tcp_prepare_keeps now inv
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (again.symm.trans offered)
  obtain ⟨-, reset | ⟨i, row, selected, slot, -⟩⟩ :=
    TcpLayerTopTimersBurstHost.prepare_some_spec now hd inv.toRel offered
  · exact .reset reset
  obtain ⟨_, there, _, _, _, _, time, _, _, _, _, _, _, _, runs⟩ :=
    prepare_row_origin_spec now hd i inv.toRel offered selected after.toRel
  obtain rfl := SlotSome.unique there slot
  obtain ⟨_, read, quiet⟩ := TcpLayerNoHangs.prepare_row_quiet now inv.toRel offered selected
  have ⟨_, _, _, same⟩ := slot
  obtain rfl := Option.some.inj (Library.ok_inj (same.symm.trans read))
  exact .row after.toRel (.of_prepare now hd i inv.toRel offered selected after.toRel _ slot)
    (runs.last_run.imp fun _ last => ⟨_, last⟩) time fun clear => quiet.resolve_left (absurd clear)

/-- **A segment that is put off leaves its connection settled.** -/
theorem SettledUpTo.put_off (held : SettledUpTo mem now at_ places passed s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (offered : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen))
    (put : (tcpTakes mem).LayerInst.deferred chosen now = ok next) : SettledUpTo mem now at_ places passed next := by
  have after := held.prepare rel offered
  have rows := RowsRel.of_deferred laws put
  refine ⟨UScalar.eq_of_val_eq ?_, rows.count.trans after.count, fun i row slot first => ?_⟩
  · rw [← after.time, effNow_val, effNow_val, TcpLayerNoHangs.deferred_clock mem put, ← Nat.max_assoc, Nat.max_self]
  obtain ⟨old, prior, rfl | ⟨selected, armed, arm, rfl⟩⟩ := rows.back i row slot
  · exact after.rows i _ prior first
  cases rel.chose offered with
  | reset reset => cases reset.symm.trans selected
  | row rel' chose run time quiet =>
    obtain rfl := Prepared.Row.inj (chose.selected.symm.trans selected)
    obtain rfl := SlotSome.unique chose.slot prior
    have below := held.below rel
    obtain rfl := after.time.symm.trans time
    have retransmit := (em (Unmarked _)).elim quiet fun marked => (after.rows _ _ prior (absurd · marked)).retransmit
    rw [TcpEffect.arm_deferred_first_eq, time] at arm
    cases Library.ok_inj arm
    refine .inr (.deferred below ?_)
    split
    · next starts =>
      have live := (TcpEffect.firstUntimed_iff.mp (Bool.and_eq_true_iff.mp starts).1).2.1
      exact .armed below retransmit (fun _ => Nat.lt_of_lt_of_le (by decide) chose.ready.rto_ge) live
        fun unsent => absurd ((TcpEffect.synUnsent_true _).mp unsent) chose.ready.syn_seated
    · next none_ => exact chose.stands rel' run (Bool.eq_false_iff.mpr none_) retransmit

/-- **With every connection settled, a put-off starts no timer.** -/
theorem SettledUpTo.starts_none (held : SettledUpTo mem now at_ places places.val s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (offered : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, chosen)) :
    ∀ nm x t seq syn, .host (.conn nm x) ∈ deferredSteps mem chosen now → x.ev ≠ .entry (.lowerDeferred t seq syn) := by
  intro nm x t seq syn logged
  have after := held.prepare rel offered
  cases rel.chose offered with
  | reset reset =>
    unfold deferredSteps at logged
    rw [reset] at logged
    dsimp only at logged
    split at logged <;> simp at logged
  | row rel' chose run time =>
    have ⟨_, _, _, read⟩ := chose.slot
    obtain rfl := after.time.symm.trans time
    rw [deferredSteps_row chose.selected read, deferredRowSteps,
      chose.starts_none rel' run (after.all chose.slot)] at logged
    simp at logged

end TcpTop
