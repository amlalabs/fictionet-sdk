import TcpLayer.Lemmas.NoHangs.Deferred.PlanRowColdOwes
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.Settled.Mark
import TcpLayer.Lemmas.Timers.Settled.PutOff
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ResolutionPrepare

/-! # The connections of a host that start no timer when a segment is put off

`run_timers` goes over the connections. At its time `at_`, those it passed are settled, and so is each whose segment
waits for the layer below to take it (`SettledUpTo`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerSettled TcpLayerStepClock TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {h : List LayerEv}
  {now at_ : U64} {places : Usize} {passed : Nat} {i : Usize} {row : conn.Conn Bf Rn}

local notation "iR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "iM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

variable (mem) in
/-- `Settled`, for the storage of the host. -/
abbrev SettledIn (at_ : U64) (row : conn.Conn Bf Rn) : Prop := Settled iR iM eR eM at_ row

variable (mem) in
/-- A call at `now` runs at the time `at_` on the host. Of its `places` connections the first `passed` are settled then,
and so is each that has the mark of a put-off. -/
structure SettledUpTo (now at_ : U64) (places : Usize) (passed : Nat)
    (s : Tcp M Bf Rn Rw Ow) : Prop where
  time : effNow s now = at_
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok places
  rows : ∀ i row, SlotSome mem s i row → (Unmarked row → i.val < passed) → SettledIn mem at_ row

variable (mem) in
/-- A step that puts nothing off keeps a settled connection settled, and sets no mark. -/
def KeepsSettled (at_ : U64) (old row : conn.Conn Bf Rn) : Prop :=
  (Unmarked old → Unmarked row) ∧ (SettledIn mem at_ old → SettledIn mem at_ row)

theorem SettledUpTo.of_rows (held : SettledUpTo mem now at_ places passed s) (time : effNow next now = at_)
    (rows : RowsRel mem (fun _ => KeepsSettled mem at_) s next) : SettledUpTo mem now at_ places passed next where
  time
  count := rows.count.trans held.count
  rows i row slot first :=
    have ⟨old, prior, clear, keeps⟩ := rows.back i row slot
    keeps (held.rows i old prior (first ∘ clear))

theorem SettledUpTo.all (held : SettledUpTo mem now at_ places places.val s) (slot : SlotSome mem s i row) :
    SettledIn mem at_ row :=
  held.rows i row slot fun _ =>
    have ⟨_, counted, inside, _⟩ := slot
    Library.ok_inj (counted.symm.trans held.count) ▸ inside

/-- With every connection settled, a step need not keep them unmarked. -/
theorem SettledUpTo.of_settled (held : SettledUpTo mem now at_ places places.val s) (time : effNow next now = at_)
    (rows : RowsRel mem (fun _ old row => SettledIn mem at_ old → SettledIn mem at_ row) s next) :
    SettledUpTo mem now at_ places places.val next :=
  ⟨time, rows.count.trans held.count, fun i row slot _ =>
    have ⟨_, prior, keeps⟩ := rows.back i row slot
    keeps (held.all prior)⟩

/-- Each write of `prepare` keeps a settled connection settled. -/
theorem settled_steps (below : at_.val < seq.FAR.val) : PrepareSteps mem at_ (KeepsSettled mem at_) where
  refl _ _ := ⟨id, id⟩
  trans first second := ⟨second.1 ∘ first.1, second.2 ∘ first.2⟩
  walked marks row :=
    ⟨fun clear => (TcpLayerTopTimersDeferred.walkRow_of_clear marks row clear).symm ▸ clear, .walked marks⟩
  ticked _ _ run := ⟨.of_tick run, .of_tick below run⟩
  planned owes run :=
    ⟨(TcpLayerNoHangs.plan_row_cold_owes _ _ _ _ _ _ _ _ _ _ _ run).1.trans, .of_plan_row below run owes⟩
  reset row owes same := by
    refine ⟨id, fun settled => ?_⟩
    by_cases closed : row.incarnation.state = .Closed
    · exact .inr (.of_dead (by simp [TcpEffect.liveState, closed]) settled.retransmit)
    · rw [same closed]
      exact settled.imp (fun ⟨rests, later⟩ => ⟨⟨rests.owes, rests.unmarked, rests.wake⟩, later⟩) (TimerStep.keeps {})

/-- No timer of a connection runs out before it wakes. -/
theorem wake_le (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (slot : SlotSome mem s i row) :
    row.incarnation.timers.wake.val ≤ row.incarnation.timers.retransmit.val ∧
      row.incarnation.timers.wake.val ≤ row.incarnation.timers.persist.val := by
  have wake := (TcpLayerTopTimersQuiet.quietRowWf_of_rel rel slot).wake_eq
  omega

theorem settled_of_closed (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (slot : SlotSome mem s i row)
    (below : at_.val < seq.FAR.val) (closed : row.incarnation.state = .Closed) : SettledIn mem at_ row := by
  refine .inr (.of_dead (by simp [TcpEffect.liveState, closed]) (below.trans_le ?_))
  rw [← (TcpLayerTopTimersQuiet.quietRowWf_of_rel rel slot).burst.closed_wake closed]
  exact (wake_le rel slot).1

/-- Once the layer below may take segments again, no connection has a mark. -/
theorem SettledUpTo.of_unmarked (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (free : s.deferred_mask = 0#u8) (time : effNow s now = at_)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok places) :
    SettledUpTo mem now at_ places 0 s where
  time
  count
  rows i row slot first := by
    have marked : ¬ Unmarked row := fun clear => absurd (first clear) (Nat.not_lt_zero _)
    refine settled_of_closed rel slot (time ▸ effNow_lt_far s now rel.clock_inv.clock_lt_far) ?_
    by_contra live
    refine rel.host_queue.deferred_rows_sync ⟨i, row, slot, live, marked⟩ (UScalar.eq_of_val_eq ?_)
    rw [free, UScalar.val_and]
    exact Nat.zero_and _

/-- A place where nothing waits to go first is passed. -/
theorem SettledUpTo.over {place : Usize} {clock : U64} (held : SettledUpTo mem now at_ places place.val s)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (reached : at_.val ≤ clock.val)
    (none_ : Tcp.first_waits mem s place clock = ok false) : SettledUpTo mem now at_ places (place.val + 1) s := by
  refine { held with rows := fun i row slot first => ?_ }
  by_cases before : Unmarked row → i.val < place.val
  · exact held.rows i row slot before
  obtain ⟨clear, here⟩ := Classical.not_imp.mp before
  obtain rfl : i = place := UScalar.eq_of_val_eq (by have := first clear; omega)
  have ⟨_, _, _, read⟩ := slot
  unfold Tcp.first_waits at none_
  rw [read, bind_ok] at none_
  dsimp only at none_
  split at none_
  · cases Library.ok_inj none_
  next later =>
  have wake : at_.val < row.incarnation.timers.wake.val := reached.trans_lt (Nat.lt_of_not_le later)
  have ⟨retransmit, persist⟩ := wake_le rel slot
  have wf := TcpLayerTopTimersQuiet.quietRowWf_of_rel rel slot
  split at none_
  · rw [TcpEffect.first_waits_eq] at none_
    refine .inr ⟨wake.trans_le retransmit, fun live => ?_, .inl ⟨Library.ok_inj none_, fun unsent => ?_, fun _ _ _ _ _ =>
      wake.trans_le persist⟩⟩
    · have four : HasFourTuple row.incarnation.state := by
        cases state : row.incarnation.state <;> simp_all [HasFourTuple, TcpEffect.liveState]
      have ⟨_, _, _, _, _, _, _, _, _, rto, _⟩ := wf.burst.ft four
      exact Nat.lt_of_lt_of_le (by decide) rto
    · exact wf.syn_una ((TcpEffect.synUnsent_true row).mp unsent).2.1
  · next owes => exact .inl ⟨⟨by simpa using owes, clear, wake⟩, wake.trans_le retransmit⟩

end TcpTop
