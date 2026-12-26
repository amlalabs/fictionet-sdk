import CoreProofs.Lemmas.Loop.For
import CoreProofs.Lemmas.RowsAgree
import FictionetStack
import StackProofs.Top.Glue.PollCachedGuardsCore
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Effect.Tcp.EarliestNearMaxLoop
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Top.Wake.RowSound

/-! # A TCP host whose deadline is never

`tcp_wake_max_iff` reads the native deadline: it is the no-deadline value exactly
when the host owes no reset and every row rests (`TcpHostRest`). The row facts
are what the poll carries while the socket set holds no TCP socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp TcpLayerHostWalks Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type}

/-- The row has no timer running and nothing to send. `deferred` says whether the
host's mark for deferred rows is set, when the row's own mark counts. -/
structure TcpRowRest (mem : memory.Memory TM B G C O) (deferred : Bool) (row : conn.Conn B G) : Prop where
  wake : row.incarnation.timers.wake = seq.FAR
  mark : deferred = true → (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8
  owes : row.owes = true → row.reset = .None ∧
    output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Nothing

/-- The row holds no work the clock's ceiling still has to settle. -/
def TcpRowSettled (row : conn.Conn B G) : Prop :=
  row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen ∨
    (row.incarnation.state ≠ .TimeWait ∧ ¬ row.incarnation.send.una < row.incarnation.send.max ∧
      ¬ row.send_buffer.len > 0#usize ∧ row.incarnation.send.fin = .None ∧ row.incarnation.idle = .Off)

/-- The host's mark for deferred rows. -/
def tcpRowsDeferred (host : Tcp TM B G C O) : Bool := (host.deferred_mask &&& DEFERRED_ROWS) != 0#u8

/-- The clock is in the upper half of its range. -/
def TcpClockHigh (host : Tcp TM B G C O) : Prop := seq.FAR.val / 2 ≤ host.clock.val

/-- Nothing for the TCP host to do until a call or an arrival. -/
structure TcpHostRest (mem : memory.Memory TM B G C O) (host : Tcp TM B G C O) : Prop where
  owed : host.owed_len = 0#usize
  rows : ∀ count (i : Usize) row,
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count → i < count →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
    TcpRowRest mem (tcpRowsDeferred host) row ∧ (TcpClockHigh host → TcpRowSettled row)

/-- Host facts every reached TCP state has: the clock is below its sentinel, the
ring of owed resets has a place, every row is sound, and a half-open one with
an unacknowledged SYN,ACK has a timer in the clock's lower half. -/
structure TcpHostSound (mem : memory.Memory TM B G C O) (host : Tcp TM B G C O) : Prop where
  counted : ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count
  clock : host.clock.val < seq.FAR.val
  ring : ∃ s, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref host.owed = ok s ∧ 0 < s.length
  row : ∀ (i : Usize) row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
    TcpTop.RowSound row
  armed : ∀ count (i : Usize) row,
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count → i < count →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows i = ok (some row) →
    row.incarnation.state = .SynReceived → row.incarnation.send.una < row.incarnation.send.max →
    row.incarnation.timers.wake = seq.FAR → TcpClockHigh host

section Walks

variable (mem : memory.Memory TM B G C O)
local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem le_far (x : U64) : x.val ≤ seq.FAR.val := by
  have := seq.FAR_val
  scalar_tac

private theorem far_pos : 2 < seq.FAR.val := by rw [seq.FAR_val]; decide

private theorem far_pred : ∃ far1, seq.FAR - 1#u64 = ok far1 ∧ far1.val = seq.FAR.val - 1 := by
  obtain ⟨far1, run, value⟩ := Library.ok_of_spec
    (U64.sub_spec (x := seq.FAR) (y := 1#u64) (by rw [seq.FAR_val]; decide))
  exact ⟨far1, run, by have : (1#u64 : U64).val = 1 := rfl; omega⟩

private theorem far_half : ∃ half, seq.FAR / 2#u64 = ok half ∧ half.val = seq.FAR.val / 2 := by
  obtain ⟨half, run, value⟩ := Library.ok_of_spec
    (U64.div_spec (x := seq.FAR) (y := 2#u64) (by decide))
  exact ⟨half, run, by simpa using value⟩

private theorem ok_ne_far {x : U64} (lt : x.val < seq.FAR.val) : ¬ (ok x : Result U64) = ok seq.FAR := by
  intro h
  have := congrArg UScalar.val (Library.ok_inj h)
  omega

private theorem zero_ne_far : ¬ (ok 0#u64 : Result U64) = ok seq.FAR :=
  ok_ne_far (by have := far_pos; have : (0#u64 : U64).val = 0 := rfl; omega)

/-- A fact of every row from `index` on is the fact of that row and of the rows after it. -/
private theorem range_step {rows : C} {count index next : Usize} {o : Option (conn.Conn B G)}
    (P : conn.Conn B G → Prop) (inRange : index < count) (read : (rowOps).row rows index = ok o)
    (nextVal : next.val = index.val + 1) :
    (∀ (i : Usize) row, index ≤ i → i < count → (rowOps).row rows i = ok (some row) → P row) ↔
      (∀ row, o = some row → P row) ∧
        ∀ (i : Usize) row, next ≤ i → i < count → (rowOps).row rows i = ok (some row) → P row := by
  constructor
  · intro all
    refine ⟨fun row eq => all index row (le_refl _) inRange (by rw [read, eq]), fun i row le => all i row ?_⟩
    change index.val ≤ i.val
    have : next.val ≤ i.val := le
    omega
  · rintro ⟨here, rest⟩ i row le lt readRow
    by_cases eq : i = index
    · subst eq
      exact here row (Library.ok_inj (read.symm.trans readRow))
    · refine rest i row ?_ lt readRow
      change next.val ≤ i.val
      have : index.val ≤ i.val := le
      have : i.val ≠ index.val := fun h => eq (UScalar.eq_of_val_eq h)
      omega

private theorem range_past {rows : C} {count index : Usize} (P : conn.Conn B G → Prop)
    (past : ¬ index < count) :
    ∀ (i : Usize) row, index ≤ i → i < count → (rowOps).row rows i = ok (some row) → P row := by
  intro i _ le lt
  exact (past (lt_of_le_of_lt le lt)).elim

/-- The native test of one row at the clock's ceiling. -/
private def ceilingTest (row : conn.Conn B G) (go : Result U64) : Result U64 := do
  let (st, b) ←
    match row.incarnation.state with
    | conn.State.Closed => ok (conn.State.Closed, false)
    | conn.State.Listen => ok (conn.State.Listen, false)
    | conn.State.SynSent => ok (conn.State.SynSent, false)
    | conn.State.SynReceived => ok (conn.State.SynReceived, false)
    | conn.State.Established => ok (conn.State.Established, false)
    | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
    | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
    | conn.State.CloseWait => ok (conn.State.CloseWait, false)
    | conn.State.Closing => ok (conn.State.Closing, false)
    | conn.State.LastAck => ok (conn.State.LastAck, false)
    | conn.State.TimeWait => ok (conn.State.TimeWait, true)
  let (f, b1) ←
    match row.incarnation.send.fin with
    | conn.Fin.None => ok (conn.Fin.None, true)
    | conn.Fin.Queued => ok (conn.Fin.Queued, false)
    | conn.Fin.Sent _ => ok (row.incarnation.send.fin, false)
  let b2 ← alive.Conn.idle_on mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with incarnation := { row.incarnation with send := { row.incarnation.send with fin := f } } }
  let b3 ←
    match st with
    | conn.State.Closed => ok true
    | conn.State.Listen => ok true
    | conn.State.SynSent => ok false
    | conn.State.SynReceived => ok false
    | conn.State.Established => ok false
    | conn.State.FinWait1 => ok false
    | conn.State.FinWait2 => ok false
    | conn.State.CloseWait => ok false
    | conn.State.Closing => ok false
    | conn.State.LastAck => ok false
    | conn.State.TimeWait => ok false
  if (¬ b3) && ((((b || (row.incarnation.send.una < row.incarnation.send.max)) ||
    (row.send_buffer.len > 0#usize)) || (¬ b1)) || b2)
  then seq.FAR - 1#u64
  else go

private theorem ceiling_test (row : conn.Conn B G) (go : Result U64) :
    ceilingTest mem row go = ok seq.FAR ↔ TcpRowSettled row ∧ go = ok seq.FAR := by
  obtain ⟨far1, farRun, farVal⟩ := far_pred
  have notFar := ok_ne_far (x := far1) (by have := far_pos; omega)
  unfold ceilingTest TcpRowSettled
  simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn, farRun]
  have ordinary : ∀ (una held : Prop) [Decidable una] [Decidable held] (fin : conn.Fin) (idle : conn.Idle),
      ((do
        let (_, b1) ←
          match fin with
          | conn.Fin.None => ok (conn.Fin.None, true)
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (fin, false)
        if (decide True) && ((((false || decide una) || decide held) || decide (¬ b1 = true)) ||
          (match idle with | .Off => false | .On => true)) then ok far1 else go) : Result U64) =
          ok seq.FAR ↔ (¬ una ∧ ¬ held ∧ fin = .None ∧ idle = .Off) ∧ go = ok seq.FAR := by
    intro una held _ _ fin idle
    cases fin <;> cases idle <;> by_cases una <;> by_cases held <;> simp_all
  cases state : row.incarnation.state
  case Closed | Listen =>
    cases row.incarnation.send.fin <;> simp
  case TimeWait =>
    cases row.incarnation.send.fin <;> simp [notFar]
  all_goals
    simp only [Std.bind_ok, uncurry_apply_pair, reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and]
    exact ordinary (row.incarnation.send.una < row.incarnation.send.max) (row.send_buffer.len > 0#usize)
      row.incarnation.send.fin row.incarnation.idle

/-- The scan at the clock's ceiling finds no work exactly when every row is settled. -/
theorem tcp_near_max_iff (law : RowsLawful rowOps) (rows : C) (count index : Usize) :
    Tcp.earliest_near_max_loop mem rows count index = ok seq.FAR ↔
      ∀ (i : Usize) row, index ≤ i → i < count → (rowOps).row rows i = ok (some row) → TcpRowSettled row := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing index with
  | _ n ih =>
  subst n
  rw [TcpEffect.Tcp.earliest_near_max_loop_eq]
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step := ih _ less next rfl
    obtain ⟨o, _, read, _⟩ := law.1 rows index
    rw [ite_eq_left inRange, read, Std.bind_ok, range_step mem TcpRowSettled inRange read nextVal]
    cases o with
    | none => simp only [added, Std.bind_ok, step, reduceCtorEq, false_implies, implies_true, true_and]
    | some row =>
      simp only [Option.some.injEq, forall_eq']
      refine (ceiling_test mem row _).trans ?_
      rw [added, Std.bind_ok, step]
  · rw [ite_eq_right inRange]
    exact iff_of_true rfl (range_past mem _ inRange)

private theorem wake_step (a b : U64) : ∃ c, (if a < b then ok a else ok b : Result U64) = ok c ∧
    c.val = min a.val b.val := by
  by_cases lt : a < b
  · have : a.val < b.val := lt
    exact ⟨a, by simp [lt], by omega⟩
  · have : ¬ a.val < b.val := lt
    exact ⟨b, by simp [lt], by omega⟩

private theorem far_min {a b c : U64} (value : c.val = min a.val b.val) :
    c = seq.FAR ↔ a = seq.FAR ∧ b = seq.FAR := by
  have ha := le_far a
  have hb := le_far b
  constructor
  · intro eq
    rw [eq] at value
    exact ⟨UScalar.eq_of_val_eq (by omega), UScalar.eq_of_val_eq (by omega)⟩
  · rintro ⟨rfl, rfl⟩
    exact UScalar.eq_of_val_eq (by omega)

/-- What the native test of an owing row asks. -/
private def EmptyPlan (row : conn.Conn B G) : Prop :=
  row.reset = .None ∧ output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Nothing

/-- The native test of an owing row goes on only with no reset owed and an empty plan. -/
private theorem owes_test (row : conn.Conn B G) (ring : Bool → Bool) (free : ∀ b, ring b = b) (go : Result U64) :
    ((do
      let (r, b3) ←
        match row.reset with
        | conn.Reset.None => ok (conn.Reset.None, false)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, true)
      let p1 ← output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r }
      let b4 ←
        match p1 with
        | output.Planned.Segment _ => ok false
        | output.Planned.Held => ok false
        | output.Planned.Nothing => ok true
      if ring b3 || (¬ b4) then ok 0#u64 else go) : Result U64) = ok seq.FAR ↔
    EmptyPlan mem row ∧ go = ok seq.FAR := by
  simp only [free]
  unfold EmptyPlan
  cases reset : row.reset with
  | None =>
    have same : { row with reset := conn.Reset.None } = row := by rw [← reset]
    simp only [Std.bind_ok, uncurry_apply_pair, same, true_and, Bool.false_or]
    constructor
    · intro run
      obtain ⟨p, plan, run⟩ := Library.bind_ok_inv run
      cases p with
      | Nothing => exact ⟨plan, by simpa using run⟩
      | Segment | Held => exact (zero_ne_far (by simpa using run)).elim
    · rintro ⟨plan, run⟩
      simp [plan, run]
  | Owed =>
    simp only [Std.bind_ok, uncurry_apply_pair, Bool.true_or, ↓reduceIte, reduceCtorEq, false_and, iff_false]
    intro run
    obtain ⟨p, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact zero_ne_far run

private theorem row_rest_iff (deferred : Bool) (row : conn.Conn B G) :
    TcpRowRest mem deferred row ↔ row.incarnation.timers.wake = seq.FAR ∧
      (deferred = true → (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8) ∧
      (row.owes = true → EmptyPlan mem row) :=
  ⟨fun h => ⟨h.wake, h.mark, h.owes⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

private theorem high_iff {host : Tcp TM B G C O} {half : U64} (halfVal : half.val = seq.FAR.val / 2) :
    host.clock ≥ half ↔ TcpClockHigh host := by
  unfold TcpClockHigh
  rw [← halfVal]
  rfl

/-- What the walks ask at their end: no finite deadline met, and nothing left at the clock's ceiling. -/
private def WalkEnd (host : Tcp TM B G C O) (count : Usize) (wake : U64) : Prop :=
  wake = seq.FAR ∧ (TcpClockHigh host → Tcp.earliest_near_max_loop mem host.rows count 0#usize = ok seq.FAR)

private theorem near_max_read {host : Tcp TM B G C O} {count : Usize}
    (countRead : (rowOps).count host.rows = ok count) :
    Tcp.earliest_near_max mem host = Tcp.earliest_near_max_loop mem host.rows count 0#usize := by
  rw [TcpEffect.Tcp.earliest_near_max_eq, countRead, Std.bind_ok]

/-- The plain walk answers no deadline exactly when every row rests. -/
theorem tcp_walk_iff (law : RowsLawful rowOps) (host : Tcp TM B G C O) (count : Usize)
    (countRead : (rowOps).count host.rows = ok count) (wake : U64) (index : Usize) :
    walk mem host count wake index = ok seq.FAR ↔
      (∀ (i : Usize) row, index ≤ i → i < count → (rowOps).row host.rows i = ok (some row) →
        TcpRowRest mem false row) ∧ WalkEnd mem host count wake := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold walk
  rw [TcpEffect.Tcp.earliest_loop_eq]
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold walk at step
    obtain ⟨o, _, read, _⟩ := law.1 host.rows index
    rw [ite_eq_left inRange, read, Std.bind_ok, range_step mem _ inRange read nextVal]
    cases o with
    | none => simp only [added, Std.bind_ok, step, reduceCtorEq, false_implies, implies_true, true_and]
    | some row =>
      obtain ⟨w, wakeRun, wakeVal⟩ := wake_step row.incarnation.timers.wake wake
      dsimp only
      simp only [Option.some.injEq, forall_eq', row_rest_iff]
      by_cases owes : row.owes = true
      · rw [ite_eq_left owes]
        refine (owes_test mem row (fun b => b) (fun _ => rfl) _).trans ?_
        rw [wakeRun, Std.bind_ok, added, Std.bind_ok, step]
        unfold WalkEnd
        rw [far_min wakeVal]
        simp only [row_rest_iff, owes, Bool.false_eq_true, false_implies, true_implies, true_and]
        tauto
      · rw [ite_eq_right owes, wakeRun, Std.bind_ok, added, Std.bind_ok, step]
        unfold WalkEnd
        rw [far_min wakeVal]
        simp only [row_rest_iff, owes, Bool.false_eq_true, false_implies, true_and, and_true]
        tauto
  · obtain ⟨half, halfRun, halfVal⟩ := far_half
    rw [ite_eq_right inRange, halfRun, Std.bind_ok]
    rw [and_iff_right (range_past mem _ inRange)]
    unfold WalkEnd
    rw [← near_max_read mem countRead]
    by_cases far : wake = seq.FAR <;> by_cases high : TcpClockHigh host <;>
      simp [far, high, high_iff halfVal]

/-- The walk at an unchanged clock with something deferred. -/
theorem tcp_dwalk_iff (law : RowsLawful rowOps) (host : Tcp TM B G C O) (count : Usize)
    (countRead : (rowOps).count host.rows = ok count) (owed : host.owed_len = 0#usize)
    {far1 : U64} (far1Val : far1.val = seq.FAR.val - 1) (hasDef : Bool) (floor : U64) (floorLt : floor.val < seq.FAR.val)
    (wake : U64) (index : Usize) :
    dwalk mem host far1 hasDef floor true count wake index = ok seq.FAR ↔
      (∀ (i : Usize) row, index ≤ i → i < count → (rowOps).row host.rows i = ok (some row) →
        TcpRowRest mem hasDef row) ∧ WalkEnd mem host count wake := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold dwalk
  rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold dwalk at step
    obtain ⟨o, _, read, _⟩ := law.1 host.rows index
    rw [ite_eq_left inRange, read, Std.bind_ok, range_step mem _ inRange read nextVal]
    cases o with
    | none => simp only [added, Std.bind_ok, step, reduceCtorEq, false_implies, implies_true, true_and]
    | some row =>
      obtain ⟨w, wakeRun, wakeVal⟩ := wake_step row.incarnation.timers.wake wake
      dsimp only
      simp only [Option.some.injEq, forall_eq', row_rest_iff]
      by_cases marked : hasDef = true
      · rw [ite_eq_left marked]
        by_cases mark : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8
        · rw [lift, Std.bind_ok, ite_eq_right (by simp [mark])]
          by_cases owes : row.owes = true
          · rw [ite_eq_left owes]
            refine (owes_test mem row (fun b => b && true) (fun b => Bool.and_true b) _).trans ?_
            rw [wakeRun, Std.bind_ok, added, Std.bind_ok, step]
            unfold WalkEnd
            rw [far_min wakeVal]
            simp only [row_rest_iff, owes, marked, mark, true_implies, true_and]
            tauto
          · rw [ite_eq_right owes, wakeRun, Std.bind_ok, added, Std.bind_ok, step]
            unfold WalkEnd
            rw [far_min wakeVal]
            simp only [row_rest_iff, owes, marked, mark, Bool.false_eq_true, false_implies, true_implies, and_true]
            tauto
        · rw [lift, Std.bind_ok, ite_eq_left (by simp [mark])]
          refine iff_of_false ?_ (fun h => mark (h.1.1.2.1 marked))
          by_cases late : row.incarnation.user_timeout_at ≤ host.clock
          · rw [ite_eq_left late]; exact zero_ne_far
          rw [ite_eq_right late]
          obtain ⟨v, vRun, vLt⟩ : ∃ v, (if row.incarnation.timers.wake < seq.FAR then
              if row.incarnation.timers.wake < floor then ok floor else ok row.incarnation.timers.wake
              else ok far1 : Result U64) = ok v ∧ v.val < seq.FAR.val := by
            have := far_pos
            split
            · rename_i lt
              split
              · exact ⟨_, rfl, floorLt⟩
              · exact ⟨_, rfl, lt⟩
            · exact ⟨_, rfl, by omega⟩
          obtain ⟨x, xRun, xVal⟩ := wake_step v wake
          rw [vRun, Std.bind_ok, xRun, Std.bind_ok, added, Std.bind_ok, step]
          rintro ⟨_, eq, _⟩
          rw [eq] at xVal
          omega
      · rw [ite_eq_right marked]
        by_cases owes : row.owes = true
        · rw [ite_eq_left owes]
          refine (owes_test mem row (fun b => b && true) (fun b => Bool.and_true b) _).trans ?_
          rw [wakeRun, Std.bind_ok, added, Std.bind_ok, step]
          unfold WalkEnd
          rw [far_min wakeVal]
          simp only [row_rest_iff, owes, marked, Bool.false_eq_true, false_implies, true_implies, true_and]
          tauto
        · rw [ite_eq_right owes, wakeRun, Std.bind_ok, added, Std.bind_ok, step]
          unfold WalkEnd
          rw [far_min wakeVal]
          simp only [row_rest_iff, owes, marked, Bool.false_eq_true, false_implies, true_and, and_true]
          tauto
  · obtain ⟨half, halfRun, halfVal⟩ := far_half
    rw [ite_eq_right inRange, ite_eq_right (by simp [owed]), halfRun, Std.bind_ok]
    rw [and_iff_right (range_past mem _ inRange)]
    unfold WalkEnd
    rw [← near_max_read mem countRead]
    by_cases far : wake = seq.FAR <;> by_cases high : TcpClockHigh host <;>
      simp [far, high, high_iff halfVal]

/-- The walk after the clock moved past the deferral. -/
theorem tcp_dwalk_advanced_iff (law : RowsLawful rowOps) (host : Tcp TM B G C O) (count : Usize)
    (countRead : (rowOps).count host.rows = ok count) (owed : host.owed_len = 0#usize)
    {far1 : U64} (hasDef : Bool) (floor : U64)
    (wake : U64) (index : Usize) :
    dwalkAdvanced mem host far1 hasDef floor true count wake index = ok seq.FAR ↔
      (∀ (i : Usize) row, index ≤ i → i < count → (rowOps).row host.rows i = ok (some row) →
        TcpRowRest mem hasDef row) ∧ WalkEnd mem host count wake := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold dwalkAdvanced
  rw [Tcp.earliest_deferred_loop0.eq_def]
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold dwalkAdvanced at step
    obtain ⟨o, _, read, _⟩ := law.1 host.rows index
    rw [ite_eq_left inRange, read, Std.bind_ok, range_step mem _ inRange read nextVal]
    cases o with
    | none => simp only [added, Std.bind_ok, step, reduceCtorEq, false_implies, implies_true, true_and]
    | some row =>
      obtain ⟨w, wakeRun, wakeVal⟩ := wake_step row.incarnation.timers.wake wake
      dsimp only
      simp only [Option.some.injEq, forall_eq', row_rest_iff]
      by_cases marked : hasDef = true
      · rw [ite_eq_left marked]
        by_cases mark : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8
        · rw [lift, Std.bind_ok, ite_eq_right (by simp [mark])]
          by_cases owes : row.owes = true
          · rw [ite_eq_left owes]
            refine (owes_test mem row (fun b => b && true) (fun b => Bool.and_true b) _).trans ?_
            rw [wakeRun, Std.bind_ok, added, Std.bind_ok, step]
            unfold WalkEnd
            rw [far_min wakeVal]
            simp only [row_rest_iff, owes, marked, mark, true_implies, true_and]
            tauto
          · rw [ite_eq_right owes, wakeRun, Std.bind_ok, added, Std.bind_ok, step]
            unfold WalkEnd
            rw [far_min wakeVal]
            simp only [row_rest_iff, owes, marked, mark, Bool.false_eq_true, false_implies, true_implies, and_true]
            tauto
        · rw [lift, Std.bind_ok, ite_eq_left (by simp [mark])]
          refine iff_of_false ?_ (fun h => mark (h.1.1.2.1 marked))
          exact zero_ne_far
      · rw [ite_eq_right marked]
        by_cases owes : row.owes = true
        · rw [ite_eq_left owes]
          refine (owes_test mem row (fun b => b && true) (fun b => Bool.and_true b) _).trans ?_
          rw [wakeRun, Std.bind_ok, added, Std.bind_ok, step]
          unfold WalkEnd
          rw [far_min wakeVal]
          simp only [row_rest_iff, owes, marked, Bool.false_eq_true, false_implies, true_implies, true_and]
          tauto
        · rw [ite_eq_right owes, wakeRun, Std.bind_ok, added, Std.bind_ok, step]
          unfold WalkEnd
          rw [far_min wakeVal]
          simp only [row_rest_iff, owes, marked, Bool.false_eq_true, false_implies, true_and, and_true]
          tauto
  · obtain ⟨half, halfRun, halfVal⟩ := far_half
    rw [ite_eq_right inRange, ite_eq_right (by simp [owed]), halfRun, Std.bind_ok]
    rw [and_iff_right (range_past mem _ inRange)]
    unfold WalkEnd
    rw [← near_max_read mem countRead]
    have last : ((do
        let terminal ← Tcp.earliest_near_max mem host
        if true then if terminal < seq.FAR then ok 0#u64 else ok terminal else ok terminal) : Result U64) =
          ok seq.FAR ↔ Tcp.earliest_near_max mem host = ok seq.FAR := by
      constructor
      · intro run
        obtain ⟨t, read, run⟩ := Library.bind_ok_inv run
        by_cases lt : t < seq.FAR
        · exact (zero_ne_far (by simpa [lt] using run)).elim
        · rw [read]; simpa [lt] using run
      · intro read
        simp [read]
    by_cases far : wake = seq.FAR
    · by_cases high : TcpClockHigh host
      · rw [ite_eq_left (by simp [far, high_iff halfVal, high])]
        refine last.trans ?_
        simp [far, high]
      · rw [ite_eq_right (by simp [high_iff halfVal, high])]
        simp [far, high]
    · rw [ite_eq_right (by simp [far])]
      simp [far]

/-- A walk of the deferred host that meets no deadline met no owed reset. -/
private theorem dwalk_owed (law : RowsLawful rowOps) (host : Tcp TM B G C O) (count : Usize)
    {far1 : U64} (far1Val : far1.val = seq.FAR.val - 1) (hasDef : Bool) (floor : U64) (ring : Bool) (wake : U64)
    (index : Usize) (run : dwalk mem host far1 hasDef floor ring count wake index = ok seq.FAR) :
    host.owed_len = 0#usize := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold dwalk at run
  rw [TcpEffect.Tcp.earliest_deferred_loop_eq] at run
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next (distance := rfl)
    unfold dwalk at step
    obtain ⟨o, _, read, _⟩ := law.1 host.rows index
    rw [ite_eq_left inRange, read, Std.bind_ok] at run
    cases o with
    | none => rw [added, Std.bind_ok] at run; exact step _ run
    | some row =>
      dsimp only at run
      have plain (run : (if row.owes then (do
          let (r, b3) ←
            match row.reset with
            | conn.Reset.None => ok (conn.Reset.None, false)
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, true)
          let p1 ← output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r }
          let b4 ←
            match p1 with
            | output.Planned.Segment _ => ok false
            | output.Planned.Held => ok false
            | output.Planned.Nothing => ok true
          if (b3 && ring) || (¬ b4) then ok 0#u64
          else do
            let wake1 ← if row.incarnation.timers.wake < wake then ok row.incarnation.timers.wake else ok wake
            let at1 ← index + 1#usize
            dwalk mem host far1 hasDef floor ring count wake1 at1)
          else do
            let wake1 ← if row.incarnation.timers.wake < wake then ok row.incarnation.timers.wake else ok wake
            let at1 ← index + 1#usize
            dwalk mem host far1 hasDef floor ring count wake1 at1 : Result U64) = ok seq.FAR) :
          host.owed_len = 0#usize := by
        split at run
        · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · exact (zero_ne_far run).elim
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            rw [added, Std.bind_ok] at run
            exact step _ run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          rw [added, Std.bind_ok] at run
          exact step _ run
      split at run
      · rw [lift, Std.bind_ok] at run
        split at run
        · split at run
          · exact (zero_ne_far run).elim
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          rw [added, Std.bind_ok] at run
          exact step _ run
        · exact plain run
      · exact plain run
  · rw [ite_eq_right inRange] at run
    by_cases owed : host.owed_len > 0#usize
    · by_cases far : wake = seq.FAR
      · rw [ite_eq_left (by simp [owed, far])] at run
        exact (ok_ne_far (by have := far_pos; omega) run).elim
      · rw [ite_eq_right (by simp [far])] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        rw [ite_eq_right (by simp [far])] at run
        exact (far (Library.ok_inj run)).elim
    · apply UScalar.eq_of_val_eq
      have : ¬ 0 < host.owed_len.val := owed
      change host.owed_len.val = 0
      omega

/-- A walk of the deferred host that meets no deadline met no owed reset. -/
private theorem dwalk_advanced_owed (law : RowsLawful rowOps) (host : Tcp TM B G C O) (count : Usize)
    {far1 : U64} (far1Val : far1.val = seq.FAR.val - 1) (hasDef : Bool) (floor : U64) (ring : Bool) (wake : U64)
    (index : Usize) (run : dwalkAdvanced mem host far1 hasDef floor ring count wake index = ok seq.FAR) :
    host.owed_len = 0#usize := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold dwalkAdvanced at run
  rw [Tcp.earliest_deferred_loop0.eq_def] at run
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next (distance := rfl)
    unfold dwalkAdvanced at step
    obtain ⟨o, _, read, _⟩ := law.1 host.rows index
    rw [ite_eq_left inRange, read, Std.bind_ok] at run
    cases o with
    | none => rw [added, Std.bind_ok] at run; exact step _ run
    | some row =>
      dsimp only at run
      have plain (run : (if row.owes then (do
          let (r, b3) ←
            match row.reset with
            | conn.Reset.None => ok (conn.Reset.None, false)
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, true)
          let p1 ← output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row with reset := r }
          let b4 ←
            match p1 with
            | output.Planned.Segment _ => ok false
            | output.Planned.Held => ok false
            | output.Planned.Nothing => ok true
          if (b3 && ring) || (¬ b4) then ok 0#u64
          else do
            let wake1 ← if row.incarnation.timers.wake < wake then ok row.incarnation.timers.wake else ok wake
            let at1 ← index + 1#usize
            dwalkAdvanced mem host far1 hasDef floor ring count wake1 at1)
          else do
            let wake1 ← if row.incarnation.timers.wake < wake then ok row.incarnation.timers.wake else ok wake
            let at1 ← index + 1#usize
            dwalkAdvanced mem host far1 hasDef floor ring count wake1 at1 : Result U64) = ok seq.FAR) :
          host.owed_len = 0#usize := by
        split at run
        · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · exact (zero_ne_far run).elim
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            rw [added, Std.bind_ok] at run
            exact step _ run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          rw [added, Std.bind_ok] at run
          exact step _ run
      split at run
      · rw [lift, Std.bind_ok] at run
        split at run
        · exact (zero_ne_far run).elim
        · exact plain run
      · exact plain run
  · rw [ite_eq_right inRange] at run
    by_cases owed : host.owed_len > 0#usize
    · by_cases far : wake = seq.FAR
      · rw [ite_eq_left (by simp [owed, far])] at run
        exact (ok_ne_far (by have := far_pos; omega) run).elim
      · rw [ite_eq_right (by simp [far])] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        rw [ite_eq_right (by simp [far])] at run
        exact (far (Library.ok_inj run)).elim
    · apply UScalar.eq_of_val_eq
      have : ¬ 0 < host.owed_len.val := owed
      change host.owed_len.val = 0
      omega

/-- The native deadline of a TCP host is never exactly when the host rests. -/
theorem tcp_wake_max_iff (law : RowsLawful rowOps) {host : Tcp TM B G C O} (sound : TcpHostSound mem host) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem host = ok core.num.U64.MAX ↔
      TcpHostRest mem host := by
  have far : core.num.U64.MAX = seq.FAR := seq.FAR_eq.symm
  obtain ⟨count, countRead⟩ := sound.counted
  have shape : TcpHostRest mem host ↔ host.owed_len = 0#usize ∧
      (∀ (i : Usize) row, 0#usize ≤ i → i < count → (rowOps).row host.rows i = ok (some row) →
        TcpRowRest mem (tcpRowsDeferred host) row) ∧ WalkEnd mem host count seq.FAR := by
    unfold WalkEnd
    rw [tcp_near_max_iff mem law]
    constructor
    · rintro ⟨owed, rows⟩
      exact ⟨owed, fun i row _ lt read => (rows count i row countRead lt read).1, rfl,
        fun high i row _ lt read => (rows count i row countRead lt read).2 high⟩
    · rintro ⟨owed, rest, _, settled⟩
      refine ⟨owed, fun count' i row read lt readRow => ?_⟩
      obtain rfl := Library.ok_inj (countRead.symm.trans read)
      exact ⟨rest i row (UScalar.zero_le _) lt readRow, fun high => settled high i row (UScalar.zero_le _) lt readRow⟩
  rw [far, shape, TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
  simp only [lift, Std.bind_ok]
  by_cases owed : host.owed_len = 0#usize
  · rw [ite_eq_right (by simp [owed]), and_iff_right owed]
    by_cases mask : host.deferred_mask = 0#u8
    · have plain : tcpRowsDeferred host = false := by
        unfold tcpRowsDeferred
        rw [mask]
        simp only [bne_eq_false_iff_eq]
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and]
        simp
      rw [ite_eq_right (by simp [mask]), countRead, Std.bind_ok, plain]
      exact tcp_walk_iff mem law host count countRead seq.FAR 0#usize
    · obtain ⟨far1, farRun, farVal⟩ := far_pred
      obtain ⟨ring, ringRead, ringPos⟩ := sound.ring
      have free : (decide (host.owed_len < Slice.len ring)) = true := by
        rw [owed]
        simpa using ringPos
      obtain ⟨floor, floorRun, floorLt⟩ : ∃ floor, (if host.deferred_at < far1 then host.deferred_at + 1#u64
          else ok far1 : Result U64) = ok floor ∧ floor.val < seq.FAR.val := by
        have := far_pos
        split
        · rename_i lt
          have lt : host.deferred_at.val < far1.val := lt
          obtain ⟨z, run, value⟩ := Library.ok_of_spec
            (U64.add_spec (x := host.deferred_at) (y := 1#u64) (by scalar_tac))
          exact ⟨z, run, by have : (1#u64 : U64).val = 1 := rfl; omega⟩
        · exact ⟨far1, rfl, by omega⟩
      rw [ite_eq_left (by simp [mask]), TcpEffect.Tcp.earliest_deferred_eq, ite_eq_right (by simp [owed])]
      simp only [lift, Std.bind_ok, farRun, floorRun, ringRead, countRead, free]
      split
      · exact tcp_dwalk_advanced_iff mem law host count countRead owed (tcpRowsDeferred host) floor seq.FAR 0#usize
      · exact tcp_dwalk_iff mem law host count countRead owed farVal (tcpRowsDeferred host) floor floorLt seq.FAR 0#usize
  · refine iff_of_false (fun run => ?_) (fun h => owed h.1)
    split at run
    · exact zero_ne_far run
    · rename_i held
      split at run
      · obtain ⟨far1, farRun, farVal⟩ := far_pred
        rw [TcpEffect.Tcp.earliest_deferred_eq] at run
        split at run
        · exact zero_ne_far run
        · simp only [lift, Std.bind_ok, farRun] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          rw [countRead, Std.bind_ok] at run
          split at run
          · exact owed (dwalk_advanced_owed mem law host count farVal _ _ _ _ _ run)
          · exact owed (dwalk_owed mem law host count farVal _ _ _ _ _ run)
      · rename_i mask
        refine held ?_
        have : host.deferred_mask = 0#u8 := by simpa only [bne_iff_ne, ne_eq, not_not] using mask
        have pos : host.owed_len > 0#usize := by
          change 0 < host.owed_len.val
          have : host.owed_len.val ≠ 0 := fun h => owed (UScalar.eq_of_val_eq h)
          omega
        rw [this]
        have none : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by
          apply UScalar.eq_of_val_eq
          rw [UScalar.val_and]
          simp
        simp [pos, none]

end Walks

#print axioms tcp_wake_max_iff

end StackGlue.Poll
