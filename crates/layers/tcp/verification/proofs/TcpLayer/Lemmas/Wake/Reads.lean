import CoreProofs.Lemmas.Loop.For
import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Effect.Tcp.EarliestNearMaxLoop
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Lemmas.Timers.Wake

/-! # What the walks behind TCP's deadline read

`earliest_reads`: `Tcp::earliest` reads the row table only through its count and
its rows, and of the host's other fields only those of `SameWakeFields`.
`TcpLayer.Top.Wake.Reads` states it of the public call `Tcp::wake`. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp TcpLayerHostWalks

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace TcpLayerWake

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- What the deadline reads of a host beside its rows is the same: the resets it owes, which of them it chooses,
whether something is put off, and then the time of that and the clock. With nothing put off it
reads of the clock only whether it is in the last half of its range. -/
structure SameWakeFields (host other : Tcp M B G C O) : Prop where
  owed : other.owed = host.owed
  owed_len : other.owed_len = host.owed_len
  chosen : TcpEffect.chosenOwed other = TcpEffect.chosenOwed host
  mask : other.deferred_mask = host.deferred_mask
  put_off : host.deferred_mask ≠ 0#u8 → other.deferred_at = host.deferred_at ∧ other.clock = host.clock
  late : seq.FAR.val / 2 ≤ other.clock.val ↔ seq.FAR.val / 2 ≤ host.clock.val

/-- The two tests of the clock at the end of a walk are one. -/
private theorem late_same {host other : Tcp M B G C O}
    (late : seq.FAR.val / 2 ≤ other.clock.val ↔ seq.FAR.val / 2 ≤ host.clock.val) :
    ∃ half : U64, seq.FAR / 2#u64 = Result.ok half ∧
      decide (host.clock ≥ half) = decide (other.clock ≥ half) := by
  obtain ⟨half, run, value⟩ := TcpLayerTopTimersWake.far_half
  refine ⟨half, run, decide_eq_decide.mpr ?_⟩
  change half.val ≤ host.clock.val ↔ half.val ≤ other.clock.val
  rw [value, late]

private theorem near_max_loop_rows {rows other : C} (same : RowsAgree rowOps rows other)
    (count index : Usize) :
    Tcp.earliest_near_max_loop tcp rows count index =
      Tcp.earliest_near_max_loop tcp other count index := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing index with
  | _ n ih =>
  subst n
  conv_lhs => rw [TcpEffect.Tcp.earliest_near_max_loop_eq]
  conv_rhs => rw [TcpEffect.Tcp.earliest_near_max_loop_eq]
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step  := ih _ less next rfl
    simp only [inRange, ↓reduceIte, same.2 index, added, Std.bind_ok, step]
  · simp only [inRange, ↓reduceIte]

private theorem walk_reads {host other : Tcp M B G C O} (same : RowsAgree rowOps host.rows other.rows)
    (fields : SameWakeFields host other)
    (count : Usize) (wake : U64) (index : Usize) :
    walk tcp host count wake index =
      walk tcp other count wake index := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold walk
  conv_lhs => rw [TcpEffect.Tcp.earliest_loop_eq]
  conv_rhs => rw [TcpEffect.Tcp.earliest_loop_eq]
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold walk at step
    simp only [inRange, ↓reduceIte, same.2 index, added, Std.bind_ok, step]
  · obtain ⟨half, halved, clocks⟩ := late_same fields.late
    simp only [inRange, ↓reduceIte, halved, Std.bind_ok, clocks, fields.owed_len,
      TcpEffect.Tcp.earliest_near_max_eq, same.1, near_max_loop_rows same]

private theorem dwalk_reads {host other : Tcp M B G C O} (same : RowsAgree rowOps host.rows other.rows)
    (fields : SameWakeFields host other) (since : other.deferred_at = host.deferred_at)
    (clock : other.clock = host.clock)
    (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalk tcp host far1 hasDef floor ringFree count wake index =
      dwalk tcp other far1 hasDef floor ringFree count wake index := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold dwalk
  conv_lhs => rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
  conv_rhs => rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold dwalk at step
    rw [since, clock] at step
    simp only [inRange, ↓reduceIte, same.2 index, added, Std.bind_ok, since, clock, step]
  · obtain ⟨half, halved, clocks⟩ := late_same fields.late
    simp only [inRange, ↓reduceIte, halved, Std.bind_ok, clocks, fields.owed_len,
      TcpEffect.Tcp.earliest_near_max_eq, same.1, near_max_loop_rows same]

private theorem dwalk_advanced_reads {host other : Tcp M B G C O} (same : RowsAgree rowOps host.rows other.rows)
    (fields : SameWakeFields host other)
    (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalkAdvanced tcp host far1 hasDef floor ringFree count wake index =
      dwalkAdvanced tcp other far1 hasDef floor ringFree count wake index := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold dwalkAdvanced
  conv_lhs => rw [Tcp.earliest_deferred_loop0.eq_def]
  conv_rhs => rw [Tcp.earliest_deferred_loop0.eq_def]
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold dwalkAdvanced at step
    simp only [inRange, ↓reduceIte, same.2 index, added, Std.bind_ok, step]
  · obtain ⟨half, halved, clocks⟩ := late_same fields.late
    simp only [inRange, ↓reduceIte, halved, Std.bind_ok, clocks, fields.owed_len,
      TcpEffect.Tcp.earliest_near_max_eq, same.1, near_max_loop_rows same]

private theorem earliest_deferred_reads {host other : Tcp M B G C O}
    (rows : RowsAgree rowOps host.rows other.rows) (same : SameWakeFields host other)
    (some_ : host.deferred_mask ≠ 0#u8) :
    Tcp.earliest_deferred tcp host = Tcp.earliest_deferred tcp other := by
  obtain ⟨since, clock⟩ := same.put_off some_
  have walked := dwalk_reads rows same since clock
  have advanced := dwalk_advanced_reads rows same
  unfold dwalk at walked
  unfold dwalkAdvanced at advanced
  simp only [TcpEffect.Tcp.earliest_deferred_eq, rows.1, walked, advanced]
  simp only [since, clock, same.owed, same.owed_len, same.mask]

/-- Two hosts whose rows read the same and that agree in `SameWakeFields` have the same deadline. -/
theorem earliest_reads {host other : Tcp M B G C O}
    (rows : RowsAgree rowOps host.rows other.rows) (same : SameWakeFields host other) :
    Tcp.earliest tcp host = Tcp.earliest tcp other := by
  have walked := walk_reads rows same
  unfold walk at walked
  simp only [TcpEffect.Tcp.earliest_eq, rows.1, walked, same.owed_len, same.chosen, same.mask]
  by_cases some_ : host.deferred_mask = 0#u8
  · simp only [some_, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  · rw [earliest_deferred_reads rows same some_]

end TcpLayerWake
