import CoreProofs.Lemmas.Loop.For
import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Effect.Tcp.EarliestNearMaxLoop
import TcpLayer.Effect.Tcp.HostWalks

/-! # What the walks behind TCP's deadline read

`earliest_reads`: `Tcp::earliest` reads the row table only through its count and
its rows, and it never reads the device MTU. `TcpLayer.Top.Wake.Reads` states it
of the public call `Tcp::wake`. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp TcpLayerHostWalks

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace TcpLayerWake

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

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

private theorem near_max_rows {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) (mtu : U32) :
    Tcp.earliest_near_max tcp host =
      Tcp.earliest_near_max tcp { host with rows := other, device_mtu := mtu } := by
  simp only [TcpEffect.Tcp.earliest_near_max_eq, same.1, near_max_loop_rows same]

private theorem walk_reads {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) (mtu : U32)
    (count : Usize) (wake : U64) (index : Usize) :
    walk tcp host count wake index =
      walk tcp { host with rows := other, device_mtu := mtu } count wake index := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold walk
  conv_lhs => rw [TcpEffect.Tcp.earliest_loop_eq]
  conv_rhs => rw [TcpEffect.Tcp.earliest_loop_eq]
  dsimp only
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold walk at step
    simp only [inRange, ↓reduceIte, same.2 index, added, Std.bind_ok, step]
  · simp only [inRange, ↓reduceIte, near_max_rows same mtu]

private theorem dwalk_reads {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) (mtu : U32)
    (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalk tcp host far1 hasDef floor ringFree count wake index =
      dwalk tcp { host with rows := other, device_mtu := mtu } far1 hasDef floor ringFree count wake index := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold dwalk
  conv_lhs => rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
  conv_rhs => rw [TcpEffect.Tcp.earliest_deferred_loop_eq]
  dsimp only
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold dwalk at step
    simp only [inRange, ↓reduceIte, same.2 index, added, Std.bind_ok, step]
  · simp only [inRange, ↓reduceIte, near_max_rows same mtu]

private theorem dwalk_advanced_reads {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) (mtu : U32)
    (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalkAdvanced tcp host far1 hasDef floor ringFree count wake index =
      dwalkAdvanced tcp { host with rows := other, device_mtu := mtu } far1 hasDef floor ringFree count wake index := by
  generalize distance : count.val - index.val = n
  induction n using Nat.strong_induction_on generalizing wake index with
  | _ n ih =>
  subst n
  unfold dwalkAdvanced
  conv_lhs => rw [Tcp.earliest_deferred_loop0.eq_def]
  conv_rhs => rw [Tcp.earliest_deferred_loop0.eq_def]
  dsimp only
  by_cases inRange : index < count
  · obtain ⟨next, added, nextVal⟩ := Loop.loopIndex_next index count inRange
    have less : count.val - next.val < count.val - index.val := by
      change index.val < count.val at inRange
      omega
    have step (w : U64) := ih _ less w next rfl
    unfold dwalkAdvanced at step
    simp only [inRange, ↓reduceIte, same.2 index, added, Std.bind_ok, step]
  · simp only [inRange, ↓reduceIte, near_max_rows same mtu]

private theorem earliest_deferred_reads {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) (mtu : U32) :
    Tcp.earliest_deferred tcp host =
      Tcp.earliest_deferred tcp { host with rows := other, device_mtu := mtu } := by
  simp only [TcpEffect.Tcp.earliest_deferred_eq, same.1, dwalk_reads same mtu, dwalk_advanced_reads same mtu]

/-- The earliest deadline reads the table only through its count and its rows, and never the device MTU. -/
theorem earliest_reads {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) (mtu : U32) :
    Tcp.earliest tcp host = Tcp.earliest tcp { host with rows := other, device_mtu := mtu } := by
  simp only [TcpEffect.Tcp.earliest_eq, same.1, earliest_deferred_reads same mtu, walk_reads same mtu]

end TcpLayerWake
