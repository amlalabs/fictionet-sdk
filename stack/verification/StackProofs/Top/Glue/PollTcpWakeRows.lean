import CoreProofs.Lemmas.Loop.For
import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Effect.Tcp.EarliestNearMaxLoop
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Effect.Tcp.LayerWake

/-! TCP wake depends on the contents and count of the table. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp TcpLayerHostWalks

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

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
    (same : RowsAgree rowOps host.rows other) :
    Tcp.earliest_near_max tcp host = Tcp.earliest_near_max tcp { host with rows := other } := by
  simp only [TcpEffect.Tcp.earliest_near_max_eq, same.1, near_max_loop_rows same]

private theorem walk_rows {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) (count : Usize) (wake : U64) (index : Usize) :
    walk tcp host count wake index = walk tcp { host with rows := other } count wake index := by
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
  · simp only [inRange, ↓reduceIte, near_max_rows same]

private theorem dwalk_rows {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other)
    (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalk tcp host far1 hasDef floor ringFree count wake index =
      dwalk tcp { host with rows := other } far1 hasDef floor ringFree count wake index := by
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
  · simp only [inRange, ↓reduceIte, near_max_rows same]

private theorem dwalk_advanced_rows {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other)
    (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalkAdvanced tcp host far1 hasDef floor ringFree count wake index =
      dwalkAdvanced tcp { host with rows := other } far1 hasDef floor ringFree count wake index := by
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
  · simp only [inRange, ↓reduceIte, near_max_rows same]

private theorem earliest_deferred_rows {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) :
    Tcp.earliest_deferred tcp host = Tcp.earliest_deferred tcp { host with rows := other } := by
  simp only [TcpEffect.Tcp.earliest_deferred_eq, same.1, dwalk_rows same, dwalk_advanced_rows same]

theorem tcp_wake_rows {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake tcp host =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake tcp { host with rows := other } := by
  simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, same.1,
    earliest_deferred_rows same, walk_rows same]

#print axioms tcp_wake_rows

end StackGlue.Poll
