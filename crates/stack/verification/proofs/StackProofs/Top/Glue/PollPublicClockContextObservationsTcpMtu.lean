import CoreProofs.Lemmas.Loop.For
import StackProofs.Top.Glue.PollBuilderPrePollTcpCommute
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.EarliestDeferred
import TcpLayer.Effect.Tcp.EarliestDeferredLoop
import TcpLayer.Effect.Tcp.EarliestLoop
import TcpLayer.Effect.Tcp.EarliestNearMax
import TcpLayer.Effect.Tcp.EarliestNearMaxLoop
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Effect.Tcp.LayerWake

/-! # The TCP deadline does not read the device MTU

A builder may install the device MTU at the first poll. Its wake reads before
that poll see the same deadline. -/

open Aeneas Aeneas.Std fictionet_stack
open fictionet_layer_tcp TcpLayerHostWalks

set_option autoImplicit false

namespace StackGlue.Poll

section

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

private theorem near_max_mtu (host : Tcp M B G C O) (mtu : U32) :
    Tcp.earliest_near_max tcp host = Tcp.earliest_near_max tcp { host with device_mtu := mtu } := by
  simp only [TcpEffect.Tcp.earliest_near_max_eq]

private theorem walk_mtu (host : Tcp M B G C O) (mtu : U32) (count : Usize) (wake : U64) (index : Usize) :
    walk tcp host count wake index = walk tcp { host with device_mtu := mtu } count wake index := by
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
    simp only [inRange, ↓reduceIte, added, Std.bind_ok, step]
  · simp only [inRange, ↓reduceIte, near_max_mtu host mtu]

private theorem dwalk_mtu (host : Tcp M B G C O) (mtu : U32)
    (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalk tcp host far1 hasDef floor ringFree count wake index =
      dwalk tcp { host with device_mtu := mtu } far1 hasDef floor ringFree count wake index := by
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
    simp only [inRange, ↓reduceIte, added, Std.bind_ok, step]
  · simp only [inRange, ↓reduceIte, near_max_mtu host mtu]

private theorem dwalk_advanced_mtu (host : Tcp M B G C O) (mtu : U32)
    (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalkAdvanced tcp host far1 hasDef floor ringFree count wake index =
      dwalkAdvanced tcp { host with device_mtu := mtu } far1 hasDef floor ringFree count wake index := by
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
    simp only [inRange, ↓reduceIte, added, Std.bind_ok, step]
  · simp only [inRange, ↓reduceIte, near_max_mtu host mtu]

private theorem earliest_deferred_mtu (host : Tcp M B G C O) (mtu : U32) :
    Tcp.earliest_deferred tcp host = Tcp.earliest_deferred tcp { host with device_mtu := mtu } := by
  simp only [TcpEffect.Tcp.earliest_deferred_eq, dwalk_mtu host mtu, dwalk_advanced_mtu host mtu]

end

/-- The TCP deadline is the same with the device MTU installed. -/
theorem tcpHostWake_withTcpMtu {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O}
    (ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) (mtu : U32) :
    tcpHostWake tcp (withTcpMtu ss mtu) = tcpHostWake tcp ss := by
  have rows (count : Usize) := (walk_mtu (tcp := tcp.fictionet_layer_tcpmemoryMemoryInst)
    ss.tcp.host mtu count seq.FAR 0#usize).symm
  have chosen : TcpEffect.chosenOwed { ss.tcp.host with device_mtu := mtu } = TcpEffect.chosenOwed ss.tcp.host :=
    TcpEffect.chosenOwed_congr rfl rfl
  dsimp only [walk] at rows
  simp only [tcpHostWake, withTcpMtu, withTcpSocksMtu, TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq,
    chosen, ← earliest_deferred_mtu, rows]

#print axioms tcpHostWake_withTcpMtu

end StackGlue.Poll
