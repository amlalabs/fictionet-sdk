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

/-! # TCP's deadline does not read the device MTU

A host read at another device MTU answers the same deadline. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp TcpLayerHostWalks

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem walk_mtu (host : Tcp M B G C O) (mtu : U32) 
    (count : Usize) (wake : U64) (index : Usize) :
    walk tcp { host with device_mtu := mtu } count wake index = walk tcp host count wake index := by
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
  · simp only [inRange, ↓reduceIte]
    rfl

private theorem dwalk_mtu (host : Tcp M B G C O) (mtu : U32) (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalk tcp { host with device_mtu := mtu } far1 hasDef floor ringFree count wake index = dwalk tcp host far1 hasDef floor ringFree count wake index := by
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
  · simp only [inRange, ↓reduceIte]
    rfl

private theorem dwalk_advanced_mtu (host : Tcp M B G C O) (mtu : U32) (far1 : U64) (hasDef : Bool) (floor : U64) (ringFree : Bool)
    (count : Usize) (wake : U64) (index : Usize) :
    dwalkAdvanced tcp { host with device_mtu := mtu } far1 hasDef floor ringFree count wake index = dwalkAdvanced tcp host far1 hasDef floor ringFree count wake index := by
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
  · simp only [inRange, ↓reduceIte]
    rfl

private theorem earliest_deferred_mtu (host : Tcp M B G C O) (mtu : U32) :
    Tcp.earliest_deferred tcp { host with device_mtu := mtu } = Tcp.earliest_deferred tcp host := by
  have one := fun a b c d e f g => dwalk_mtu (tcp := tcp) host mtu a b c d e f g
  have two := fun a b c d e f g => dwalk_advanced_mtu (tcp := tcp) host mtu a b c d e f g
  unfold dwalk at one
  unfold dwalkAdvanced at two
  dsimp only at one two
  simp only [TcpEffect.Tcp.earliest_deferred_eq, one, two]

theorem tcp_wake_mtu (host : Tcp M B G C O) (mtu : U32) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake tcp { host with device_mtu := mtu } =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake tcp host := by
  have one := fun a b c => walk_mtu (tcp := tcp) host mtu a b c
  unfold walk at one
  dsimp only at one
  simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, earliest_deferred_mtu, one]

#print axioms tcp_wake_mtu

end StackGlue.Poll
