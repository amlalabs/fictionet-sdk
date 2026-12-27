import TcpLayer.Top.CookieTags
import TcpLayer.Top.Join.SettleSpec

/-! # What a log with settlements took and made up, in its base log -/

open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {config : fictionet_layer_tcp.memory.Config} {deviceMtu : Aeneas.Std.U32}
  {key : Aeneas.Std.Array Aeneas.Std.U8 32#usize} {cookieKey : Option TcpCookieKey}
  {es : List TcpSettleEv}

theorem base_below : es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).below =
    (project es).flatMap CallsEv.below := by
  rw [project, List.flatMap_assoc]
  refine List.flatMap_congr fun e _ => ?_
  cases e with
  | base e => exact (List.append_nil _).symm
  | _ => rfl

theorem base_above {a : Above} :
    .base a ∈ es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).above ↔
      a ∈ (project es).flatMap CallsEv.above := by
  rw [project, List.flatMap_assoc]
  simp only [List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  cases e with
  | base e =>
    change _ ∈ (CallsEv.above e).map TcpSettleAbove.base ↔ _
    simp [TcpSettleEv.toBase]
  | _ => simp [TcpSettleEv.toBase, openResolutionFormWithSettle, formWithSettle, CallsEv.above]

theorem base_up {u : Up} :
    .base u ∈ es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).up ↔
      u ∈ (project es).flatMap CallsEv.up := by
  rw [project, List.flatMap_assoc]
  simp only [List.mem_flatMap]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  cases e with
  | base e =>
    change _ ∈ (CallsEv.up e).map TcpSettleUp.base ↔ _
    simp [TcpSettleEv.toBase]
  | _ => simp [TcpSettleEv.toBase, openResolutionFormWithSettle, formWithSettle, CallsEv.up]

#print axioms base_below
#print axioms base_above
#print axioms base_up

end TcpLayerTopJoin
