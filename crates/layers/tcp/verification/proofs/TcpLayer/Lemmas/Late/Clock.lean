import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.SettleSpec

/-! # The host's clock is the clock of its log -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- The time of a call at `now`: the later of `now` and the host's clock. -/
theorem clock_of_rel (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (now : U64) :
    (tcpForm config key cookieKey deviceMtu).clock l now = max s.clock.val (callTime now) := by
  obtain ⟨kept, _, inv, -⟩ := rel
  rw [tcpForm, settle_clock_eq kept.allowed.2]
  refine ((resolution_clock _ _).trans (strict_clock _ _)).trans ?_
  rw [Rfc.clock, inv.toRel.clock_inv.clock_eq, max_comm]

end TcpTop
