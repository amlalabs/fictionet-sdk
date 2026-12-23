import TcpLayer.Effect.Tcp.SetDeviceMtu
import TcpLayer.Top.Calls.Relation

/-! # `Tcp::set_device_mtu` with the MTU the host has

The stack makes the call before every poll. On the MTU the host started on it changes nothing. Another
MTU after the start is not covered. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- The device MTU the host already has changes nothing. -/
theorem set_device_mtu_same {mtu : U32} (same : s.device_mtu = mtu) :
    Tcp.set_device_mtu mem s mtu = ok s := by
  subst same
  exact TcpEffect.Tcp.set_device_mtu_eq mem s _

/-- The device MTU the host started on changes nothing, in every state. -/
theorem setDeviceMtu (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    Tcp.set_device_mtu mem s deviceMtu = ok s := by
  obtain ⟨_, _, base, _⟩ := rel
  exact set_device_mtu_same base.clock_inv.device_mtu_eq

end TcpTop
