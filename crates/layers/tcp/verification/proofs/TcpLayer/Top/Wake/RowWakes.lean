import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Top.Calls.Relation

/-! # The wake of the host is one for each connection -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {w : U64} {nm : Nat}

theorem row_wakes (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w) : RowWakes mem s nm w := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := inv.witness
  exact fun _ _ slot _ open_ => (wake_row rows.rows inv.toRel.host_queue slot open_ run).1

end TcpTop
