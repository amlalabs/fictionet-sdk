import TcpLayer.Top.Calls.Relation

/-! # On the record of a connection the peer never answered, no segment was put off but a SYN -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

theorem TcpRel.heard_first {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (nm : Nat) :
    HeardFirst (subLog nm (toHostLog (project l))) :=
  let ⟨_, _, base⟩ := rel
  base.1.toRel.opened.heard nm

#print axioms TcpRel.heard_first

end TcpTop
