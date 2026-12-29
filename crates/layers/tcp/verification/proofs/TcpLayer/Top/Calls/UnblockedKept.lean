import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ResolutionTrace

/-! # Telling TCP to go on keeps the host's relation, with nothing logged -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem TcpRel.unblocked (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok s') : TcpRel mem laws config key cookieKey deviceMtu s' l h := by
  obtain ⟨kept, _, base⟩ := rel
  obtain ⟨_, run', after⟩ := tcp_resolution_unblocked base (lasting_settledBefore l)
  obtain rfl := Library.ok_inj (run.symm.trans run')
  exact ⟨kept, _, after⟩

end TcpTop
