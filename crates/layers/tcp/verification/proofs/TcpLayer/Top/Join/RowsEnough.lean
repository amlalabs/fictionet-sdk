import TcpLayer.Top.Join.SettleRel

/-! # The host never has fewer rows than the configuration asks for -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem rows_enough {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv}
    {h : List LayerEvSettle} (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧
      config.connections.val ≤ n.val := by
  obtain ⟨_, _, top, _⟩ := rel
  obtain ⟨_, _, rows, _, _⟩ := top.witness
  exact rows.1.count_ok.imp fun _ found => ⟨found.1, found.2.1⟩

#print axioms rows_enough

end TcpLayerTopJoin
