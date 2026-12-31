import UdpLayer.Inv.CallRel
import UdpLayer.Top.RowsOk
import UdpLayer.Top.NewFacts
import UdpLayer.Top.NewSockets

/-! # The layer after `Udp::new` stands for the empty host -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `Udp::new` gives a state that stands for the empty host of `rfc/udp`, under the settings it was given. -/
theorem udp_new_related (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD} {s₀ : Udp X M P R AD}
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    ∃ n q tagged, StableCallRel mem (udpNewCfg mem host arenas s₀) (udpNewFacts mem host arenas) n s₀ [] [] q tagged := by
  have made := udp_new_made mem config host arenas s₀ start
  obtain ⟨n, _, sim, _⟩ := new_sim mem (rows_ok rows) config host arenas s₀ made.boot start
  exact ⟨n, _, [], .initial mem (made.layerFacts.coherent made.cfgOk (udp_new_sockets_free start)) (rows_ok rows) sim,
    fun _ _ present => by cases present⟩

end UdpLayerTop
