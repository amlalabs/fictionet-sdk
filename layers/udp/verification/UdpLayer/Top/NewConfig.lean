import UdpLayer.Top.NewFacts

/-! # What `Udp::new` makes, read off a configuration the layer stands on

`udp_new_made_of_config`: a configuration `c` the constructed layer stands on (`SimConfig`), with
the layer's key and bootstrap mode, is the one its arguments give (`udpNewCfg`), and `UdpNewMade`
holds of it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem udp_new_made_of_config {config : memory.Config} {host : memory.HostConfig}
    {arenas : memory.Arenas X M P R AD} {s : Udp X M P R AD} {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts}
    (start : Udp.new mem config host arenas = ok (some s)) (made : facts = udpNewFacts mem config host arenas)
    (model : LayerFactsOf c facts)
    (slots : c.slotCount = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst arenas.rows)
    (stands : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses s.send_error s.send_error_at)
    (key : s.ephemeral_key = c.ephemeralKey) (boot : s.bootstrap.mode = c.boot) :
    c = udpNewCfg mem config host arenas s ∧ UdpNewMade mem config host arenas s c facts :=
  udp_new_made_of_fields mem config host arenas s c facts start made model slots stands.source4 stands.source6
    stands.size4_max stands.size6_max stands.addresses key boot

end UdpLayerTop
