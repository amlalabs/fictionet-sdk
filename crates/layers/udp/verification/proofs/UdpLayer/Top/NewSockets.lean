import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Sim.New
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Top.LayerFacts
import UdpLayer.Top.SocketsMade

/-! # The facts of `rfc/udp` are coherent for a layer `Udp::new` makes

No socket the table begins with is bound, and each has no memory or holds the least a host must be able to receive. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

/-- The facts of a layer that begins with such sockets are coherent. -/
theorem LayerFactsOf.coherent {c : Cfg} {facts : Udp.Host.Facts} (rules : LayerFactsOf c facts) (cfg : CfgOk c)
    (free : ∀ s ∈ facts.sockets, Udp.Host.HoldsLeast s.octets ∧ s.port = none) : facts.Coherent :=
  factsCoherent_of_cfg cfg facts rules.settings free rules.max_send_options rules.host_addresses rules.send_tunnel_ports
    rules.local_fragmentation rules.send_facts rules.host (by rw [rules.ephemeral]; exact ephemeralFacts_permitted)
    fun k ports req => by rw [rules.ephemeral, rules.ephemeral_draw]; exact ephemeralDrawOf_valid _ k ports req

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

theorem udp_new_sockets_free {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD}
    {udp : Udp X M P R AD} (new : Udp.new mem config host arenas = ok (some udp)) :
    ∀ s ∈ socketsMade mem arenas.rows, Udp.Host.HoldsLeast s.octets ∧ s.port = none := by
  obtain ⟨_, _, n, takes, _⟩ := new_start mem new
  intro s there
  obtain ⟨k, below, rfl⟩ := List.getElem_of_mem there
  have inside : k < n.val := by rwa [socketsMade_length takes.count] at below
  have is : (UScalar.ofNatCore k (Nat.lt_trans inside n.hBounds) : Usize).val = k := UScalar.ofNatCore_val_eq _
  obtain ⟨_, _, read, reads, fit⟩ := takes.queues _ (is.symm ▸ inside)
  have made := socketsMade_get takes.count (is.symm ▸ inside) read reads.rx_payload
  rw [is, List.getElem?_eq_getElem below] at made
  rw [Option.some.inj made]
  exact ⟨fit.size.imp And.right And.right, rfl⟩

end UdpLayerTop
