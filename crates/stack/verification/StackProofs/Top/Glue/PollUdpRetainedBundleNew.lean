import StackProofs.Top.Glue.PollUdpRetainedBundleState
import UdpLayer.Step.New
import UdpLayer.Top.CallForm

/-! # The state `Udp::new` builds is a retained state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsNew (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Constructor witness from actual `Udp.new`: establishes
`RetainedUdpBundleRel mem c₀ facts₀ n s₀ [] []` directly from `Udp.new`,
matching `udpConfiguredStableRel_of_new`. -/
theorem retainedUdpBundleRel_of_new
    (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsLawful (uRowsNew mem))
    (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas UM U P Rows Addr) (s₀ : UdpState)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts),
      facts₀ = Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
        config.payload_bytes host.ephemeral_key
        (Udp.Host.udpSlotCount (uRowsNew mem) arenas.rows) ephemeral_draw ∧
      LayerFactsOf c₀ facts₀ ∧
      FactsMatchesBase facts₀ c₀ ∧
      c₀.slotCount = Udp.Host.udpSlotCount (uRowsNew mem) arenas.rows ∧
      RetainedUdpBundleRel mem c₀ facts₀ n s₀ [] [] := by
  have captured := new_configures_bootstrap mem config host arenas s₀ start
  set b := s₀.bootstrap.mode
  have hb : mem.BOOTSTRAP = ok b := captured
  intro v4 v6 s4
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨n, hcfg, hsim0, hreads, cleared⟩ := new_sim mem rows config host arenas s₀ hb start
  set ad : UdpEffect.AddressLists :=
    { v4 := Udp.Host.readOr (mem.AddressListInst.ipv4 arenas.addresses) (Slice.new U32),
      v6 := Udp.Host.readOr (mem.AddressListInst.ipv6 arenas.addresses) (Slice.new U128),
      any_ip := Udp.Host.readOr (mem.AddressListInst.any_ip arenas.addresses) false }
  have hv4eq : v4 = ad.v4.val := by
    show Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) [] = _
    rw [hreads.ipv4]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v4 : Result _) = pure ad.v4 from rfl, map_pure]; rfl)
  have hv6eq : v6 = ad.v6.val := by
    show Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) [] = _
    rw [hreads.ipv6]
    exact Udp.Host.readOr_ok _ (by
      rw [show (ok ad.v6 : Result _) = pure ad.v6 from rfl, map_pure]; rfl)
  rw [hv4eq, hv6eq]
  set c₀ : Cfg :=
    { s4 := s4, s6 := host.source6, z4 := host.size4_max, z6 := host.size6_max,
      cap := config.payload_bytes.val, ephemeralKey := host.ephemeral_key,
      slotCount := Udp.Host.udpSlotCount (uRowsNew mem) arenas.rows,
      addrs := ad, boot := b }
  set facts₀ : Udp.Host.Facts :=
    Udp.Host.udpLayerFacts s4 host.source6 ad.v4.val ad.v6.val
      host.size4_max host.size6_max config.payload_bytes host.ephemeral_key
      (Udp.Host.udpSlotCount (uRowsNew mem) arenas.rows) ephemeral_draw
  have hlf : LayerFactsOf c₀ facts₀ :=
    udpLayerFacts_eq (uRowsNew mem) config host arenas s4 ad b (new_any_ip_off mem config host arenas s₀ start)
  have hcoh : facts₀.Coherent :=
    factsCoherent_of_cfg hcfg facts₀ hlf.settings hlf.send_buffer hlf.max_send_options
      hlf.host_addresses hlf.send_tunnel_ports hlf.local_fragmentation hlf.send_facts hlf.host
      (by rw [hlf.ephemeral]; exact ephemeralFacts_permitted)
      (fun k ports req => by rw [hlf.ephemeral, hlf.ephemeral_draw]; exact ephemeralDrawOf_valid c₀.ephemeralKey k ports req)
  have rcr0 := ResolutionCallRel.initial mem hcoh hsim0 cleared
  have run0 : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) []
      { res := { udp := { host := { ports := [] } } }, live := none } :=
    .nil ⟨hcoh, rfl⟩
  have kept0 : Kept (retainedUdpForm facts₀ c₀) udpPullReading [] [] :=
    ⟨⟨_, run0⟩, rfl, rfl, .nil, .nil⟩
  have body0 : UdpSizeNormalBody mem c₀ s₀ { udp := { host := { ports := [] } } } [] n [] :=
    ⟨rcr0.sim, rcr0.agrees, rcr0.queueMap, rcr0.heads, rcr0.fifo, rcr0.tailsReady, rcr0.tagPresent,
      rcr0.emptyReady⟩
  refine ⟨c₀, n, facts₀, rfl, hlf, factsMatchesBase_of_layerFactsOf hlf, rfl,
    { res := { udp := { host := { ports := [] } } }, live := none }, [],
    ⟨run0, kept0, body0.toRetained ?_, fun _ _ hmem => by cases hmem⟩⟩
  intro j sock hj hRow
  obtain ⟨es, met, pay, hTx⟩ := (body0.fifo j sock hj hRow).tx
  exact ⟨es, met, pay, hTx.view, by simpa using hTx.sends.length_eq, fun k _ hkp => by cases hkp⟩

#print axioms retainedUdpBundleRel_of_new

end StackGlue.Poll
