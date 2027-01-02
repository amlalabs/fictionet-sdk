import IpLayer.Step.Build
import IpLayer.Top.Rfc.IpRelCore
import IpLayer.Top.Rfc.Hosts

/-! # `Ip.build`'s state is related ct to the empty logs

The start of `ip_meets_rfc` and of the driven theorem (`Top/Driven`): the
state `Ip.build` gives is `IpRelCore`-related, at the configuration's host,
to no events and no calls, its runs from a start with `Ip.build`'s arena
counts. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **`Ip.build`'s state is related to the empty logs.** -/
theorem ip_built_rel
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {H : Whole.Hosts} {config : Config}
    {limits : memory.Limits}
    {addrs4 : Slice Cidr4} {addrs6 : Slice Cidr6} {groups4 : Slice U32} {groups6 : Slice U128}
    {s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {g4' : List U32} {g6' : List U128}
    {ct : Whole.State → Prop}
    (hb : IpBuilt mem config limits addrs4 addrs6 groups4 groups6 s₀ g4' g6')
    (hct : ∀ q₀, q₀.slots = s₀.reasm.count.val → q₀.ring = s₀.host.icmp.most.val →
      q₀.refused = Ip.Calls.refused mem s₀.host.icmp.bytes → ct q₀)
    (hH : HostsOf H config addrs4.val g4' g6') (grows : mem.MESSAGE_BYTES_GROW = ok true → H.grows₀)
    (hsix : H.six₀ = RfcFormIpReading.ipSixOf config.gateway6 (addrs6.val.map fun e => (e.address, e.«prefix»)))
    (hgw : H.gateway4₀ = RfcFormIpReading.ipGateway4 config.gateway4)
    (hlb : H.loopback₀ = config.loopback) (hto : H.timeout4₀ = config.reassembly_timeout_ms.val)
    (hslots : H.slots₀ = s₀.reasm.count.val) :
    IpRelCore mem H config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6' ct s₀ [] [] := by
  have hinv0 := hb.inv
  have hinv6_0 := hb.v6_inv
  have hnow0 := hb.now_zero
  have hicmp_pos := hb.icmp_pos
  have hslots_pos := hb.slots_pos
  let q₀ : Whole.State :=
    { initialWholeState s₀.reasm.count.val s₀.host.icmp.most.val s₀.host.path_mtu_entries.1.val
        s₀.host.path_mtu_entries.2.val (some s₀.reasm.data_max.val)
        (RfcFormIpReading.ipSixOf config.gateway6 (addrs6.val.map fun e => (e.address, e.«prefix»))) with
      gateway4 := RfcFormIpReading.ipGateway4 config.gateway4, loopback := config.loopback,
      timeout4 := config.reassembly_timeout_ms.val, refused := Ip.Calls.refused mem s₀.host.icmp.bytes }
  have hstart : IpLayerRuns.Start H q₀ :=
    ⟨initialWholeState_initial (pmtu4 := s₀.host.path_mtu_entries.1.val)
        (pmtu6 := s₀.host.path_mtu_entries.2.val) (arenaData4 := some s₀.reasm.data_max.val)
        (six := RfcFormIpReading.ipSixOf config.gateway6 (addrs6.val.map fun e => (e.address, e.«prefix»)))
        hslots_pos hicmp_pos,
      hsix.symm, hgw.symm, hlb.symm, hto.symm, hslots.symm⟩
  refine ⟨q₀,
    { runs := .start hstart (hct _ rfl rfl rfl) fun b => by
        by_cases inside : b < 64 <;>
          simp [IpLayerId4.hostIds, IpLayerId4.counters, hb.ident4_new, Std.Array.repeat, List.getD_eq_getElem?_getD,
            inside, -List.reduceReplicate]
      host := ⟨hostsOf_now hH (by unfold GatewayOf; rfl) hinv0.six hinv0.gateway4 hinv0.loopback hinv0.timeout4, grows,
        fun _ member => by cases member⟩
      inv := hinv0
      v6_entries := hinv6_0
      kept := ?_
      now_eq := ?_
      aged := by rw [hnow0]; rfl }⟩
  · exact
      { allowed := ⟨q₀, .nil hstart⟩
        below := rfl
        above := rfl
        up := .nil
        down := .nil }
  · rw [hnow0]; rfl

end IpLayerTop
