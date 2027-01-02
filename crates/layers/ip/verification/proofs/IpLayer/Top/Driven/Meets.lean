import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Step.Driven.TickRel
import IpLayer.Step.Driven.ExpireRel
import IpLayer.Top.Rfc.Hosts

/-! # IP as the fused stack drives it

`ip_meets_rfc` gives a relation with `Ip.build`'s state related to the
empty logs and IP meeting `rfc/ip`. The fused stack also calls two things
that are not `Takes`, `Layer` or API calls, and its own facts read two
native fields of IP; the driven theorem needs them for the same relation:

* `Host::path_mtu_clock` (which `Stack::advance_clock` calls) keeps the
  relation, the log grown by events at the call's clock that take nothing,
  and on time (`ip_tick_keeps`);
* `Ip::expire` at a time not before IP's clock returns and keeps it the
  same way (`ip_expire_keeps`);
* a related IP's clock is its log's latest time, and its configuration
  (so its MTU) the one it was built with. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerBuild IpLayerTop IpLayerDriven
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerDriven

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **IP as the fused stack drives it.** For every lawful storage instance
and every configuration `Ip.build` accepts, one relation: `Ip.build`'s
state is related to the empty logs; IP meets `rfc/ip` (as in
`ip_meets_rfc`); `Host::path_mtu_clock` and `Ip::expire` (at a time not
before IP's clock) keep it, their events at the call's clock and on time;
and a related IP's clock is its log's latest time and its configuration
the one it was built with. -/
theorem ip_driven_meets_rfc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hA4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      mem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      mem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      mem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      mem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessagesSliceMessageInst
      mem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      mem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hGrow : Machines.Storage.GrowsLawful mem.MESSAGE_BYTES_GROW mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      mem.more_message_bytes)
    (hP4 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      mem.coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      mem.coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (config : Config) (limits : memory.Limits)
    (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (addrs4 : Slice Cidr4) (addrs6 : Slice Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀)) :
    ∃ Rel,
      Rel s₀ [] [] ∧ Ip.Calls.LossesRefused mem s₀ Rel ∧
      Machines.Calls.MeetsRfc
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
          mem)
        (IpLayerTop.ipTransportApi mem)
        (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                  (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                    config.reassembly_timeout_ms config.loopback
                    (addrs4.val.map fun e => (e.address, e.«prefix»))
                    (addrs6.val.map fun e => (e.address, e.«prefix»))
                    groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                  RfcFormIpReading.ipHostChoices)
        RfcFormIpReading.ipReading
        RfcFormIpReading.ipMaxPacketLen
        RfcFormIpReading.ipBack
        RfcFormIpReading.ipBackUp
        Rel
        (fun rq n => n = rq.payload.val)
        (fun rd n => n = rd.bytes.val) true (fills := some fun rq => rq.options.len.val) ∧
      (∀ {s l h} (now : U64) {host'}, Rel s l h → Host.path_mtu_clock mem s.host now = ok host' →
        ∃ es, Rel { s with host := host' } (l ++ es) h ∧
          (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                    (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                      config.reassembly_timeout_ms config.loopback
                      (addrs4.val.map fun e => (e.address, e.«prefix»))
                      (addrs6.val.map fun e => (e.address, e.«prefix»))
                      groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                    RfcFormIpReading.ipHostChoices).At
            ((FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                      (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                        config.reassembly_timeout_ms config.loopback
                        (addrs4.val.map fun e => (e.address, e.«prefix»))
                        (addrs6.val.map fun e => (e.address, e.«prefix»))
                        groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                      RfcFormIpReading.ipHostChoices).clock l now) es ∧
          Machines.Calls.OnTime
            (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                      (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                        config.reassembly_timeout_ms config.loopback
                        (addrs4.val.map fun e => (e.address, e.«prefix»))
                        (addrs6.val.map fun e => (e.address, e.«prefix»))
                        groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                      RfcFormIpReading.ipHostChoices) l es
            ((FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                      (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                        config.reassembly_timeout_ms config.loopback
                        (addrs4.val.map fun e => (e.address, e.«prefix»))
                        (addrs6.val.map fun e => (e.address, e.«prefix»))
                        groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                      RfcFormIpReading.ipHostChoices).clock l now)
            ((FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                      (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                        config.reassembly_timeout_ms config.loopback
                        (addrs4.val.map fun e => (e.address, e.«prefix»))
                        (addrs6.val.map fun e => (e.address, e.«prefix»))
                        groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                      RfcFormIpReading.ipHostChoices).clock l now)) ∧
      (∀ {s l h} (now : U64), Rel s l h → s.host.now.val ≤ now.val →
        ∃ s' es, Ip.expire mem s now = ok s' ∧ Rel s' (l ++ es) h ∧
          (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                    (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                      config.reassembly_timeout_ms config.loopback
                      (addrs4.val.map fun e => (e.address, e.«prefix»))
                      (addrs6.val.map fun e => (e.address, e.«prefix»))
                      groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                    RfcFormIpReading.ipHostChoices).At
            ((FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                      (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                        config.reassembly_timeout_ms config.loopback
                        (addrs4.val.map fun e => (e.address, e.«prefix»))
                        (addrs6.val.map fun e => (e.address, e.«prefix»))
                        groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                      RfcFormIpReading.ipHostChoices).clock l now) es ∧
          Machines.Calls.OnTime
            (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                      (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                        config.reassembly_timeout_ms config.loopback
                        (addrs4.val.map fun e => (e.address, e.«prefix»))
                        (addrs6.val.map fun e => (e.address, e.«prefix»))
                        groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                      RfcFormIpReading.ipHostChoices) l es
            ((FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                      (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                        config.reassembly_timeout_ms config.loopback
                        (addrs4.val.map fun e => (e.address, e.«prefix»))
                        (addrs6.val.map fun e => (e.address, e.«prefix»))
                        groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                      RfcFormIpReading.ipHostChoices).clock l now)
            ((FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                      (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                        config.reassembly_timeout_ms config.loopback
                        (addrs4.val.map fun e => (e.address, e.«prefix»))
                        (addrs6.val.map fun e => (e.address, e.«prefix»))
                        groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                      RfcFormIpReading.ipHostChoices).clock l now)) ∧
      (∀ {s l h}, Rel s l h →
        s.host.now.val =
          (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
                    (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
                      config.reassembly_timeout_ms config.loopback
                      (addrs4.val.map fun e => (e.address, e.«prefix»))
                      (addrs6.val.map fun e => (e.address, e.«prefix»))
                      groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
                    RfcFormIpReading.ipHostChoices).latest l ∧
        GatewayOf config s.host.config) := by
  have hlaws : MemLaws mem :=
    { law4 := hA4, law6 := hA6, lawR4 := hR4, lawR6 := hR6, lawSl := hSl, lawRe := hRe, lawM := hMs,
      lawB := hMb, growsB := hGrow, lawP4 := hP4, lawP6 := hP6 }
  obtain ⟨g4', g6', hb⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  let H := RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
    config.reassembly_timeout_ms config.loopback (addrs4.val.map fun e => (e.address, e.«prefix»))
    (addrs6.val.map fun e => (e.address, e.«prefix»)) groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true)
  have hH : HostsOf H config addrs4.val g4' g6' := fun held router gateway4 _ _ =>
    (ipHostAt_groups_congr _ _ _ _ _ _ _ _ _ hb.groups4_any hb.groups6_any held router gateway4).symm
  refine ⟨IpRelHosts mem H config addrs4.val g4' g6' (StartRefused mem s₀),
    ⟨config, ⟨addrs6.val, addrs6.val, []⟩, by unfold GatewayOf; rfl,
        ip_built_rel hb (fun _ _ _ => id) hH id rfl rfl rfl rfl (congrArg UScalar.val hb.slots_eq.symm)⟩, IpRelHosts.losses fun _ => id,
    ip_meets_rfc_exceptIds4 mem H config addrs4.val g4' g6' hH,
    fun now _ rel run => ?_, fun now rel hle => ?_, fun rel => ?_⟩
  · obtain ⟨c, e6, hc, rel⟩ := rel
    obtain ⟨es, rel', at', on⟩ := ip_tick_keeps mem H c addrs4.val e6 g4' g6' now rel run
    have rel'' : IpRelHosts mem H config addrs4.val g4' g6' (StartRefused mem s₀) _ _ _ := ⟨c, e6, hc, rel'⟩
    exact ⟨es, rel'', by rw [ipRfcIds4_clock]; exact at', by rw [ipRfcIds4_clock]; exact rel''.onTime_ids4 on⟩
  · obtain ⟨c, e6, hc, rel⟩ := rel
    obtain ⟨s', es, run, rel', -, at', on, -⟩ :=
      ip_expire_keeps mem H c addrs4.val e6 g4' g6' now rel hle
    have rel'' : IpRelHosts mem H config addrs4.val g4' g6' (StartRefused mem s₀) _ _ _ := ⟨c, e6, hc, rel'⟩
    exact ⟨s', es, run, rel'', by rw [ipRfcIds4_clock]; exact at', by rw [ipRfcIds4_clock]; exact rel''.onTime_ids4 on⟩
  · obtain ⟨c, e6, hc, q, hrq⟩ := rel
    exact ⟨by rw [ipRfcIds4_latest]; exact hrq.now_eq, by rw [hrq.inv.cfgEq]; exact hc⟩

end IpLayerDriven
