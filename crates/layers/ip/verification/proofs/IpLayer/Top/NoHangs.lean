import IpLayer.Top.Rfc.LossesRefused
import IpLayer.Step.Build
import IpLayer.Top.Rfc.BuildRel
import IpLayer.Top.NoHangs.Rel
import IpLayer.Top.Rfc.ExceptIds4

/-! # IP does not hang

`ip_no_hangs`: on the hypotheses of `ip_meets_rfc`, a relation `Ip.build`'s
state is related by, the meeting of `rfc/ip` word for word as
`ip_meets_rfc` states it, and on the states it relates
`Machines.Calls.NoHangs` with `ipTicks` silent moves at one time: the
reassembly slots `Ip.build` set, 8192 for each ICMP place, and one
(`Top/NoHangs/Rel.lean`). The relation is `IpRelCore` with its runs from
a start with those counts: every spec step keeps them
(`IpLayerRuns.runs_counts`), so every related state has them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpLayerBuild IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- IP's bound on silent moves at one time: from the reassembly slots and the
ICMP places of the IP `Ip.build` made. The message in a place leaves in at most
8192 frames, and the layer below refuses each by itself. -/
def ipTicks (s₀ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  s₀.reasm.count.val + 8192 * s₀.host.icmp.count.val + 1

/-- **IP does not hang.** For every lawful storage instance and every
configuration `Ip.build` accepts: a relation `Ip.build`'s state is related
by, IP meeting `rfc/ip` (as `ip_meets_rfc`), and on the related states
`Machines.Calls.NoHangs` with `ipTicks` silent moves. -/
theorem ip_no_hangs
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
      Machines.Calls.NoHangs
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
          mem)
        (fun s => ∃ l h, Rel s l h) (ipTicks s₀) := by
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
  refine ⟨IpRelHosts mem H config addrs4.val g4' g6'
      (fun q => (q.slots = s₀.reasm.count.val ∧ q.ring = s₀.host.icmp.most.val) ∧ StartRefused mem s₀ q),
    ⟨config, ⟨addrs6.val, addrs6.val, []⟩, by unfold GatewayOf; rfl,
        ip_built_rel hb (fun q₀ slots ring refused => ⟨⟨slots, ring⟩, refused⟩) hH id rfl rfl rfl rfl (congrArg UScalar.val hb.slots_eq.symm)⟩, IpRelHosts.losses fun _ => And.right, ?_⟩
  have places : s₀.host.icmp.count.val = s₀.host.icmp.most.val + s₀.reasm.count.val := hb.inv.placesFrozen
  unfold ipTicks
  rw [places]
  exact ⟨ip_meets_rfc_exceptIds4 mem H config addrs4.val g4' g6' hH,
    IpLayerNoHangs.ip_rel_no_hangs mem H config addrs4.val g4' g6'
      s₀.reasm.count.val s₀.host.icmp.most.val hH fun _ => And.left⟩

#print axioms ip_no_hangs

end IpLayerTop
