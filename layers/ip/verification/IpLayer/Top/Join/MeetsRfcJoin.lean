import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Top.Join.Retries

/-! # IP's top theorem with its retry calls (`ip_meets_rfc_join`)

`ip_meets_rfc` with one more fact of the relation it gives: IP's retry calls
in a join keep it (`ip_joinCalls`), over any lower layer whose `want_retry`
makes `want`'s change. A join over IP needs both of one relation
(`JoinLessons.Operations`), and `ip_meets_rfc` names its relation only
inside an existential. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- **IP layer top theorem, with IP's retry calls**: `ip_meets_rfc`, and its
relation is kept by IP's `deferred_for` and `lower_progress` in a join
(`JoinCalls`) over any lower layer whose `want_retry` makes `want`'s change. -/
theorem ip_meets_rfc_join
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
      Rel s₀ [] [] ∧
      Machines.Calls.MeetsRfc
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
          mem)
        ({ call := fun s now qy => match qy with
             | .maxSizes q => do
                 let x ← Ip.max_sizes4 mem s now q
                 ok (RfcFormIpReading.IpAnswer.sizes x, s)
             | .pathTooBig t => do
                 let s' ← Ip.path_too_big mem s now t
                 ok (RfcFormIpReading.IpAnswer.taken, s')
           admits := fun _ _ => True } :
        Machines.Calls.Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) RfcFormIpReading.IpCall
          RfcFormIpReading.IpAnswer)
        (FictionetSpec.Ip.Host.Whole.whole
          (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
            config.reassembly_timeout_ms config.loopback
            (addrs4.val.map fun e => (e.address, e.«prefix»))
            (addrs6.val.map fun e => (e.address, e.«prefix»))
            groups4.val groups6.val)
          RfcFormIpReading.ipHostChoices)
        RfcFormIpReading.ipReading
        RfcFormIpReading.ipMaxPacketLen
        RfcFormIpReading.ipBack
        RfcFormIpReading.ipBackUp
        Rel
        (fun rq n => n = rq.payload.val)
        (fun rd n => n = rd.bytes.val) true ∧
      ∀ {L Rd : Type}
        {lower : fictionet_core.layer.Layer L (fictionet_interface_packets.Frame U32) Rd
          fictionet_interface_datagrams.SendRefusal},
        (∀ {l l' : L} {now : U64} {q : fictionet_interface_packets.Frame U32} {w : U64},
          lower.want l now q = ok l' → lower.wake l' = ok w →
            ∃ r, lower.want_retry l now q = ok (r, l')) →
        Machines.Calls.JoinCalls lower
          (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
            mem).LayerInst
          (fun u h => ∃ l, Rel u l h) := by
  have hlaws : MemLaws mem :=
    { law4 := hA4, law6 := hA6, lawR4 := hR4, lawR6 := hR6, lawSl := hSl, lawRe := hRe, lawM := hMs,
      lawB := hMb, lawP4 := hP4, lawP6 := hP6 }
  obtain ⟨g4', g6', hb⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  have hto_half := hb.timeout_half
  let H := RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
    config.reassembly_timeout_ms config.loopback (addrs4.val.map fun e => (e.address, e.«prefix»))
    (addrs6.val.map fun e => (e.address, e.«prefix»)) groups4.val groups6.val
  have hH : HostsOf H config addrs4.val g4' g6' := fun held router =>
    (ipHostAt_groups_congr _ _ _ _ _ _ _ _ _ _ hb.groups4_any hb.groups6_any held router).symm
  refine ⟨IpRelHosts mem H config addrs4.val g4' g6' (fun _ => True),
    ⟨config, addrs6.val, by unfold GatewayOf; rfl, ip_built_rel hb (fun _ _ _ => trivial) hH rfl⟩, ?_⟩
  exact ⟨ip_meets_rfc_aux mem H config addrs4.val g4' g6' hH hto_half,
    fun want => ip_joinCalls mem H config addrs4.val g4' g6' (fun _ => True) want⟩

#print axioms ip_meets_rfc_join

end IpLayerTop
