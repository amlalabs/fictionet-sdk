import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.Reasm6Delivers
import IpLayer.Top.Join.Retries

/-! # IP's top theorem with its retry calls (`ip_meets_rfc_join`)

`ip_meets_rfc` with one more fact of the relation it gives: IP's retry calls
in a join keep it (`ip_joinCalls`), over any lower layer whose `want_retry`
makes `want`'s change. The relation also identifies the state and history
used by the resolution callbacks. -/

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
    let hosts := RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
      config.reassembly_timeout_ms config.loopback
      (addrs4.val.map fun e => (e.address, e.«prefix»))
      (addrs6.val.map fun e => (e.address, e.«prefix»))
      groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true)
    ∃ g4 g6 Rel,
      Rel = IpRelHosts mem hosts config addrs4.val g4 g6 (StartRefused mem s₀) ∧
      Rel s₀ [] [] ∧ Ip.Calls.LossesRefused mem s₀ Rel ∧
      Machines.Calls.MeetsRfc
        (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
          mem)
        (IpLayerTop.ipTransportApi mem)
        (FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
          (FictionetSpec.Ip.Ipv4IdentificationCounted (EndpointsProofs.ipv4IdCounter
            (EndpointsProofs.foldKey config.ipv4_id_key) id4.BUCKETS.val))
          hosts RfcFormIpReading.ipHostChoices)
        RfcFormIpReading.ipReading
        RfcFormIpReading.ipMaxPacketLen
        RfcFormIpReading.ipBack
        RfcFormIpReading.ipBackUp
        Rel
        (fun rq n => n = rq.payload.val)
        (fun rd n => n = rd.bytes.val) true (fills := some fun rq => rq.options.len.val) ∧
      ∀ {L Rd : Type}
        {lower : fictionet_core.layer.Layer L (fictionet_interface_packets.Frame U32) Rd
          fictionet_interface_datagrams.SendRefusal},
        (∀ {l l' : L} {now : U64} {q : fictionet_interface_packets.Frame U32} {w : U64},
          lower.want l now q = ok l' → lower.wake l' = ok w →
            ∃ r, lower.want_retry l now q = ok (r, l')) →
        Machines.Calls.JoinCalls lower
          (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
            mem).LayerInst
          (fun u h => ∃ l, Rel u l h) := by
  intro H
  have hlaws : MemLaws mem :=
    { law4 := hA4, law6 := hA6, lawR4 := hR4, lawR6 := hR6, lawSl := hSl, lawRe := hRe, lawM := hMs,
      lawB := hMb, growsB := hGrow, lawP4 := hP4, lawP6 := hP6 }
  obtain ⟨g4', g6', hb⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  have hH : HostsOf H config addrs4.val g4' g6' := fun held router gateway4 _ _ =>
    (ipHostAt_groups_congr _ _ _ _ _ _ _ _ _ hb.groups4_any hb.groups6_any held router gateway4).symm
  refine ⟨g4', g6', _, rfl,
    ⟨config, ⟨addrs6.val, addrs6.val, []⟩, by unfold GatewayOf; rfl,
        ip_built_rel hb (fun _ _ _ => id) hH id rfl rfl rfl rfl (congrArg UScalar.val hb.slots_eq.symm)⟩, IpRelHosts.losses fun _ => id, ?_⟩
  exact ⟨ip_meets_rfc_exceptIds4 mem H config addrs4.val g4' g6' hH,
    fun want => ip_joinCalls mem H config addrs4.val g4' g6' (StartRefused mem s₀) want⟩

#print axioms ip_meets_rfc_join

end IpLayerTop
