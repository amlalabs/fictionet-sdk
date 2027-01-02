import IpLayer.Top.Rfc.LossesRefused
import CoreProofs.Lemmas.StorageGrows
import IpLayer.Top.Rfc.ExceptIds4
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Step.Build
import IpLayer.Step.V6.Reasm
import IpLayer.Top.Rfc.IpMeetsRfcAux
import IpLayer.Top.Rfc.BuildRel
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP layer top theorem against `rfc/ip` (`Whole.wholeAnyIds4`)

This file: `ip_meets_rfc`, `reasm4_delivers_rfc`, `reasm6_delivers_rfc`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpLayerBuild
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Top theorem (`ip_meets_rfc`) -/

/-- **IP layer top theorem**: for every lawful storage instance and every
configuration accepted by `Ip.build`, the translated IP layer (`fictionet_layer_ip.Ip`)
meets `rfc/ip` (`Whole.wholeAnyIds4`) in the Form 2 call form (`Machines.Calls.MeetsRfc`).
The layer built has no static route and its calls add none, so the theorem covers
hosts without static routes.

The octets of the ICMP messages may be of a memory that grows and refuses. Then the host may lose a message for each refusal, and
`Ip.Calls.LossesRefused` ties each lost message to its own. With one that never grows the rules are those of a host that loses none
(`RfcFormIpReading.ipHostsOf_never_grows`, `Ip.Calls.LossesRefused.none`). -/
theorem ip_meets_rfc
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
        (fun rd n => n = rd.bytes.val) true (fills := some fun rq => rq.options.len.val) := by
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
        ip_built_rel hb (fun _ _ _ => id) hH id rfl rfl rfl rfl (congrArg UScalar.val hb.slots_eq.symm)⟩, IpRelHosts.losses fun _ => id, ?_⟩
  exact ip_meets_rfc_exceptIds4 mem H config addrs4.val g4' g6' hH

theorem ipInv_with_changes
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (changes : U64) :
    IpInv mem c e4 e6 g4 g6
      { s with host := { s.host with six := { s.host.six with changes } } } q :=
  { hinv with
    pmax := hinv.pmax.frame rfl rfl rfl
    six :=
      { hinv.six with
        configured := by simpa [configuredOf, placesOf] using hinv.six.configured }
    sixFit := ⟨hinv.sixFit.valid, hinv.sixFit.limit, hinv.sixFit.arena, hinv.sixFit.mtu⟩ }

/-- Changing only the IPv6 configuration change counter `six.changes` on an
`Ip.build` state preserves `ip_meets_rfc`: neither the RFC state nor `IpInv`
reads that counter. The relation is IP's `IpRelHosts` for the built
host, so a join can use what that relation keeps (`IpRelHosts.take_failed_v6`). -/
theorem ip_meets_rfc_with_changes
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
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀))
    (changes : U64) :
    ∃ Rel,
      Rel { s₀ with host := { s₀.host with six := { s₀.host.six with changes } } } [] [] ∧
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
      ∃ g4 g6, Rel = IpRelHosts mem
        (RfcFormIpReading.ipHostsOf config.gateway4 config.gateway6 config.hop_limit config.mtu
          config.reassembly_timeout_ms config.loopback
          (addrs4.val.map fun e => (e.address, e.«prefix»))
          (addrs6.val.map fun e => (e.address, e.«prefix»))
          groups4.val groups6.val limits.slots.val (mem.MESSAGE_BYTES_GROW = ok true))
        config addrs4.val g4 g6 (fun _ => True) := by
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
  obtain ⟨q₀, hrel⟩ :=
    ip_built_rel hb (fun _ _ _ _ => trivial) hH id rfl rfl rfl rfl (congrArg UScalar.val hb.slots_eq.symm)
  refine ⟨IpRelHosts mem H config addrs4.val g4' g6' (fun _ => True),
    ⟨config, ⟨addrs6.val, addrs6.val, []⟩, by unfold GatewayOf; rfl,
      ⟨q₀, { hrel with inv := ipInv_with_changes hrel.inv changes }⟩⟩, ?_⟩
  exact ⟨ip_meets_rfc_exceptIds4 mem H config addrs4.val g4' g6' hH, g4', g6', rfl⟩


/-! ## Direct RFC 791 / RFC 8200 / RFC 3168 reassembly delivery theorems

Standalone positive delivery theorems for IPv4 (`v4.reassembled` + `Ip.held`)
and IPv6 (`v6.reassembled` + `Ip.held`) with zero `crates/layers/ip/verification/`
constants in their statements (passes `#rfc_acceptance` Check 2) and universal
over all configurations accepted by `Ip.build` (zero fixed MTU/buffer literals). -/

/-- **Positive RFC 791 / RFC 3168 IPv4 reassembly delivery theorem (`reasm4_delivers_rfc`)**:
universal over arbitrary host configurations accepted by `Ip.build`, memory
layouts, and fragment sets. When a completed IPv4 reassembly slot holds a
deliverable transport datagram that Total Length can count (`hfit`, RFC 791
section 3.1), `v4.reassembled` MUST hold (never silently
drop) and `Ip.held` MUST deliver the reassembled datagram satisfying
`FictionetSpec.Ip.Ipv4Reassembly`. -/
theorem reasm4_delivers_rfc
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
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀))
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hhost : s.host = s₀.host)
    (now : U64) (atIdx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (fs : List Ipv4Datagram) (first last : Ipv4Datagram) (hdr : Bytes)
    (hdm_le : s.reasm.data_max.val ≤ U16.max + 1)
    (hdm_mod : s.reasm.data_max.val % 8 = 0)
    (hhold_none : s.reasm.holding = s.reasm.count)
    (hat : atIdx.val < s.reasm.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hcnt_le : s.reasm.count.val ≤ ss.length)
    (hblen : s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ bs.length)
    (hvl : atIdx.val < ss.val.length)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (htot_le : (ss.val[atIdx.val]'hvl).total.val ≤ s.reasm.data_max.val)
    (h20 : 20 ≤ (ss.val[atIdx.val]'hvl).head.val)
    (h60 : (ss.val[atIdx.val]'hvl).head.val ≤ 60)
    (hfit : (ss.val[atIdx.val]'hvl).head.val + (ss.val[atIdx.val]'hvl).total.val ≤ U16.max)
    (hhdr_eq :
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      RfcFormIpReading.ipWire (bs.val.slice (off + 128 - (ss.val[atIdx.val]'hvl).head.val) (off + 128)) = hdr)
    (hihl : v4Ihl hdr * 4 = hdr.length)
    (hecn_fold : (ss.val[atIdx.val]'hvl).ecn.val =
      (fs.map (fun f => f.header.tos.toNat % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn_nomix : ¬ (0 ∈ fs.map (fun f => f.header.tos.toNat % 4) ∧
      3 ∈ fs.map (fun f => f.header.tos.toNat % 4)))
    (hfs_valid : ∀ f ∈ fs, ¬ Ipv4Whole f ∧ ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f)
    (hfs_same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv4Datagram a b)
    (hfirst_in : first ∈ fs) (hfirst0 : fragStart first = 0)
    (hfirst_m : ipv4Meaning (hdr ++ first.payload) = some first)
    (hlast_in : last ∈ fs) (hlast_mf : last.header.mf = false)
    (hlast_end : fragEnd last = (ss.val[atIdx.val]'hvl).total.val)
    (hbody_cov : ∀ k < (ss.val[atIdx.val]'hvl).total.val, ∃ f ∈ fs,
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      fragStart f ≤ k ∧ k < fragEnd f ∧
      (RfcFormIpReading.ipWire (bs.val.slice (off + 128) (off + 128 + (ss.val[atIdx.val]'hvl).total.val)))[k]? =
        f.payload[k - fragStart f]?)
    (hdeliver : ∀ code < 4,
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      let host := RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
        config.reassembly_timeout_ms config.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val
      let full := reassembledEcn4 hdr (ss.val[atIdx.val]'hvl).total.val code ++
        RfcFormIpReading.ipWire (bs.val.slice (off + 128) (off + 128 + (ss.val[atIdx.val]'hvl).total.val))
      Accepted4 host full (RfcFormIpReading.ipCastOf (ss.val[atIdx.val]'hvl).cast) ∧
      v4Protocol full ≠ 1 ∧
      host.upper4 (v4Protocol full) = true) :
    ∃ s' pr dg d,
      v4.reassembled mem s now atIdx = ok (.Held, s') ∧
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held mem s' =
        ok (some (.Upward (.Transport pr dg))) ∧
      ipv4Meaning (RfcFormIpReading.ipWire dg.packet.val) = some d ∧
      Ipv4Reassembly fs d := by
  have hlaws : MemLaws mem :=
    { law4 := hA4, law6 := hA6, lawR4 := hR4, lawR6 := hR6, lawSl := hSl, lawRe := hRe, lawM := hMs,
      lawB := hMb, growsB := hGrow, lawP4 := hP4, lawP6 := hP6 }
  obtain ⟨g4', g6', hb⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  have hcfg_eq := hb.host_eq
  have hinv0 := hb.inv
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv0.addr4
  have hdm65 : s.reasm.data_max.val ≤ 65536 := by
    have : U16.max = 65535 := by simp [U16.max, U16.numBits]
    omega
  have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; omega
  have hhead_rw : slotHeadBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).head.val =
      bs.val.slice (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128 -
        (ss.val[atIdx.val]'hvl).head.val)
        (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128) := by
    unfold slotHeadBytes slotBase slotBytesNat; rw [hceil]
  have hdata_rw : slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val =
      bs.val.slice (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128)
        (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128 +
          (ss.val[atIdx.val]'hvl).total.val) := by
    unfold slotDataBytes slotBase slotBytesNat; rw [hceil]
  have hres := IpLayerV4.reasm4_delivers_internal mem config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6'
    s now atIdx s4 ss bs fs first last hdr
    (by rw [hhost]; exact hinv0.cfgEq) hinv0.cfgOk (by rw [hhost]; exact hinv0.none_taken4)
    (by rw [hhost]; exact hs4) (by rw [hhost]; exact hs4le) (by rw [hhost]; exact hs4eq)
    (by rw [hhost]; exact hinv0.groups4Len) (by rw [hhost]; exact hinv0.groups4Take)
    hSl hRe hdm65 hdm_mod hhold_none hat hss hbs hcnt_le hblen hvl hv4 htot_ne htot_le
    h20 h60 (by have : U16.max = 65535 := by simp [U16.max, U16.numBits]
                omega)
    (by rw [hhead_rw, ← ipWire_eq_wire]; exact hhdr_eq) hihl
    hecn_fold hecn_nomix hfs_valid hfs_same hfirst_in hfirst0 hfirst_m hlast_in hlast_mf hlast_end
    (fun k hk => by rw [hdata_rw, ← ipWire_eq_wire]; exact hbody_cov k hk)
    (fun code hcode => by
      dsimp only
      rw [hdata_rw, ← ipWire_eq_wire, hcfg_eq, ← ipCastOf_eq]
      exact hdeliver code hcode)
  exact hres

/-- **Positive RFC 8200 / RFC 3168 IPv6 reassembly delivery theorem (`reasm6_delivers_rfc`)**:
universal over arbitrary host configurations accepted by `Ip.build`, memory
layouts, and fragment sets. When a completed IPv6 reassembly slot holds a
deliverable transport datagram, `v6.reassembled` MUST hold (never silently
drop) and `Ip.held` MUST deliver the reassembled datagram satisfying
`FictionetSpec.Ip.Ipv6Reassembly`. -/
theorem reasm6_delivers_rfc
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
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀))
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (atIdx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (fs : List Ipv6Fragment) (first last : Ipv6Fragment)
    (hdm_le : s.reasm.data_max.val ≤ U16.max + 1)
    (hdm_mod : s.reasm.data_max.val % 8 = 0)
    (hhold_none : s.reasm.holding = s.reasm.count)
    (hat : atIdx.val < s.reasm.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hcnt_le : s.reasm.count.val ≤ ss.length)
    (hblen : s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ bs.length)
    (hvl : atIdx.val < ss.val.length)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hhd_128 : (ss.val[atIdx.val]'hvl).head.val ≤ 128)
    (htot_le : (ss.val[atIdx.val]'hvl).total.val ≤ s.reasm.data_max.val)
    (h40 : 40 ≤ first.perFragment.length)
    (hhead_eq : (ss.val[atIdx.val]'hvl).head.val = first.perFragment.length)
    (hhdr_eq :
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      RfcFormIpReading.ipWire (bs.val.slice (off + 128 - (ss.val[atIdx.val]'hvl).head.val) (off + 128)) =
        first.perFragment)
    (hfield_eq : (ss.val[atIdx.val]'hvl).field.val = first.nhField)
    (hfield_pos : first.nhField = 6 ∨ (40 ≤ first.nhField ∧ first.nhField < first.perFragment.length))
    (hnext_eq : (ss.val[atIdx.val]'hvl).next.val = first.nextHeader)
    (hpl_fit : first.perFragment.length - 40 + last.stop ≤ U16.max)
    (hecn_fold : (ss.val[atIdx.val]'hvl).ecn.val =
      (fs.map (fun f => v6TrafficClass f.perFragment % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn_nomix : ¬ (0 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4) ∧
      3 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4)))
    (hfirst_in : first ∈ fs) (hfirst0 : first.offset = 0)
    (hlast_in : last ∈ fs) (hlast_more : last.more = false)
    (hlast_stop : last.stop = (ss.val[atIdx.val]'hvl).total.val)
    (hfs_same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv6Packet a b)
    (hfs_no_ov : ∀ (i j : Nat) (a b : Ipv6Fragment), i ≠ j → fs[i]? = some a → fs[j]? = some b →
      ¬ Ipv6Overlap false a b)
    (hfs_le : ∀ f ∈ fs, f.stop ≤ last.stop)
    (hfs_last_eq : ∀ f ∈ fs, f.more = false → f.stop = last.stop)
    (hfs_cov : ∀ k < last.stop, ∃ f ∈ fs, f.start ≤ k ∧ k < f.stop)
    (hfs_win : ∀ a ∈ fs, ∀ b ∈ fs, b.arrival ≤ a.arrival + 60)
    (hbody_match : ∀ f ∈ fs,
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      slice (RfcFormIpReading.ipWire (bs.val.slice (off + 128) (off + 128 + (ss.val[atIdx.val]'hvl).total.val)))
        f.start f.data.length = f.data)
    (hdeliver : ∀ code < 4,
      let off := atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8)
      let host := RfcFormIpReading.ipHostOf config.gateway4 config.gateway6 config.hop_limit config.mtu
        config.reassembly_timeout_ms config.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val
      let plOrig := first.perFragment.length - 40 + last.stop
      let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
        (natBytes 2 plOrig)
      let hdr := overwrite base 1
        [UInt8.ofNat (byteAt base 1 / 64 * 64 + code * 16 + byteAt base 1 % 16)]
      let full := hdr ++
        RfcFormIpReading.ipWire (bs.val.slice (off + 128) (off + 128 + (ss.val[atIdx.val]'hvl).total.val))
      ∃ pr pos, Accepted6 host full pr pos ∧
        pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ host.upper6 pr = true) :
    ∃ s' pr dg,
      v6.reassembled mem s now atIdx = ok ((.Held, none), s') ∧
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held mem s' =
        ok (some (.Upward (.Transport pr dg))) ∧
      Ipv6Reassembly false fs (RfcFormIpReading.ipWire dg.packet.val) := by
  have hlaws : MemLaws mem :=
    { law4 := hA4, law6 := hA6, lawR4 := hR4, lawR6 := hR6, lawSl := hSl, lawRe := hRe, lawM := hMs,
      lawB := hMb, growsB := hGrow, lawP4 := hP4, lawP6 := hP6 }
  obtain ⟨g4', g6', hb⟩ :=
    ip_build_spec mem hlaws config limits arenas addrs4 addrs6 groups4 groups6 s₀ start
  have hcfg_eq := hb.host_eq
  have hinv0 := hb.inv
  have hdm65 : s.reasm.data_max.val ≤ 65536 := by
    have : U16.max = 65535 := by simp [U16.max, U16.numBits]
    omega
  have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; omega
  have hhead_rw : slotHeadBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).head.val =
      bs.val.slice (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128 -
        (ss.val[atIdx.val]'hvl).head.val)
        (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128) := by
    unfold slotHeadBytes slotBase slotBytesNat; rw [hceil]
  have hdata_rw : slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val =
      bs.val.slice (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128)
        (atIdx.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) + 128 +
          (ss.val[atIdx.val]'hvl).total.val) := by
    unfold slotDataBytes slotBase slotBytesNat; rw [hceil]
  exact IpLayerV6.reasm6_delivers_internal mem config addrs4.val ⟨addrs6.val, addrs6.val, []⟩ g4' g6'
    s now atIdx ss bs fs first last hinv0.cfgOk hSl hRe hdm65 hdm_mod hhold_none hat
    hss hbs hcnt_le hblen hvl hv6 htot_ne hhd_128 htot_le h40 hhead_eq
    (by rw [hhead_rw, ← ipWire_eq_wire]; exact hhdr_eq)
    hfield_eq hfield_pos hnext_eq hpl_fit hecn_fold hecn_nomix
    hfirst_in hfirst0 hlast_in hlast_more hlast_stop hfs_same hfs_no_ov hfs_le hfs_last_eq
    hfs_cov hfs_win
    (fun f hf => by rw [hdata_rw, ← ipWire_eq_wire]; exact hbody_match f hf)
    (fun code hcode => by
      dsimp only
      rw [hdata_rw, ← ipWire_eq_wire, hcfg_eq]
      exact hdeliver code hcode)


end IpLayerTop
