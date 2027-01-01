import IpLayer.Top.OptionsAt4
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Write4
import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Lemmas.SpecFields.Recv4
import IpLayer.Lemmas.SpecFields.ProtoReply
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.SpecFields.WireFacts

/-! # IP layer proofs: V4 acquisition gate

This file: `acceptedAcquiring4_not_addressed`, `acceptedAcquiring4_whole`, `addr4_from_header`, `acquired4_gate`, `acquired4_gate_open`, `acquired4_accepted`, `datagram_acquiring_native`, `datagram4_readback_fields`, `datagram_acquiring_readback`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v4.datagram`, `v4.quoted`, `v4.reply_target_forbidden`, `v4.on_arrival_net`, `v4.handle_redirect` -/

/-- The header fields of the meaning `d` of `p` that acquisition reads, as `p` carries them. -/
private structure AcquisitionMeaningFields (p : List UInt8) (d : Ipv4Datagram) : Prop where
  mf : d.header.mf = v4MF p
  fragment_offset : d.header.fragmentOffset = BitVec.ofNat 13 (v4FragmentOffset p)
  protocol : d.header.protocol = BitVec.ofNat 8 (v4Protocol p)
  src : d.header.src = addr4 (source4 p)
  dst : d.header.dst = addr4 (destination4 p)

private theorem acquisition_meaning_fields (p : List UInt8) (d : Ipv4Datagram)
    (read : ipv4Meaning p = some d) :
    AcquisitionMeaningFields p d := by
  unfold ipv4Meaning at read
  dsimp only at read
  split at read
  · split at read
    · have eq := Option.some.inj read
      subst d
      constructor <;> simp [addr4, source4, destination4, beNat_slice4, v4Src, v4Dst]
    · cases read
  · cases read

theorem acceptedAcquiring4_not_addressed {cfg : HostConfig} {mode : Bool}
    {p : List UInt8} {link : StackBoundary.LinkCast}
    (accepted : AcceptedAcquiring4 cfg mode p link true) :
    ¬ Addressed4 cfg p link := by
  obtain ⟨accepted⟩ := accepted.fields
  have dst := (acquisition_meaning_fields p accepted.d accepted.meaning).dst
  intro addressed
  have destined := ((addressed4_iff cfg p link accepted.well_formed.fields.len_ge_20).mp addressed).1
  rw [← dst] at destined
  exact accepted.takes.fields.not_for_host destined

theorem acceptedAcquiring4_whole {cfg : HostConfig} {mode : Bool}
    {p : List UInt8} {link : StackBoundary.LinkCast}
    (accepted : AcceptedAcquiring4 cfg mode p link true) :
    Whole4 p := by
  obtain ⟨accepted⟩ := accepted.fields
  have fields := acquisition_meaning_fields p accepted.d accepted.meaning
  have takes := accepted.takes.fields
  have mf := fields.mf
  have offset := fields.fragment_offset
  refine ⟨mf.symm.trans takes.mf_clear, ?_⟩
  have off := takes.offset_zero
  rw [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at off
  · exact off
  · unfold v4FragmentOffset
    exact Nat.mod_lt _ (by decide)

theorem addr4_from_header (p : List UInt8) (i : Nat) (value : U32)
    (read : value.val = be32 p i) : addr4 (slice p i 4) = value.bv := by
  unfold addr4
  rw [beNat_slice4, ← read]
  apply BitVec.eq_of_toNat_eq
  simp [UScalar.bv_toNat]

private theorem unicast_top_iff (a : BitVec 32) :
    a.toNat / 2 ^ 28 < 14 ↔
      ¬ v4IsLimitedBroadcast a ∧ ¬ v4IsMulticast a ∧ ¬ v4IsClassE a := by
  have bound := a.isLt
  simp only [v4IsLimitedBroadcast, v4IsMulticast, v4IsClassE]
  constructor
  · intro high
    refine ⟨by omega, by omega, fun ⟨last, _⟩ => by omega⟩
  · intro ⟨notBig, notGroup, notClassE⟩
    by_contra bad
    have last : a.toNat / 2 ^ 28 = 15 := by omega
    exact notClassE ⟨last, notBig⟩

private theorem acquisition_scan_iff (e4 : List Cidr4) (s d : U32) (cfg : HostConfig)
    (loopback : Bool)
    (src : (hostAddresses cfg).directedBroadcast s.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val)
    (dst : (hostAddresses cfg).directedBroadcast d.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val)
    (own : (hostAddresses cfg).ownAddress s.bv ↔ ∃ e ∈ e4, e.address.val = s.val)
    (ordinary : (hostAddresses cfg).rejectOwnSource = true ↔ loopback = false) :
    e4.any (acquisitionRejects4 loopback s d) = false ↔
      (¬ (hostAddresses cfg).directedBroadcast s.bv ∧
        ¬ ((hostAddresses cfg).rejectOwnSource = true ∧ (hostAddresses cfg).ownAddress s.bv)) ∧
      ¬ (hostAddresses cfg).directedBroadcast d.bv := by
  rw [src, dst, own, ordinary]
  simp only [List.any_eq_false, acquisitionRejects4_true, PrefixRejects4]
  constructor
  · intro clear
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨entry, member, small, equal⟩
      exact clear entry member (Or.inl (Or.inl ⟨small, equal⟩))
    · rintro ⟨ordinaryLink, entry, member, equal⟩
      exact clear entry member (Or.inl (Or.inr ⟨ordinaryLink, equal⟩))
    · rintro ⟨entry, member, small, equal⟩
      exact clear entry member (Or.inr ⟨small, equal⟩)
  · rintro ⟨⟨noSrcBroadcast, noOwn⟩, noDstBroadcast⟩ entry member ((⟨small, equal⟩ | ⟨ordinaryLink, equal⟩) | ⟨small, equal⟩)
    · exact noSrcBroadcast ⟨entry, member, small, equal⟩
    · exact noOwn ⟨ordinaryLink, entry, member, equal⟩
    · exact noDstBroadcast ⟨entry, member, small, equal⟩

/-- The native acquisition gate reads the configured mode, unicast link,
whole UDP header and source and destination broadcast checks. -/
theorem acquired4_gate
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header)
    (link : fictionet_interface_packets.LinkCast) (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length) :
    v4.Host.acquired4 mem host h link = ok
      (decide ((match host.acquiring4 with | .No => false | .OnLink => true) = true ∧
        link = .Unicast ∧ h.protocol.val = 17 ∧ h.more_fragments = false ∧
        h.fragment_offset.val = 0 ∧ h.destination.val / 2 ^ 24 ≠ 0 ∧
        h.destination.val / 2 ^ 24 ≠ 127 ∧ h.destination.val / 2 ^ 28 < 14 ∧ h.destination.val ≠ 2852061183 ∧
        h.source.val / 2 ^ 28 ≠ 14 ∧ ¬ IpEffect.BroadcastEverywhere4 h.source ∧ h.source.val / 2 ^ 24 ≠ 127) &&
        !(addresses.val.take host.v4_len.val).any (acquisitionRejects4 host.config.loopback h.source h.destination)) := by
  unfold v4.Host.acquired4
  have frag : v4.is_fragment h = ok (h.more_fragments || (h.fragment_offset != 0#u16)) := rfl
  obtain ⟨high, highRun, highVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 28#i32) (by decide) (by decide))
  obtain ⟨octet, octetRun, octetVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 24#i32) (by decide) (by decide))
  have highValue : high.val = h.source.val / 2 ^ 28 := by
    rw [highVal, Nat.shiftRight_eq_div_pow]
    rfl
  have octetValue : octet.val = h.source.val / 2 ^ 24 := by
    rw [octetVal, Nat.shiftRight_eq_div_pow]
    rfl
  have proto : fictionet_layer_ip.UDP.val = 17 := by
    unfold fictionet_layer_ip.UDP
    rfl
  have offset : h.fragment_offset = 0#u16 ↔ h.fragment_offset.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have notLoop : octet = 127#u32 ↔ h.source.val / 2 ^ 24 = 127 := by
    rw [← octetValue]
    exact ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have group : high = 14#u32 ↔ h.source.val / 2 ^ 28 = 14 := by
    rw [← highValue]
    exact ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  obtain ⟨scan, scanRun, scanVal⟩ := ok_of_spec
    (acquired4_loop_spec host.config host.v4_len h.source h.destination addresses fits host.v4_len.val
      0#usize (by simp))
  have loopResult : v4.Host.acquired4_loop host.config host.v4_len h.source h.destination addresses 0#usize =
      ok (!(addresses.val.take host.v4_len.val).any (acquisitionRejects4 host.config.loopback h.source h.destination)) := by
    simpa [scanVal] using scanRun
  cases mode : host.acquiring4 <;> cases frame : link <;>
    simp [bind_ok, frag, IpEffect.is_unicast4_run, highRun, octetRun, read, loopResult,
      IpEffect.broadcast_everywhere4_run, proto, offset, notLoop, group, Bool.or_assoc, Bool.decide_and]
  split
  · rename_i bad
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp [Bool.and_eq_true]
    intro protoGood unfragmented offsetZero validDst dstNotLoop dstUnicast dstNotLocal srcNotGroup srcNotLimited
      srcNotLoop
    exfalso
    rcases bad with p | (mf | nonzero) | ni | si | sl | lp
    · exact p protoGood
    · rw [unfragmented] at mf; cases mf
    · exact nonzero offsetZero
    · exact dstNotLocal (ni validDst dstNotLoop dstUnicast)
    · exact srcNotGroup si
    · exact srcNotLimited sl
    · exact srcNotLoop lp
  · rename_i good
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    push Not at good
    have mfFalse : h.more_fragments = false := Bool.eq_false_iff.mpr good.2.1.1
    tauto

/-- The checks the native acquisition gate passed, by name. -/
structure AcquiredGateOpen (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_proto_ip.ipv4.Header) (link : fictionet_interface_packets.LinkCast)
    (addresses : Slice Cidr4) : Prop where
  enabled : (match host.acquiring4 with | .No => false | .OnLink => true) = true
  unicast : link = .Unicast
  udp : h.protocol.val = 17
  mf_clear : h.more_fragments = false
  offset_zero : h.fragment_offset.val = 0
  dst_not_zero : h.destination.val / 2 ^ 24 ≠ 0
  dst_not_loopback : h.destination.val / 2 ^ 24 ≠ 127
  dst_unicast : h.destination.val / 2 ^ 28 < 14
  dst_not_link_local_broadcast : h.destination.val ≠ 2852061183
  src_not_multicast : h.source.val / 2 ^ 28 ≠ 14
  src_not_broadcast_everywhere : ¬ IpEffect.BroadcastEverywhere4 h.source
  src_not_loopback : h.source.val / 2 ^ 24 ≠ 127
  allowed_prefixes : (addresses.val.take host.v4_len.val).any
    (acquisitionRejects4 host.config.loopback h.source h.destination) = false

/-- When the native acquisition gate passes, its checks, read by name. -/
theorem acquired4_gate_open
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header)
    (link : fictionet_interface_packets.LinkCast) (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length)
    (ran : v4.Host.acquired4 mem host h link = ok true) :
    AcquiredGateOpen host h link addresses := by
  have gate := acquired4_gate mem host h link addresses read fits
  rw [ran, Result.ok.injEq] at gate
  symm at gate
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at gate
  obtain ⟨⟨x_enabled, x_unicast, x_udp, x_mf_clear, x_offset_zero, x_dst_not_zero,
      x_dst_not_loopback, x_dst_unicast, x_dst_not_link_local, x_src_not_multicast, x_src_not_everywhere, x_src_not_loopback⟩,
      x_no_broadcast⟩ := gate
  exact ⟨x_enabled, x_unicast, x_udp, x_mf_clear, x_offset_zero, x_dst_not_zero,
      x_dst_not_loopback, x_dst_unicast, x_dst_not_link_local, x_src_not_multicast, x_src_not_everywhere, x_src_not_loopback,
      x_no_broadcast⟩

/-- On the fallback after ordinary address classification, the native
acquisition decision is exactly the IPv4 acquisition rule. -/
theorem acquired4_accepted
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take host.v4_len.val = e4)
    (loopback : host.config.loopback = c.loopback)
    (acquiring : Bool) (mode : acquiring = (match host.acquiring4 with | .No => false | .OnLink => true))
    (link : fictionet_interface_packets.LinkCast) (p : List UInt8)
    (hw : WellFormed4 p) (clean : Clean4 p)
    (d : Ipv4Datagram) (meaning : ipv4Meaning p = some d)
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) p (castOf link))
    (sourceVal : h.source.val = v4Src p) (destVal : h.destination.val = v4Dst p)
    (protocolVal : h.protocol.val = v4Protocol p) (more : h.more_fragments = v4MF p)
    (offsetVal : h.fragment_offset.val = v4FragmentOffset p) :
    v4.Host.acquired4 mem host h link ⦃ b =>
      b = true ↔ AcceptedAcquiring4 (hostOf c e4 e6 g4 g6) acquiring p (castOf link) true ⦄ := by
  rw [acquired4_gate mem host h link addresses read fits]
  simp only [WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', list]
  rw [← mode, loopback]
  let cfg := hostOf c e4 e6 g4 g6
  have model :=
    acquisition_meaning_fields p d meaning
  have modelMf := model.mf
  have modelOffset := model.fragment_offset
  have modelProtocol := model.protocol
  have modelSrc := model.src
  have modelDst := model.dst
  have srcBits : addr4 (source4 p) = h.source.bv :=
    addr4_from_header p 12 h.source sourceVal
  have dstBits : addr4 (destination4 p) = h.destination.bv :=
    addr4_from_header p 16 h.destination destVal
  have proto : d.header.protocol.toNat = h.protocol.val := by
    rw [modelProtocol, ← protocolVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt h.protocol)]
  have off : d.header.fragmentOffset.toNat = h.fragment_offset.val := by
    rw [modelOffset, BitVec.toNat_ofNat, offsetVal]
    unfold v4FragmentOffset
    omega
  have sourceBc :
      (hostAddresses cfg).directedBroadcast h.source.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = h.source.val := by
    change cfg.broadcast4 (natBytes 4 h.source.bv.toNat) = true ↔ _
    rw [UScalar.bv_toNat]
    exact broadcast4_hostOf_iff c e4 e6 g4 g6 h.source
  have destBc :
      (hostAddresses cfg).directedBroadcast h.destination.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = h.destination.val := by
    change cfg.broadcast4 (natBytes 4 h.destination.bv.toNat) = true ↔ _
    rw [UScalar.bv_toNat]
    exact broadcast4_hostOf_iff c e4 e6 g4 g6 h.destination
  have model : AcceptedAcquiring4 cfg acquiring p (castOf link) true ↔
      Ipv4AcquiringTakes (hostAddresses cfg) acquiring (decide (castOf link = .unicast)) d := by
    constructor
    · intro accepted
      obtain ⟨accepted⟩ := accepted.fields
      have same := Option.some.inj (accepted.meaning.symm.trans meaning)
      have take := accepted.takes
      rw [same] at take
      exact take
    · exact fun take => AcceptedAcquiring4Fields.spec {
        well_formed := hw, clean := clean, d := d, meaning := meaning, takes := take }
  have linkEq : castOf link = .unicast ↔ link = .Unicast := by cases link <;> simp [castOf]
  have sourceOwn : (hostAddresses cfg).ownAddress h.source.bv ↔
      ∃ entry ∈ e4, entry.address.val = h.source.val := by
    change cfg.local4 (natBytes 4 h.source.bv.toNat) = true ↔ _
    rw [UScalar.bv_toNat]
    exact local4_hostOf_iff c e4 e6 g4 g6 h.source
  have ordinaryLink : (hostAddresses cfg).rejectOwnSource = true ↔ c.loopback = false := by
    change (!c.loopback) = true ↔ _
    simp only [Bool.not_eq_true']
  have forwardSrc :
      ¬ Ipv4SourceInvalid (hostAddresses cfg) true h.source.bv ↔
      h.source.val / 2 ^ 28 ≠ 14 ∧ ¬ IpEffect.BroadcastEverywhere4 h.source ∧ h.source.val / 2 ^ 24 ≠ 127 ∧
        (¬ (hostAddresses cfg).directedBroadcast h.source.bv ∧
          ¬ ((hostAddresses cfg).rejectOwnSource = true ∧ (hostAddresses cfg).ownAddress h.source.bv)) := by
    simp only [Ipv4SourceInvalid, not_or, true_and, v4IsLoopback, v4IsLimitedBroadcast,
      v4IsMulticast, UScalar.bv_toNat, IpEffect.BroadcastEverywhere4, IpEffect.link_local_broadcast_bv]
    constructor
    · rintro ⟨lim, dir, linkLocal, mc, loop, own⟩
      exact ⟨mc, ⟨lim, linkLocal⟩, loop, dir, own⟩
    · rintro ⟨mc, ⟨lim, linkLocal⟩, loop, dir, own⟩
      exact ⟨lim, dir, linkLocal, mc, loop, own⟩
  change ((_ ∧ _) ↔ AcceptedAcquiring4 cfg acquiring p (castOf link) true)
  rw [model]
  unfold Ipv4AcquiringTakes
  simp only [decide_eq_true_eq, linkEq, proto, off, modelMf, ← more, modelSrc, modelDst,
    srcBits, dstBits, v4IsThisNetwork, v4IsLoopback, UScalar.bv_toNat, ne_eq, IpEffect.link_local_broadcast_bv, forwardSrc]
  rw [acquisition_scan_iff e4 h.source h.destination cfg c.loopback sourceBc destBc sourceOwn ordinaryLink]
  constructor
  · rintro ⟨⟨enabled, unit, pr, mf, frag, network, loop, high, dstLocal, srcMc, srcMax, srcLo⟩, noSrc, _⟩
    have sourceOk := forwardSrc.mpr ⟨srcMc, srcMax, srcLo, noSrc⟩
    have notDest : ¬ Ipv4DestinedForHost (hostAddresses cfg) true h.destination.bv := by
      intro addressed
      apply ordinary
      apply (addressed4_iff cfg p (castOf link) hw.fields.len_ge_20).mpr
      rw [srcBits, dstBits]
      exact ⟨addressed, sourceOk, by rw [unit]; simp [castOf]⟩
    have ⟨limited, multicast, classE⟩ := (unicast_top_iff h.destination.bv).mp high
    exact ⟨enabled, unit, pr, mf, frag, notDest, network, loop, multicast, limited, classE, dstLocal, srcMc,
      srcMax, srcLo, noSrc⟩
  · rintro ⟨enabled, unit, pr, mf, frag, notDest, network, loop, multicast, limited, classE, dstLocal, srcMc,
      srcMax, srcLo, noSrc⟩
    have high := (unicast_top_iff h.destination.bv).mpr ⟨limited, multicast, classE⟩
    have noDst : ¬ (hostAddresses cfg).directedBroadcast h.destination.bv := by
      intro broadcast
      apply notDest
      refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl broadcast)))⟩
      simpa only [v4IsLoopback, UScalar.bv_toNat, true_and] using loop
    exact ⟨⟨enabled, unit, pr, mf, frag, network, loop, high, dstLocal, srcMc, srcMax, srcLo⟩, noSrc, noDst⟩

/-- The delivery classification of an IPv4 datagram for its link and IP casts. -/
def datagramDelivery4 (cast : v4.Cast4) (link : fictionet_interface_packets.LinkCast) :
    fictionet_interface_datagrams.DatagramDelivery :=
  match link, cast with
  | .Broadcast, _ | .Unicast, .Broadcast => .Broadcast
  | .Multicast, _ | .Unicast, .Multicast => .Multicast
  | .Unicast, _ => .Unicast

/-- The source classification used by the IPv4 delivery path. -/
def datagramSource4 (source : U32) : fictionet_interface_datagrams.DatagramSource :=
  if source.val / 2 ^ 24 = 0 then .Unspecified else .Unicast

theorem datagram_source4_shift (source : U32) :
    ∃ top, source >>> 24#i32 = ok top ∧
      (if top = 0#u32 then ok .Unspecified else ok .Unicast) = ok (datagramSource4 source) := by
  obtain ⟨top, shifted, value, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := source) (y := 24#i32) (by decide) (by decide))
  have division : top.val = source.val / 2 ^ 24 := by
    rw [value, Nat.shiftRight_eq_div_pow]
    rfl
  have zero : top = 0#u32 ↔ source.val / 2 ^ 24 = 0 := by
    rw [← division]
    exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  refine ⟨top, shifted, ?_⟩
  simp only [datagramSource4, zero]
  split <;> rfl

/-- Acquisition preserves the wire destination without supplying a local
specific address or permitting a reply. -/
theorem datagram_acquiring_native
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_proto_ip.ipv4.Header)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8) :
    v4.datagram mem host h .Acquiring link pkt = ok
      { packet := pkt
        endpoints := .V4 h.source h.destination
        traffic_class := h.tos
        delivery := datagramDelivery4 .Acquiring link
        source_class := datagramSource4 h.source
        start := UScalar.cast .U32 h.header_len
        «end» := UScalar.cast .U32 h.total_len
        specific := .Acquiring
        link := link
        reply_allowed := false
        directed_broadcast := false
        source_directed_broadcast := false
        from_outside := true
        source_anycast := false
        options_start := 20#u8
        options_apart := 0#u16 } := by
  obtain ⟨_, hshift, hclass⟩ := datagram_source4_shift h.source
  obtain ⟨_, htop, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 28#i32) (by decide) (by decide))
  unfold v4.datagram v4.may_report4
  cases link <;> simp [hshift, htop, hclass, lift, datagramDelivery4, options_at4]

/-- What the datagram `datagram4 w` and the header `h` read of `w`, as the datagram handed
up records them. -/
structure Datagram4Readback (w : List UInt8) (h : fictionet_proto_ip.ipv4.Header) : Prop where
  source_bytes : source4 (datagram4 w) = source4 w
  destination_bytes : destination4 (datagram4 w) = destination4 w
  payload : slice (datagram4 w) (v4HeaderLen w) (v4TotalLength w - v4HeaderLen w) = payload4 w
  options : passedOptions4 (datagram4 w) = passedOptions4 w
  tos : v4Tos (datagram4 w) = v4Tos w
  header_len : (UScalar.cast .U32 h.header_len : U32).val = v4HeaderLen w
  total_len : (UScalar.cast .U32 h.total_len : U32).val = v4TotalLength w

theorem datagram4_readback_fields (w : List UInt8) (hw : WellFormed4 w)
    (h : fictionet_proto_ip.ipv4.Header) (hhl : h.header_len.val = v4HeaderLen w)
    (htl : h.total_len.val = v4TotalLength w) :
    Datagram4Readback w h := by
  have htl_le : v4TotalLength w ≤ w.length := hw.fields.total_le_len
  have h20_le : 20 ≤ v4TotalLength w := by have := hw.fields.ihl_ge_5; have := hw.fields.header_le_total; omega
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.fields.header_le_total
  have hsrc_w : source4 (datagram4 w) = source4 w := by
    unfold datagram4 source4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hdst_w : destination4 (datagram4 w) = destination4 w := by
    unfold datagram4 destination4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hhdr_w : header4 (datagram4 w) = header4 w := by
    have hihl_d : v4Ihl (datagram4 w) = v4Ihl w := by
      unfold v4Ihl datagram4; simp [byteAt, show 0 < v4TotalLength w by omega]
    unfold header4; unfold v4HeaderLen at hhl_le
    rw [hihl_d, datagram4, List.take_take, Nat.min_eq_left hhl_le]
  have htos_w : v4Tos (datagram4 w) = v4Tos w := by
    unfold v4Tos datagram4; simp [byteAt, show 1 < v4TotalLength w by omega]
  have hpay_w : slice (datagram4 w) (v4HeaderLen w) (v4TotalLength w - v4HeaderLen w) = payload4 w := by
    unfold datagram4 payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_le
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hopt_w : passedOptions4 (datagram4 w) = passedOptions4 w := by
    unfold passedOptions4; rw [hhdr_w]
  have hhl_u32 : (UScalar.cast .U32 h.header_len : U32).val = v4HeaderLen w := by
    rw [UScalar.cast_val_eq, hhl]; exact Nat.mod_eq_of_lt (by
      unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
      change v4Ihl w * 4 < 4294967296; omega)
  have htl_u32 : (UScalar.cast .U32 h.total_len : U32).val = v4TotalLength w := by
    rw [UScalar.cast_val_eq, htl]; exact Nat.mod_eq_of_lt (by
      have := IpLayerWire.beNat_lt w 2 2; unfold v4TotalLength be16
      change beNat w 2 2 < 4294967296; omega)
  exact {
    source_bytes := hsrc_w, destination_bytes := hdst_w, payload := hpay_w, options := hopt_w,
    tos := htos_w, header_len := hhl_u32, total_len := htl_u32 }

/-- An acquisition datagram is read with its original address in the IPv4
header and with no host-specific address. -/
theorem datagram_acquiring_readback
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (h : fictionet_proto_ip.ipv4.Header) (link : fictionet_interface_packets.LinkCast)
    (pkt : Slice U8) (w : List UInt8) (interfaces : List (List UInt8))
    (hw : WellFormed4 w) (hpkt : wire pkt.val = datagram4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (htos : h.tos.val = v4Tos w) (unicast : link = .Unicast)
    (srcNotMulticast : h.source.val / 2 ^ 28 ≠ 14) (srcNotLimited : h.source.val ≠ 2 ^ 32 - 1)
    (dstBelow : h.destination.val / 2 ^ 28 < 14)
    (dest : (cfg.broadcast4 (destination4 w) || zero4 (destination4 w)) = false)
    (source : cfg.broadcast4 (source4 w) = false) :
    ∃ dg, v4.datagram mem host h .Acquiring link pkt = ok dg ∧ dg.packet = pkt ∧
      ReadDatagram4 dg { received4 cfg w (castOf link) none interfaces with replyAllowed := false } := by
  have readback := datagram4_readback_fields w hw h hhl htl
  have hs := readback.source_bytes
  have hd := readback.destination_bytes
  have hp := readback.payload
  have ho := readback.options
  have ht := readback.tos
  have hstart := readback.header_len
  have hend := readback.total_len
  refine ⟨_, datagram_acquiring_native mem host h link pkt, rfl, ?_⟩
  apply ReadDatagram4Fields.spec
  unfold received4
  exact {
    source_eq := by rw [hpkt, hs]
    destination_eq := by rw [hpkt, hd]
    specific_eq := rfl
    bytes_eq := by rw [hpkt, hstart, hend, hp]
    options_eq := by rw [hpkt, ho]
    tos_eq := by rw [hpkt, ht]
    reply_allowed_eq := rfl
    directed_broadcast_eq := dest
    link_eq := rfl
    source_directed_broadcast_eq := source
    from_outside_eq := rfl
    source_anycast_eq := rfl
    endpoints := ⟨_, _, rfl⟩
    classified := fun nonacquiring => False.elim (nonacquiring rfl)
    wire := by
      subst unicast
      have ⟨four, from_, to_, tos⟩ := IpLayerWireFacts.datagram4_header_wire w hw pkt hpkt h hsrc hdst htos
      refine ⟨⟨four, from_, to_, tos, rfl, rfl⟩,
        ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      · rw [IpLayerWireFacts.delivery4_unicast_below h.source h.destination dstBelow]
        rfl
      · rw [IpLayerWireFacts.source_class4_unicast h.source h.destination srcNotLimited
          srcNotMulticast]
        rfl }

end IpLayerV4
