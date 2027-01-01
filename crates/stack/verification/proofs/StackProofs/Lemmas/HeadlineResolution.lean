import StackProofs.Acceptance.OnMemory
import LayerJoin.ChainResolution
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Top.Pads
import LinkLayer.Top.Deps.Crossed
import LinkLayer.Top.Resolving
import UdpLayer.Top.Join.Resolution

/-! # Resolution at the Link and IP join -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackHeadlineJoin

/-- The Link-IP join reads the resolution from Link, whose query keeps Link's relation and logs its answer.
IP retains the corresponding history events around its default callbacks. -/
theorem link_ip_resolution
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {linkRel : lm.State → List _root_.Link.Calls.Ev → LinkLayerForm.LinkCrossed → Prop}
    (linkResolving : ∀ {s l h}, linkRel s l h → ∀ request, ∃ token,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 lm.mem s
        request = ok (token, s) ∧
      linkRel s l (h ++ token.toList.map fun t => Ev.resolving t.val))
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (okTime : U64 → Prop) :
    JoinResolution
      (fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        lm.mem)
      (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
        mem)
      (fun s h => ∃ l, linkRel s l h)
      (fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h)
      okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, related⟩
    exact ⟨s, rfl, l, related.record_failed token.val⟩
  resolving := by
    rintro s h request ⟨l, related⟩
    obtain ⟨token, read, after⟩ := linkResolving related request
    exact ⟨token, s, read, l, after⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ _ deferred kept _ _ _
    obtain ⟨log, related⟩ := kept
    exact ⟨s, next, rfl, deferred, log, related.record_waiting token.val⟩

/-- At the outer join, taking a failed token from the Link-IP chain
clears IP's slot and records the token in the chain's outward history. -/
theorem link_ip_take_failed
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 Lesson Q A : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (linkRel : lm.State → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q A
      fictionet_interface_datagrams.SendRefusal) → Prop)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (tells : fictionet_core.layer.Told lm.State Lesson)
    (learns : fictionet_core.layer.Learns (fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) Lesson) :
    let lo :=
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        lm.mem
    let up :=
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
        mem
    let ipRel := fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h
    ∀ {s h}, ChainInv lo up linkRel ipRel s h → ∃ token next,
      (chainT up lo tells learns).LayerInst.take_failed_v6 s = ok (token, next) ∧
        ChainInv lo up linkRel ipRel next (h ++ token.toList.map fun t => Ev.failedUp t.val) := by
  intro lo up ipRel s h related
  apply chain_take_failed (tells := tells) (learns := learns) ?_ related
  rintro _ _ ⟨log, ipRelated⟩
  obtain ⟨token, next, took, advanced⟩ := ipRelated.take_failed_v6
  exact ⟨token, next, took, log, advanced⟩

/-- The network chain answers the outer join with the Link token. IP's
own resolution callback answers no token and leaves its relation intact. -/
theorem link_ip_outer_resolving
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 Lesson Q A : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (linkRel : lm.State → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q A
      fictionet_interface_datagrams.SendRefusal) → Prop)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (tells : fictionet_core.layer.Told lm.State Lesson)
    (learns : fictionet_core.layer.Learns (fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) Lesson) :
    let lo :=
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        lm.mem
    let up :=
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
        mem
    let ipRel := fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h
    ∀ {api bound backM backU sizeAbove sizeBelow okTime due accepts}
      {fills : Option (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading → Nat)}
      (_ipLawful : Lawful up api bound backM backU ipRel sizeAbove sizeBelow okTime due accepts (fills := fills))
      (_inside : JoinResolution lo up linkRel ipRel okTime)
      {s h} (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading),
      ChainInv lo up linkRel ipRel s h → ∃ token next,
        (chainT up lo tells learns).LayerInst.resolving_v6 s request = ok (token, next) ∧
        ChainInv lo up linkRel ipRel next (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  intro lo up ipRel api bound backM backU sizeAbove sizeBelow okTime due accepts fills ipLawful inside s h request related
  exact chain_resolving (tells := tells) (learns := learns) ipLawful inside.resolving
    (fun {ip _} _ related => ⟨none, ip, rfl, by simpa using related⟩) request related

/-- The network chain takes the token actually stored by IP. The empty
slot is read as no failure, so every delivered token is nonzero. -/
theorem link_ip_failed_token
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 Lesson : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tells : fictionet_core.layer.Told lm.State Lesson)
    (learns : fictionet_core.layer.Learns (fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) Lesson) :
    let lo :=
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        lm.mem
    let up :=
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
        mem
    ∀ {s next token},
      (chainT up lo tells learns).LayerInst.take_failed_v6 s = ok (some token, next) →
      s.upper.failed_v6 = token ∧ token ≠ 0#u128 := by
  intro lo up s next token taken
  change fictionet_core.layer.Chain.Insts.Fictionet_coreLayerLayer.take_failed_v6
    up up.LayerInst lo tells learns s = _ at taken
  unfold fictionet_core.layer.Chain.Insts.Fictionet_coreLayerLayer.take_failed_v6 at taken
  have read := IpEffect.ip_take_failed_v6_effect mem s.upper
  change up.LayerInst.take_failed_v6 s.upper = _ at read
  simp only [read, Std.bind_ok, Std.uncurry_apply_pair] at taken
  have answer := (Prod.mk.inj (Library.ok_inj taken)).1
  split at answer
  · cases answer
  · rename_i nonzero
    obtain rfl := Option.some.inj answer
    exact ⟨rfl, nonzero⟩

/-- A positive answer from the network chain identifies a nonzero
Link token for the IPv6 request IP prepared. -/
theorem link_ip_resolution_token
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 Lesson : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tells : fictionet_core.layer.Told lm.State Lesson)
    (learns : fictionet_core.layer.Learns (fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) Lesson) :
    let lo :=
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        lm.mem
    let up :=
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
        mem
    ∀ {s next token} (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading),
      (chainT up lo tells learns).LayerInst.resolving_v6 s request = ok (some token, next) →
      token ≠ 0#u128 ∧ ∃ address, request.destination = .V6 address := by
  intro lo up s next token request reported
  change fictionet_core.layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
    up up.LayerInst lo tells learns s request = _ at reported
  unfold fictionet_core.layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 at reported
  obtain ⟨⟨out, prepared⟩, read, reported⟩ := Library.bind_ok_inv reported
  simp only [Std.uncurry_apply_pair] at reported
  cases out with
  | Never _ => cases (Prod.mk.inj (Library.ok_inj reported)).1
  | Later =>
    dsimp only at reported
    have noToken : up.LayerInst.resolving_v6 prepared request = ok (none, prepared) := rfl
    simp only [noToken, Std.bind_ok, Std.uncurry_apply_pair] at reported
    cases (Prod.mk.inj (Library.ok_inj reported)).1
  | Now hd =>
    dsimp only at reported
    obtain ⟨answer, resolve, exactToken⟩ := LinkLayerTop.resolving_v6_answers s.lower hd.requested
    change lo.LayerInst.resolving_v6 s.lower hd.requested = ok (answer, s.lower) at resolve
    simp only [resolve, Std.bind_ok, Std.uncurry_apply_pair] at reported
    obtain ⟨nonzero, _, hop, _⟩ :=
      exactToken token (Prod.mk.inj (Library.ok_inj reported)).1
    refine ⟨nonzero, ?_⟩
    cases family : request.destination with
    | V6 address => exact ⟨address, rfl⟩
    | V4 address =>
      obtain ⟨_, sameHop⟩ := IpLayerPads.ipv4_header_hop mem s.upper prepared request hd family read
      rw [sameHop] at hop
      cases hop

/-- A token from the network chain comes from an IPv6 transport request:
IP preserves the family of a forwarded IPv4 request and Link only reports
IPv6 resolutions. -/
theorem link_ip_resolution_is_ipv6
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 Lesson : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tells : fictionet_core.layer.Told lm.State Lesson)
    (learns : fictionet_core.layer.Learns (fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) Lesson) :
    let lo :=
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        lm.mem
    let up :=
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
        mem
    ∀ {s next token} (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading),
      (chainT up lo tells learns).LayerInst.resolving_v6 s request = ok (some token, next) →
      ∃ address, request.destination = .V6 address :=
  fun request reported => (link_ip_resolution_token mem tells learns request reported).2

/-- The network chain's resolution answer identifies the IPv6 packet
whose prepared UDP socket is marked and deferred. -/
theorem udp_waiting_on_link_ip
    {MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6 Lesson X M P R AD : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tells : fictionet_core.layer.Told lm.State Lesson)
    (learns : fictionet_core.layer.Learns (fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb P4 P6) Lesson)
    {udpMem : fictionet_layer_udp.memory.Memory X M P R AD}
    (metadata : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : UdpLayerSim.Cfg} {facts : Udp.Host.Facts} {n : Usize} :
    let lo :=
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        lm.mem
    let ip :=
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
        ipMem
    let udp := fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal udpMem
    let related := fun s h => ∃ l q tagged, UdpLayerTop.StableCallRel udpMem c facts n s l h q tagged
    ∀ {net net' s₀ h₀ s h now hd} (token : U128),
      (chainT ip lo tells learns).LayerInst.resolving_v6 net hd.requested = ok (some token, net') →
      related s₀ h₀ → udp.prepare s₀ now = ok (some hd, s) → related s h →
      ∃ marked deferred,
        udp.waiting_for_v6 s token = ok marked ∧ udp.deferred marked now = ok deferred ∧
        related deferred (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  intro lo ip udp related net net' s₀ h₀ s h now hd token read before prepared ready
  obtain ⟨agree, write, past, noneBack⟩ := rows
  have rowLaw : UdpLayerSim.RowsOk udpMem.fictionet_corelayerRowsSelf_RowsSocketInst :=
    ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  exact UdpLayerTop.udp_resolution_waiting (.of_chain metadata) (.of_chain payload) rowLaw token before prepared
    (link_ip_resolution_is_ipv6 ipMem tells learns hd.requested read) ready

#print axioms udp_waiting_on_link_ip
#print axioms link_ip_failed_token
#print axioms link_ip_resolution_token
#print axioms link_ip_resolution_is_ipv6
#print axioms link_ip_resolution
#print axioms link_ip_take_failed
#print axioms link_ip_outer_resolving

end StackHeadlineJoin
