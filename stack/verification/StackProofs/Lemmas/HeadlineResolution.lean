import LayerJoin.ChainResolution
import IpLayer.Top.Rfc.IpRelDeferred
import LinkLayer.Top.Join.ResolutionFailure

/-! # Resolution at the Link and IP join -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls

set_option autoImplicit false

namespace StackHeadlineJoin

/-- The Link-IP join reads the resolution from Link's incomplete entry.
IP retains the corresponding history events around its default callbacks. -/
theorem link_ip_resolution
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (linkConfig : _root_.Link.Calls.Config) (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (okTime : U64 → Prop) :
    JoinResolution
      (fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        LinkLayerState.Mem)
      (fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem)
      (fun s h => ∃ l, LinkLayerTop.TopRel linkConfig s l h)
      (fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h)
      okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro s h _ token _ ⟨l, related⟩
    exact ⟨s, rfl, l, related.record_failed token.val⟩
  resolving := by
    rintro s h request ⟨l, related⟩
    obtain ⟨token, read, after⟩ := related.resolving_v6 request
    exact ⟨token, s, read, l, after⟩
  waiting := by
    rintro _ _ _ s next _ _ _ _ _ _ token _ _ deferred ⟨l, related⟩ _ _ _
    exact ⟨s, next, rfl, deferred, l, related.record_waiting token.val⟩

/-- At the outer join, taking a failed token from the Link-IP chain
clears IP's slot and records the token in the chain's outward history. -/
theorem link_ip_take_failed
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 Lesson Q A : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (linkRel : LinkLayerState.ArrayLink → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q A
      fictionet_interface_datagrams.SendRefusal) → Prop)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (tells : fictionet_core.layer.Told LinkLayerState.ArrayLink Lesson)
    (learns : fictionet_core.layer.Learns (fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) Lesson) :
    let lo :=
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        LinkLayerState.Mem
    let up :=
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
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
    (linkRel : LinkLayerState.ArrayLink → List (Ev
      (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q A
      fictionet_interface_datagrams.SendRefusal) → Prop)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (tells : fictionet_core.layer.Told LinkLayerState.ArrayLink Lesson)
    (learns : fictionet_core.layer.Learns (fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) Lesson) :
    let lo :=
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
        LinkLayerState.Mem
    let up :=
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
        mem
    let ipRel := fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h
    ∀ {api bound backM backU sizeAbove sizeBelow okTime due accepts}
      (_ipLawful : Lawful up api bound backM backU ipRel sizeAbove sizeBelow okTime due accepts)
      (_inside : JoinResolution lo up linkRel ipRel okTime)
      {s h} (request : fictionet_interface_datagrams.IpSend U32 Unit),
      ChainInv lo up linkRel ipRel s h → ∃ token next,
        (chainT up lo tells learns).LayerInst.resolving_v6 s request = ok (token, next) ∧
        ChainInv lo up linkRel ipRel next (h ++ token.toList.map fun t => Ev.resolving t.val) := by
  intro lo up ipRel api bound backM backU sizeAbove sizeBelow okTime due accepts ipLawful inside s h request related
  exact chain_resolving (tells := tells) (learns := learns) ipLawful inside.resolving
    (fun {ip _} _ related => ⟨none, ip, rfl, by simpa using related⟩) request related

#print axioms link_ip_resolution
#print axioms link_ip_take_failed
#print axioms link_ip_outer_resolving

end StackHeadlineJoin
