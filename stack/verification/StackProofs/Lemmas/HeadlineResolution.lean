import LayerJoin.ChainIngress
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

#print axioms link_ip_resolution

end StackHeadlineJoin
