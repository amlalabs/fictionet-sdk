import UdpLayer.Lemmas.Queue

/-! # What waits to be sent on a socket whose sources were checked again -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The octets stay, and each datagram stays in its place with its source checked again. -/
theorem checked_view (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {sock next : Socket M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    {s4 : U32} {s6 : U128} {ad : AD} {a : UdpEffect.AddressLists} (reads : UdpEffect.ReadsAs mem.AddressListInst ad a)
    (run : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
      sock s4 s6 ad = ok next) :
    ∃ es' met', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        next.tx es' met' pay ∧ List.Forall₂ (QueueRechecked s4 s6 a) es es' := by
  obtain ⟨_, _, _, out⟩ := check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst _ metas sock view s4 s6 ad a reads
  cases Library.ok_inj (out.call.symm.trans run)
  exact ⟨_, _, out.view, out.rechecked⟩

end UdpLayerTop
