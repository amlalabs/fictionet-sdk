import StackProofs.Top.Driven.Call
import StackProofs.Top.Driven.IfaceChain
import IpLayer.Top.Pads
import LayerRfc.Form

/-! The IP header and wrap receipts used by a prepared transport send. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (ipLayer ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An IP offer supplies the same header before wrapping and requires no
extra padding on either medium. -/
theorem ip_ready_header_state {ip next : StackDriven.IpState R MB}
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (ready : (ipLayer R MB).header ip request = ok (.Now header, next)) :
    next = ip ∧ header.least = 0#usize := by
  obtain ⟨unchanged, zero⟩ := IpLayerPads.ready_header_state (ipMem R MB) ip next request header ready
  exact ⟨unchanged, UScalar.eq_of_val_eq zero⟩

/-- The live IP header law supplies the length of the wrap returned on
the transport's borrowed packet. -/
theorem ip_live_wrap_length
    {ip prepared next : StackDriven.IpState R MB} {tick : U64}
    {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    {packet wire : Slice U8}
    {IE IF IU IW IN IQ IA : Type} {api : Machines.Calls.Api (StackDriven.IpState R MB) IQ IA}
    {rfc : Machines.Rfc IE IF IU IW IN}
    {reading bound back backUp rel sized sizedDown waits arrival logs history}
    (spec : Machines.Calls.MeetsRfc (ipTakes R MB) api rfc
      reading bound back backUp rel sized sizedDown waits arrival)
    (live : rel ip logs history)
    (preparedHeader : (ipLayer R MB).header ip request = ok (.Now header, prepared))
    (fits : header.len.val ≤ packet.length)
    (size : sized request (packet.length - header.len.val))
    (wrapped : (ipLayer R MB).wrap prepared tick request packet = ok (next, wire)) :
    wire.length = packet.length := by
  obtain ⟨answer, staged, actual, _, _, ready, _⟩ := spec.header request live
  obtain ⟨rfl, sameState⟩ := Prod.mk.inj (Library.ok_inj (actual.symm.trans preparedHeader))
  subst staged
  obtain ⟨_, bytes, _, wrote, len, _⟩ := (ready header rfl).2.2.1 tick packet fits size
  obtain ⟨_, sameBytes⟩ := Prod.mk.inj (Library.ok_inj (wrote.symm.trans wrapped))
  exact sameBytes ▸ len

#print axioms ip_ready_header_state
#print axioms ip_live_wrap_length

end StackGlue.Poll
