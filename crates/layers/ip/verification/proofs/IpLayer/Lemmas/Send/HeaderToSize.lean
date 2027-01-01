import IpLayer.Effect.HeaderTo
import IpLayer.Lemmas.Queue.Front

/-! # The header of a send asks the layer below for the header's octets and the payload -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

theorem header_to_size {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)} {len : Usize} {most : U32}
    {hop : Option fictionet_core.addresses.Address} (bounded : len.val ≤ 40)
    (run : header_to request len most hop = ok (.Now head)) :
    head.requested.tos = request.tos ∧ head.len = len ∧ head.requested.bytes.val = head.len.val + request.payload.val ∧
      request.payload.val ≤ most.val := by
  cases (header_to_effect _ _ _ _ _).mp run with
  | now within length sum =>
    obtain ⟨cast, value⟩ := IpLayerQueue.length_u32_ok len (by scalar_tac)
    cases Library.ok_inj (length.symm.trans cast)
    have added := UScalar.add_equiv (UScalar.cast .U32 len) request.payload
    rw [sum] at added
    exact ⟨rfl, rfl, added.2.1.trans (by rw [value]), Nat.le_of_not_lt within⟩

end IpLayerTop
