import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.FrameWritten
import LinkLayer.Top.HeaderLength
import LinkLayer.Top.Reading
import StackProofs.Effect.Tx.LinkIpChain

/-! The IP payload boundary through a literal native Link header and wrap. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- A successful native Link header gives the exact payload offset of the
returned medium, even when it records a neighbour hint. -/
theorem native_link_header_payload_offset {before staged : lm.State}
    {rq : fictionet_interface_packets.Frame U32}
    {hd : layer.Header fictionet_interface_frames.Device}
    (header : lm.takes.LayerInst.header before rq = ok (.Now hd, staged)) :
    hd.len.val = (match staged.medium with | .Ethernet => 14 | .Ip => 0) := by
  rw [(LinkLayerTop.Later.header header).medium]
  exact LinkLayerTop.header_len header

/-- The literal native wrap preserves the input length and the bytes beyond
the prepared Link header. The IPv6 neighbour update is part of the same wrap. -/
theorem native_link_wrap_keeps_payload {staged after : lm.State}
    {now : U64} {rq : fictionet_interface_packets.Frame U32} {input output : Slice U8}
    {offset : Nat} (offsetOf : offset = (match staged.medium with | .Ethernet => 14 | .Ip => 0))
    (room : offset ≤ input.length)
    (wrapped : lm.takes.LayerInst.wrap staged now rq input = ok (after, output)) :
    output.length = input.length ∧ output.val.drop offset = input.val.drop offset := by
  refine ⟨(LinkLayerTop.Written.wrap wrapped).length, ?_⟩
  have kept := LinkLayerTop.wrap_keeps_packet wrapped
  subst offsetOf
  cases medium : staged.medium with
  | Ip => rw [medium] at kept; rw [kept]
  | Ethernet => rw [medium] at kept room; exact kept room

#print axioms native_link_header_payload_offset
#print axioms native_link_wrap_keeps_payload

end StackGlue.Poll
