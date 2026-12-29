import DhcpEngine.Lemmas.Client.Stage
import DhcpEngine.Lemmas.Client.Encode.Send

/-! # The octets of every message the client sends conform

`Inv.sent`: the encoder's `send_conforms_view` for a message `Client.message`
builds, from the client of a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpClientView

variable {B M O Q V W S E : Type} {OUT : Nat}
  {asRef : core.convert.AsRef B (Slice U8)} (cl : core.clone.Clone B)
  {inst : Memory M B O Q V W S} {EInst : Entropy E}

/-- A message built from the client's configuration, also with the 'xid'
`emit_selected` gives it, is encoded to octets that conform to its spec
message and fit its datagram. -/
theorem Inv.sent {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c built : Client B M O Q V W S} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))}
    (h : Inv asRef inst OUT EInst config vals entropy c g T) (same : built.config = c.config)
    {kind : Kind} {send : Send} (built_ : Client.message asRef cl inst built kind = ok send)
    (xid : Option U32) :
    let s := match xid with
      | none => send
      | some x => { send with xid := x }
    Dhcp.Conforms (bytesOf inst c s) (DhcpEngineSend.sendToMessage config vals.val s) ∧
      Dhcp.DatagramSizeOk (bytesOf inst c s) (DhcpEngineSend.sendToDest s) := by
  obtain rfl := h.config_eq
  have shaped := DhcpClientEncode.message_shaped asRef cl inst built kind send built_
  rw [same] at shaped
  cases xid with
  | none => exact DhcpClientEncode.send_conforms_view inst c vals h.values h.accepted send shaped
  | some x =>
    exact DhcpClientEncode.send_conforms_view inst c vals h.values h.accepted _
      (DhcpClientEncode.shaped_xid shaped x)

end DhcpClientView
