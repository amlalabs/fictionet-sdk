import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckEcnSync
import TcpLayer.Lemmas.Frame.DeviceMssSync

/-! # `device_mss_sync` of the row a `<SYN,ACK>` establishes

`agree` sets the send MSS to Eff.snd.MSS, at most `min(SendMSS, device MSS)` less the
Timestamps option when agreed (`synAck_smss_le`), and SYN-SENT took the `<SYN,ACK>` only
with that send MSS nonzero (arrive.rs `arrive_syn_sent` resets when `send_mss_for` is 0;
`SynAckRowFacts.send_room`). So the send MSS and the option fit the device MSS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSynSentEstLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentEstFields

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

theorem synAck_device_mss_sync {c : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg rtt kact row)
    (hrm : c.incarnation.agreed.receive_mss = TcpEffect.deviceMss c.incarnation.ends.network deviceMtu) :
    TcpLayerTopFrame.DeviceMssFits deviceMtu row := by
  have hsm : row.incarnation.agreed.send_mss = smss := by
    rw [h.agreed]; exact (synAckAgreed_fields _ _ _).1
  refine TcpLayerTopFrame.device_mss_sync_of_agreed
    (sendMss := (synAckSpecAgreed c mss ws shift seg).sendMss) (fun _ => ?_) (fun _ => ?_)
  · have b := synAck_smss_le h hrm
    rw [← hsm] at b
    exact b
  · have r := h.send_room
    rw [← hsm] at r
    exact r

end

end TcpLayerTopHandshakeSynSentEstFields
