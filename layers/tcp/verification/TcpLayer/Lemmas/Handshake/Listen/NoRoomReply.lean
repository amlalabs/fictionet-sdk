import TcpLayer.Lemmas.Handshake.Listen.MssUsable
import TcpProtoSpec
import TcpSegmentRfc

/-! # A listener's reset to a SYN without send room meets `ListenOk`

When the listener's MSS check fails (`¬ ListenSynMssUsable`: the device MSS is
at most the SYN,ACK's option overhead), MMS_S = device MSS + 20 is at most
TCPhdrsize, so the SYN leaves no send room (`noSendRoom`, RFC 9293 section
3.7.1) and the listener's reset is the reply `ListenOk` allows.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveListenSyn

/-- The Timestamps option a decoded SYN carries is the one its wire options carry. -/
theorem stamps_isSome_of_rep {decoded : fictionet_proto_tcp.segment.Decoded} {seg : Segment}
    (options : TcpSegmentRfc.Rep decoded.options seg.options) :
    decoded.options.timestamps.isSome = !seg.tsValues.isEmpty := by
  have ts := congrArg Option.isSome options.ts
  rw [Option.isSome_map] at ts
  rw [ts]
  change ((seg.options.filterMap TcpSegmentRfc.tsOf).head?.isSome) =
    !(seg.options.filterMap fun | .timestamps v e => some (v, e) | _ => none).isEmpty
  have same : (seg.options.filterMap TcpSegmentRfc.tsOf) =
      (seg.options.filterMap fun | .timestamps v e => some (v, e) | _ => none) := by
    congr 1; funext o; cases o <;> rfl
  rw [same]
  cases (seg.options.filterMap fun | .timestamps v e => some (v, e) | _ => none) <;> rfl

/-- A listener resetting a SYN that fails its MSS check: the SYN leaves no
send room at MMS_S = device MSS + 20, so the reset is the reply `ListenOk`
allows. -/
theorem listen_zero_mss_reply_ok {mmsS : Nat} {B E : Type} {deviceMtu : U32}
    {net : fictionet_proto_tcp.segment.Network}
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (incoming : Arrival) (reply : Segment) (offer : Bool)
    (rejected : ¬ ListenSynMssUsable deviceMtu net row decoded)
    (options : TcpSegmentRfc.Rep decoded.options incoming.segment.options)
    (offerRead : row.settings.offer_timestamps = offer)
    (admitted : discardsSyn incoming = false)
    (unicast : discardsBroadcast incoming = false)
    (syn : incoming.segment.header.flags.syn = true)
    (rst : incoming.segment.header.flags.rst = false)
    (noFin : incoming.segment.header.flags.fin = false)
    (reset : RstFormOk incoming.segment reply)
    (mms : mmsS = (TcpEffect.deviceMss net deviceMtu).val + 20) :
    ListenOk mmsS offer incoming (.reply reply) true := by
  unfold ListenOk
  refine ⟨admitted, unicast, rst, Or.inr ⟨syn, Or.inr noFin, ?_⟩, reset⟩
  rw [noSendRoom_iff, mms]
  unfold ListenSynMssUsable at rejected
  rw [offerRead, stamps_isSome_of_rep options] at rejected
  unfold tsUsedWith synHdrSize
  revert rejected
  generalize (offer && !incoming.segment.tsValues.isEmpty) = used
  cases used <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

end TcpLayerTopHandshakeArriveListenSyn
