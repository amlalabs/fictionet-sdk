import TcpWork.Calls.CookieCookieCodecIssue
import ProtoTcpWork.Calls.SegmentOptionsReceivedGeneral
import FictionetLayerTcp.Groups.cookie_CookieCodec_syn_ack
import FictionetLayerTcpCounted.cookie_CookieCodec_issue
import FictionetLayerTcpCounted.cookie_CookieCodec_syn_ack

/-! # The work of `cookie.CookieCodec.syn_ack`

One `issue`, then the SYN-ACK's fields. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem cookie.CookieCodec.syn_ack.work (self : cookie.CookieCodec) (ends : conn.Ends)
    (peer_isn : Std.U32) (peer_mss advertised_mss : Std.U16) (now : Std.U64) :
    Bounded (cookie.CookieCodec.syn_ack self ends peer_isn peer_mss advertised_mss now)
      (2 + fictionet_proto_tcp.Counted.segment.Summary.absent.cost + cookie.mss_table.cost +
        (100 + fictionet_core.Counted.siphash.fold_key.cost +
        50 * (fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
          fictionet_core.Counted.siphash.siphash24_loop1.body.cost) +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost)) := by
  have issue := cookie.CookieCodec.issue.work
  unfold cookie.CookieCodec.syn_ack
  bound_done

end fictionet_layer_tcp.Counted
