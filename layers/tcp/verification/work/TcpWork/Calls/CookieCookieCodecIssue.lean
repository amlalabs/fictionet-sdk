import TcpWork.Calls.CookieCookieCodecEncode
import FictionetLayerTcp.Groups.cookie_CookieCodec_issue
import FictionetLayerTcpCounted.cookie_mss_table
import FictionetLayerTcpCounted.cookie_CookieCodec_issue

/-! # The work of `cookie.CookieCodec.issue`

The MSS table read, then one `encode`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem cookie.CookieCodec.issue.work (self : cookie.CookieCodec) (ends : conn.Ends)
    (peer_isn : Std.U32) (peer_mss : Std.U16) (now : Std.U64) :
    Bounded (cookie.CookieCodec.issue self ends peer_isn peer_mss now)
      (1 + cookie.mss_table.cost + (100 + fictionet_core.Counted.siphash.fold_key.cost +
        50 * (fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
          fictionet_core.Counted.siphash.siphash24_loop1.body.cost) +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost)) := by
  have enc := cookie.CookieCodec.encode.work
  unfold cookie.CookieCodec.issue
  bound_done

end fictionet_layer_tcp.Counted
