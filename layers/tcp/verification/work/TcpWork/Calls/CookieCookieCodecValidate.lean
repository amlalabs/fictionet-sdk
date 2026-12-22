import TcpWork.Calls.CookieCookieCodecEncode
import FictionetLayerTcp.Groups.cookie_CookieCodec_validate
import FictionetLayerTcpCounted.cookie_mss_table
import FictionetLayerTcpCounted.cookie_CookieCodec_validate
import FictionetLayerTcpCounted.cookie_MSS_BITS

/-! # The work of `cookie.CookieCodec.validate`

At most two `encode`s (this epoch's and the one before), then the MSS table. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem cookie.CookieCodec.validate.work (self : cookie.CookieCodec) (ends : conn.Ends)
    (peer_isn token : Std.U32) (now : Std.U64) :
    Bounded (cookie.CookieCodec.validate self ends peer_isn token now)
      (1 + cookie.MSS_MASK.cost + cookie.mss_table.cost +
        2 * (100 + fictionet_core.Counted.siphash.fold_key.cost +
        50 * (fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
          fictionet_core.Counted.siphash.siphash24_loop1.body.cost) +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost)) := by
  have enc := cookie.CookieCodec.encode.work
  unfold cookie.CookieCodec.validate
  bound_done

end fictionet_layer_tcp.Counted
