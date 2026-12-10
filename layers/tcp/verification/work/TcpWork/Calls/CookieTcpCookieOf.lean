import FictionetLayerTcpCounted.cookie_Tcp_cookie_of
import TcpWork.Calls.CookieCookieCodecValidate

/-! # The work of `cookie.Tcp.cookie_of`

A completing ACK's cookie checked: one `validate`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem cookie.Tcp.cookie_of.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
    {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (ends : conn.Ends)
    (seg : arrive.Seg) (now : Std.U64) :
    Bounded (cookie.Tcp.cookie_of memoryMemoryInst self ends seg now)
      (2 + cookie.MSS_MASK.cost + cookie.mss_table.cost +
        2 * (100 + fictionet_core.Counted.siphash.fold_key.cost +
        50 * (fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
          fictionet_core.Counted.siphash.siphash24_loop1.body.cost) +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost)) := by
  have validate := cookie.CookieCodec.validate.work
  unfold cookie.Tcp.cookie_of
  bound_done

end fictionet_layer_tcp.Counted
