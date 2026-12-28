import FictionetLayerTcpCounted.stream_Tcp_write_send_at
import TcpWork.Calls.RingRingWrite

/-! # The work of `stream.Tcp.write_send_at`

The row read and checked, and `data` written into its send buffer
(`ring.Ring.write`), the clock stepped: a few steps and one an octet of `data`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem stream.Tcp.write_send_at.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) («at» : Std.Usize)
    (data : Slice Std.U8) :
    Bounded (stream.Tcp.write_send_at memoryMemoryInst self now «at» data)
      (2 + user.Conn.send_refusal.cost + user.Conn.send_past_limit.cost + tcp_error_of.cost +
        user.Conn.text_held.cost + output.Conn.text_untimed.cost + Tcp.step_clock.cost + (6 + ring.wrap.cost + 2 * data.length)) := by
  unfold stream.Tcp.write_send_at
  bound_done

end fictionet_layer_tcp.Counted
