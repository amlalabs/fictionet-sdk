import FictionetLayerTcpCounted.stream_copy_prefix
import TcpWork.Calls.StreamCopyPrefix
import FictionetLayerTcpCounted.stream_Tcp_read_recv_at

/-! # The work of `stream.Tcp.read_recv_at`

The row read and checked, and its received octets copied into `out` in at
most two pieces (`stream.copy_prefix`, each at most `out`'s octets), the
octets consumed and the clock stepped. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem stream.Tcp.read_recv_at.work {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs :
    Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
    Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) («at» : Std.Usize)
    (out : Slice Std.U8) :
    Bounded (stream.Tcp.read_recv_at memoryMemoryInst self now «at» out)
      (6 + stream.ready_of.cost + user.Conn.consume_nonempty.cost + stream.read_empty_at.cost +
        Tcp.step_clock.cost + 2 * out.length) := by
  have hlen : ∀ (dst src d : Slice Std.U8) (k : Std.Usize) (c : Nat),
      (stream.copy_prefix dst src).run = ok ((k, d), c) → d.length = dst.length :=
    fun _ _ _ _ _ h => stream.copy_prefix.len h
  unfold stream.Tcp.read_recv_at
  bound_walk_split
  bound_prep
  all_goals (try simp only [Slice.len_val, Nat.sub_zero] at *)
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
