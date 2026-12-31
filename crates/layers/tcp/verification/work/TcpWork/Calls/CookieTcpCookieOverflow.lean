import FictionetLayerTcpCounted.cookie_Tcp_cookie_of
import TcpWork.Calls.CookieTcpCookieOf
import TcpWork.Calls.CookieCookieCodecSynAck
import TcpWork.Calls.TcpPersistentListenerSlot
import FictionetLayerTcpCounted.cookie_Tcp_cookie_overflow

/-! # The work of `cookie.Tcp.cookie_overflow`

A segment no row takes, with SYN cookies on: one scan of the `n` rows for a
listener on the port, then a cookie checked (`cookie_of`) or issued
(`syn_ack`) and its SYN-ACK queued. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem cookie.Tcp.cookie_overflow.work {M : Type _} {Clause0_Buffer : Type _}
    {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (now : Std.U64)
    (mtu : Std.U32) {n : Std.Usize}
    (hc : memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows =
      ok n) :
    Bounded (cookie.Tcp.cookie_overflow memoryMemoryInst self network decoded seg now mtu)
      (n.val * (2 + bound_to_peer.cost) + 10 + ends_of.cost + conn.device_mss.cost +
        Tcp.queue_owed.cost + fictionet_proto_tcp.Counted.segment.Summary.absent.cost +
        cookie.MSS_MASK.cost + cookie.mss_table.cost +
        2 * (100 + fictionet_core.Counted.siphash.fold_key.cost +
        50 * (fictionet_core.Counted.siphash.siphash24_loop0.body.cost +
          fictionet_core.Counted.siphash.siphash24_loop1.body.cost) +
        fictionet_core.Counted.siphash.init.cost + fictionet_core.Counted.siphash.compress.cost +
        fictionet_core.Counted.siphash.finalize.cost)) := by
  have scan := Tcp.persistent_listener_slot.work memoryMemoryInst self network
    decoded.fields.destination_port hc
  have hcookie := cookie.Tcp.cookie_of.work memoryMemoryInst self
  have synAck := cookie.CookieCodec.syn_ack.work
  unfold cookie.Tcp.cookie_overflow
  bound_done

end fictionet_layer_tcp.Counted
