import FictionetLayerTcp.Groups.arrive_Conn_listen_again
import TcpLayer.Effect.Flight.Clear

/-! # `Conn::listen_again`, the one place proofs read it

`Conn::listen_again self` resets a passive connection row back to `LISTEN`:
it clears `send_buffer`, `recv_buffer`, and `early`, clears `COLD_DEFERRED`
from `cold_mask`, sets `state` to `Listen`, clears `ended`, `ack_owed`, `wait_v6`,
`keep_alive_owed`, `timers`, `send.fin`, `recv.fin`, `tw_at_far`,
`retrans.first_handoff`, `challenge.count`, `recovery_exit`, and `reopen`,
and sets `keep_alive_at` and `user_timeout_at` to `FAR`.

`listen_again_eq` states this exact output and is the only proof that
unfolds `arrive.Conn.listen_again`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row returned to LISTEN, with its buffers, timers and address wait cleared. -/
abbrev listenAgainRow (self : conn.Conn B E) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        state := conn.State.Listen,
        ended := none,
        ack_owed := false,
        wait_v6 := 0#u128,
        keep_alive_owed := conn.KeepAlive.No,
        cold_mask := self.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED,
        timers := conn.Timers.NONE,
        send := { self.incarnation.send with fin := conn.Fin.None },
        recv := { self.incarnation.recv with fin := false },
        tw_at_far := false,
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        retrans :=
          { self.incarnation.retrans with
            first_handoff := conn.FirstHandoff.None },
        challenge := { self.incarnation.challenge with count := 0#u32 } },
    recovery_exit := none,
    reopen := { from_tw := false, prev_max := seq.CYCLE },
    send_buffer := { self.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { self.recv_buffer with start := 0#usize, len := 0#usize },
    flight := flightCleared self.flight,
    early := { self.early with len := 0#usize, dropped := 0#u64 } }

/-- The effect lemma of `Conn::listen_again`: clears the send, receive, and
early buffers, clears `COLD_DEFERRED` from `cold_mask`, and resets the row's
incarnation and reopen fields back to `LISTEN`. -/
theorem listen_again_eq (self : conn.Conn B E) :
    arrive.Conn.listen_again iR iM eR eM self =
      ok
        (listenAgainRow self) := by
  unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear
  simp only [lift, bind_ok, flight_clear_eq]

end TcpEffect
