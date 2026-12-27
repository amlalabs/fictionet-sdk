import FictionetLayerTcp.Groups.conn_Timers_NONE
import TcpLayer.Effect.Flight.Clear
import FictionetLayerTcp.Groups.arrive_Conn_close_row

/-! # `Conn::close_row`, the one place proofs read it

`Conn::close_row self` transitions a connection row to `Closed`: it clears
`ack_owed`, `keep_alive_owed`, `COLD_DEFERRED` and `COLD_IW` in `cold_mask`,
`timers` (`Timers::NONE`), `send.fin`, `tw_at_far`, and `retrans.first_handoff`,
sets the keep-alive and user timeout deadlines to `FAR`, and clears the reopen
marker, tracked flight, and any active path retry. The row waits for no
IPv6 address resolution any more (`wait_v6` is 0). It marks the row changed
and sets `owes` according to whether a reset is pending (`closeRowOwes`).

`close_row_eq` states this exact output and is the only proof that unfolds
`arrive.Conn.close_row`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether a pending reset leaves output owed on the closed row. -/
def closeRowOwes : conn.Reset → Bool
  | .None => false
  | .Owed .. => true

/-- The effect lemma of `Conn::close_row`: moves the incarnation to `Closed`,
clears `COLD_DEFERRED` and `COLD_IW`, stops all timers, clears `send.fin`,
`retrans.first_handoff`, and `reopen`, marks `changed`, and keeps `owes` iff a
reset is owed. -/
theorem close_row_eq (self : conn.Conn B E) :
    arrive.Conn.close_row iR iM eR eM self =
      ok
        { self with
          incarnation :=
            { self.incarnation with
              state := conn.State.Closed,
              ack_owed := false,
              keep_alive_owed := conn.KeepAlive.No,
              cold_mask := self.incarnation.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
              timers := conn.Timers.NONE,
              send := { self.incarnation.send with fin := conn.Fin.None },
              tw_at_far := false,
              wait_v6 := 0#u128,
              keep_alive_at := seq.FAR,
              user_timeout_at := seq.FAR,
              retrans :=
                { self.incarnation.retrans with
                  first_handoff := conn.FirstHandoff.None } },
          owes := closeRowOwes self.reset,
          changed := true,
          flight := flightCleared self.flight,
          reopen := { from_tw := false, prev_max := seq.CYCLE } } := by
  unfold arrive.Conn.close_row
  simp only [flight_clear_eq, lift, bind_ok]
  cases self.reset
  · simp only [bind_ok, uncurry_apply_pair, closeRowOwes, not_true_eq_false, decide_false]
  · simp only [bind_ok, uncurry_apply_pair, closeRowOwes, Bool.false_eq_true,
      not_false_eq_true, decide_true]

end TcpEffect
