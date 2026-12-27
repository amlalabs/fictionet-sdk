import FictionetLayerTcpCounted.seat_syn_iss
import TcpWork.Calls.Isn
import TcpWork.Calls.UserConnSeatIss

/-! # The work of `seat_syn_iss`

The ISS chosen (`isn`), kept above the last incarnation's after a
TIME-WAIT handoff, and seated (`user.Conn.seat_iss`). -/

counted_work fictionet_layer_tcp.Counted.seat_syn_iss
