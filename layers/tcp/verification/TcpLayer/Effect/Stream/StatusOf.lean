import FictionetLayerTcp.Groups.stream_status_of

/-! A row supplies its state, receive and send counts, and peer FIN.
`status_of_eq` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem status_of_eq {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    stream.status_of row = ok {
      state := row.incarnation.state
      ready := UScalar.cast .U64 row.recv_buffer.len
      queued := UScalar.cast .U64 row.send_buffer.len
      ended := row.incarnation.recv.fin } := by
  unfold stream.status_of
  simp only [lift, bind_ok]

end TcpEffect
