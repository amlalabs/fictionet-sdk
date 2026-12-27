import FictionetLayerTcpCounted.output_shift_for_loop
import TcpWork.Calls.UserConnSeatIss
import TcpWork.Calls.OutputShiftFor
import FictionetLayerTcpCounted.user_Conn_start_sending

/-! # The work of `user.Conn.start_sending`

The ISS seated at zero, the row's tables cleared, the window shift chosen
(`output.shift_for`) and the row's timers and state set: the same bound
for every row. -/

counted_work fictionet_layer_tcp.Counted.user.Conn.start_sending
