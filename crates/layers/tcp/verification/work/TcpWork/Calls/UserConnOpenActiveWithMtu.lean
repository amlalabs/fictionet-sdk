import FictionetLayerTcpCounted.user_invalid_remote
import TcpWork.Calls.UserConnStartSending
import FictionetLayerTcpCounted.user_Conn_open_active_with_mtu

/-! # The work of `user.Conn.open_active_with_mtu`

The open checked, the row's settings reset, its ends and sums set, the
sending side started (`user.Conn.start_sending`) and the MSS chosen: the
same bound for every row. -/

counted_work fictionet_layer_tcp.Counted.user.Conn.open_active_with_mtu
