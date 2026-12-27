import FictionetLayerTcpCounted.user_invalid_remote
import TcpWork.Calls.UserConnOpenActiveWithMtu
import FictionetLayerTcpCounted.user_Conn_open_active
import FictionetLayerTcpCounted.user_Conn_open_active_with_mtu

/-! # The work of `user.Conn.open_active`

One step and `user.Conn.open_active_with_mtu`. -/

counted_work fictionet_layer_tcp.Counted.user.Conn.open_active
