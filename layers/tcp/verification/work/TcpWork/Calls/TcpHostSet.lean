import FictionetLayerTcpCounted.Tcp_host_set
import TcpWork.Calls.TsOffset

/-! # The work of `Tcp.host_set`

The row read, the setting applied, and the timestamp offset hashed again
when the setting turns timestamps on (`ts_offset`): the same bound for
every row. -/

counted_work fictionet_layer_tcp.Counted.Tcp.host_set
