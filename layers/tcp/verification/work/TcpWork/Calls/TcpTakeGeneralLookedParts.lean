import FictionetLayerTcpCounted.Tcp_tick_row_for_take
import TcpWork.Hosts.TwinParts
import FictionetLayerTcpCounted.Tcp_take_general_looked

/-! # The parts of `Tcp.take_general_looked`

The general path's tail is proved a piece at a time (`twin_parts`):
`rowTail`, the row step on the row the segment is for and its reply, which
follows the end of a TIME-WAIT row a SYN was handed off from; `handTail`,
everything after the TIME-WAIT hand-off (the reset checks, the end of
TIME-WAIT and `rowTail`). -/

namespace fictionet_layer_tcp.Counted

twin_parts Tcp.take_general_looked
  | rowTail := after_match handed
  | handTail := after Tcp.time_wait_handoff

end fictionet_layer_tcp.Counted
