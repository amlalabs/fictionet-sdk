import TcpWork.Calls.ArriveRowWithMtu
import TcpWork.Calls.ArriveRowWith
open fictionet_layer_tcp.Counted
-- K at (NE, NS, NF, L) = (E + 1, R + 4, F, L) for (E, R, F, L) at the corners
#reduce arrive_row_with_mtu.K 1 4 0 0
#reduce arrive_row_with_mtu.K 2 4 0 0
#reduce arrive_row_with_mtu.K 1 5 0 0
#reduce arrive_row_with_mtu.K 1 4 1 0
#reduce arrive_row_with_mtu.K 1 4 0 1
#reduce arrive_row_with_mtu.K 2 4 0 1
#reduce arrive_row_with_mtu.K 3 4 0 0
#reduce arrive_row_with_mtu.K 1 4 0 2
#reduce arrive_row_with.K 1 4 0 0
#reduce arrive_row_with.K 2 4 0 1
