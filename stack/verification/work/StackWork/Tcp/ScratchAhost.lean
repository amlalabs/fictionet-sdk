import TcpWork.Calls.ArriveConnAdvanceUna
import TcpWork.Calls.UserConnAcceptSynWithMtu
import TcpWork.Calls.UserConnSeatIss

open fictionet_layer_tcp.Counted

#reduce arrive.Conn.advance_una.K 0 0 0 0
#reduce arrive.Conn.advance_una.K 0 10 0 0
#reduce arrive.Conn.advance_una.K 0 0 10 0
#reduce arrive.Conn.advance_una.K 0 10 10 0
#reduce arrive.Conn.advance_una.K 0 100 100 0
#reduce arrive.Conn.advance_una.K 0 100 0 0
#reduce arrive.Conn.advance_una.K 0 0 100 0
#reduce arrive.Conn.advance_una.K 7 0 0 5
#reduce user.Conn.accept_syn_with_mtu.K 0 0 0 0
#reduce user.Conn.accept_syn_with_mtu.K 9 9 9 9

set_option pp.deepTerms true in
#print arrive.Conn.advance_una_inner.K
