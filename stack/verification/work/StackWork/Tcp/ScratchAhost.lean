import TcpWork.Calls.ArriveConnAdvanceUna
import TcpWork.Calls.UserConnAcceptSynWithMtu
import TcpWork.Calls.UserConnSeatIss

open fictionet_layer_tcp.Counted

#eval (List.range 4).flatMap fun a => (List.range 4).flatMap fun b => (List.range 4).flatMap fun c =>
  (List.range 3).map fun d =>
    let p := (a * 10, b * 10, c * 10, d * 1000)
    (p, arrive.Conn.advance_una.K p.1 p.2.1 p.2.2.1 p.2.2.2,
      user.Conn.accept_syn_with_mtu.K p.1 p.2.1 p.2.2.1 p.2.2.2)

#check @user.Conn.seat_iss.work

set_option pp.deepTerms true in
#print arrive.Conn.advance_una.K
set_option pp.deepTerms true in
#print user.Conn.accept_syn_with_mtu.K
