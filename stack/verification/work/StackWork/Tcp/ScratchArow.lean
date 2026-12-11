import TcpWork.Calls.ArriveRowWithMtu
import TcpWork.Calls.ArriveRowWith

open fictionet_layer_tcp.Counted

#eval (List.range 3).flatMap fun a => (List.range 3).flatMap fun b => (List.range 3).flatMap fun c =>
  (List.range 3).map fun d =>
    let p := (a * 10, b * 10, c * 10, d * 1000)
    (p, arrive_row_with_mtu.K p.1 p.2.1 p.2.2.1 p.2.2.2, arrive_row_with.K p.1 p.2.1 p.2.2.1 p.2.2.2)

set_option pp.deepTerms true in
#print arrive_row_with_mtu.K
set_option pp.deepTerms true in
#print arrive_row_with.K
