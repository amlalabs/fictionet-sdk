import IpWork.Loops.QueueReroute
import IpWork.RouteCalls
import IpWork.AddressCalls
import FictionetLayerIpCounted.v4_on_arrival_net_loop

/-! # Work of table and queue lookup composition -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.icmp.Icmp.reroute4
counted_work fictionet_layer_ip.Counted.v4.handle_redirect
