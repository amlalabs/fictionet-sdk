import IpWork.NextHopCalls
import IpWork.AddressCalls
import FictionetLayerIpCounted.Host_next_hop6
import FictionetLayerIpCounted.Host_next_hop6_v6
import FictionetLayerIpCounted.routes_is_unicast6

/-! # Work of routing helper calls -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.Host.next_hop4_for
counted_work fictionet_layer_ip.Counted.Host.next_hop6
counted_work fictionet_layer_ip.Counted.Host.next_hop6_v6
counted_work fictionet_layer_ip.Counted.v6.Host.any_ip_ours6
counted_work fictionet_layer_ip.Counted.Host.route6_for
counted_work fictionet_layer_ip.Counted.Host.hop6_for
