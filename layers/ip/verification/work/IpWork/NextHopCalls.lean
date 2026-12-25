import IpWork.Loops.NextHop
import IpWork.Loops.Direct
import IpWork.AddressCalls
import FictionetLayerIpCounted.Host_next_hop4_for_at
import FictionetLayerIpCounted.Host_next_hop6_at_loop

/-! # Work of routing lookups -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.Host.next_hop4_v4_at
counted_work fictionet_layer_ip.Counted.Configured6.on_link
counted_work fictionet_layer_ip.Counted.Host.next_hop6_at
counted_work fictionet_layer_ip.Counted.Host.is_direct4
counted_work fictionet_layer_ip.Counted.Host.next_hop4_for_at
