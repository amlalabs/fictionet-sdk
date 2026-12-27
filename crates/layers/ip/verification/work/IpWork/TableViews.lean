import FictionetLayerIpCounted.Host_addresses4
import FictionetLayerIpCounted.Host_addresses6
import FictionetLayerIpCounted.Host_mtu6
import FictionetLayerIpCounted.Host_pmtu6_entries

import FictionetLayerIpCounted.Host_clear_routes4
import FictionetLayerIpCounted.Host_clear_routes6
import FictionetLayerIpCounted.v6_MTU_MIN
import FictionetLayerIpCounted.Host_path_mtu_clock
import FictionetLayerIpCounted.Host_set_now
import FictionetLayerIpCounted.Host_tick
import FictionetLayerIpCounted.Host_payload_max4

import FictionetLayerIpCounted.Host_add_route4
import FictionetLayerIpCounted.Host_add_route6
import FictionetLayerIpCounted.Host_payload_max6

/-! # Work of public configuration calls and views -/

namespace fictionet_layer_ip.Counted

alias Host.addresses4.work := Host.addresses4.bounded
alias Host.addresses6.work := Host.addresses6.bounded
alias Host.mtu6.work := Host.mtu6.bounded
alias Host.pmtu6_entries.work := Host.pmtu6_entries.bounded

alias Host.clear_routes4.work := Host.clear_routes4.bounded
alias Host.clear_routes6.work := Host.clear_routes6.bounded
alias Host.link_parameters.work := Host.link_parameters.bounded
alias Host.path_mtu_clock.work := Host.path_mtu_clock.bounded
alias Host.set_now.work := Host.set_now.bounded
alias Host.tick.work := Host.tick.bounded
alias Host.payload_max4.work := Host.payload_max4.bounded
alias Host.payload_max6.work := Host.payload_max6.bounded

alias Host.add_route4.work := Host.add_route4.bounded
alias Host.add_route6.work := Host.add_route6.bounded

end fictionet_layer_ip.Counted
