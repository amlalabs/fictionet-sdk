import FictionetLayerIpCounted.Host_addresses4
import FictionetLayerIpCounted.Host_addresses6
import FictionetLayerIpCounted.Host_mtu6
import FictionetLayerIpCounted.Host_pmtu6_entries

/-! # Work of public configuration views -/

namespace fictionet_layer_ip.Counted

alias Host.addresses4.work := Host.addresses4.bounded
alias Host.addresses6.work := Host.addresses6.bounded
alias Host.mtu6.work := Host.mtu6.bounded
alias Host.pmtu6_entries.work := Host.pmtu6_entries.bounded

end fictionet_layer_ip.Counted
