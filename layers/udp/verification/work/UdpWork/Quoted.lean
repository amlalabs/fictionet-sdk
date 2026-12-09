import FictionetLayerUdpCounted.quoted_source_loop
import FictionetLayerUdpCounted.quoted_destination_loop
import UdpWork.Loops.QuotedSourceLoop
import UdpWork.Loops.QuotedDestinationLoop

/-! # The work of `quoted_source` and `quoted_destination`: at most 16 rounds -/

counted_cost fictionet_layer_udp.Counted.quoted_source
counted_cost fictionet_layer_udp.Counted.quoted_destination
#print fictionet_layer_udp.Counted.quoted_source.cost
