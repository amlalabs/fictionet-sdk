import FictionetInterfaceDatagramsCounted.DatagramSharedASliceU8_ipv6_endpoints
import FictionetInterfaceDatagramsCounted.ErroredSharedASliceU8_message
import DatagramsWork.Sixteen

/-! # The work of the IPv6 endpoint and Packet Too Big readers

Each reads at most two 16-octet addresses (`sixteen`) and a few fixed
octets, so its work is a numeral: `counted_cost` finds it. -/

counted_cost fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.ipv6_endpoints
counted_cost fictionet_interface_datagrams.Counted.too_big_of
counted_cost fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.too_big
