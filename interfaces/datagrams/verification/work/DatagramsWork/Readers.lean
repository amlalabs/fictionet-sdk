import FictionetInterfaceDatagramsCounted.DatagramSharedASliceU8_addresses
import FictionetInterfaceDatagramsCounted.ErroredSharedASliceU8_header_at
import DatagramsWork.Sixteen

/-! # The work of the datagram readers that read a 16-octet address

Each runs `sixteen` at most twice, so its work is a numeral: `counted_cost`
finds it. -/

counted_cost fictionet_interface_datagrams.Counted.DatagramSharedASliceU8.addresses
counted_cost fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.source
counted_cost fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.destination
counted_cost fictionet_interface_datagrams.Counted.ErroredSharedASliceU8.specific_destination
