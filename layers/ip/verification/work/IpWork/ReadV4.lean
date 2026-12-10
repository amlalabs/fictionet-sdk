import IpWork.ProtocolV4
import IpWork.NestedAddressCalls
import FictionetLayerIpCounted.v4_datagram
import FictionetLayerIpCounted.v4_taken

/-! # Work of composed read-only calls -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.taken
counted_work fictionet_layer_ip.Counted.v4.held
