import IpWork.Loops.AddressScans
import IpWork.ScanCalls
import FictionetLayerIpCounted.Host_has_group4
import FictionetLayerIpCounted.Host_has_group6
import FictionetLayerIpCounted.Host_holds4_loop
import FictionetLayerIpCounted.v4_Host_any_ip_ours4

/-! # Work of address and group lookup helpers -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.Host.has_group4
counted_work fictionet_layer_ip.Counted.Host.has_group6
counted_work fictionet_layer_ip.Counted.v4.Host.acquired4
counted_work fictionet_layer_ip.Counted.v4.reply_target_forbidden
counted_work fictionet_layer_ip.Counted.v4.on_arrival_net
counted_work fictionet_layer_ip.Counted.v4.Host.any_ip_ours4_at
counted_work fictionet_layer_ip.Counted.v4.Host.any_ip_ours4
