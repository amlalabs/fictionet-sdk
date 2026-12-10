import IpWork.AddressCalls
import IpWork.ProtocolHelpers
import IpWork.ReadV6Helpers
import FictionetLayerIpCounted.v6_echo
import FictionetLayerIpCounted.v4_reply_target_forbidden_loop

/-! # Work of reply call composition

The common storage-backed write cost remains explicit. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.echo {S : Nat}
  (hSend : ∀ state ends message data,
    Bounded (fictionet_layer_ip.Counted.v4.send memoryMemoryInst state ends message data) S)

counted_work fictionet_layer_ip.Counted.v6.echo {S : Nat}
  (hSend : ∀ state ends message data room,
    Bounded (fictionet_layer_ip.Counted.v6.send memoryMemoryInst state ends message data room) S)
