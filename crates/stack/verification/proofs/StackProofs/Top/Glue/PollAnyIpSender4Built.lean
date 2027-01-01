import StackProofs.Top.Glue.PollAnyIpSender
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase

/-! The IPv4 datagram the host writes for a send from any source it sends from is one it may
send: a source only taken in counts as its own for that send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The sources `header_for` sends an IPv4 datagram from at the clock `clock`: none, in address
initialization; an address the host holds; one it only takes in. -/
def SendSource4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (clock : U64)
    (rq : IpSend U32 fictionet_interface_datagrams.Leading) (src dst : U32) : Prop :=
  (src.val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧ rq.protocol.val = 17 ∧
      src.val = 0 ∧ dst.val = 4294967295) ∨
    (src.val / 2 ^ 24 ≠ 0 ∧
      (e4.any (fun e => e.address == src) = true ∨ takenSender4 c e4 r4 clock src = true))

end StackGlue.Poll
