import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollEntryIpConfiguredReasmWire
import StackProofs.Effect.Tx.LinkIpChain

/-! # An ICMPv6 message the host owes goes over the longest static route

The host picks the longest static route to the destination of the message, or its default router
when there is none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The IPv6 packet `f` is owed at `now` over `selected`, the longest static route to its
destination, or over the default router with none. -/
structure RoutedFrame6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (redirect : Option (U32 × U32 × U8 × U32)) (now : Nat)
    (selected : Option U128) (f : StackBoundary.Frame) : Prop where
  long : 40 ≤ f.bytes.length
  version : byteAt f.bytes 0 / 16 = 6
  owed : OwedFrameOk { c with gateway6 := selected.getD c.gateway6 } e4 e6 g4 g6 redirect f
  router : ∀ gw, selected = some gw → gw ≠ 0#u128
  longest : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (destination6 f.bytes)) now
    (selected.map UScalar.bv)

/-- A frame that encodes an IPv6 packet to `dst` is owed over the longest static route to `dst`. -/
theorem RoutedFrame6.of_encodes {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {now : U64}
    {redirect : Option (U32 × U32 × U8 × U32)} {f : StackBoundary.Frame} {dst : U128}
    {cfg : Ipv6Config} {packet : Ipv6Packet} (encodes : Ipv6Encodes cfg packet f.bytes)
    (to_ : v6Dst f.bytes = dst.val)
    (owed : OwedFrameOk { c with gateway6 := (selectRoute6 r6 dst now).getD c.gateway6 }
      e4 e6 g4 g6 redirect f) :
    RoutedFrame6 c e4 e6 r6 g4 g6 redirect now.val (selectRoute6 r6 dst now) f := by
  have shape := IpLayerSend.encoded6_shape encodes
  refine ⟨shape.1, shape.2, owed, fun _ chosen => selectRoute6_nonzero r6 dst now chosen, ?_⟩
  rw [destination6_eq f.bytes shape.1, to_, addr6_natBytes]
  exact selectRoute6_longest r6 dst now

end StackGlue.Poll
