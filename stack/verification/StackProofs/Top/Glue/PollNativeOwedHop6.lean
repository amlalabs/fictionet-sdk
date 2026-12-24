import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static

/-! # An ICMPv6 message the host owes goes over the longest static route

The host picks the longest static route to the destination of the message, or its default router
when there is none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The IPv6 packet `f` is owed at `now` over `selected`, the longest static route to its
destination, or over the default router with none. -/
structure RoutedFrame6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (redirect : Option (U32 × U32 × U8 × U32)) (now : Nat)
    (selected : Option U128) (f : StackBoundary.Frame) : Prop where
  long : 40 ≤ f.bytes.length
  version : byteAt f.bytes 0 / 16 = 6
  owed : OwedFrameOk { c with gateway6 := selected.getD c.gateway6 } e4 e6 g4 g6 redirect f
  router : ∀ gw, selected = some gw → gw ≠ 0#u128
  longest : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (destination6 f.bytes)) now
    (selected.map UScalar.bv)

/-- The native lookup gives the longest static route of the host. -/
theorem IpEvolvedInv.longest6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (dst : U128) :
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv s.host.now.val
      ((selectRoute6 r6 dst s.host.now).map UScalar.bv) := by
  have longest := selectRoute6_longest_prefix s.host.routes6.to_slice s.host.routes6_len dst s.host.now
  have rows : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
    simpa only [Array.val_to_slice, liveRoutes6] using inv.routes6Take
  rwa [rows] at longest

/-- A frame that encodes an IPv6 packet to `dst` is owed over the longest static route to `dst`. -/
theorem RoutedFrame6.of_encodes {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {redirect : Option (U32 × U32 × U8 × U32)} {f : StackBoundary.Frame} {dst : U128}
    {cfg : Ipv6Config} {packet : Ipv6Packet} (encodes : Ipv6Encodes cfg packet f.bytes)
    (to_ : v6Dst f.bytes = dst.val)
    (owed : OwedFrameOk { c with gateway6 := (selectRoute6 r6 dst s.host.now).getD c.gateway6 }
      e4 e6 g4 g6 redirect f) :
    RoutedFrame6 c e4 e6 r6 g4 g6 redirect s.host.now.val (selectRoute6 r6 dst s.host.now) f := by
  have shape : f.bytes.length ≥ 40 ∧ v6Version f.bytes = 6 := by
    have meaning := encodes.2.2.1
    unfold ipv6Meaning at meaning
    by_cases whole : f.bytes.length ≥ 40 ∧
        f.bytes.length ≥ 40 + v6PacketPayloadLength f.bytes ∧ v6Version f.bytes = 6
    · exact ⟨whole.1, whole.2.2⟩
    · simp [whole] at meaning
  refine ⟨shape.1, shape.2, owed, fun _ chosen => selectRoute6_nonzero r6 dst s.host.now chosen, ?_⟩
  rw [destination6_eq f.bytes shape.1, to_, addr6_natBytes]
  exact inv.longest6 dst

#print axioms RoutedFrame6.of_encodes

end StackGlue.Poll
