import IpLayer.Lemmas.V4.NoErrorAbout
import IpLayer.Top.Error4.Response

/-! The ICMPv4 Time Exceeded about a fragment whose reassembly ended its time, as RFC 792 and
RFC 1122 3.2.2 want it, for any host that has the source and knows the broadcast addresses of
`e4`: the host as it is, and the host that takes the fragment's destination in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The Time Exceeded about the first fragment `z`, with the destination of `z` or another address of the host as source. -/
theorem timeExceeded4_response {cfg : HostConfig} {e4 : List Cidr4}
    {z : Zero} {from_ source destination : U32} {out : Ipv4Datagram} {quote : Slice U8} {bytes : List UInt8}
    (ends : ErrorEnds4 cfg e4 z.invoking from_ source destination)
    (trusted : V4HeaderTrusted z.invoking) (first : v4FragmentOffset z.invoking = 0) (more : v4MF z.invoking = true)
    (alone : z.linkGroup = false) (kept : destination4 z.header = destination4 z.invoking)
    (octets : destination4 z.invoking = natBytes 4 destination.val) (noError : ¬ zeroNoErrorAbout4 z)
    (quoted : Icmp4Quote z.invoking (wire quote.val))
    (encoded : Ipv4Encodes out bytes) (whole : Ipv4Whole out) (limit : out.header.ttl.toNat ≠ 0)
    (icmp : out.header.protocol.toNat = 1) (src : out.header.src = from_.bv) (dst : out.header.dst = source.bv)
    (meaning : Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload) :
    Icmp4ErrorResponse (errorContext4 cfg cfg.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 cfg (destination4 z.header)⟩
      .reassemblyTimeout out (.timeExceeded 1 (wire quote.val)) := by
  rw [alone, kept, octets, Bool.eq_false_iff.mpr (mt (ends.broadcastTo _).mp ends.toSingle.narrow)]
  exact error4_response ends trusted first (icmp4NotError_of_not_zeroNoErrorAbout4 noError) encoded whole limit icmp src dst
    meaning ⟨first, more, wire quote.val, rfl⟩ quoted

end IpLayerTop
