import Link.Facts.Core
import FictionetProtoLink.Groups.ndp_uses_option
import Library

open Aeneas Aeneas.Std Result fictionet_proto_link CodecMeaning

namespace LinkNdOptions

def headerKind : ndp.Header → Link.Nd.Kind
  | .RouterSolicitation => .routerSolicitation
  | .RouterAdvertisement .. => .routerAdvertisement
  | .NeighborSolicitation _ => .neighborSolicitation
  | .NeighborAdvertisement .. => .neighborAdvertisement
  | .Redirect .. => .redirect

/-- The codec delivers the options the message kind uses (RFC 4861), and
in a Neighbor Solicitation also the Nonce option, type 14 (RFC 3971
section 5.3.2), which RFC 7527 section 4.1 puts in every DAD probe. -/
theorem uses_option_spec (h : ndp.Header) (kind : U8) :
    ndp.uses_option h kind = ok ((headerKind h).uses.contains kind.val ||
      (headerKind h == .neighborSolicitation && kind.val == 14)) := by
  cases h <;>
    simp [ndp.uses_option, headerKind, Link.Nd.Kind.uses,
      Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, Link.Nd.optPrefixInfo,
      Link.Nd.optRedirectedHeader, Link.Nd.optMtu, UScalar.eq_equiv] <;>
    split <;> simp_all [UScalar.eq_equiv, uscalar_mk_val]

end LinkNdOptions
