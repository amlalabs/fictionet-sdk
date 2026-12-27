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

theorem uses_option_spec (h : ndp.Header) (kind : U8) :
    ndp.uses_option h kind = ok ((headerKind h).usesWithNonce true |>.contains kind.val) := by
  cases h <;>
    simp [ndp.uses_option, headerKind, Link.Nd.Kind.usesWithNonce, Link.Nd.Kind.uses,
      Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, Link.Nd.optPrefixInfo,
      Link.Nd.optRedirectedHeader, Link.Nd.optMtu, Link.Nd.optNonce, UScalar.eq_equiv] <;>
    split <;> simp_all [UScalar.eq_equiv, uscalar_mk_val]

end LinkNdOptions
