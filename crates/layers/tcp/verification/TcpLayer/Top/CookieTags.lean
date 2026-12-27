import RfcFormTcpCookieTag
import TcpProtoSpec.Cookie

/-! # The cookie tag of a host's key

`tcpCookieTags` is what `rfc/tcp`'s host reads as its cookie tag: the tag of its key, or none.
`tcpCookieTag` hides the computation of `keyTag` behind an opaque value. -/

open Aeneas Aeneas.Std
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCookieTag

private structure CookieTagValue where
  tag : Std.Array U8 32#usize → Cookie.Tag
  equation : tag = keyTag

private noncomputable opaque tcpCookieTagValue : CookieTagValue :=
  { tag := keyTag, equation := rfl }

noncomputable def tcpCookieTag : Std.Array U8 32#usize → Cookie.Tag :=
  tcpCookieTagValue.tag

/-- `tcpCookieTag` is the reading `keyTag` statements name. -/
theorem tcpCookieTag_eq_keyTag : tcpCookieTag = keyTag :=
  tcpCookieTagValue.equation

end TcpLayerCookieTag

/-- A host's cookie key: the 32 octets `set_cookie_key` installs. -/
abbrev TcpCookieKey : Type := Aeneas.Std.Array Aeneas.Std.U8 32#usize

/-- The cookie tag the TCP host form reads for a host whose cookie key is
`cookieKey` (none: a host that answers no SYN with a cookie). -/
@[reducible] noncomputable def tcpCookieTags : Option TcpCookieKey → Option TcpProtoSpec.Cookie.Tag
  | none => none
  | some k => some (TcpLayerCookieTag.tcpCookieTag k)
