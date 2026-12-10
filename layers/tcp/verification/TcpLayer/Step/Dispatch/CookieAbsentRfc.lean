import TcpLayer.Lemmas.Cookie.NoKey

/-! # A host without a cookie key answers no segment with a cookie

`take_general` calls `cookie_overflow` at both of its "no row" exits and
`open_cookie_listener` on the row it found, before the row takes the
segment. On a host with no cookie key both are identities:
`cookie_overflow` answers nothing and keeps the host, so the segment goes on
to the CLOSED path of RFC 9293 §3.10.7.1, and `open_cookie_listener` keeps
the host, so the row takes the segment as before. RFC 4987 §3.6 is then not
in use: no <SYN> is answered with a cookie and no <ACK> is read as one.

`cookie_absent_rfc` states this of the two calls.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerDispatch

variable {M Bf Rn Rw Ow : Type}

/-- RFC 4987 §3.6 is not in use without a key: on a host with no cookie key,
`cookie_overflow` answers nothing and keeps the host (the CLOSED path of RFC
9293 §3.10.7.1 runs), and `open_cookie_listener` keeps the host, whatever the
segment, the row, the time and the route. -/
theorem cookie_absent_rfc {mem : memory.Memory M Bf Rn Rw Ow} (s : Tcp M Bf Rn Rw Ow)
    (noKey : s.cookies = none) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (syns : Syns) (now : U64)
    (mtu : U32) (at_ : Usize) :
    cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (none, s) ∧
      cookie.Tcp.open_cookie_listener mem s at_ network decoded seg syns now mtu = ok s :=
  ⟨TcpLayerCookie.cookie_overflow_no_key mem network decoded seg now mtu noKey,
    TcpEffect.open_cookie_listener_no_key mem s at_ network decoded seg syns now mtu noKey⟩

#print axioms cookie_absent_rfc

end TcpLayerDispatch
