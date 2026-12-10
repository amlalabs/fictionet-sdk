import TcpLayer.Lemmas.Cookie.Tag

/-!
# The confirmation a seated row read is the spec's `Cookie.confirms`

`open_cookie_listener` seats a connection only when `cookie_of` answers the
peer's MSS (`OpenCookieListenerRun.seated`, its `cookie` field). That answer
is `validate`'s on SEG.SEQ-1 and SEG.ACK-1 with the host's key, so the
segment confirms a cookie of the key's tag (`tcpCookieTag`) at the call's
time, with that MSS (RFC 4987 §3.6, `Cookie.confirms`;
`TcpLayerCookieTag.confirms_of_validate`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCookieConfirms

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A `cookie_of` that answers the MSS `peerMss` on a host keyed with `codec`
means the segment `x` it read confirms a cookie of `codec`'s tag at `now`,
with that MSS. -/
theorem confirms_of_cookie_of {s : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {sg : arrive.Seg}
    {now : U64} {peerMss : U16} {codec : cookie.CookieCodec} (x : Segment)
    (key : s.cookies = some codec)
    (cookie : cookie.Tcp.cookie_of mem s ends sg now = ok (some peerMss))
    (hsrc : x.header.srcPort = UInt16.ofNat ends.remote_port.val)
    (hdst : x.header.dstPort = UInt16.ofNat ends.local_port.val)
    (hseq : x.header.seq = UInt32.ofNat sg.seq.val)
    (hack : x.header.ack = UInt32.ofNat sg.ack.val)
    (hfl : x.header.flags = Flags.ofNat sg.flags.val) :
    Cookie.confirms (TcpLayerCookieTag.tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network)
      now.val x = some peerMss.val := by
  generalize answer : some peerMss = r at cookie
  cases (TcpEffect.Cookie.cookie_of_effect mem s ends sg now r).mp cookie with
  | noCookieSent => cases answer
  | wrongFlags => cases answer
  | tooOld => cases answer
  | noKey => cases answer
  | validated _ flags _ keyed validate =>
    subst answer
    rw [key] at keyed
    cases keyed
    exact TcpLayerCookieTag.confirms_of_validate codec ends x sg.seq sg.ack sg.flags now peerMss
      hsrc hdst hseq hack hfl flags validate

end TcpLayerCookieConfirms
