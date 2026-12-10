import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc

/-! # A host without a cookie key answers no segment with a cookie

`take_general` calls `cookie_overflow` at both of its "no row" exits and
`open_cookie_listener` on the row it found, before the row takes the
segment. On a host with no cookie key both are identities:
`cookie_overflow` answers nothing and keeps the host, so the segment goes on
to the CLOSED path of RFC 9293 §3.10.7.1, and `open_cookie_listener` keeps
the host, so the row takes the segment as before. The statement also names
the CLOSED rule the segment then meets (`closed_reply_rfc`, the half of
`closed_rfc` that reads no owed ring). RFC 4987 §3.6 is then not
in use: no <SYN> is answered with a cookie and no <ACK> is read as one.

`cookie_absent_rfc` states this of the two calls.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerDispatch

variable {M Bf Rn Rw Ow : Type}

/-- RFC 4987 §3.6 is not in use without a key: on a host with no cookie key,
`cookie_overflow` answers nothing and keeps the host, and
`open_cookie_listener` keeps the host, whatever the segment, the row, the
time and the route. The segment then takes the CLOSED path of RFC 9293
§3.10.7.1: for the arrival it is, `arrive.reset_for` answers, and when it
answers no reply, the CLOSED rule (`ClosedOk`) allows none. -/
theorem cookie_absent_rfc {mem : memory.Memory M Bf Rn Rw Ow} (s : Tcp M Bf Rn Rw Ow)
    (noKey : s.cookies = none) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (syns : Syns) (now : U64)
    (mtu : U32) (at_ : Usize) :
    cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok (none, s) ∧
      fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ network decoded seg syns now mtu = ok s ∧
      ∀ arr : TcpProtoSpec.Arrival, TcpProtoSpec.Lookup.discardsIngress arr = false →
        arr.segment.header.seq = UInt32.ofNat seg.seq.val →
        arr.segment.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val →
        seg.text.val = arr.segment.data.length → seg.text.val < 4294967296 →
        ∃ rep, arrive.reset_for seg = ok rep ∧ (rep = .None → TcpProtoSpec.ClosedOk arr none) :=
  ⟨TcpLayerCookie.cookie_overflow_no_key mem network decoded seg now mtu noKey,
    TcpEffect.open_cookie_listener_no_key mem s at_ network decoded seg syns now mtu noKey,
    fun arr admitted hseq hf ht hlt => closed_reply_rfc seg arr admitted hseq hf ht hlt⟩

#print axioms cookie_absent_rfc

end TcpLayerDispatch
