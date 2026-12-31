import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn

/-!
# `EvOk` with a cookie key reads the records through what they hold

`HostForm.EvOk` reads the connection logs `cs` only through the records held
(`recordAt`, `held`), the listener setting (`tsForNewAt`), the hard ICMP
close (`HardIcmpCloseOk`) and, for a cookie <SYN,ACK> or a held confirmation
(RFC 4987 §3.6), the ports a live connection keeps (`TcpLayerCookie.KeptAlike`). Readings that
agree on these give the same `EvOk`, with or without a cookie key.

`evOk_congr_keyed`: the keyed
`TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen` (any tag, with the
`KeptAlike` premise), under the name the cookie host lemmas use.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookieHost

variable {M : Type}

theorem evOk_congr_keyed {mmsS : TcpProtoSpec.IpVersion → Nat} {cs1 cs2 : Nat → List (Inc M)} {pre : List (HostEv M)} {e : HostEv M}
    (hrec : ∀ n, recordAt cs1 pre n = recordAt cs2 pre n)
    (hts : ∀ n, tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hard : ∀ n t passive, HardIcmpCloseOk cs1 pre n t passive → HardIcmpCloseOk cs2 pre n t passive)
    (hkept : TcpLayerCookie.KeptAlike cs1 cs2 pre)
    {dropSynFin : Bool} {cookies : Option Cookie.Keyed} :
    EvOk mmsS cs1 pre e dropSynFin cookies → EvOk mmsS cs2 pre e dropSynFin cookies :=
  TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen hrec hts hard hkept

end TcpLayerCookieHost
