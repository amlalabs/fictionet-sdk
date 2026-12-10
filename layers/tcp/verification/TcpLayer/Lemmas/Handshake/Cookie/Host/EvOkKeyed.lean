import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn

/-!
# `EvOk` with a cookie key reads the records through what they hold

`HostForm.EvOk` reads the connection logs `cs` only through the records held
(`recordAt`, `held`), the listener setting (`tsForNewAt`), the hard ICMP
close (`HardIcmpCloseOk`) and, for a cookie <SYN,ACK> or a held confirmation
(RFC 4987 §3.6), the ports a live connection keeps (`kept`). Readings that
agree on these give the same `EvOk`, with or without a cookie key.

`evOk_congr_keyed`: `TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen`
at any cookie key: the two cookie arms read `held` and `kept`, every other
arm reads no key.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerCookieHost

variable {M : Type}

theorem evOk_congr_keyed {cs1 cs2 : Nat → List (Inc M)} {pre : List (HostEv M)} {e : HostEv M}
    (hrec : ∀ n, recordAt cs1 pre n = recordAt cs2 pre n)
    (hts : ∀ n, tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hard : ∀ n t passive, HardIcmpCloseOk cs1 pre n t passive → HardIcmpCloseOk cs2 pre n t passive)
    (hkept : kept cs1 pre = kept cs2 pre)
    {dropSynFin : Bool} {cookies : Option Cookie.Keyed} :
    EvOk cs1 pre e dropSynFin cookies → EvOk cs2 pre e dropSynFin cookies := by
  have hheld : held cs1 pre = held cs2 pre := by unfold held; rw [funext hrec]
  cases e with
  | cookie t a r =>
    unfold EvOk
    rw [hheld, hkept]
    exact id
  | cookieHeld t a =>
    unfold EvOk
    rw [hheld, hkept]
    exact id
  | conn n x =>
    exact TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen (e := .conn n x) hrec hts hard hkept (dropSynFin := dropSynFin)
  | closed t a r =>
    exact TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen (e := .closed t a r) hrec hts hard hkept (dropSynFin := dropSynFin)
  | listen t n a r =>
    exact TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen (e := .listen t n a r) hrec hts hard hkept (dropSynFin := dropSynFin)
  | ignored t a =>
    exact TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen (e := .ignored t a) hrec hts hard hkept (dropSynFin := dropSynFin)
  | discarded t src dst s err =>
    exact TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen (e := .discarded t src dst s err)
      hrec hts hard hkept (dropSynFin := dropSynFin)
  | refused t l la why =>
    exact TcpLayerTopHandshakeListenSynTrace.evOk_congr_listen (e := .refused t l la why) hrec hts hard hkept (dropSynFin := dropSynFin)

end TcpLayerCookieHost
