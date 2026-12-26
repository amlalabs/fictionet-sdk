import TcpLayer.Lemmas.Handshake.Cookie.Stash.RouteNone
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Step.Data.Arrive.Cookie.QueuedStep

/-! # The first no-row exit, answered with a cookie

A segment from IP for which the first lookup (`find_for` on the host) finds
no row, on a host whose `cookie_overflow` queues a cookie <SYN,ACK> on the
clocked host: `take` answers `Cookie`, `arrive` answers `Done`, and the
relation holds with the log extended by the `cookieOwe` event
(`arrive_transport_cookie`). The relation-level work is `cookie_queued_step`;
this lemma reads the arrival (`Arriving`, its pair, its addresses) as
`arrive_transport_closed` does.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

/-- The pair, IP layer and addresses of an arrival read off the native
ends of the segment. -/
theorem arrival_ends_facts (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hnet_of : network_of srcA dstA = ok (some net)) (hends : ends_of net sp dp = ok ends)
    (arr : Arriving) (hsrc : arr.source = tcpToAddr srcA) (hdst : arr.destination = tcpToAddr dstA)
    (hpair_eq : arr.pair = ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩)
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) :
    arr.pair = endsToPair ends ∧
      network arr.pair = some (TcpSegmentRfc.netOf ends.network) ∧
      arr.destination = (match ends.network with
        | .V4 l _ => AddressesRoutes.Address.v4 l.bv
        | .V6 l _ => AddressesRoutes.Address.v6 l.bv) ∧
      arr.source = (match ends.network with
        | .V4 _ r => AddressesRoutes.Address.v4 r.bv
        | .V6 _ r => AddressesRoutes.Address.v6 r.bv) := by
  rw [TcpEffect.ends_of_eq] at hends
  have hnetp := hnet_pair (UInt16.ofNat sp.val) (UInt16.ofNat dp.val)
  rw [← hpair_eq] at hnetp
  cases srcA with
  | V4 a =>
    cases dstA with
    | V4 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      cases Library.ok_inj hends
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpair_eq]; simp only [endsToPair, tcpToAddr]
      · rw [hnetp]; rfl
      · rw [hdst]; rfl
      · rw [hsrc]; rfl
    | V6 _ => simp [TcpEffect.network_of_eq] at hnet_of
  | V6 a =>
    cases dstA with
    | V4 _ => simp [TcpEffect.network_of_eq] at hnet_of
    | V6 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet_of
      subst hnet_of
      cases Library.ok_inj hends
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpair_eq]; simp only [endsToPair, tcpToAddr]
      · rw [hnetp]; rfl
      · rw [hdst]; rfl
      · rw [hsrc]; rfl

end TcpLayerTopHandshakeArriveDispatch
