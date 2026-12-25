import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers

/-! # The addresses of a segment that a listener takes, seen from our side -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerTopHandshakeArriveListenSyn

/-- The pair with the destination as our side gives the segment's network turned around, its local address is
the destination, and ends on that network record the pair. -/
theorem pair_of_network_of {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} (h : network_of src dst = ok (some net)) :
    (∀ dp sp, HostForm.network ⟨⟨tcpToAddr dst, dp⟩, ⟨tcpToAddr src, sp⟩⟩ = some (netSwap (netOf net))) ∧
    (netSwap (netOf net)).localAddress = tcpToAddr dst ∧
    ∀ ends : conn.Ends, ends.network = swapNet net → endsToPair ends =
      ⟨⟨tcpToAddr dst, UInt16.ofNat ends.local_port.val⟩, ⟨tcpToAddr src, UInt16.ofNat ends.remote_port.val⟩⟩ := by
  cases src <;> cases dst <;>
    simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst h
    exact ⟨fun _ _ => rfl, rfl, fun ends he => by simp [endsToPair, he, swapNet, tcpToAddr]⟩

end TcpLayerTopHandshakeArriveListenSyn
