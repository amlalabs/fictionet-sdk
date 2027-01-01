import AddressOctets
import RfcFormTcpReading
import DatagramsInterface.Effect.Length
import DatagramsInterface.Effect.LeadingNone
import Library
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Top.CallForm.NetworkAddrs

/-! # What TCP asks IP to carry for a reset it owes

It depends on the reset alone, so TCP asks for the same each time it offers the reset. It is short, and goes between the
addresses of the reset. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_datagrams (IpSend)
open TcpLayerTop (localAddrOf remoteAddrOf)
open TcpProtoSpec.HostCalls (tcpToAddr)

set_option autoImplicit false

namespace TcpTop

variable {owed : Owed} {request : IpSend U32 fictionet_interface_datagrams.Leading}

/-- TCP asks IP for `request` to send the reset `owed`. -/
def OwedRequest (owed : Owed) (request : IpSend U32 fictionet_interface_datagrams.Leading) : Prop :=
  send_of_owed owed (TcpEffect.wireLen owed) = ok request

theorem OwedRequest.unique {other : IpSend U32 fictionet_interface_datagrams.Leading} (asks : OwedRequest owed request) (again : OwedRequest owed other) :
    other = request := Library.ok_inj (again.symm.trans asks)

/-- What `send_of_with` asks for goes between the addresses it was given. -/
theorem ends_of_send {network len tos hop} (ran : send_of_with network len tos hop = ok request) :
    addresses_of network = ok (request.source, request.destination) := by
  rw [TcpEffect.send_of_with_eq] at ran
  obtain ⟨⟨_, _⟩, named, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  exact Library.ok_inj ran ▸ named

theorem OwedRequest.ends (asks : OwedRequest owed request) :
    addresses_of owed.ends.network = ok (request.source, request.destination) := ends_of_send asks

theorem OwedRequest.short (asks : OwedRequest owed request) : request.payload.val ≤ 32 := by
  unfold OwedRequest at asks
  rw [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq] at asks
  obtain ⟨⟨_, _⟩, -, asks⟩ := Library.bind_ok_inv asks
  obtain ⟨_, length, asks⟩ := Library.bind_ok_inv asks
  obtain rfl := Library.ok_inj asks
  obtain ⟨_, ran, value⟩ := DatagramsEffect.length_val (TcpEffect.wireLen owed)
  obtain rfl := Library.ok_inj (ran.symm.trans length)
  rw [value, TcpEffect.wireLen_val]
  split_ifs <;> decide

/-- TCP is no host that initializes. -/
theorem OwedRequest.plain (asks : OwedRequest owed request) : request.initializing = false := by
  unfold OwedRequest at asks
  rw [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq] at asks
  obtain ⟨⟨_, _⟩, -, asks⟩ := Library.bind_ok_inv asks
  obtain ⟨_, -, asks⟩ := Library.bind_ok_inv asks
  exact Library.ok_inj asks ▸ rfl

/-- The request is TCP's own, on the way of the reply, without IP options. -/
theorem OwedRequest.fields (asks : OwedRequest owed request) :
    tcpToAddr request.source = localAddrOf owed.ends.network ∧ tcpToAddr request.destination = remoteAddrOf owed.ends.network ∧
      request.protocol = 6#u8 ∧ request.options.len = 0#u8 ∧ request.tos = owed.tos := by
  have ends := asks.ends
  unfold OwedRequest at asks
  rw [TcpEffect.send_of_owed_eq, TcpEffect.send_of_with_eq] at asks
  obtain ⟨⟨_, _⟩, -, asks⟩ := Library.bind_ok_inv asks
  obtain ⟨_, -, asks⟩ := Library.bind_ok_inv asks
  obtain rfl := Library.ok_inj asks
  refine and_assoc.mp ⟨?_, by simp [PROTOCOL], DatagramsEffect.none_len, rfl⟩
  cases network : owed.ends.network <;> rw [network] at ends
  · rw [TcpEffect.addresses_of_v4] at ends
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ends
    exact ⟨by simp [tcpToAddr, localAddrOf, AddressOctets.u32_from_to],
        by simp [tcpToAddr, remoteAddrOf, AddressOctets.u32_from_to]⟩
  · rw [TcpEffect.addresses_of_v6] at ends
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ends
    exact ⟨by simp [tcpToAddr, localAddrOf, AddressOctets.u128_from_to],
        by simp [tcpToAddr, remoteAddrOf, AddressOctets.u128_from_to]⟩

#print axioms OwedRequest.ends
#print axioms OwedRequest.short

end TcpTop
