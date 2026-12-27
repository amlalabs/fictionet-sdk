import AddressOctets
import DatagramsInterface.Effect.Length
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith

/-! # What TCP asks IP to carry for a reset it owes

It depends on the reset alone, so TCP asks for the same each time it offers the reset. It is short, and goes between the
addresses of the reset. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace TcpTop

variable {owed : Owed} {request : IpSend U32 Unit}

/-- TCP asks IP for `request` to send the reset `owed`. -/
def OwedRequest (owed : Owed) (request : IpSend U32 Unit) : Prop :=
  send_of_owed owed (TcpEffect.wireLen owed) = ok request

theorem OwedRequest.unique {other : IpSend U32 Unit} (asks : OwedRequest owed request) (again : OwedRequest owed other) :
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

/-- The wire length used by TCP when it offers the owed reply. -/
theorem OwedRequest.send (asks : OwedRequest owed request) :
    ∃ len, owed.wire_len = ok len ∧ send_of_owed owed len = ok request :=
  ⟨_, TcpEffect.owed_wire_len_eq owed, asks⟩

/-- The IP request names the reply's specified local address, in the destination's family. -/
theorem OwedRequest.source (asks : OwedRequest owed request)
    (specified : match owed.ends.network with
      | .V4 source _ => source ≠ 0#u32
      | .V6 source _ => source ≠ 0#u128) :
    match request.destination with
    | .V4 _ => ∃ src, request.source = .V4 src ∧ core.num.U32.from_be_bytes src ≠ 0#u32
    | .V6 _ => ∃ src, request.source = .V6 src ∧ core.num.U128.from_be_bytes src ≠ 0#u128 := by
  have ends := asks.ends
  cases network : owed.ends.network with
  | V4 =>
    rw [network] at specified ends
    have ⟨from_, to_⟩ := Library.ok_pair_inj ((TcpEffect.addresses_of_v4 _ _).symm.trans ends)
    rw [← to_]
    exact ⟨_, from_.symm, by rwa [AddressOctets.u32_from_to]⟩
  | V6 =>
    rw [network] at specified ends
    have ⟨from_, to_⟩ := Library.ok_pair_inj ((TcpEffect.addresses_of_v6 _ _).symm.trans ends)
    rw [← to_]
    exact ⟨_, from_.symm, by rwa [AddressOctets.u128_from_to]⟩

#print axioms OwedRequest.ends
#print axioms OwedRequest.short

end TcpTop
