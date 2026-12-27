import FictionetLayerUdp.Groups.connected_ConnectedUdp_new
import Library

/-! # `ConnectedUdp::new`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected

set_option autoImplicit false

namespace UdpEffect

/-- What `new` checks of the four addresses and the two ports. -/
structure EndsOk (binding : ConnectedUdp) : Prop where
  local_port : binding.local.port ≠ 0#u16
  remote_port : binding.remote.port ≠ 0#u16
  local_unicast : unicast binding.local.address = ok true
  remote_unicast : unicast binding.remote.address = ok true
  source_unicast : unicast binding.inner_source = ok true
  destination_unicast : unicast binding.inner_destination = ok true
  outer : ∃ pair, udp_addresses binding.local.address binding.remote.address = ok (some pair)
  inner : ∃ pair, udp_addresses binding.inner_source binding.inner_destination = ok (some pair)

/-- A binding `new` made has the ends it was asked for, and they are in order. -/
theorem new_to_run {binding made : ConnectedUdp} {limit : U32}
    (ran : ConnectedUdp.new binding.local binding.remote binding.inner_source
      binding.inner_destination binding.protocol limit = ok (some made)) :
    EndsOk binding := by
  unfold ConnectedUdp.new at ran
  split at ran
  · cases Library.ok_inj ran
  split at ran
  · cases Library.ok_inj ran
  obtain ⟨b, local_unicast, ran⟩ := Library.bind_ok_inv ran
  obtain rfl : b = true := by cases b <;> [cases Library.ok_inj ran; rfl]
  obtain ⟨b, remote_unicast, ran⟩ := Library.bind_ok_inv ran
  obtain rfl : b = true := by cases b <;> [cases Library.ok_inj ran; rfl]
  obtain ⟨b, source_unicast, ran⟩ := Library.bind_ok_inv ran
  obtain rfl : b = true := by cases b <;> [cases Library.ok_inj ran; rfl]
  obtain ⟨b, destination_unicast, ran⟩ := Library.bind_ok_inv ran
  obtain rfl : b = true := by cases b <;> [cases Library.ok_inj ran; rfl]
  obtain ⟨outer, outerRan, ran⟩ := Library.bind_ok_inv ran
  cases outer with
  | none => cases Library.ok_inj ran
  | some outer =>
    obtain ⟨inner, innerRan, ran⟩ := Library.bind_ok_inv ran
    cases inner with
    | none => cases Library.ok_inj ran
    | some inner =>
      exact { local_port := ‹_›, remote_port := ‹_›, local_unicast, remote_unicast,
              source_unicast, destination_unicast, outer := ⟨_, outerRan⟩, inner := ⟨_, innerRan⟩ }

end UdpEffect
