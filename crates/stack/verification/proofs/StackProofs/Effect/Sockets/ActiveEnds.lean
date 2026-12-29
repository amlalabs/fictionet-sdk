import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.sockets_tcp_ConnectError
import Library

/-! # The ends `connect` opens between: `active_ends` by its tests -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

local notation "Ends" => core.result.Result (addresses.Address × Bool) sockets.tcp.ConnectError

/-- The last tests, for the source chosen: a remote a connection may go to, and a way there. -/
def endsFrom (stack : stackOn! lm im) (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint)
    (source : addresses.Address) : Result Ends := do
  let bad ← sockets.tcp_calls.bad_remote remote.address
  if (remote.port = 0#u16) || bad then ok (.Err .Unaddressable)
  else
    let way ← Stack.reaches lm.mem im.mem stack source remote.address
    if way then ok (.Ok (source, decide (from_.port = 0#u16))) else ok (.Err .Unaddressable)

/-- The source: the address asked for, or one the stack chooses for the remote. -/
def endsOf (stack : stackOn! lm im) (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint) : Result Ends :=
  match from_.address with
  | none => do
    let chosen ← Stack.source_for lm.mem im.mem stack remote.address
    match chosen with
    | none => ok (.Err .Unaddressable)
    | some source => endsFrom stack remote from_ source
  | some source => do
    let zero ← sockets.udp_calls.unspecified source
    if zero then ok (.Err .Unaddressable) else endsFrom stack remote from_ source

theorem active_ends_eq (cx : iface.context.Context) (stack : stackOn! lm im)
    (remote : addresses.Endpoint)
    (from_ : sockets.ListenEndpoint) :
    sockets.tcp_calls.active_ends lm.mem im.mem cx stack remote from_ = (match remote.address with
      | .V4 octets => do
        let broadcast ← cx.directed_broadcast (core.num.U32.from_be_bytes octets)
        if broadcast then ok (.Err .Unaddressable)
        else endsOf stack remote from_
      | .V6 _ => if cx.device_ip_mtu < fictionet_layer_link.nd.MIN_LINK_MTU then ok (.Err .Unaddressable)
        else endsOf stack remote from_) := by
  unfold sockets.tcp_calls.active_ends endsOf endsFrom iface.context.Context.impl.device_ip_mtu
  cases remote.address <;> cases from_.address <;> simp only [lift, Std.bind_ok] <;> rfl

/-- Ends are given only for a remote a connection may go to, with a way there. -/
theorem active_ends_passed {cx : iface.context.Context} {stack : stackOn! lm im} {remote : addresses.Endpoint}
    {from_ : sockets.ListenEndpoint} {source : addresses.Address} {drawn : Bool}
    (run : sockets.tcp_calls.active_ends lm.mem im.mem cx stack remote from_ = ok (.Ok (source, drawn))) :
    remote.port ≠ 0#u16 ∧ sockets.tcp_calls.bad_remote remote.address = ok false ∧
      Stack.reaches lm.mem im.mem stack source remote.address = ok true := by
  have tests {source'} (run : endsFrom stack remote from_ source' = ok (.Ok (source, drawn))) :
      remote.port ≠ 0#u16 ∧ sockets.tcp_calls.bad_remote remote.address = ok false ∧
        Stack.reaches lm.mem im.mem stack source remote.address = ok true := by
    obtain ⟨bad, tested, run⟩ := Library.bind_ok_inv run
    split at run
    · cases Library.ok_inj run
    next good =>
      obtain ⟨way, reached, run⟩ := Library.bind_ok_inv run
      cases way <;> cases Library.ok_inj run
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at good
      exact ⟨good.1, good.2 ▸ tested, reached⟩
  have ends_ (run : endsOf stack remote from_ = ok (.Ok (source, drawn))) :
      remote.port ≠ 0#u16 ∧ sockets.tcp_calls.bad_remote remote.address = ok false ∧
        Stack.reaches lm.mem im.mem stack source remote.address = ok true := by
    unfold endsOf at run
    split at run
    · obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
      cases found with
      | none => cases Library.ok_inj run
      | some _ => exact tests run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases Library.ok_inj run
      · exact tests run
  rw [active_ends_eq] at run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · cases Library.ok_inj run
    · exact ends_ run
  · split at run
    · cases Library.ok_inj run
    · exact ends_ run

end StackEffect
