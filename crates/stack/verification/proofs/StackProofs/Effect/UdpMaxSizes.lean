import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_udp_max_sizes
import StackProofs.Effect.Tx.Memory

/-! # `udp_max_sizes`: the sizes IP answers

The stack asks IP for the remote address and hands both numbers on. A datagram to the host itself may be as long as the host
receives, so there the second number is the first. For an IPv4 remote the stack names the local address as the source, or
`0.0.0.0` when that is an IPv6 address. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

/-- The IPv4 source the stack names to IP: `source`, or `0.0.0.0` for an IPv6 address. -/
def sizeSource4 (source : fictionet_core.addresses.Address) : U32 :=
  match source with
  | .V4 octets => core.num.U32.from_be_bytes octets
  | .V6 _ => 0#u32

private theorem widen (x : U32) : (UScalar.cast .Usize x : Usize).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)

/-- For an IPv4 remote the answer is that of `Ip::max_sizes4`. -/
theorem udp_max_sizes_v4 {stack : stackOn! lm im} (source : fictionet_core.addresses.Address)
    {remote : Array U8 4#usize} {tos : U8} {sizes : U32 × U32}
    (asked : fictionet_layer_ip.Ip.max_sizes4 (Tx.ipMem im) stack.ip stack.last_now
      (sizeSource4 source, core.num.U32.from_be_bytes remote, tos) = ok sizes) {home : Bool}
    (turned : tx.Stack.turns_back_at lm.mem im.mem stack (.V4 remote) stack.last_now = ok home) :
    ∃ answer, Stack.udp_max_sizes lm.mem im.mem stack source (.V4 remote) tos = ok answer ∧
      answer.1.val = sizes.1.val ∧ answer.2.val = if home then sizes.1.val else sizes.2.val := by
  refine ⟨(UScalar.cast .Usize sizes.1, if home then UScalar.cast .Usize sizes.1 else UScalar.cast .Usize sizes.2), ?_, widen _,
    by cases home <;> exact widen _⟩
  obtain ⟨receive, send⟩ := sizes
  unfold Stack.udp_max_sizes
  cases source <;> simp only [sizeSource4] at asked <;> simp only [lift, Std.bind_ok] <;>
    erw [asked, Std.bind_ok, uncurry_apply_pair, turned, Std.bind_ok] <;>
    cases home <;> rfl

/-- For an IPv6 remote the answer is that of `Ip::max_sizes6`. -/
theorem udp_max_sizes_v6 {stack : stackOn! lm im} (source : fictionet_core.addresses.Address)
    {remote : Array U8 16#usize} (tos : U8) {sizes : U32 × U32}
    (asked : fictionet_layer_ip.Ip.max_sizes6 (Tx.ipMem im) stack.ip
      (core.num.U128.from_be_bytes remote) = ok sizes) {home : Bool}
    (turned : tx.Stack.turns_back_at lm.mem im.mem stack (.V6 remote) stack.last_now = ok home) :
    ∃ answer, Stack.udp_max_sizes lm.mem im.mem stack source (.V6 remote) tos = ok answer ∧
      answer.1.val = sizes.1.val ∧ answer.2.val = if home then sizes.1.val else sizes.2.val := by
  refine ⟨(UScalar.cast .Usize sizes.1, if home then UScalar.cast .Usize sizes.1 else UScalar.cast .Usize sizes.2), ?_, widen _,
    by cases home <;> exact widen _⟩
  obtain ⟨receive, send⟩ := sizes
  unfold Stack.udp_max_sizes
  simp only [lift, Std.bind_ok]
  erw [asked, Std.bind_ok, uncurry_apply_pair, turned, Std.bind_ok]
  cases home <;> rfl

end StackEffect
