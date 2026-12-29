import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.Stack_holds_source
import FictionetStack.Groups.sockets_udp_calls_unheld
import UdpLayer.Top.Address

/-! # The send check's source test

`unheld` refuses the source of a send when it is unspecified, so that the host had none to choose,
or when `Stack.holds_source` answers that the host does not hold it (`UdpSourceUnheld`).
`udpStackHolds` says that it passes. The zero test of the native check is UDP's (`unspecified_eq`).

Only this file unfolds `sockets.udp_calls.unheld`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open UdpLayerRfc

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

theorem v4_ne_zero_of_zero_false {u : Std.Array U8 4#usize}
    (h : (toAddress (.V4 u)).zero = false) : core.num.U32.from_be_bytes u ≠ 0#u32 := by
  rw [UdpLayerTop.toAddress_v4_zero] at h; simpa using h

theorem v6_ne_zero_of_zero_false {u : Std.Array U8 16#usize}
    (h : (toAddress (.V6 u)).zero = false) : core.num.U128.from_be_bytes u ≠ 0#u128 := by
  rw [UdpLayerTop.toAddress_v6_zero] at h; simpa using h

/-- The stack's zero test is UDP's. -/
theorem unspecified_eq (loc : addresses.Address) :
    sockets.udp_calls.unspecified loc = ok (toAddress loc).zero := by
  cases loc with
  | V4 u =>
    rw [UdpLayerTop.toAddress_v4_zero]
    by_cases h0 : core.num.U32.from_be_bytes u = 0#u32
    · simp [sockets.udp_calls.unspecified, lift, h0]
    · simp [sockets.udp_calls.unspecified, lift, h0]
  | V6 u =>
    rw [UdpLayerTop.toAddress_v6_zero]
    by_cases h0 : core.num.U128.from_be_bytes u = 0#u128
    · simp [sockets.udp_calls.unspecified, lift, h0]
    · simp [sockets.udp_calls.unspecified, lift, h0]

/-- Whether the send check passes for the source `loc`. -/
def udpStackHolds {im : IpMemory} (st : stackOn! lm im) (loc : addresses.Address) : Bool :=
  !(toAddress loc).zero &&
    match (Stack.holds_source lm.mem im.mem st loc).match with
    | .ok held => held
    | _ => false

/-- Why `unheld` refuses `loc`: it is unspecified, or the host does not hold it. -/
def UdpSourceUnheld {im : IpMemory} (st : stackOn! lm im) (loc : addresses.Address) : Prop :=
  (toAddress loc).zero = true ∨ Stack.holds_source lm.mem im.mem st loc = ok false

variable {im : IpMemory} {st : stackOn! lm im} {loc : addresses.Address}

theorem unheld_iff : sockets.udp_calls.unheld lm.mem im.mem st loc = ok true ↔ UdpSourceUnheld st loc := by
  unfold sockets.udp_calls.unheld UdpSourceUnheld
  rw [unspecified_eq, Std.bind_ok]
  cases (toAddress loc).zero <;> cases Stack.holds_source lm.mem im.mem st loc using Result.cases <;> simp

/-- A source the check passes is not unheld. -/
theorem unheld_of_udpStackHolds (h : udpStackHolds st loc = true) : sockets.udp_calls.unheld lm.mem im.mem st loc = ok false := by
  unfold sockets.udp_calls.unheld
  unfold udpStackHolds at h
  rw [unspecified_eq, Std.bind_ok]
  cases zero : (toAddress loc).zero <;> cases held : Stack.holds_source lm.mem im.mem st loc using Result.cases <;> simp_all

/-- What `unheld` answering false reads: the check passes the source. -/
theorem udpStackHolds_of_unheld (h : sockets.udp_calls.unheld lm.mem im.mem st loc = ok false) : udpStackHolds st loc = true := by
  unfold sockets.udp_calls.unheld at h
  unfold udpStackHolds
  rw [unspecified_eq, Std.bind_ok] at h
  cases zero : (toAddress loc).zero <;> cases held : Stack.holds_source lm.mem im.mem st loc using Result.cases <;> simp_all

/-- `unheld` returns where `Stack.holds_source` does. -/
theorem unheld_returns_of_holds {held : Bool} (holds : Stack.holds_source lm.mem im.mem st loc = ok held) :
    ∃ u, sockets.udp_calls.unheld lm.mem im.mem st loc = ok u := by
  unfold sockets.udp_calls.unheld
  rw [unspecified_eq, Std.bind_ok, holds, Std.bind_ok]
  cases (toAddress loc).zero <;> exact ⟨_, rfl⟩

end StackGlue.Poll
