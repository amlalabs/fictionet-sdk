import FictionetStack.Groups.Stack_holds_source
import FictionetStack.Groups.sockets_udp_calls_unheld
import UdpLayer.Top.Address

/-! # The send check's source test

`udpStackHolds st loc` is whether the send check passes for the source `loc`:
0.0.0.0 and :: always do, any other address does when `Stack.holds_source`
answers true. `unheld_of_udpStackHolds` says the native `unheld` then answers
false. The zero test of the native check is UDP's (`unspecified_eq`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerRfc

set_option autoImplicit false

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

/-- Whether the send check passes for source `loc`: 0.0.0.0 / :: always does; any other
address does when `Stack.holds_source` answers true. -/
def udpStackHolds {R MB : Usize} (st : Stack R MB) (loc : addresses.Address) : Bool :=
  (toAddress loc).zero ||
    match (Stack.holds_source st loc).match with
    | .ok b => b
    | _ => false

/-- A source the check passes is not unheld. -/
theorem unheld_of_udpStackHolds {R MB : Usize} {st : Stack R MB} {loc : addresses.Address}
    (h : udpStackHolds st loc = true) : sockets.udp_calls.unheld st loc = ok false := by
  unfold udpStackHolds at h
  unfold sockets.udp_calls.unheld
  rw [unspecified_eq, Std.bind_ok]
  cases hz : (toAddress loc).zero
  · rw [hz, Bool.false_or] at h
    cases hs : Stack.holds_source st loc using Result.cases with
    | ret b => rw [hs, Result.match.ok] at h; simp only at h; simp [h]
    | vis e k => rw [hs, Result.match.vis] at h; cases h
    | div => rw [hs, Result.match.div] at h; cases h
  · rfl

/-- What `unheld` answering true reads: the source is nonzero and `holds_source` answered false. -/
theorem holds_source_of_unheld {R MB : Usize} {st : Stack R MB} {loc : addresses.Address}
    (h : sockets.udp_calls.unheld st loc = ok true) :
    (toAddress loc).zero = false ∧ Stack.holds_source st loc = ok false := by
  unfold sockets.udp_calls.unheld at h
  rw [unspecified_eq, Std.bind_ok] at h
  cases hz : (toAddress loc).zero
  · rw [hz] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    cases b
    · exact ⟨rfl, hb⟩
    · simp at h
  · rw [hz] at h; simp at h

end StackGlue.Poll
