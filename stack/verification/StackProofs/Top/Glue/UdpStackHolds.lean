import FictionetStack.Groups.Stack_holds_source
import FictionetStack.Groups.sockets_udp_calls_unheld
import UdpLayer.Top.Address
import StackProofs.Effect.Stack.Sources

/-! # The send check's source test

`udpStackHolds st loc` is whether the send check passes for the source `loc`:
`::` always does, `0.0.0.0` does when the stack holds an IPv4 source address
(`st.sources.1 ≠ 0#u32`), and any nonzero address does when `Stack.holds_source`
answers true. `unheld_of_udpStackHolds` says the native `unheld` then answers
false. `UdpSourceUnheld` states the two cases in which `unheld` answers true.
The zero test of the native check is UDP's (`unspecified_eq`).
Only this file unfolds `sockets.udp_calls.unheld`. -/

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

/-- Whether the send check passes for source `loc`: `::` always does; `0.0.0.0`
does when the stack has an IPv4 source address (`st.sources.1 ≠ 0#u32`); any
nonzero address does when `Stack.holds_source` answers true. -/
def udpStackHolds {R MB : Usize} (st : Stack R MB) (loc : addresses.Address) : Bool :=
  if (toAddress loc).zero then
    match loc with
    | .V4 _ => decide (st.sources.1 ≠ 0#u32)
    | .V6 _ => true
  else
    match (Stack.holds_source st loc).match with
    | .ok b => b
    | _ => false

/-- Why `unheld` refused `loc`: either `loc` is nonzero and `Stack.holds_source`
answered `false`, or `loc` is `0.0.0.0` and the stack has no IPv4 source
(`st.sources.1 = 0#u32`). -/
def UdpSourceUnheld {R MB : Usize} (st : Stack R MB) (loc : addresses.Address) : Prop :=
  ((toAddress loc).zero = false ∧ Stack.holds_source st loc = ok false) ∨
  ((toAddress loc).zero = true ∧ (∃ a, loc = .V4 a) ∧ st.sources.1 = 0#u32)

/-- Wildcard IPv4 passes `udpStackHolds` whenever the stack has an IPv4 source. -/
theorem udpStackHolds_v4_zero {R MB : Usize} {st : Stack R MB} (h : st.sources.1 ≠ 0#u32) :
    udpStackHolds st (.V4 (Array.repeat 4#usize 0#u8)) = true := by
  unfold udpStackHolds
  have hz : (toAddress (.V4 (Array.repeat 4#usize 0#u8))).zero = true := by decide
  rw [hz]
  simp [h]

/-- A source the check passes is not unheld. -/
theorem unheld_of_udpStackHolds {R MB : Usize} {st : Stack R MB} {loc : addresses.Address}
    (h : udpStackHolds st loc = true) : sockets.udp_calls.unheld st loc = ok false := by
  unfold udpStackHolds at h
  unfold sockets.udp_calls.unheld
  rw [unspecified_eq, Std.bind_ok]
  cases hz : (toAddress loc).zero
  · rw [hz] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hs : Stack.holds_source st loc using Result.cases with
    | ret b => rw [hs, Result.match.ok] at h; simp only at h; simp [h]
    | vis e k => rw [hs, Result.match.vis] at h; cases h
    | div => rw [hs, Result.match.div] at h; cases h
  · rw [hz] at h
    simp only [↓reduceIte] at h ⊢
    cases loc with
    | V4 u =>
      have hnz : st.sources.1 ≠ 0#u32 := by simpa using h
      simp only [StackEffect.sources_eq, Std.bind_ok, ↓reduceIte]
      rcases hsrc : st.sources with ⟨i, j⟩
      rw [hsrc] at hnz
      simp [hnz]
    | V6 u =>
      simp

/-- A nonzero source rejected by `Stack.holds_source` is unheld. -/
theorem unheld_of_holds_source_false {R MB : Usize} {st : Stack R MB} {loc : addresses.Address}
    (hnz : (toAddress loc).zero = false) (hnot : Stack.holds_source st loc = ok false) :
    sockets.udp_calls.unheld st loc = ok true := by
  unfold sockets.udp_calls.unheld
  rw [unspecified_eq, hnz, Std.bind_ok]
  simp [hnot]

/-- Wildcard IPv4 with no IPv4 source on the stack is unheld. -/
theorem unheld_of_no_ipv4_source {R MB : Usize} {st : Stack R MB} {loc : addresses.Address}
    (hz : (toAddress loc).zero = true) (hv4 : ∃ a, loc = .V4 a) (h0 : st.sources.1 = 0#u32) :
    sockets.udp_calls.unheld st loc = ok true := by
  obtain ⟨a, rfl⟩ := hv4
  unfold sockets.udp_calls.unheld
  rw [unspecified_eq, hz, Std.bind_ok]
  simp only [StackEffect.sources_eq, Std.bind_ok, ↓reduceIte]
  rcases hsrc : st.sources with ⟨i, j⟩
  rw [hsrc] at h0
  simp only at h0
  simp [h0]

/-- What `unheld` answering false reads: the check passes the source. -/
theorem udpStackHolds_of_unheld {R MB : Usize} {st : Stack R MB} {loc : addresses.Address}
    (h : sockets.udp_calls.unheld st loc = ok false) : udpStackHolds st loc = true := by
  unfold sockets.udp_calls.unheld at h
  rw [unspecified_eq, Std.bind_ok] at h
  unfold udpStackHolds
  cases hz : (toAddress loc).zero
  · rw [hz] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    cases b
    · simp at h
    · simp [hb]
  · rw [hz] at h
    simp only [↓reduceIte] at h
    cases loc with
    | V4 a =>
      simp only [Std.bind_ok, ↓reduceIte, Stack.impl.sources] at h
      rcases hsrc : st.sources with ⟨i, j⟩
      rw [hsrc] at h
      have h0 : i ≠ 0#u32 := by simpa using Library.ok_inj h
      simp [h0]
    | V6 a => rfl

/-- What `unheld` answering true reads: either the source is nonzero and
`holds_source` answered false, or it is `0.0.0.0` with no IPv4 source on the
stack. -/
theorem source_unheld_of_unheld {R MB : Usize} {st : Stack R MB} {loc : addresses.Address}
    (h : sockets.udp_calls.unheld st loc = ok true) :
    UdpSourceUnheld st loc := by
  unfold sockets.udp_calls.unheld at h
  rw [unspecified_eq, Std.bind_ok] at h
  cases hz : (toAddress loc).zero
  · rw [hz] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
    cases b
    · exact Or.inl ⟨hz, hb⟩
    · simp at h
  · rw [hz] at h
    simp only [↓reduceIte] at h
    cases loc with
    | V4 a =>
      simp only [Std.bind_ok, ↓reduceIte, StackEffect.sources_eq] at h
      rcases hsrc : st.sources with ⟨i, j⟩
      rw [hsrc] at h
      have h0 : i = 0#u32 := by simpa using Library.ok_inj h
      exact Or.inr ⟨hz, ⟨a, rfl⟩, by rw [hsrc]; exact h0⟩
    | V6 a =>
      simp at h

/-- When `Stack.holds_source` returns, `unheld` returns `!udpStackHolds`. -/
theorem unheld_eq_of_holds_source {R MB : Usize} {st : Stack R MB} {loc : addresses.Address} {b : Bool}
    (hb : Stack.holds_source st loc = ok b) :
    sockets.udp_calls.unheld st loc = ok (!udpStackHolds st loc) := by
  unfold sockets.udp_calls.unheld udpStackHolds
  rw [unspecified_eq, Std.bind_ok]
  cases hz : (toAddress loc).zero
  · simp only [Bool.false_eq_true, ↓reduceIte, hb, Std.bind_ok, Result.match.ok]
    cases b <;> rfl
  · simp only [↓reduceIte]
    cases loc with
    | V4 a =>
      simp only [Std.bind_ok, ↓reduceIte, StackEffect.sources_eq]
      rcases hsrc : st.sources with ⟨i, j⟩
      by_cases h0 : i = 0#u32 <;> simp [h0]
    | V6 a =>
      simp

end StackGlue.Poll
