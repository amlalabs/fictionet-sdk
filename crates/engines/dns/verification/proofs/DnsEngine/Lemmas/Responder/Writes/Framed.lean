import Dns.Facts.Wire
import DnsEngine.Inv.Responder.Run
import DnsFraming
import Library

/-! # A framed reply in the buffer of a stream

`serve` writes each reply with its length before it (RFC 1035 4.2.2), after the `written` octets that it wrote before (`frame_written`). A
reply that has no room changes nothing (`frame_refused`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsResponderLift

variable {out after view : Slice U8} {back : Slice U8 → Slice U8} {written : Usize}
  {reply : fictionet_proto_dns.dns_framing.StreamMessage}

/-- `setSlice!` of a list as long as the rest is the front and that list. -/
theorem setSlice_full {α : Type} (s s' : List α) (i : Nat) (hi : i ≤ s.length)
    (hl : s'.length = s.length - i) : s.setSlice! i s' = s.take i ++ s' := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (le_of_eq hl), List.take_of_length_le (le_refl _),
    List.drop_eq_nil_of_le (by omega), List.append_nil]

/-- The octets after the first `written` ones, lent out and handed back. -/
theorem lent (inOut : written.val ≤ out.length)
    (lend : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out { start := written } = ok (view, back)) :
    view.val = out.val.drop written.val ∧ ∀ {given : Slice U8}, given.length = out.length - written.val →
      (back given).val = out.val.take written.val ++ given.val := by
  obtain ⟨⟨_, _⟩, run, isView, -, isBack⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec (α := U8) { start := written } out inOut)
  simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] at lend
  rw [run, ok.injEq, Prod.mk.injEq] at lend
  obtain ⟨rfl, rfl⟩ := lend
  exact ⟨isView, fun length => by rw [isBack]; exact setSlice_full _ _ _ inOut length⟩

/-- The frame of `reply` is written in the `n` octets after the first `written` ones. -/
structure FrameWritten (out : Slice U8) (written : Usize) (reply : Slice U8) (n : Usize) (back after : Slice U8) : Prop where
  size : n.val = reply.length + 2
  room : written.val + n.val ≤ out.length
  length : after.length = out.length - written.val
  octets : wireOf (after.val.take n.val) = Dns.tcpFrame (wireOf reply.val)
  back_eq : back.val = out.val.take written.val ++ after.val

theorem frame_written {n : Usize} (inOut : written.val ≤ out.length)
    (lend : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out { start := written } = ok (view, back))
    (wrote : fictionet_proto_dns.dns_framing.StreamMessage.write_to_prefix reply view = ok (.Ok n, after)) :
    FrameWritten out written reply.message n (back after) after := by
  obtain ⟨isView, isBack⟩ := lent inOut lend
  obtain ⟨_, _, run, fits, big, cut⟩ := DnsFraming.write_tcpFrame reply view
  rw [wrote, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  have small : reply.message.length < 2 ^ 16 := not_le.mp fun over => by cases (big over).1
  have room : reply.message.length + 2 ≤ view.length := not_lt.mp fun over => by cases (cut small over).1
  obtain ⟨_, same, size, octets, rest⟩ := fits small room
  cases same
  have size : n.val = reply.message.length + 2 := by rw [size]; simp [Dns.tcpFrame]; omega
  have viewLength : view.length = out.length - written.val := by simp only [Slice.length, isView, List.length_drop]
  have length : after.length = out.length - written.val := by
    have front := congrArg List.length octets
    have rest := congrArg List.length rest
    simp only [List.length_map, List.length_take, List.length_drop, Dns.tcpFrame, List.length_append, Dns.Wire.length_beBytes] at front rest
    simp only [Slice.length] at size room viewLength inOut ⊢
    omega
  exact ⟨size, by omega, length, octets, isBack length⟩

theorem FrameWritten.same_length {n : Usize} {reply : Slice U8} (is : FrameWritten out written reply n after view) : after.length = out.length := by
  have room := is.room
  have length := is.length
  simp only [Slice.length, is.back_eq, List.length_append, List.length_take] at room length ⊢
  omega

/-- The frame stands after what was written before. -/
theorem FrameWritten.octets_all {n : Usize} {reply : Slice U8} (is : FrameWritten out written reply n after view) :
    wireOf (after.val.take (written.val + n.val)) = wireOf (out.val.take written.val) ++ Dns.tcpFrame (wireOf reply.val) := by
  have front : (out.val.take written.val).length = written.val := by
    have room := is.room
    simp only [Slice.length] at room
    rw [List.length_take]; omega
  rw [is.back_eq, ← is.octets, List.take_append, List.take_of_length_le (by omega), front, Nat.add_sub_cancel_left]
  simp [wireOf]

/-- A reply that was not written is too long for a frame, or for the room. -/
theorem frame_refused {flaw : fictionet_codec.error.Flaw} (inOut : written.val ≤ out.length)
    (lend : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out { start := written } = ok (view, back))
    (wrote : fictionet_proto_dns.dns_framing.StreamMessage.write_to_prefix reply view = ok (.Err flaw, after)) :
    back after = out ∧ (reply.message.length < 2 ^ 16 → out.length - written.val < reply.message.length + 2) := by
  obtain ⟨isView, isBack⟩ := lent inOut lend
  have viewLength : view.length = out.length - written.val := by simp only [Slice.length, isView, List.length_drop]
  obtain ⟨_, _, run, fits, big, cut⟩ := DnsFraming.write_tcpFrame reply view
  rw [wrote, ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl⟩ := run
  have short : reply.message.length < 2 ^ 16 → view.length < reply.message.length + 2 := fun small => not_le.mp fun room => by
    obtain ⟨_, same, -⟩ := fits small room
    cases same
  have same : after = view := by
    by_cases small : reply.message.length < 2 ^ 16
    · exact (cut small (short small)).2
    · exact (big (not_lt.mp small)).2
  refine ⟨Slice.ext _ _ ?_, viewLength ▸ short⟩
  rw [same, isBack viewLength, isView, List.take_append_drop]

end DnsResponderLift
