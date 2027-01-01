import StackProofs.Top.Glue.PollReturnsDevice
import FictionetStack.Groups.iface_egress_lent
import UdpLayer.Lemmas.Rfc.RangeMut
import UdpLayer.Step.Receive
import Library

/-! # The room a device lends, and the windows that the layers write

Each window of a slice lies in it, and the slice has its length after the window is written back. So
the frame goes back to the device as long as the room was, whatever was written. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- A window of `size` octets and what writes it back. -/
structure RoomWindow (out : Slice U8) (size : Nat) (part : Slice U8) (put : Slice U8 → Slice U8) : Prop where
  size : part.length = size
  put : ∀ written : Slice U8, (put written).length = out.length

theorem room_between (out : Slice U8) (first last : Usize) (ordered : first.val ≤ last.val) (inside : last.val ≤ out.length) :
    ∃ part put, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start := first, «end» := last } = ok (part, put) ∧ RoomWindow out (last.val - first.val) part put := by
  obtain ⟨part, put, cut, shape⟩ := UdpLayerRfc.range_mut_spec ({ start := first, «end» := last } : core.ops.range.Range Usize)
    out ordered inside
  refine ⟨part, put, cut, shape.length, fun written => ?_⟩
  rw [shape.write]
  simp [Slice.length]

theorem room_to (out : Slice U8) (last : Usize) (inside : last.val ≤ out.length) :
    ∃ part put, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
      { «end» := last } = ok (part, put) ∧ RoomWindow out last.val part put := by
  obtain ⟨part, put, cut, shape⟩ := UdpLayerSim.range_to_mut_spec last out inside
  refine ⟨part, put, cut, shape.length, fun written => ?_⟩
  have whole := congrArg List.length (shape.write written)
  simpa [Slice.length] using whole

theorem room_from (out : Slice U8) (first : Usize) (inside : first.val ≤ out.length) :
    ∃ part put, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out
      { start := first } = ok (part, put) ∧ RoomWindow out (out.length - first.val) part put := by
  obtain ⟨⟨part, put⟩, cut, _, size, write⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      ({ start := first } : core.ops.range.RangeFrom Usize) out inside)
  refine ⟨part, put, cut, size, fun written => ?_⟩
  have whole := congrArg List.length (write written)
  simpa [Slice.length] using whole

theorem room_filled (part : Slice U8) (octet : U8) :
    ∃ filled, core.slice.Slice.fill core.clone.CloneU8 part octet = ok filled := by
  obtain ⟨filled, run, _⟩ := Library.ok_of_spec
    (core.slice.Slice.fill.spec core.clone.CloneU8 part octet (by simp [core.clone.impls.CloneU8.clone]))
  exact ⟨filled, run⟩

theorem room_copied (part from_ : Slice U8) (size : part.length = from_.length) :
    ∃ copied, core.slice.Slice.copy_from_slice core.marker.CopyU8 part from_ = ok copied := by
  obtain ⟨copied, run, _⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 part from_ size)
  exact ⟨copied, run⟩

/-- What `lent` answers: no room and the device as it was, or enough room, which goes back written. -/
theorem DeviceSends.lends {D : Type} {driver : device.Device D} {Holds : D → Prop} {most : Nat}
    (sends : DeviceSends driver Holds most) {dev : D} (holds : Holds dev) (now : fictionet_core.Time) {len : Usize}
    (fits : len.val ≤ most) :
    ∃ room back, iface.egress.lent driver dev now len = ok (room, back) ∧ (room = none → Holds (back none)) ∧
      ∀ buf, room = some buf → len.val ≤ buf.length ∧ ∀ written : Slice U8, written.length = buf.length →
        ∃ next, driver.send (back (some written)) = ok next ∧ Holds next := by
  obtain ⟨lent, back, transmit, refused, taken⟩ := sends.transmit now holds fits
  unfold iface.egress.lent
  rw [transmit, Std.bind_ok, Std.uncurry_apply_pair]
  cases lent with
  | none => exact ⟨none, _, rfl, fun _ => refused (.inl rfl), nofun⟩
  | some buf =>
    have size : (Slice.len buf).val = buf.length := Slice.len_val buf
    dsimp only
    by_cases enough : Slice.len buf ≥ len
    · have enough' : len.val ≤ buf.length := by rw [← size]; exact enough
      rw [ite_eq_left enough]
      refine ⟨some buf, _, rfl, nofun, fun other is => ?_⟩
      obtain rfl := Option.some.inj is
      exact ⟨enough', taken _ rfl enough'⟩
    · have less : buf.length < len.val := by
        have : ¬ len.val ≤ (Slice.len buf).val := enough
        omega
      rw [ite_eq_right enough]
      exact ⟨none, _, rfl, fun _ => refused (.inr ⟨buf, rfl, less⟩), nofun⟩

#print axioms room_from
#print axioms DeviceSends.lends

end StackGlue.Poll
