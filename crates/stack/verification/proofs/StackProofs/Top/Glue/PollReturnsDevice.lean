import FictionetStack.Groups.device_Device

/-! # What the polls ask of a device in order to return

`Holds` is the device's own invariant and `waiting` counts the frames it would give before it
answers that it has none. A device that always has one more frame has no such count, and `poll`
then takes frames for ever: `receive_frames` ends when `receive` answers none, and by nothing else.
The receive limit bounds the length of a frame and not their number.

`receive` may leave the frame where it is, as the loopback devices do; it is `release` that takes
it away. So the count falls over the pair. `transmit` is asked for at most `most` octets. It may
lend none, fewer or more: none and fewer are a device without room, and end the egress. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type}

/-- Receiving returns, and each frame taken leaves fewer. -/
structure DeviceReceives (driver : device.Device D) (Holds : D → Prop) (waiting : D → Nat) : Prop where
  receive : ∀ {dev : D} (now : fictionet_core.Time), Holds dev → ∃ frame lent, driver.receive dev now = ok (frame, lent) ∧
    (frame = none → Holds lent) ∧
    (frame ≠ none → ∃ next, driver.release lent = ok next ∧ Holds next ∧ waiting next < waiting dev)

/-- Sending returns, for a frame of at most `most` octets. -/
structure DeviceSends (driver : device.Device D) (Holds : D → Prop) (most : Nat) : Prop where
  transmit : ∀ {dev : D} (now : fictionet_core.Time) {len : Usize}, Holds dev → len.val ≤ most →
    ∃ lent back, driver.transmit dev now len = ok (lent, back) ∧
      ((lent = none ∨ ∃ room, lent = some room ∧ room.length < len.val) → Holds (back lent)) ∧
      ∀ room, lent = some room → len.val ≤ room.length → ∀ written : Slice U8, written.length = room.length →
        ∃ next, driver.send (back (some written)) = ok next ∧ Holds next

end StackGlue.Poll
