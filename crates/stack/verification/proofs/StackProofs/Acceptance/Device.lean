import FictionetStack

/-! # What a device sees of a call

`Receives` and `Sends` read the calls of the public `Device` that one call of the stack makes: a
frame is received and released before the next one, and a frame is sent only in room the device
lent for it. A length the device refused is on record, for a refusal ends what the poll owes to send. The
statement holds for every device, also for one that writes down what it is asked: there the refused lengths
are the ones the stack asked for, and no others.

A device may take so many frames in a call and then no more. A stack that has another one asks for its room,
and is refused in that very call; what it does not ask for it cannot keep back. The stack may ask for no
frame longer than the link carries (`CallShows.asked`), and for no long one when it can have none
(`CallShows.cause`). -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {D : Type} (driver : device.Device D) (now : fictionet_core.Time)

/-- The device gives the frames it has, one after the other, till it has none. -/
inductive Receives : D → List (List U8) → D → Prop where
  | none {dev after : D} (asked : driver.receive dev now = ok (none, after)) : Receives dev [] after
  | frame {dev lent freed after : D} {frame : Slice U8} {more : List (List U8)}
      (asked : driver.receive dev now = ok (some frame, lent)) (released : driver.release lent = ok freed)
      (rest : Receives freed more after) : Receives dev (frame.val :: more) after

/-- The stack asks for room of some length, time and again: the device lends less or nothing, which is
a refusal of that length, or the stack fills the room and sends the frame. -/
inductive Sends : D → List Nat → List (List U8) → D → Prop where
  | nothing (dev : D) : Sends dev [] [] dev
  | refused {dev after : D} {len : Usize} {room : Option (Slice U8)} {back : Option (Slice U8) → D}
      {refused : List Nat} {frames : List (List U8)} (asked : driver.transmit dev now len = ok (room, back))
      (less : ∀ buf, room = some buf → buf.len < len) (rest : Sends (back room) refused frames after) :
      Sends dev (len.val :: refused) frames after
  | sent {dev taken after : D} {len : Usize} {buf frame written : Slice U8} {back : Option (Slice U8) → D}
      {refused : List Nat} {frames : List (List U8)} (asked : driver.transmit dev now len = ok (some buf, back))
      (enough : len ≤ buf.len) (long : frame.len = len) (filled : written.val = frame.val ++ buf.val.drop len.val)
      (gave : driver.send (back (some written)) = ok taken) (rest : Sends taken refused frames after) :
      Sends dev refused (frame.val :: frames) after

end StackAccept
