import StackProofs.Top.Glue.PollNetTraceDeviceReplayRun

/-! # A device that writes down each call it gets

`recordingDevice driver` is `driver` with a list beside the device. Each native call adds
one entry: what it was given, what it answered, and the device before and after. A
refusal adds its entry too, also when it leaves the device as it was. So the list a native
run leaves is the list of the calls that run made, and no other.

`PublicDeviceOrder` reads such a list: each entry is a native call on the device the one
before it left, and the calls of `PublicDeviceCall` are the same, taken together. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- One native call of a method of the device. -/
inductive PublicDeviceEntry (D : Type) where
  | received (now : fictionet_core.Time) (before : D) (answer : Option (Slice U8)) (after : D)
  | released (before after : D)
  /-- Room for a frame of `len` octets: what the device answered, and what the stack gave
  back when it was done with it. -/
  | asked (now : fictionet_core.Time) (before : D) (len : Usize) (answer back : Option (Slice U8)) (after : D)
  | sent (before after : D)

/-- The same device. What it answers, and what it becomes, do not depend on the list. -/
def recordingDevice {D : Type} (driver : device.Device D) : device.Device (D × List (PublicDeviceEntry D)) where
  capabilities dev := driver.capabilities dev.1
  receive dev now := do
    let (answer, next) ← driver.receive dev.1 now
    ok (answer, next, dev.2 ++ [.received now dev.1 answer next])
  release dev := do
    let next ← driver.release dev.1
    ok (next, dev.2 ++ [.released dev.1 next])
  transmit dev now len := do
    let (answer, back) ← driver.transmit dev.1 now len
    ok (answer, fun given => (back given, dev.2 ++ [.asked now dev.1 len answer given (back given)]))
  send dev := do
    let next ← driver.send dev.1
    ok (next, dev.2 ++ [.sent dev.1 next])

/-- The entries of native calls, each on the device the one before left, and the calls they
are: a frame given and released, none given, no room, or a frame written. -/
inductive PublicDeviceOrder {D : Type} (driver : device.Device D) :
    D → List (PublicDeviceEntry D) → List (PublicDeviceCall D) → D → Prop where
  | done (dev : D) : PublicDeviceOrder driver dev [] [] dev
  | nothing {dev next out : D} {now : fictionet_core.Time} {entries : List (PublicDeviceEntry D)}
      {calls : List (PublicDeviceCall D)} (receive : driver.receive dev now = ok (none, next))
      (rest : PublicDeviceOrder driver next entries calls out) :
      PublicDeviceOrder driver dev (.received now dev none next :: entries) (.nothing now :: calls) out
  | received {dev lent next out : D} {now : fictionet_core.Time} {limit : Usize} {frame : Slice U8}
      {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
      (receive : driver.receive dev now = ok (some frame, lent)) (release : driver.release lent = ok next)
      (rest : PublicDeviceOrder driver next entries calls out) :
      PublicDeviceOrder driver dev (.received now dev (some frame) lent :: .released lent next :: entries)
        (.received now limit frame :: calls) out
  /-- No buffer, or one too short, given back as it came. `back raw` may be `dev` again. -/
  | noRoom {dev out : D} {now : fictionet_core.Time} {len : Usize} {raw : Option (Slice U8)}
      {back : Option (Slice U8) → D} {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buffer, raw = some buffer ∧ buffer.len < len)
      (rest : PublicDeviceOrder driver (back raw) entries calls out) :
      PublicDeviceOrder driver dev (.asked now dev len raw raw (back raw) :: entries) (.noRoom now len :: calls) out
  | wrote {dev next out : D} {now : fictionet_core.Time} {len : Usize} {buffer emitted written : Slice U8}
      {back : Option (Slice U8) → D} {write : DeviceTransmitFrame D} {entries : List (PublicDeviceEntry D)}
      {calls : List (PublicDeviceCall D)}
      (transmit : driver.transmit dev now len = ok (some buffer, back)) (enough : len ≤ buffer.len)
      (length : emitted.len = len) (filled : written = grantWriteback buffer emitted)
      (send : driver.send (back (some written)) = ok next)
      (same : write.operation = ⟨dev, len, buffer, emitted, written, next⟩)
      (rest : PublicDeviceOrder driver next entries calls out) :
      PublicDeviceOrder driver dev
        (.asked now dev len (some buffer) (some written) (back (some written)) :: .sent (back (some written)) next ::
          entries) (.wrote now write :: calls) out

/-- The run of the device is the one of these entries. -/
theorem PublicDeviceOrder.run {D : Type} {driver : device.Device D} {before after : D}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (order : PublicDeviceOrder driver before entries calls after) : PublicDeviceRun driver before calls after := by
  induction order with
  | done dev => exact .done dev
  | nothing receive _ ih => exact .nothing receive ih
  | received receive release _ ih => exact .received receive release ih
  | noRoom transmit unavailable _ ih => exact .noRoom transmit unavailable ih
  | wrote transmit enough length filled send same _ ih => exact .wrote transmit enough length filled send same ih

theorem PublicDeviceOrder.append {D : Type} {driver : device.Device D} {first middle last : D}
    {entries more : List (PublicDeviceEntry D)} {calls next : List (PublicDeviceCall D)}
    (one : PublicDeviceOrder driver first entries calls middle) (two : PublicDeviceOrder driver middle more next last) :
    PublicDeviceOrder driver first (entries ++ more) (calls ++ next) last := by
  induction one with
  | done => exact two
  | nothing receive _ ih => exact .nothing receive (ih two)
  | received receive release _ ih => exact .received receive release (ih two)
  | noRoom transmit unavailable _ ih => exact .noRoom transmit unavailable (ih two)
  | wrote transmit enough length filled send same _ ih => exact .wrote transmit enough length filled send same (ih two)

/-- How often the stack asked for room. -/
def PublicDeviceEntry.asks {D : Type} (entries : List (PublicDeviceEntry D)) : List (fictionet_core.Time × Usize) :=
  entries.filterMap fun | .asked now _ len _ _ _ => some (now, len) | _ => none

/-- The list has one entry for each attempt: each time without room and each write. -/
theorem PublicDeviceOrder.asks {D : Type} {driver : device.Device D} {before after : D}
    {entries : List (PublicDeviceEntry D)} {calls : List (PublicDeviceCall D)}
    (order : PublicDeviceOrder driver before entries calls after) :
    PublicDeviceEntry.asks entries = calls.filterMap fun
      | .noRoom now len => some (now, len) | .wrote now write => some (now, write.operation.len) | _ => none := by
  induction order with
  | done => rfl
  | nothing _ _ ih | received _ _ _ ih => exact ih
  | noRoom _ _ _ ih => exact congrArg (_ :: ·) ih
  | wrote _ _ _ _ _ same _ ih => simp only [PublicDeviceEntry.asks, List.filterMap_cons, same] at ih ⊢; rw [ih]

#print axioms PublicDeviceOrder.run
#print axioms PublicDeviceOrder.append
#print axioms PublicDeviceOrder.asks

end StackGlue.Poll
