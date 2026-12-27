import StackProofs.Top.Glue.PollNetTraceReplay

/-! # Every device call of a trace, in order

`PublicDeviceCall` is one thing the native code asked of the device: the next received
frame, with its release, or room for a frame to send, with the send. `PublicDeviceRun`
is a list of them, each from the device the one before returned. A call answered with
nothing is in the list too, since the device may change at it.

`PublicObservation.physical` is what crossed the device in an observation list: the frames
read, the frames past the receive limit, and all the writes, on both media. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- One native device call, at the time it was given. -/
inductive PublicDeviceCall (D : Type) where
  /-- The device had no frame. -/
  | nothing (now : time.Instant)
  /-- It gave a frame and took it back, while this was the receive limit. -/
  | received (now : time.Instant) (limit : Usize) (frame : Slice U8)
  /-- It had no room for a frame of this length. -/
  | noRoom (now : time.Instant) (len : Usize)
  /-- It took the frame, with the whole buffer it lent. -/
  | wrote (now : time.Instant) (write : DeviceTransmitFrame D)

/-- A frame that crossed the device. -/
inductive PublicPhysicalFrame (D : Type) where
  | read (frame : Slice U8)
  /-- Past the receive limit: taken from the device, and read by no layer. -/
  | tooLong (frame : Slice U8)
  | written (write : DeviceTransmitFrame D)

def PublicDeviceCall.now {D : Type} : PublicDeviceCall D → time.Instant
  | .nothing now | .received now _ _ | .noRoom now _ | .wrote now _ => now

def PublicDeviceCall.frame {D : Type} : PublicDeviceCall D → Option (PublicPhysicalFrame D)
  | .received _ limit frame => some (if limit.val < frame.length then .tooLong frame else .read frame)
  | .wrote _ write => some (.written write)
  | _ => none

/-- The native calls, each from the device the one before returned. -/
inductive PublicDeviceRun {D : Type} (driver : device.Device D) : D → List (PublicDeviceCall D) → D → Prop where
  | done (dev : D) : PublicDeviceRun driver dev [] dev
  | nothing {dev next out : D} {now : time.Instant} {calls : List (PublicDeviceCall D)}
      (receive : driver.receive dev now = ok (none, next)) (rest : PublicDeviceRun driver next calls out) :
      PublicDeviceRun driver dev (.nothing now :: calls) out
  | received {dev lent next out : D} {now : time.Instant} {limit : Usize} {frame : Slice U8}
      {calls : List (PublicDeviceCall D)} (receive : driver.receive dev now = ok (some frame, lent))
      (release : driver.release lent = ok next) (rest : PublicDeviceRun driver next calls out) :
      PublicDeviceRun driver dev (.received now limit frame :: calls) out
  | noRoom {dev out : D} {now : time.Instant} {len : Usize} {raw : Option (Slice U8)}
      {back : Option (Slice U8) → D} {calls : List (PublicDeviceCall D)}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buffer, raw = some buffer ∧ buffer.len < len)
      (rest : PublicDeviceRun driver (back raw) calls out) : PublicDeviceRun driver dev (.noRoom now len :: calls) out
  /-- The octets written are the first `len` of the buffer. What was behind them stays. -/
  | wrote {dev next out : D} {now : time.Instant} {len : Usize} {buffer emitted written : Slice U8}
      {back : Option (Slice U8) → D} {write : DeviceTransmitFrame D} {calls : List (PublicDeviceCall D)}
      (transmit : driver.transmit dev now len = ok (some buffer, back)) (enough : len ≤ buffer.len)
      (length : emitted.len = len) (filled : written = grantWriteback buffer emitted)
      (send : driver.send (back (some written)) = ok next)
      (same : write.operation = ⟨dev, len, buffer, emitted, written, next⟩)
      (rest : PublicDeviceRun driver next calls out) : PublicDeviceRun driver dev (.wrote now write :: calls) out

theorem PublicDeviceRun.append {D : Type} {driver : device.Device D} {first middle last : D}
    {calls more : List (PublicDeviceCall D)} (one : PublicDeviceRun driver first calls middle)
    (two : PublicDeviceRun driver middle more last) : PublicDeviceRun driver first (calls ++ more) last := by
  induction one with
  | done => exact two
  | nothing receive _ ih => exact .nothing receive (ih two)
  | received receive release _ ih => exact .received receive release (ih two)
  | noRoom transmit unavailable _ ih => exact .noRoom transmit unavailable (ih two)
  | wrote transmit enough length filled send same _ ih => exact .wrote transmit enough length filled send same (ih two)

theorem PublicDeviceRun.none_asked {D : Type} {driver : device.Device D} {before after : D}
    (run : PublicDeviceRun driver before [] after) : after = before := by
  cases run; rfl

/-- The receive loop of a poll ends at the first time the device has no frame. -/
theorem RxDeviceTrace.run {D : Type} {driver : device.Device D} {now : time.Instant} {before after : D}
    {frames : List (Slice U8)} (trace : RxDeviceTrace driver now before frames after) (limit : Usize) :
    PublicDeviceRun driver before (frames.map (.received now limit) ++ [.nothing now]) after := by
  induction trace with
  | none receive => exact .nothing receive (.done _)
  | frame receive release _ ih => exact .received receive release ih

/-- The writes of egress, and between them each time the device had no room. -/
theorem TxGrantTrace.run {D : Type} {driver : device.Device D} {now : time.Instant} {before after : D}
    {writes : List (DeviceTransmitFrame D)}
    (trace : TxGrantTrace driver now before (writes.map DeviceTransmitFrame.operation) after) :
    ∃ calls, PublicDeviceRun driver before calls after ∧ calls.filterMap PublicDeviceCall.frame = writes.map .written ∧
      (∀ call ∈ calls, call.now = now) ∧ ∀ now' limit frame, .received now' limit frame ∉ calls := by
  generalize same : writes.map DeviceTransmitFrame.operation = ops at trace
  induction trace generalizing writes with
  | nil dev =>
    obtain rfl := List.map_eq_nil_iff.mp same
    exact ⟨[], .done dev, rfl, fun _ no => (nomatch no), fun _ _ _ no => (nomatch no)⟩
  | @denied dev done len raw back frames transmit unavailable _ ih =>
    obtain ⟨calls, run, shown, times, none_⟩ := ih same
    refine ⟨.noRoom now len :: calls, .noRoom transmit unavailable run, shown, ?_, ?_⟩
    · intro call here
      rcases List.mem_cons.mp here with rfl | here
      · rfl
      · exact times call here
    · intro now' limit frame here
      rcases List.mem_cons.mp here with no | here
      · cases no
      · exact none_ _ _ _ here
  | @sent dev done sent len buf emitted written back frames transmit enough length filled send _ ih =>
    obtain ⟨write, rest, rfl, first, tail⟩ := List.map_eq_cons_iff.mp same
    obtain ⟨calls, run, shown, times, none_⟩ := ih tail
    refine ⟨.wrote now write :: calls, .wrote transmit enough length filled send first run, ?_, ?_, ?_⟩
    · rw [List.map_cons, ← shown]; rfl
    · intro call here
      rcases List.mem_cons.mp here with rfl | here
      · rfl
      · exact times call here
    · intro now' limit frame here
      rcases List.mem_cons.mp here with no | here
      · cases no
      · exact none_ _ _ _ here

namespace PublicObservation

variable {p : PublicProfile}

/-- What crossed the device, in order: nothing that did is left out. -/
def physical (seen : List (PublicObservation p)) : List (PublicPhysicalFrame p.D) :=
  seen.filterMap fun
    | .received f => some (.read f)
    | .overLimit f => some (.tooLong f)
    | .transmitted w => some (.written w)
    | _ => none

/-- The octets of every frame written, on either medium. -/
def writtenOctets (seen : List (PublicObservation p)) : List (List U8) :=
  seen.filterMap fun | .transmitted w => some w.operation.emitted.val | _ => none

@[simp] theorem physical_append (a b : List (PublicObservation p)) :
    physical (a ++ b) = physical a ++ physical b := List.filterMap_append

@[simp] theorem writtenOctets_append (a b : List (PublicObservation p)) :
    writtenOctets (a ++ b) = writtenOctets a ++ writtenOctets b := List.filterMap_append

end PublicObservation

#print axioms PublicDeviceRun.append
#print axioms RxDeviceTrace.run
#print axioms TxGrantTrace.run

end StackGlue.Poll
