import StackProofs.Top.Glue.PollDeviceGrantEmit

/-! # The ordered device writes of the native transmit calls -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type}

/-- Observable record of one transmitted frame at any native-supported grant
length (`len ≤ grantBuf.len`): input device, requested length, actual full
granted buffer, exact `len`-byte emitted wire octets, exact full buffer written
back to the device (`grantWriteback grantBuf emitted`), and post-send device. -/
structure GrantFrameOp (D : Type) where
  devIn : D
  len : Usize
  grantBuf : Slice U8
  emitted : Slice U8
  writtenBuf : Slice U8
  devOut : D

/-- Ordered TX device history for any native-supported grant length
(`len ≤ buf.len`), including every denied call (`none` or short buffer) and its
exact untouched writeback, plus every sent frame's exact used extent and native
writeback passed to `driver.send`. -/
inductive TxGrantTrace (driver : device.Device D) (now : fictionet_core.Time) :
    D → List (GrantFrameOp D) → D → Prop
  | nil (dev : D) : TxGrantTrace driver now dev [] dev
  | denied {dev done : D} {len : Usize} {raw : Option (Slice U8)}
      {back : Option (Slice U8) → D} {frames : List (GrantFrameOp D)}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len)
      (rest : TxGrantTrace driver now (back raw) frames done) :
      TxGrantTrace driver now dev frames done
  | sent {dev done sent : D} {len : Usize} {buf emitted written : Slice U8}
      {back : Option (Slice U8) → D} {frames : List (GrantFrameOp D)}
      (transmit : driver.transmit dev now len = ok (some buf, back))
      (enough : len ≤ buf.len)
      (emittedLen : emitted.len = len)
      (writeback : written = grantWriteback buf emitted)
      (send : driver.send (back (some written)) = ok sent)
      (rest : TxGrantTrace driver now sent frames done) :
      TxGrantTrace driver now dev (⟨dev, len, buf, emitted, written, sent⟩ :: frames) done

theorem TxGrantTrace.append {driver : device.Device D} {now : fictionet_core.Time}
    {dev mid out : D} {frames rest : List (GrantFrameOp D)}
    (first : TxGrantTrace driver now dev frames mid)
    (next : TxGrantTrace driver now mid rest out) :
    TxGrantTrace driver now dev (frames ++ rest) out := by
  induction first with
  | nil => exact next
  | denied transmit unavailable _ ih => exact .denied transmit unavailable (ih next)
  | sent transmit enough emittedLen writeback send _ ih =>
    exact .sent transmit enough emittedLen writeback send (ih next)

end StackGlue.Poll
