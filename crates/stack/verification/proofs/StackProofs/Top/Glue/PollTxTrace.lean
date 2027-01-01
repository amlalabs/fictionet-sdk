import StackProofs.Top.Glue.PollTurnOrder

/-! The device calls represented by a joined egress trace. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type} {driver : device.Device D} {now : fictionet_core.Time}

/-- The successful frames in order, with every denied call and its writeback
between them. A short loan returns its original slice without sending. -/
inductive TxDeviceTrace (driver : device.Device D) (now : fictionet_core.Time) :
    D → List (FrameOp D) → D → Prop
  | nil (dev : D) : TxDeviceTrace driver now dev [] dev
  | denied {dev done : D} {len : Usize} {raw : Option (Slice U8)} {back : Option (Slice U8) → D}
      {frames : List (FrameOp D)}
      (transmit : driver.transmit dev now len = ok (raw, back))
      (unavailable : raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < len)
      (rest : TxDeviceTrace driver now (back raw) frames done) :
      TxDeviceTrace driver now dev frames done
  | sent {dev done sent : D} {len : Usize} {buf bytes : Slice U8} {back : Option (Slice U8) → D}
      {frames : List (FrameOp D)}
      (transmit : driver.transmit dev now len = ok (some buf, back))
      (exactLen : buf.len = len)
      (send : driver.send (back (some bytes)) = ok sent)
      (rest : TxDeviceTrace driver now sent frames done) :
      TxDeviceTrace driver now dev (⟨dev, len, buf, bytes, sent⟩ :: frames) done

theorem TxDeviceTrace.append {dev mid out : D} {frames rest : List (FrameOp D)}
    (first : TxDeviceTrace driver now dev frames mid)
    (next : TxDeviceTrace driver now mid rest out) :
    TxDeviceTrace driver now dev (frames ++ rest) out := by
  induction first with
  | nil => exact next
  | denied transmit unavailable _ ih => exact .denied transmit unavailable (ih next)
  | sent transmit exactLen send _ ih => exact .sent transmit exactLen send (ih next)

variable {frames : List (FrameOp D)}

end StackGlue.Poll
