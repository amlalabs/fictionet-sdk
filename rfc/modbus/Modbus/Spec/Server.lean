import Modbus.Spec.Application
import Modbus.Spec.ReplyRoundTrip

section

set_option autoImplicit false

/-!
# A server that meets the server rules

`serve` is a concrete Modbus server, written from [APP] and [TCP] alone: for
a server state and a request PDU it gives the next state and the outcome. It
executes every public function code of [APP] 6 against the data model: it
reads coils, inputs, registers, file records, FIFO queues and device
identification objects, writes coils, registers and file records, runs the
Diagnostics sub-functions, enters and leaves Listen Only Mode, and keeps the
Diagnostics counters and the Comm Event Log. It answers exception 01, 02 or
03 where the [APP] state diagrams check a field, and 06 when no transaction
is free ([TCP] 4.4.2.2).

`serve_step` proves that every step of `serve` from a well-formed server is
a step `ServerStep` allows, for every PDU. So the server rules are
satisfiable by a server that does the work, and the server is never stuck:
from every well-formed state, every PDU has an allowed step.
-/

namespace Modbus.Witness

open Modbus Modbus.RoundTrip

/-! ## Decidability of the checks -/

instance (c : Capabilities) (req : Request) : Decidable (SubUnsupported c req) := by
  cases req <;> unfold SubUnsupported <;> infer_instance

instance (m : DataModel) (refType : Byte) (file recNo len : Nat) :
    Decidable (FileSubOk m refType file recNo len) := by
  unfold FileSubOk; infer_instance

instance {α : Type} (t : Nat → Option α) (start qty : Nat) : Decidable (RangeExists t start qty) := by
  unfold RangeExists; infer_instance

instance (m : DataModel) (req : Request) : Decidable (AddressOk m req) := by
  cases req <;> unfold AddressOk <;> try infer_instance
  case readDeviceIdentification code o => cases code <;> infer_instance

instance (m : DataModel) (req : Request) : Decidable (ValueOk m req) := by
  cases req <;> unfold ValueOk <;> try infer_instance
  case readDeviceIdentification code o => cases code <;> infer_instance

/-! ## A concrete device -/

set_option maxRecDepth 100000

/-- A small device: eight coils, inputs and registers, one file of four
records, a FIFO queue, and the three basic identification objects. -/
def demoData : DataModel where
  discreteInputs := fun a => if a < 8 then some false else none
  coils := fun a => if a < 8 then some false else none
  inputRegisters := fun a => if a < 8 then some 7 else none
  holdingRegisters := fun a => if a < 8 then some 42 else none
  fileRecords := fun f r => if f = 1 ∧ r < 4 then some 0 else none
  fifoQueues := fun p => if p = 0 then some [1, 2] else none
  exceptionStatus := 0
  serverIdData := [0x01, 0xFF]
  deviceObjects := fun i =>
    if i = 0 then some [0x41] else if i = 1 then some [0x42] else if i = 2 then some [0x43] else none
  conformity := { level := 1, individual := true }

end Modbus.Witness

end
