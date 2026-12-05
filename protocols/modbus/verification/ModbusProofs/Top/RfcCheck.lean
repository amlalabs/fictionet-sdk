import ModbusProofs.Top.Rfc

/-! # Inputs for the Modbus acceptance file

Slices of concrete PDUs and ADUs that the spec accepts, from the request
and response layouts of [APP] 6 and the MBAP header of [TCP] 3.1.3. The
acceptance file feeds them to broken stand-ins of the translated readers
and encoders, which answer them wrongly. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus

namespace ModbusRfcCheck

/-- A slice of the given bytes. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

/-- A big-endian 16-bit field. -/
def be (hi lo : U8) : fictionet_pz.byteorder.U16 := Std.Array.make 2#usize [hi, lo]

/-- An `Except` that is `ok` is not an `error`. -/
theorem not_error_of_ok {ε α : Type} {x : ε} {e : Except ε α} (h : Except.error x = e)
    (hb : e.toBool = true) : False := by
  subst h
  cases hb

end ModbusRfcCheck
