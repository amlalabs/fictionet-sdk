import RfcAcceptance
import ModbusRfc
import ModbusRfcCheck

/-! # RFC acceptance: the Modbus codec

The top theorems of `protocols/modbus` (`ModbusRfc`), each checked against
the Modbus spec (`rfc/modbus`, `ModbusProtoSpec`). Each mutant gives a wrong
answer that the spec rules out on one concrete PDU or ADU. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_modbus ModbusRfcCheck

#rfc_acceptance ModbusRfc.frame_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.frame := fun _ => ok .NeedMore)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 7#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    have := congrArg (fun f : Modbus.Frame => match f with | .needMore => true | _ => false) hv
    revert this
    decide)
  (pin := 15348650043713158753)

#rfc_acceptance ModbusRfc.encode_adu_rfc
  (witness := ⟨0#u16, 0#u16, 0#u8, sl [], trivial⟩)
  (mutant modbus.encode_adu := fun _ _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h 1#u16 0#u16 1#u8 (sl [7#u8])
    rw [Result.ok.injEq] at ho
    subst ho
    exact absurd (by unfold Modbus.Adu.WellFormed; decide) hm)
  (pin := 9791355535348830471)

#rfc_acceptance ModbusRfc.encode_exception_rfc
  (witness := ⟨0#u8, 0#u8, trivial⟩)
  (mutant modbus.encode_exception := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h 131#u8 2#u8
    rw [Result.ok.injEq] at ho
    subst ho
    exact absurd hm (by decide))
  (pin := 2128477224092434735)

#rfc_acceptance ModbusRfc.encode_exception_complete_rfc
  (witness := ⟨0#u8, 0#u8, trivial⟩)
  (mutant modbus.encode_exception := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨e, he, -⟩ := h 3#u8 2#u8
    simp at he)
  (pin := 9698713958998559713)

#rfc_acceptance ModbusRfc.read_request_rfc
  (witness := ⟨.Coils, sl [], trivial⟩)
  (mutant modbus.read_request := fun _ _ => ok (.Err .PduTooLong))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .Coils (sl [0#u8, 0#u8, 0#u8, 1#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 17333134771866244233)

#rfc_acceptance ModbusRfc.read_single_write_rfc
  (witness := ⟨.Register, sl [], trivial⟩)
  (mutant modbus.read_single_write := fun _ _ => ok (.Err .PduTooLong))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .Register (sl [0#u8, 0#u8, 0#u8, 5#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 15303437042170097292)

#rfc_acceptance ModbusRfc.read_empty_request_rfc
  (witness := ⟨.ReadExceptionStatus, sl [], trivial⟩)
  (mutant modbus.read_empty_request := fun _ _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .ReadExceptionStatus (sl [])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 2519195087088748576)

#rfc_acceptance ModbusRfc.read_fifo_request_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_fifo_request := fun _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [0#u8, 0#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 10788434893514415456)

#rfc_acceptance ModbusRfc.read_mei_request_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_mei_request := fun _ => ok (.Err .ReservedMeiType))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [14#u8, 1#u8, 0#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 1440108266997793288)

#rfc_acceptance ModbusRfc.read_diagnostic_request_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_diagnostic_request := fun _ => ok (.Err .ReservedSubfunction))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [0#u8, 0#u8, 18#u8, 52#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 9702715930878789347)

#rfc_acceptance ModbusRfc.read_mask_write_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_mask_write := fun _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 6329678161163010453)

#rfc_acceptance ModbusRfc.read_multiple_write_rfc
  (witness := ⟨.Registers, sl [], trivial⟩)
  (mutant modbus.read_multiple_write := fun _ _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .Registers (sl [0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 5#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 14508937744941064433)

#rfc_acceptance ModbusRfc.read_read_write_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_read_write := fun _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ :=
      h (sl [0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 5#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 5047850841443269189)

#rfc_acceptance ModbusRfc.read_file_request_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_file_request := fun _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [7#u8, 6#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 5774542651479996142)

#rfc_acceptance ModbusRfc.encode_read_rfc
  (witness := ⟨.Coils, ⟨be 0#u8 0#u8, be 0#u8 1#u8⟩, trivial⟩)
  (mutant modbus.encode_read := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h .Coils ⟨be 0#u8 0#u8, be 0#u8 1#u8⟩
    rw [Result.ok.injEq] at ho
    subst ho
    exact hm ⟨Modbus.encodeRequest (.readCoils 0 1), by rfl⟩)
  (pin := 2931089041994152604)

#rfc_acceptance ModbusRfc.encode_mask_write_rfc
  (witness := ⟨⟨be 0#u8 0#u8, be 0#u8 0#u8, be 0#u8 0#u8⟩, trivial⟩)
  (mutant modbus.encode_mask_write := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨e, he, -⟩ := h ⟨be 0#u8 0#u8, be 0#u8 0#u8, be 0#u8 0#u8⟩
    simp at he)
  (pin := 4721170374229376596)

#rfc_acceptance ModbusRfc.read_response_rfc
  (witness := ⟨.Coils, ⟨be 0#u8 0#u8, be 0#u8 1#u8⟩, sl [], trivial⟩)
  (mutant modbus.read_response := fun _ _ _ => ok (.Err .InvalidRequest))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .Coils ⟨be 0#u8 0#u8, be 0#u8 1#u8⟩ (sl [1#u8, 1#u8, 1#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 6656783016783048814)

/- `decodeRequest` is covered for the function codes the crate reads:
1-8, 11, 12, 15-17, 20, 22-24 and 43; Write File Record (21) has no reader
in the crate. `encodeRequest` is covered for 1-4 and 22, the requests the
crate encodes. `decodeResponse` is covered for the responses to 1-4. -/
#rfc_coverage (spec := ModbusProtoSpec)
  Modbus.decodeFrame => ModbusRfc.frame_rfc
  Modbus.encodeAdu => ModbusRfc.encode_adu_rfc
  Modbus.Adu.WellFormed => ModbusRfc.encode_adu_rfc
  Modbus.exceptionFcByte => ModbusRfc.encode_exception_complete_rfc
  Modbus.decodeRequest => ModbusRfc.read_request_rfc
  Modbus.parseReadSubs => ModbusRfc.read_file_request_rfc
  Modbus.encodeRequest => ModbusRfc.encode_read_rfc
  Modbus.EncodesRequest => ModbusRfc.encode_read_rfc
  Modbus.decodeResponse => ModbusRfc.read_response_rfc
  Modbus.EncodesResponse => not covered
  Modbus.EncodesAdu => not covered
  Modbus.RequestPaddingZero => not covered
  Modbus.readStream => not covered
  Modbus.Request.Valid => not covered
  Modbus.Request.FieldsValid => not covered
  Modbus.RequestFunctionCode => not covered
  Modbus.UserDefinedCode => not covered
  Modbus.UnitIdOk => not covered
  Modbus.DirectUnitId => not covered
  Modbus.SerialSlaveAddress => not covered
