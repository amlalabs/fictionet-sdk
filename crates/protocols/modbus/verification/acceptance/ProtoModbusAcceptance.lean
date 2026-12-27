import RfcAcceptance
import ModbusProofs.Top.Rfc
import ModbusProofs.Top.RfcCheck
import ModbusProofs.Top.Request
import ModbusProofs.Top.CoilsEmit

/-! # RFC acceptance: the Modbus codec

The top theorems of `crates/protocols/modbus` (`ModbusRfc`), each checked against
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
  (pin := 93770970972655608)

#rfc_acceptance ModbusRfc.encode_adu_rfc
  (witness := by refine ⟨0#u16, 0#u16, ?_⟩; exact ⟨0#u8, sl [], trivial⟩)
  (mutant modbus.encode_adu := fun _ _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h 1#u16 0#u16 1#u8 (sl [7#u8])
    rw [Result.ok.injEq] at ho
    subst ho
    exact absurd (by unfold Modbus.Adu.WellFormed; decide) hm)
  (pin := 11554828405271204708)

#rfc_acceptance ModbusRfc.encode_exception_rfc
  (witness := ⟨0#u8, 0#u8, trivial⟩)
  (mutant modbus.encode_exception := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h 131#u8 2#u8
    rw [Result.ok.injEq] at ho
    subst ho
    exact absurd hm (by decide))
  (pin := 18060930651644093557)

#rfc_acceptance ModbusRfc.encode_exception_complete_rfc
  (witness := ⟨0#u8, 0#u8, trivial⟩)
  (mutant modbus.encode_exception := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨e, he, -⟩ := h 3#u8 2#u8
    simp at he)
  (pin := 13589519236730039016)

#rfc_acceptance ModbusRfc.read_request_rfc
  (witness := ⟨.Coils, sl [], trivial⟩)
  (mutant modbus.read_request := fun _ _ => ok (.Err .PduTooLong))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .Coils (sl [0#u8, 0#u8, 0#u8, 1#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 8983006370901194140)

#rfc_acceptance ModbusRfc.read_single_write_rfc
  (witness := ⟨.Register, sl [], trivial⟩)
  (mutant modbus.read_single_write := fun _ _ => ok (.Err .PduTooLong))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .Register (sl [0#u8, 0#u8, 0#u8, 5#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 5784593724161947384)

#rfc_acceptance ModbusRfc.read_empty_request_rfc
  (witness := ⟨.ReadExceptionStatus, sl [], trivial⟩)
  (mutant modbus.read_empty_request := fun _ _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .ReadExceptionStatus (sl [])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 7896217088721091996)

#rfc_acceptance ModbusRfc.read_fifo_request_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_fifo_request := fun _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [0#u8, 0#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 8106977625748371697)

#rfc_acceptance ModbusRfc.read_mei_request_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_mei_request := fun _ => ok (.Err .ReservedMeiType))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [14#u8, 1#u8, 0#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 3282229672604290619)

#rfc_acceptance ModbusRfc.read_diagnostic_request_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_diagnostic_request := fun _ => ok (.Err .ReservedSubfunction))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [0#u8, 0#u8, 18#u8, 52#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 15950713367529229513)

#rfc_acceptance ModbusRfc.read_mask_write_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_mask_write := fun _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 4566998642055927072)

#rfc_acceptance ModbusRfc.read_multiple_write_rfc
  (witness := ⟨.Registers, sl [], trivial⟩)
  (mutant modbus.read_multiple_write := fun _ _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .Registers (sl [0#u8, 0#u8, 0#u8, 1#u8, 2#u8, 0#u8, 5#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 6690987821146984543)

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
  (pin := 11231062485989996303)

#rfc_acceptance ModbusRfc.read_file_request_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_file_request := fun _ => ok (.Err .LengthMismatch))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [7#u8, 6#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 4384166583929156335)

#rfc_acceptance ModbusRfc.encode_read_rfc
  (witness := ⟨.Coils, ModbusEffect.rangeValue [0#u8, 0#u8, 0#u8, 1#u8], trivial⟩)
  (mutant modbus.encode_read := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h .Coils (ModbusEffect.rangeValue [0#u8, 0#u8, 0#u8, 1#u8])
    rw [Result.ok.injEq] at ho
    subst ho
    exact hm ⟨Modbus.encodeRequest (.readCoils 0 1), by rfl⟩)
  (pin := 5967255514053705541)

#rfc_acceptance ModbusRfc.encode_mask_write_rfc
  (witness := ⟨ModbusEffect.maskParsed [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8], trivial⟩)
  (mutant modbus.encode_mask_write := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨e, he, -⟩ := h (ModbusEffect.maskParsed [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    simp at he)
  (pin := 16354980303114064177)

#rfc_acceptance ModbusRfc.read_response_rfc
  (witness := ⟨.Coils, ModbusEffect.rangeValue [0#u8, 0#u8, 0#u8, 1#u8], sl [], trivial⟩)
  (mutant modbus.read_response := fun _ _ _ => ok (.Err .InvalidRequest))
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h .Coils (ModbusEffect.rangeValue [0#u8, 0#u8, 0#u8, 1#u8]) (sl [1#u8, 1#u8, 1#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    exact not_error_of_ok hv (by decide))
  (pin := 12148200093595169259)

#rfc_acceptance ModbusRfc.encode_adu_encodes_rfc
  (witness := by refine ⟨0#u16, 0#u16, ?_⟩; exact ⟨0#u8, sl [], trivial⟩)
  (mutant modbus.encode_adu := fun _ _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h 1#u16 0#u16 1#u8 (sl [7#u8])
    rw [Result.ok.injEq] at ho
    subst ho
    exact hm _ ⟨by unfold Modbus.Adu.WellFormed; decide, rfl⟩)
  (pin := 2649504755357494666)

#rfc_acceptance ModbusRfc.frame_encode_adu_rfc
  (witness := by
    refine ⟨1#u16, 0#u16, 1#u8, ?_⟩
    refine ⟨sl [7#u8], sl [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 7#u8], [], ?_⟩
    exact ⟨by unfold Modbus.Adu.WellFormed; decide, by rw [sl_val, sl_val]; decide, trivial⟩)
  (mutant modbus.frame := fun _ => ok .NeedMore)
  (refutes := by
    intro h
    obtain ⟨_, _, _, hrest⟩ := h 1#u16 0#u16 1#u8 (sl [7#u8])
      (sl [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 7#u8]) []
      (by unfold Modbus.Adu.WellFormed; decide) (by rw [sl_val, sl_val]; decide)
    obtain ⟨hf, -⟩ := hrest
    simp at hf)
  (pin := 3876846269218325246)

#rfc_acceptance ModbusRfc.frame_stream_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.frame := fun _ => ok .NeedMore)
  (refutes := by
    intro h
    obtain ⟨r, hr, hv⟩ := h (sl [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 7#u8])
    rw [Result.ok.injEq] at hr
    subst hr
    have hd : Modbus.decodeFrame [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 7#u8] =
        .adu ⟨1, 0, 1#u8, [7#u8]⟩ [] := by decide
    simp only [sl_val, Modbus.readStream_of_adu hd] at hv
    simp at hv)
  (pin := 17568651224538096157)

#rfc_acceptance ModbusRfc.encode_exception_request_code_rfc
  (witness := ⟨1, by unfold Modbus.RequestFunctionCode; decide, 0#u8, trivial⟩)
  (mutant modbus.encode_exception := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨e, he, -⟩ := h 1 (by unfold Modbus.RequestFunctionCode; decide) 2#u8
    simp at he)
  (pin := 6582746159341573866)

#rfc_acceptance ModbusRfc.encode_exception_response_rfc
  (witness := by
    refine ⟨.readCoils 0 1, by unfold Modbus.Request.Valid Modbus.Request.FieldsValid; decide, ?_⟩
    exact ⟨.illegalDataAddress, by decide, trivial⟩)
  (mutant modbus.encode_exception := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨e, he, -⟩ := h (.readCoils 0 1)
      (by unfold Modbus.Request.Valid Modbus.Request.FieldsValid; decide) .illegalDataAddress
      (by decide)
    simp at he)
  (pin := 14291540891131969063)

#rfc_acceptance ModbusRfc.encode_read_valid_rfc
  (witness := ⟨.Coils, ModbusEffect.rangeValue [0#u8, 0#u8, 0#u8, 1#u8], trivial⟩)
  (mutant modbus.encode_read := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hv⟩ := h .Coils (ModbusEffect.rangeValue [0#u8, 0#u8, 0#u8, 1#u8])
    rw [Result.ok.injEq] at ho
    subst ho
    have := hv.mpr (by unfold Modbus.Request.Valid Modbus.Request.FieldsValid; decide)
    simp at this)
  (pin := 4370188335782631912)

#rfc_acceptance ModbusRfc.encode_mask_write_encodes_rfc
  (witness := ⟨ModbusEffect.maskParsed [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8], trivial⟩)
  (mutant modbus.encode_mask_write := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨e, he, -⟩ := h (ModbusEffect.maskParsed [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    simp at he)
  (pin := 7746394562554292047)

#rfc_acceptance ModbusRfc.encode_exception_decodes_rfc
  (witness := by
    refine ⟨.readCoils 0 1, by unfold Modbus.Request.Valid Modbus.Request.FieldsValid; decide, ?_⟩
    exact ⟨0#u8, 0#u8, trivial⟩)
  (mutant modbus.encode_exception := fun _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h (.readCoils 0 1)
      (by unfold Modbus.Request.Valid Modbus.Request.FieldsValid; decide) 131#u8 2#u8
    rw [Result.ok.injEq] at ho
    subst ho
    exact absurd hm.1 (by decide))
  (pin := 13898141207930067345)

#rfc_acceptance ModbusRfc.encode_mask_write_response_rfc
  (witness := ⟨ModbusEffect.maskParsed [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8], trivial⟩)
  (mutant modbus.encode_mask_write := fun _ => ok none)
  (refutes := by
    intro h
    obtain ⟨e, he, -⟩ := h (ModbusEffect.maskParsed [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    simp at he)
  (pin := 744432362951747834)

/- `decodeRequest` is covered for the function codes the crate reads:
1-8, 11, 12, 15-17, 20, 22-24 and 43; Write File Record (21) has no reader
in the crate. `encodeRequest` is covered for 1-4 and 22, the requests the
crate encodes. `decodeResponse` is covered for the responses to 1-4.
`EncodesResponse` is covered for the responses the crate writes: the
exception responses (`encode_exception_decodes_rfc`, on every input, and
`encode_exception_response_rfc`) and the normal response to Mask Write
Register (`encode_mask_write_response_rfc`). The exception encoder takes
the exception function byte from its caller and does not build it from a
request. `Request.Valid` is covered for the read requests (1-4), the only
requests the crate refuses to encode.

`exceptionFunctionCode` is a function, not a rule, and is not listed. The
crate adds 0x80 only in the response reader, which `read_response_rfc`
checks through `decodeResponse`.

Not covered, with the reason:
- `RequestFunctionCode`: the crate has no code that reads or chooses a
  request function code. Each request reader and encoder takes its function
  as a Rust enum, and the exception encoder takes the exception byte
  already formed. The dispatch on the function byte is the engine's.
- `RequestPaddingZero`: the crate writes no Write Multiple Coils request,
  the one request the rule constrains.
- `UserDefinedCode`: the crate has no reader or encoder for user-defined
  function codes.
- `UnitIdOk`, `DirectUnitId`, `SerialSlaveAddress`: the Unit Identifier a
  client chooses for its target ([TCP] 4.4.1.2, used by `ClientSend`); the
  ADU encoder and the frame reader carry the byte they are given unchanged
  (`encode_adu_rfc`, `frame_rfc`), and choosing it is the client's. -/
#rfc_acceptance ModbusRequest.read_pdu_function_code_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_pdu := fun _ => ok (.Err .Empty))
  (refutes := by
    intro h
    have := (h (sl [0#u8])).2 0#u8 [] (by simp) (by simp) (by simp [Modbus.RequestFunctionCode])
    simp at this)
  (pin := 12620652158379140625)

#rfc_acceptance ModbusRequest.read_pdu_user_defined_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant modbus.read_pdu := fun _ => ok (.Err .Empty))
  (refutes := by
    intro h
    obtain ⟨span, hs, -⟩ := (h (sl [65#u8])).1 65#u8 [] (by simp) (by simp)
      (by simp [Modbus.UserDefinedCode])
    simp at hs)
  (pin := 8861770643922515421)

#rfc_acceptance ModbusCoilsEmit.encode_write_coils_rfc
  (witness := ⟨0#u16, 0#u16, sl [], trivial⟩)
  (mutant modbus.encode_write_coils := fun _ _ _ => ok none)
  (refutes := by
    intro h
    obtain ⟨out, ho, hm⟩ := h 0#u16 1#u16 (sl [1#u8])
    rw [Result.ok.injEq] at ho
    subst ho
    apply hm
    simp [Modbus.Request.Valid, Modbus.Request.FieldsValid, Modbus.Request.staticAddressOk,
      Modbus.unpackBits, Modbus.bitsOfByte, Modbus.ceil8])
  (pin := 14753499924750370722)

#rfc_coverage (spec := Modbus.Spec.ProtoSpec)
  Modbus.decodeFrame => ModbusRfc.frame_rfc
  Modbus.encodeAdu => ModbusRfc.encode_adu_rfc
  Modbus.Adu.WellFormed => ModbusRfc.encode_adu_rfc
  Modbus.exceptionFcByte => ModbusRfc.encode_exception_complete_rfc
  Modbus.decodeRequest => ModbusRfc.read_request_rfc
  Modbus.parseReadSubs => ModbusRfc.read_file_request_rfc
  Modbus.encodeRequest => ModbusRfc.encode_read_rfc
  Modbus.EncodesRequest => ModbusRfc.encode_read_rfc
  Modbus.decodeResponse => ModbusRfc.read_response_rfc
  Modbus.EncodesResponse => ModbusRfc.encode_exception_decodes_rfc
  Modbus.EncodesAdu => ModbusRfc.encode_adu_encodes_rfc
  Modbus.readStream => ModbusRfc.frame_stream_rfc
  Modbus.Request.Valid => ModbusRfc.encode_read_valid_rfc
  Modbus.Request.FieldsValid => ModbusRfc.encode_read_valid_rfc
  Modbus.RequestFunctionCode => ModbusRequest.read_pdu_function_code_rfc
  Modbus.RequestPaddingZero => ModbusCoilsEmit.encode_write_coils_rfc
  Modbus.UserDefinedCode => ModbusRequest.read_pdu_user_defined_rfc
  Modbus.UnitIdOk => not covered
  Modbus.DirectUnitId => not covered
  Modbus.SerialSlaveAddress => not covered
