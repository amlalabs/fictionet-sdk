import Modbus.Witnesses.Fixtures
import WirePrelude

section

namespace Modbus
scoped instance (n : Nat) : OfNat Byte n := ⟨Wire.byte n⟩
set_option maxRecDepth 100000

-- [APP] 6.1: read coils 20-38
example : decodeRequest [0x01, 0x00, 0x13, 0x00, 0x13] = .ok (.readCoils 19 19) := by rfl
example : decodeResponse (.readCoils 19 19) [0x01, 0x03, 0xCD, 0x6B, 0x05] =
    .ok (.normal (.readCoils ((unpackBits [0xCD, 0x6B, 0x05]).take 19))) := by rfl
-- [APP] 6.3: read registers 108-110
example : decodeResponse (.readHoldingRegisters 107 3)
    [0x03, 0x06, 0x02, 0x2B, 0x00, 0x00, 0x00, 0x64] =
    .ok (.normal (.readHoldingRegisters [555, 0, 100])) := by rfl
-- [APP] 6.5: write coil 173 ON, echoed
example : decodeRequest [0x05, 0x00, 0xAC, 0xFF, 0x00] = .ok (.writeSingleCoil 172 true) := by rfl
example : decodeResponse (.writeSingleCoil 172 true) [0x05, 0x00, 0xAC, 0xFF, 0x00] =
    .ok (.normal (.writeSingleCoil 172 true)) := by rfl
example : decodeRequest [0x05, 0x00, 0xAC, 0x12, 0x34] = .error .illegalCoilValue := by rfl
-- Public codes awaiting assignment are not user-defined functions.
example : decodeRequest [0x13] = .error .unassignedFunctionCode := by rfl
-- [APP] 6.8.2: Return Query Data A5 37
example : decodeRequest [0x08, 0x00, 0x00, 0xA5, 0x37] =
    .ok (.diagnostics (.returnQueryData [0xA5, 0x37])) := by rfl
example : decodeRequest [0x08, 0x00, 0x13, 0x00, 0x00] = .error .reservedSubfunction := by rfl
-- [APP] 6.8: query data occupies a whole number of two-byte fields
example : decodeRequest [0x08, 0x00, 0x00, 0xA5] =
    .error (.illegalDiagnosticData .returnQueryData) := by rfl
-- [APP] 6.9 and 6.10
example : decodeResponse .getCommEventCounter [0x0B, 0xFF, 0xFF, 0x01, 0x08] =
    .ok (.normal (.getCommEventCounter true 264)) := by rfl
example : decodeResponse .getCommEventLog
    [0x0C, 0x08, 0x00, 0x00, 0x01, 0x08, 0x01, 0x21, 0x20, 0x00] =
    .ok (.normal (.getCommEventLog false 264 289
      [.enteredListenOnly, .restart])) := by rfl
-- [APP] 6.11: write 10 coils from coil 20
example : decodeRequest [0x0F, 0x00, 0x13, 0x00, 0x0A, 0x02, 0xCD, 0x01] =
    .ok (.writeMultipleCoils 19 ((unpackBits [0xCD, 0x01]).take 10)) := by rfl
-- [APP] 6.12
example : decodeRequest [0x10, 0x00, 0x01, 0x00, 0x02, 0x04, 0x00, 0x0A, 0x01, 0x02] =
    .ok (.writeMultipleRegisters 1 [10, 258]) := by rfl
-- [APP] 6.14: two groups
example : decodeResponse
    (.readFileRecord [⟨6, 4, 1, 2⟩, ⟨6, 3, 9, 2⟩])
    [0x14, 0x0C, 0x05, 0x06, 0x0D, 0xFE, 0x00, 0x20, 0x05, 0x06, 0x33, 0xCD, 0x00, 0x40] =
    .ok (.normal (.readFileRecord [[0x0DFE, 0x0020], [0x33CD, 0x0040]])) := by rfl
example : decodeRequest
    [0x14, 0x0E, 0x06, 0x00, 0x04, 0x00, 0x01, 0x00, 0x02,
     0x06, 0x00, 0x03, 0x00, 0x09, 0x00, 0x02] =
    .ok (.readFileRecord [⟨6, 4, 1, 2⟩, ⟨6, 3, 9, 2⟩]) := by rfl
-- [APP] 6.15
example : decodeRequest
    [0x15, 0x0D, 0x06, 0x00, 0x04, 0x00, 0x07, 0x00, 0x03, 0x06, 0xAF, 0x04, 0xBE, 0x10, 0x0D] =
    .ok (.writeFileRecord [⟨6, 4, 7, [0x06AF, 0x04BE, 0x100D]⟩]) := by rfl
-- [APP] 6.16
example : decodeRequest [0x16, 0x00, 0x04, 0x00, 0xF2, 0x00, 0x25] =
    .ok (.maskWriteRegister 4 0xF2 0x25) := by rfl
example : (0x12 &&& 0xF2) ||| (0x25 &&& (0xFFFF - 0xF2)) = 0x17 := by rfl
-- [APP] 6.17
example : decodeRequest
    [0x17, 0x00, 0x03, 0x00, 0x06, 0x00, 0x0E, 0x00, 0x03, 0x06, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF] =
    .ok (.readWriteMultipleRegisters 3 6 14 [0xFF, 0xFF, 0xFF]) := by rfl
-- [APP] 6.18
example : decodeResponse (.readFifoQueue 0x04DE)
    [0x18, 0x00, 0x06, 0x00, 0x02, 0x01, 0xB8, 0x12, 0x84] =
    .ok (.normal (.readFifoQueue [440, 4740])) := by rfl
-- [APP] 6.21: second transaction of the segmented example (with Number Of
-- Objects corrected to 1, see the header)
example : decodeResponse (.readDeviceIdentification .basic 2)
    [0x2B, 0x0E, 0x01, 0x01, 0x00, 0x00, 0x01, 0x02, 0x05, 0x56, 0x32, 0x2E, 0x31, 0x31] =
    .ok (.normal (.readDeviceIdentification
      { code := .basic, conformity := 1, moreFollows := false, nextObjectId := 0,
        objects := [(2, [0x56, 0x32, 0x2E, 0x31, 0x31])] })) := by rfl
-- [APP] 6.21: a basic (01) stream response may not carry an extended object
example : decodeResponse (.readDeviceIdentification .basic 0)
    [0x2B, 0x0E, 0x01, 0x83, 0x00, 0x00, 0x01, 0x80, 0x01, 0x41] =
    .error .objectAboveLevel := by rfl
-- [APP] 6.21: individual access from a "stream access only" device
example : decodeResponse (.readDeviceIdentification .specific 0)
    [0x2B, 0x0E, 0x04, 0x01, 0x00, 0x00, 0x01, 0x00, 0x01, 0x41] =
    .error .badIndividualAccess := by rfl
-- [APP] 6.21: object id 0x07 is reserved
example : decodeResponse (.readDeviceIdentification .regular 7)
    [0x2B, 0x0E, 0x02, 0x02, 0x00, 0x00, 0x01, 0x07, 0x01, 0x41] =
    .error .reservedObjectId := by rfl
example : decodeRequest [0x2B, 0x0E, 0x05, 0x00] = .error .illegalReadDevIdCode := by rfl
example : decodeRequest [0x2B, 0x0E, 0x01] = .error .devIdLengthMismatch := by rfl
-- [TCP] 4.4.2.2: function code 0 is answered 80 01
example : exceptionFcByte 0x00 = 0x80 := by rfl
example : exceptionFcByte 0x03 = 0x83 := by rfl
-- [TCP] figure 16: an MBAP Length of 1 is an MBAP error
example : decodeFrame [0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0xFF] = .error (.lengthTooSmall 1) := by
  rfl
-- [APP] 7: exception response to a read coils request
example : decodeResponse (.readCoils 0x04A1 1) [0x81, 0x02] = .ok (.exception 0x81 0x02) := by rfl
-- [APP] 4.1: an exception PDU carries a code of the [APP] 7 table. Codes 00,
-- 07 and 0C are not in it.
example : decodeResponse (.readCoils 0 1) [0x81, 0x00] = .error .badExceptionCode := by rfl
example : decodeResponse (.readCoils 0 1) [0x81, 0x07] = .error .badExceptionCode := by rfl
example : decodeResponse (.readCoils 0 1) [0x81, 0x0C] = .error .badExceptionCode := by rfl
-- [APP] 7: 08 goes with functions 20 and 21 and reference type 6; 05 goes
-- with programming commands, which no Error row of [APP] 6 lists.
example : decodeResponse (.readCoils 0 1) [0x81, 0x08] = .error .badExceptionCode := by rfl
example : decodeResponse (.readCoils 0 1) [0x81, 0x05] = .error .badExceptionCode := by rfl
example : decodeResponse (.readFileRecord [⟨6, 4, 1, 2⟩]) [0x94, 0x08] =
    .ok (.exception 0x94 0x08) := by rfl
example : decodeResponse (.other 65 []) [0xC1, 0x05] = .ok (.exception 0xC1 0x05) := by rfl
-- [APP] 6.7: the Error row of Read Exception Status lists 01 and 04 only.
example : decodeResponse .readExceptionStatus [0x87, 0x03] = .error .badExceptionCode := by rfl
example : decodeResponse .readExceptionStatus [0x87, 0x04] = .ok (.exception 0x87 0x04) := by rfl
-- [TCP] 4.4.2.2 and [APP] 7: busy and the gateway codes answer any request.
example : decodeResponse (.readCoils 0 1) [0x81, 0x06] = .ok (.exception 0x81 0x06) := by rfl
example : decodeResponse .readExceptionStatus [0x87, 0x0B] = .ok (.exception 0x87 0x0B) := by rfl
-- [APP] 5, Annex A: a reserved function code is not a request.
example : decodeRequest [0x5A, 0x00] = .error .reservedFunctionCode := by rfl
example : decodeRequest [0x41, 0x00] = .ok (.other 65 [0x00]) := by rfl
-- Report Server ID includes the Server ID before the Run Indicator Status.
example : decodeResponse .reportServerId [0x11, 0x01, 0x00] = .error .noRunIndicator := by rfl
-- An individual extended object cannot claim basic conformity.
example : decodeResponse (.readDeviceIdentification .specific 0x80)
    [0x2B, 0x0E, 0x04, 0x81, 0x00, 0x00, 0x01, 0x80, 0x01, 0x41] =
    .error .objectAboveLevel := by rfl
-- A complete stream starting at zero includes all mandatory basic objects.
example : decodeResponse (.readDeviceIdentification .basic 0)
    [0x2B, 0x0E, 0x01, 0x01, 0x00, 0x00, 0x01, 0x00, 0x01, 0x41] =
    .error .badDeviceIdStream := by rfl
-- Object identifiers need not be in increasing numeric order.
example : decodeResponse (.readDeviceIdentification .basic 0)
    [0x2B, 0x0E, 0x01, 0x01, 0x00, 0x00, 0x03, 0x00, 0x00, 0x02, 0x00, 0x01, 0x00] =
    .ok (.normal (.readDeviceIdentification
      { code := .basic, conformity := 1, moreFollows := false, nextObjectId := 0,
        objects := [(0, []), (2, []), (1, [])] })) := by rfl
-- [TCP] 4.4.1.2 example header: transaction 0x1501, length 6, unit 0xFF
example : decodeFrame [0x15, 0x01, 0x00, 0x00, 0x00, 0x06, 0xFF, 0x03, 0x00, 0x04, 0x00, 0x01] =
    .adu { transactionId := 0x1501, protocolId := 0, unitId := 0xFF,
           pdu := [0x03, 0x00, 0x04, 0x00, 0x01] } [] := by rfl

-- [APP] 6.1: a zero-quantity request cannot authorize a response.
example : decodeResponse (.readCoils 0 0) [1, 0] = .error .invalidRequest := by rfl
-- [APP] 6.14: a response data field larger than 0xF5 cannot be requested.
example : decodeRequest [0x14, 7, 6, 0, 1, 0, 0, 0, 122] =
    .error .responseTooLong := by rfl
-- [APP] 4.4 and 6.14: fixed address bounds do not depend on a server map.
example : decodeRequest [1, 0xFF, 0xFF, 0, 2] = .error .addressOutOfRange := by rfl
example : decodeRequest [0x14, 7, 5, 0, 1, 0, 0, 0, 1] =
    .error .addressOutOfRange := by rfl
-- [APP] 4.1: setting the exception bit preserves an already-set bit.
example : exceptionFcByte 0x83 = 0x83 := by rfl
/-! ## Remaining source examples and nearby rejection checks

APP 6.13 leaves the response's device data unspecified; only its request
is a concrete vector. APP 6.19-6.20 and Annex B delegate CANopen contents
to CiA and supply no concrete PDU. TCP 5 is an illustrative implementation
guideline, outside this spec's stated scope.
-/

-- APP 4.2: register value 1234 is sent as 12 followed by 34.
example : u16 0x1234 = [0x12, 0x34] ∧ be16 0x12 0x34 = 0x1234 := by decide
-- APP 6.2: discrete inputs 197-218, including the two zero padding bits.
example : decodeRequest [0x02, 0x00, 0xC4, 0x00, 0x16] =
    .ok (.readDiscreteInputs 196 22) := by rfl
example : decodeResponse (.readDiscreteInputs 196 22) [0x02, 0x03, 0xAC, 0xDB, 0x35] =
    .ok (.normal (.readDiscreteInputs
      [false, false, true, true, false, true, false, true,
       true, true, false, true, true, false, true, true,
       true, false, true, false, true, true])) := by rfl
-- APP 6.3-6.4: request half of the holding-register example and input register 9.
example : decodeRequest [0x03, 0x00, 0x6B, 0x00, 0x03] =
    .ok (.readHoldingRegisters 107 3) := by rfl
example : decodeRequest [0x04, 0x00, 0x08, 0x00, 0x01] =
    .ok (.readInputRegisters 8 1) := by rfl
example : decodeResponse (.readInputRegisters 8 1) [0x04, 0x02, 0x00, 0x0A] =
    .ok (.normal (.readInputRegisters [10])) := by rfl
-- APP 6.6: register 2 is written to 0003 and echoed.
example : decodeRequest [0x06, 0x00, 0x01, 0x00, 0x03] =
    .ok (.writeSingleRegister 1 3) := by rfl
example : decodeResponse (.writeSingleRegister 1 3) [0x06, 0x00, 0x01, 0x00, 0x03] =
    .ok (.normal (.writeSingleRegister 1 3)) := by rfl
-- APP 6.7-6.10: serial application examples, including the diagnostic echo.
example : decodeRequest [0x07] = .ok .readExceptionStatus := by rfl
example : decodeResponse .readExceptionStatus [0x07, 0x6D] =
    .ok (.normal (.readExceptionStatus 0x6D)) := by rfl
example : decodeResponse (.diagnostics (.returnQueryData [0xA5, 0x37]))
    [0x08, 0x00, 0x00, 0xA5, 0x37] =
    .ok (.normal (.diagnostics (.returnQueryData [0xA5, 0x37]))) := by rfl
example : decodeRequest [0x0B] = .ok .getCommEventCounter := by rfl
example : decodeRequest [0x0C] = .ok .getCommEventLog := by rfl
-- APP 6.11-6.12: write responses echo the address and quantity.
example : decodeResponse (.writeMultipleCoils 19 ((unpackBits [0xCD, 0x01]).take 10))
    [0x0F, 0x00, 0x13, 0x00, 0x0A] =
    .ok (.normal (.writeMultipleCoils 19 10)) := by rfl
example : decodeResponse (.writeMultipleRegisters 1 [10, 258]) [0x10, 0, 1, 0, 2] =
    .ok (.normal (.writeMultipleRegisters 1 2)) := by rfl
example : decodeRequest [0x11] = .ok .reportServerId := by rfl
-- APP 6.15-6.16: complete file-write and mask-write echoes.
example : decodeResponse (.writeFileRecord [⟨6, 4, 7, [0x06AF, 0x04BE, 0x100D]⟩])
    [0x15, 0x0D, 0x06, 0x00, 0x04, 0x00, 0x07, 0x00, 0x03,
     0x06, 0xAF, 0x04, 0xBE, 0x10, 0x0D] =
    .ok (.normal (.writeFileRecord [⟨6, 4, 7, [0x06AF, 0x04BE, 0x100D]⟩])) := by rfl
example : decodeResponse (.maskWriteRegister 4 0xF2 0x25)
    [0x16, 0x00, 0x04, 0x00, 0xF2, 0x00, 0x25] =
    .ok (.normal (.maskWriteRegister 4 0xF2 0x25)) := by rfl
-- APP 6.17-6.18: the combined read/write response and FIFO request.
example : decodeResponse (.readWriteMultipleRegisters 3 6 14 [0xFF, 0xFF, 0xFF])
    [0x17, 0x0C, 0x00, 0xFE, 0x0A, 0xCD, 0x00, 0x01, 0x00, 0x03,
     0x00, 0x0D, 0x00, 0xFF] =
    .ok (.normal (.readWriteMultipleRegisters [254, 2765, 1, 3, 13, 255])) := by rfl
example : decodeRequest [0x18, 0x04, 0xDE] = .ok (.readFifoQueue 0x04DE) := by rfl

-- APP 6.21: the printed text values, without typographical quotation marks.
example : exampleProduct.length = 15 := by rfl
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0, 0, 3, 0, 0x16] ++ exampleCompany ++
      [1, 0x0D] ++ exampleProduct ++ [2, 5] ++ exampleRevision) =
    .error .lengthMismatch := by rfl
-- The same example with the product length matching its actual text.
example : decodeRequest [0x2B, 0x0E, 1, 0] =
    .ok (.readDeviceIdentification .basic 0) := by rfl
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0, 0, 3, 0, 0x16] ++ exampleCompany ++
      [1, 15] ++ exampleProduct ++ [2, 5] ++ exampleRevision) =
    .ok (.normal (.readDeviceIdentification
      ⟨.basic, 1, false, 0, [(0, exampleCompany), (1, exampleProduct), (2, exampleRevision)]⟩)) := by rfl
-- The first segmented response prints three objects but contains only two.
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0xFF, 2, 3, 0, 0x16] ++ exampleCompany ++
      [1, 0x1C] ++ exampleLongProduct) = .error .lengthMismatch := by rfl
-- The printed long product also has 29 bytes, rather than the stated 1C.
example : exampleLongProduct.length = 29 := by rfl
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0xFF, 2, 2, 0, 0x16] ++ exampleCompany ++
      [1, 0x1C] ++ exampleLongProduct) = .error .lengthMismatch := by rfl
-- With both lengths and object count matching, continuation is 2.
example : decodeResponse (.readDeviceIdentification .basic 0)
    ([0x2B, 0x0E, 1, 1, 0xFF, 2, 2, 0, 0x16] ++ exampleCompany ++
      [1, 29] ++ exampleLongProduct) =
    .ok (.normal (.readDeviceIdentification
      ⟨.basic, 1, true, 2, [(0, exampleCompany), (1, exampleLongProduct)]⟩)) := by rfl
-- The printed second response also says three objects but contains only one.
example : decodeRequest [0x2B, 0x0E, 1, 2] =
    .ok (.readDeviceIdentification .basic 2) := by rfl
example : decodeResponse (.readDeviceIdentification .basic 2)
    ([0x2B, 0x0E, 1, 1, 0, 0, 3, 2, 5] ++ exampleRevision) =
    .error .lengthMismatch := by rfl
-- APP 7: request half of the exception example.
example : decodeRequest [1, 4, 0xA1, 0, 1] = .ok (.readCoils 0x04A1 1) := by rfl
-- TCP 4.4.1.2: the PDU within the published transaction 1501 example.
example : decodeRequest [3, 0, 4, 0, 1] = .ok (.readHoldingRegisters 4 1) := by rfl

-- Reject mutations of the examples: zero quantity, bad padding, wrong echo,
-- file reference type, malformed MBAP, unmatched transaction and bad protocol.
example : decodeRequest [1, 0, 0x13, 0, 0] = .error .quantityOutOfRange := by rfl
example : decodeResponse (.readDiscreteInputs 196 22) [2, 3, 0xAC, 0xDB, 0xF5] =
    .error .paddingNotZero := by rfl
example : decodeResponse (.writeSingleRegister 1 3) [6, 0, 1, 0, 4] =
    .error .echoMismatch := by rfl
example : decodeFrame [0, 1, 0, 0, 0, 0xFF, 0xFF] =
    .error (.lengthTooLarge 255) := by rfl


example : readStream [0x15, 0x01, 0x00, 0x00, 0x00, 0x06, 0xFF, 0x03, 0x00, 0x04, 0x00, 0x01,
    0x15, 0x02, 0x00, 0x00, 0x00, 0x06, 0xFF, 0x03, 0x00, 0x04, 0x00, 0x01, 0x15, 0x03] =
    ([⟨0x1501, 0, 0xFF, [0x03, 0x00, 0x04, 0x00, 0x01]⟩,
      ⟨0x1502, 0, 0xFF, [0x03, 0x00, 0x04, 0x00, 0x01]⟩], .needMore [0x15, 0x03]) := by
  show readStream (encodeAdu ⟨0x1501, 0, 0xFF, [0x03, 0x00, 0x04, 0x00, 0x01]⟩ ++
    (encodeAdu ⟨0x1502, 0, 0xFF, [0x03, 0x00, 0x04, 0x00, 0x01]⟩ ++ [0x15, 0x03])) = _
  rw [readStream_encodeAdu _ _ (by decide), readStream_encodeAdu _ _ (by decide),
    readStream_of_needMore (bs := [0x15, 0x03]) rfl]

-- [TCP] figure 16: an MBAP Length of 1 ends the stream with its header.
example : readStream [0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0xFF, 0x03] =
    ([], .error (.lengthTooSmall 1) ⟨1, 0, 0xFF⟩) := by
  obtain ⟨t1, t0, p1, p0, l1, l0, u, tail, hb, he⟩ :=
    readStream_of_error (bs := [0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0xFF, 0x03])
      (e := .lengthTooSmall 1) (by decide)
  simp only [List.cons.injEq] at hb
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb
  rw [he]; rfl

end Modbus

end

section

namespace Modbus
set_option maxRecDepth 100000
example : DevIdContinuation
    (some ⟨.basic, 1, true, 2,
      [(0, "Company identification".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)),
       (1, "Product code XXXXXXXXXXXXXXXX".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat))]⟩)
    .basic 2 := by right; exact ⟨rfl, rfl, rfl⟩

end Modbus

end

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip
set_option maxRecDepth 100000
/-- It writes a register and the write is in the data ([APP] 6.6). -/
example : (serve demoServer [0x06, 0x00, 0x02, 0x00, 0x07]).1.data.holdingRegisters 2 = some 7 := by
  rfl

end Modbus.Witness

end

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip
/-- Distinct valid requests have distinct canonical encodings. -/
theorem encodeRequest_injective {q q' : Request} (hq : q.Valid) (hq' : q'.Valid)
    (h : encodeRequest q = encodeRequest q') : q = q' :=
  encodesRequest_unique (decodeRequest_encode q hq) (h ▸ decodeRequest_encode q' hq')

/-- A response PDU has one meaning as an answer to a request ([APP] 4.1, 6,
7). -/
theorem encodesResponse_unique {q : Request} {r r' : Response} {pdu : Bytes}
    (h : EncodesResponse q r pdu) (h' : EncodesResponse q r' pdu) : r = r' := by
  unfold EncodesResponse at h h'
  rw [h] at h'
  cases h'
  rfl

/-- A well-formed ADU has one encoding, and its bytes one ADU ([TCP] 3.1.3). -/
theorem encodeAdu_injective {a b : Adu} (ha : a.WellFormed) (hb : b.WellFormed)
    (h : encodeAdu a = encodeAdu b) : a = b := by
  have h1 := decodeFrame_encodeAdu a [] ha
  have h2 := decodeFrame_encodeAdu b [] hb
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

end Modbus.Witness

end
