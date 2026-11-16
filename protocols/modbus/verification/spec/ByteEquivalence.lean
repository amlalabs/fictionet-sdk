import OldProtocol
import Mathlib.Tactic.SplitIfs

namespace ByteComparison

set_option linter.unusedSimpArgs false

def toByte (b : UInt8) : Wire.Byte := ⟨b.toBitVec⟩
def fromByte (b : Wire.Byte) : UInt8 := ⟨b.bv⟩
def toBytes (bs : List UInt8) : Wire.Bytes := bs.map toByte
def fromBytes (bs : Wire.Bytes) : List UInt8 := bs.map fromByte

@[simp] theorem byte_from_to (b) : fromByte (toByte b) = b := rfl
@[simp] theorem byte_to_from (b) : toByte (fromByte b) = b := rfl
@[simp] theorem bytes_from_to (bs) : fromBytes (toBytes bs) = bs := by
  simp [fromBytes, toBytes, List.map_map, Function.comp_def]
@[simp] theorem bytes_to_from (bs) : toBytes (fromBytes bs) = bs := by
  simp [fromBytes, toBytes, List.map_map, Function.comp_def]
@[simp] theorem byte_val (b) : (toByte b).val = b.toNat := rfl
@[simp] theorem byte_nat (n) : toByte (UInt8.ofNat n) = Wire.byte n := rfl
@[simp] theorem bytes_length (bs) : (toBytes bs).length = bs.length := by simp [toBytes]
@[simp] theorem bytes_cons (b bs) : toBytes (b :: bs) = toByte b :: toBytes bs := rfl
@[simp] theorem bytes_nil : toBytes [] = [] := rfl
@[simp] theorem bytes_take (bs n) : toBytes (bs.take n) = (toBytes bs).take n := List.map_take
@[simp] theorem bytes_drop (bs n) : toBytes (bs.drop n) = (toBytes bs).drop n := List.map_drop
@[simp] theorem bytes_append (a b) : toBytes (a ++ b) = toBytes a ++ toBytes b := List.map_append
theorem bits_val (bs) : OldModbus.bitsVal bs = Modbus.bitsVal bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [OldModbus.bitsVal, Modbus.bitsVal, ih]

theorem be16 (h l) : OldModbus.be16 h l = Modbus.be16 (toByte h) (toByte l) := by
  simp [OldModbus.be16, Modbus.be16, Wire.beNat]
theorem u16 (n) : toBytes (OldModbus.u16 n) = Modbus.u16 n := by
  simp [OldModbus.u16, Modbus.u16, Wire.beBytes, toBytes, byte_nat]

theorem bit (b i) : OldModbus.bitOf b i = Modbus.bitOf (toByte b) i := rfl
theorem bits (b) : OldModbus.bitsOfByte b = Modbus.bitsOfByte (toByte b) := rfl
theorem unpack (bs) : OldModbus.unpackBits bs = Modbus.unpackBits (toBytes bs) := by
  simp only [OldModbus.unpackBits, Modbus.unpackBits, toBytes, List.flatMap_map]
  rfl
theorem pack_aux (n bs) : toBytes (OldModbus.packBitsAux n bs) = Modbus.packBitsAux n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [OldModbus.packBitsAux, Modbus.packBitsAux, bytes_cons, byte_nat, bits_val, ih]
theorem pack (bs) : toBytes (OldModbus.packBits bs) = Modbus.packBits bs := pack_aux _ _
theorem padding (bs n) : OldModbus.paddingZero bs n = Modbus.paddingZero (toBytes bs) n := by
  simp only [OldModbus.paddingZero, Modbus.paddingZero, ← unpack]

theorem regs : ∀ bs, OldModbus.regsOf bs = Modbus.regsOf (toBytes bs)
  | [] => rfl
  | [_] => rfl
  | h :: l :: rest => by
    simp only [OldModbus.regsOf, bytes_cons, Modbus.regsOf, ← regs rest, ← be16]
theorem regs_bytes (vs) : toBytes (OldModbus.regsBytes vs) = Modbus.regsBytes vs := by
  simp only [OldModbus.regsBytes, Modbus.regsBytes, toBytes, List.map_flatMap]
  exact congrArg (fun f => vs.flatMap f) (funext u16)

def readTo (s : OldModbus.FileReadSub) : Modbus.FileReadSub :=
  ⟨toByte s.refType, s.fileNumber, s.recordNumber, s.recordLength⟩
def readFrom (s : Modbus.FileReadSub) : OldModbus.FileReadSub :=
  ⟨fromByte s.refType, s.fileNumber, s.recordNumber, s.recordLength⟩
def writeTo (s : OldModbus.FileWriteSub) : Modbus.FileWriteSub :=
  ⟨toByte s.refType, s.fileNumber, s.recordNumber, s.data⟩
def writeFrom (s : Modbus.FileWriteSub) : OldModbus.FileWriteSub :=
  ⟨fromByte s.refType, s.fileNumber, s.recordNumber, s.data⟩
@[simp] theorem read_from_to (s) : readFrom (readTo s) = s := rfl
@[simp] theorem read_to_from (s) : readTo (readFrom s) = s := rfl
@[simp] theorem write_from_to (s) : writeFrom (writeTo s) = s := rfl
@[simp] theorem write_to_from (s) : writeTo (writeFrom s) = s := rfl

theorem read_subs : ∀ bs, (OldModbus.parseReadSubs bs).map (List.map readTo) =
    Modbus.parseReadSubs (toBytes bs)
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
  | [_, _, _, _, _, _] => rfl
  | r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest => by
    simp only [OldModbus.parseReadSubs, bytes_cons, Modbus.parseReadSubs, ← read_subs rest,
      Option.map_map, Function.comp_def, List.map_cons, readTo, be16]

theorem write_subs (fuel bs) : (OldModbus.parseWriteSubs fuel bs).map (List.map writeTo) =
    Modbus.parseWriteSubs fuel (toBytes bs) := by
  induction fuel generalizing bs with
  | zero => cases bs <;> rfl
  | succ fuel ih =>
    match bs with
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] => rfl
    | r :: f1 :: f0 :: n1 :: n0 :: l1 :: l0 :: rest =>
      simp only [OldModbus.parseWriteSubs, bytes_cons, Modbus.parseWriteSubs,
        ← be16, bytes_length, ← bytes_take, ← bytes_drop, ← regs]
      split
      · rfl
      · cases OldModbus.regsOf (rest.take (2 * OldModbus.be16 l1 l0)) with
        | none => rfl
        | some vs =>
          simp only [← ih, Option.map_map, Function.comp_def, List.map_cons, writeTo, be16]

theorem read_size (ss) : OldModbus.readFileResponseSize ss =
    Modbus.readFileResponseSize (ss.map readTo) := by
  simp [OldModbus.readFileResponseSize, Modbus.readFileResponseSize, readTo,
    List.map_map, Function.comp_def]

theorem file_responses (ss bs) : OldModbus.parseFileResps ss bs =
    Modbus.parseFileResps (ss.map readTo) (toBytes bs) := by
  induction ss generalizing bs with
  | nil => cases bs <;> rfl
  | cons s ss ih =>
    match bs with
    | [] | [_] => rfl
    | frl :: rt :: rest =>
      simp only [OldModbus.parseFileResps, List.map_cons, bytes_cons, Modbus.parseFileResps,
        readTo, byte_val, bytes_length, ← bytes_take, ← bytes_drop, ← regs]
      split
      · cases OldModbus.regsOf (rest.take (2 * s.recordLength)) <;> simp only [← ih]
      · rfl

def objectTo (o : Nat × OldModbus.Bytes) : Nat × Modbus.Bytes := (o.1, toBytes o.2)
theorem objects (n bs) : (OldModbus.parseObjects n bs).map (List.map objectTo) =
    Modbus.parseObjects n (toBytes bs) := by
  induction n generalizing bs with
  | zero => cases bs <;> rfl
  | succ n ih =>
    match bs with
    | [] | [_] => rfl
    | oid :: len :: rest =>
      simp only [OldModbus.parseObjects, bytes_cons, Modbus.parseObjects,
        byte_val, bytes_length, ← bytes_take, ← bytes_drop]
      split
      · rfl
      · simp only [← ih, Option.map_map, Function.comp_def, List.map_cons, objectTo]

theorem object_ok (o) : OldModbus.objectValueOk o = Modbus.objectValueOk (objectTo o) := by
  simp [OldModbus.objectValueOk, Modbus.objectValueOk, objectTo, toBytes, List.all_map]
  rfl

theorem busy (h l) : OldModbus.statusBusy h l = Modbus.statusBusy (toByte h) (toByte l) := by
  simp only [OldModbus.statusBusy, Modbus.statusBusy, ← be16]

theorem direct_unit (u) : OldModbus.DirectUnitId u ↔ Modbus.DirectUnitId (toByte u) := by
  change (u = 0xFF ∨ u = 0) ↔ (toByte u = toByte 0xFF ∨ toByte u = toByte 0)
  have inj (a b) : toByte a = toByte b ↔ a = b :=
    ⟨fun h => congrArg fromByte h, congrArg toByte⟩
  simp only [inj]

theorem exception_fc (b) : toByte (OldModbus.exceptionFcByte b) = Modbus.exceptionFcByte (toByte b) := by
  change toByte (if b.toNat < 128 then b + 128 else b) =
    if b.toNat < 128 then Wire.byte (b.toNat + 128) else toByte b
  by_cases h : b.toNat < 128
  · rw [ite_eq_left h, ite_eq_left h]
    apply Aeneas.Std.UScalar.eq_of_val_eq
    change (b + 128).toNat = (b.toNat + 128) % 256
    exact UInt8.toNat_add _ _
  · rw [ite_eq_right h, ite_eq_right h]

def aduTo (a : OldModbus.Adu) : Modbus.Adu :=
  ⟨a.transactionId, a.protocolId, toByte a.unitId, toBytes a.pdu⟩
def aduFrom (a : Modbus.Adu) : OldModbus.Adu :=
  ⟨a.transactionId, a.protocolId, fromByte a.unitId, fromBytes a.pdu⟩
@[simp] theorem adu_from_to (a) : aduFrom (aduTo a) = a := by
  cases a; simp [aduFrom, aduTo]
@[simp] theorem adu_to_from (a) : aduTo (aduFrom a) = a := by
  cases a; simp [aduFrom, aduTo]
theorem adu_wellformed (a) : a.WellFormed ↔ (aduTo a).WellFormed := by
  simp [OldModbus.Adu.WellFormed, Modbus.Adu.WellFormed, aduTo,
    OldModbus.maxPduLength, Modbus.maxPduLength]
theorem adu_encode (a) : toBytes (OldModbus.encodeAdu a) = Modbus.encodeAdu (aduTo a) := by
  simp only [OldModbus.encodeAdu, Modbus.encodeAdu, aduTo, bytes_length,
    bytes_append, bytes_cons, bytes_nil, u16]
theorem adu_encodes (a bs) : OldModbus.EncodesAdu a bs ↔
    Modbus.EncodesAdu (aduTo a) (toBytes bs) := by
  simp only [OldModbus.EncodesAdu, Modbus.EncodesAdu, ← adu_wellformed, ← adu_encode]
  have heq (xs ys) : toBytes xs = toBytes ys ↔ xs = ys :=
    ⟨fun h => by simpa using congrArg fromBytes h, congrArg toBytes⟩
  rw [heq]
def frameTo : OldModbus.Frame → Modbus.Frame
  | .needMore => .needMore
  | .adu a rest => .adu (aduTo a) (toBytes rest)
  | .error (.lengthTooSmall n) => .error (.lengthTooSmall n)
  | .error (.lengthTooLarge n) => .error (.lengthTooLarge n)
theorem frame_decode (bs) : frameTo (OldModbus.decodeFrame bs) = Modbus.decodeFrame (toBytes bs) := by
  match bs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] => rfl
  | t1 :: t0 :: p1 :: p0 :: l1 :: l0 :: u :: rest =>
    simp only [OldModbus.decodeFrame, Modbus.decodeFrame, bytes_cons, bytes_length, ← be16,
      OldModbus.maxPduLength, Modbus.maxPduLength]
    split_ifs <;> try simp_all [frameTo, aduTo, bytes_take, bytes_drop, be16]
    all_goals split_ifs <;> try simp_all [frameTo, aduTo, bytes_take, bytes_drop, be16]
    all_goals omega

def targetTo : OldModbus.UnitTarget → Modbus.UnitTarget
  | .direct => .direct | .gateway s => .gateway s
def targetFrom : Modbus.UnitTarget → OldModbus.UnitTarget
  | .direct => .direct | .gateway s => .gateway s
@[simp] theorem target_from_to (t) : targetFrom (targetTo t) = t := by cases t <;> rfl
@[simp] theorem target_to_from (t) : targetTo (targetFrom t) = t := by cases t <;> rfl
theorem unit_id (t u) : OldModbus.UnitIdOk t u ↔ Modbus.UnitIdOk (targetTo t) (toByte u) := by
  cases t
  · exact direct_unit u
  · rfl

theorem request_padding (bs) : OldModbus.RequestPaddingZero bs ↔
    Modbus.RequestPaddingZero (toBytes bs) := by
  match bs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => rfl
  | fc :: a1 :: a0 :: q1 :: q0 :: bc :: vals =>
    simp only [OldModbus.RequestPaddingZero, Modbus.RequestPaddingZero, bytes_cons,
      byte_val, ← be16, ← padding]

end ByteComparison
