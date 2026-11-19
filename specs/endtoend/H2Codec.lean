import H2Witness
import H2Translated

/-! # The control's octets, and the translated codec on them

`flights_exact` gives every octet that crossed the byte stream in the control,
flight by flight, as the spec encodings of the frames the engines wrote (and
the agent's raw malformed frame). On exactly those frames, the translated
frame emitter writes the same octets, the translated frame parser reads them
as the spec decoder does, and it refuses the malformed SETTINGS frame with a
length error. On every field block in them, the translated HPACK parser reads
the representations the spec reader reads, and the translated HPACK emitter
writes them back to the same octets. -/

namespace EndToEnd.Http2.Control
open Http2Spec.Interface Http2Spec.Interface.Satisfiable
open Aeneas Aeneas.Std Result
open EndToEnd.Http2.Translated (readFrame readError writeFrame readBlock writeBlock specFrame Shape)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def serverSettings : Http2.Frame :=
  .settings false ((Http2Spec.Entries .server { headerTableSize := 0 }).map protocolSetting)
def settingsAck : Http2.Frame := .settings true []

/-- RFC 7541 §6.2.2: `:status: 200` as a literal without indexing, new name. -/
def okBlock : Bytes := (fieldReps okFields).flatMap writeRep

def getHeaders (stream : Nat) (first : Bool) : Http2.Frame :=
  .headers stream true true none none (if first then 0x20 :: getBlock else getBlock)
def okHeaders (stream : Nat) : Http2.Frame := .headers stream false true none none okBlock
def okData (stream : Nat) : Http2.Frame := .data stream true none body
def goawayFrame : Http2.Frame := .goaway 3 .frameSizeError []

def prefaceFlights : List Bytes :=
  [Http2.clientMagic ++ Http2.encode clientSettings,
   Http2.encode serverSettings ++ Http2.encode settingsAck]

def getFlights (stream : Nat) (first : Bool) : List Bytes :=
  [(if first then Http2.encode settingsAck else []) ++ Http2.encode (getHeaders stream first),
   Http2.encode (okHeaders stream) ++ Http2.encode (okData stream)]

def allFlights (o : Outcome) : List Bytes :=
  o.first ++ o.get1.frames ++ o.get3.frames ++ o.bad.frames ++ o.again ++ o.get1again.frames

/-- Every octet the control's sockets wrote, flight by flight. -/
theorem flights_exact : allFlights run.1 =
    prefaceFlights ++ getFlights 1 true ++ getFlights 3 false ++
      [malformed, Http2.encode goawayFrame] ++ prefaceFlights ++ getFlights 1 true := by
  decide +kernel

/-- Every frame the engines wrote in the control. -/
def sentFrames : List Http2.Frame :=
  [clientSettings, serverSettings, settingsAck, getHeaders 1 true, okHeaders 1, okData 1,
   getHeaders 3 false, okHeaders 3, okData 3, goawayFrame]

/-- Every field block in the control. -/
def blocks : List Bytes := [0x20 :: getBlock, getBlock, okBlock]

attribute [local cbv_opaque] Aeneas.Std.bind Result.ok Result.fail Result.match System.Platform.numBits
attribute [local cbv_eval] Result.match.ok Result.match.fail
attribute [local cbv_eval] bind_ok bind_fail

private theorem max_word : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]

attribute [local cbv_eval] max_word U32.max_eq U8.max_eq U16.max_eq U64.max_eq

/-- The platform-sized words, so the width case can replace their size. -/
private theorem isize_bits : IScalarTy.Isize.numBits = System.Platform.numBits := rfl
private theorem usize_bits : UScalarTy.Usize.numBits = System.Platform.numBits := rfl

/-- Machine signed words, such as enum discriminants, are equal when their
bits are. -/
private theorem iscalar_eq {ty : IScalarTy} (a b : IScalar ty) :
    (a = b) = (a.bv.toNat = b.bv.toNat) := by
  cases a; cases b
  simp [BitVec.toNat_inj]

attribute [local cbv_eval] isize_bits usize_bits iscalar_eq

-- Evaluate Aeneas machine words under each of Lean's two platform-width cases.
-- Every replacement uses the local case equality as its kernel proof.
open Lean Meta in
local cbv_simproc ↓ platformWidth (System.Platform.numBits) := fun e => do
  let lctx ← getLCtx
  for decl in lctx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if ← isDefEq lhs e then return .step rhs decl.toExpr
  return .rfl

set_option maxRecDepth 16384 in
set_option cbv.maxSteps 40000000 in
/-- The translated frame emitter writes each frame's spec encoding. -/
theorem translated_writes : sentFrames.map writeFrame = sentFrames.map (fun f => ok (some (Http2.encode f))) := by
  rcases System.Platform.numBits_eq with width | width <;> cbv

set_option maxRecDepth 16384 in
set_option cbv.maxSteps 40000000 in
/-- The translated frame parser reads each written frame as the spec decoder does. -/
theorem translated_reads : sentFrames.map (fun f => readFrame (Http2.encode f)) =
    sentFrames.map (fun f => ok (specFrame (Http2.encode f))) := by
  rcases System.Platform.numBits_eq with width | width <;> cbv

set_option maxRecDepth 16384 in
set_option cbv.maxSteps 40000000 in
/-- RFC 9113 §6.5: the translated parser refuses the malformed SETTINGS frame
with its length error, as the spec decoder refuses it. -/
theorem translated_refuses : readFrame malformed = ok .rejected ∧
    readError malformed = ok (some .Length) ∧ specFrame malformed = .rejected := by
  rcases System.Platform.numBits_eq with width | width <;> refine ⟨?_, ?_, ?_⟩ <;> cbv

set_option maxRecDepth 16384 in
set_option cbv.maxSteps 40000000 in
/-- The translated HPACK parser reads each block's representations as the spec
reader does, and the translated emitter writes them back to the same octets. -/
theorem translated_blocks : blocks.map readBlock = blocks.map (fun b => ok (readReps b.length b)) ∧
    blocks.map (fun b => (readReps b.length b).map writeBlock) =
      blocks.map (fun b => some (ok (some b))) := by
  rcases System.Platform.numBits_eq with width | width <;> refine ⟨?_, ?_⟩ <;> cbv

end EndToEnd.Http2.Control
