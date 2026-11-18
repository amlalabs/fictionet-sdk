import FictionetProtoHttp2
import FictionetProtoHpack
import H2Hpack

/-! # The translated frame codec and HPACK coder on the control's octets

The Rust frame codec (`protocols/http2`: `FrameParser`, `Frame::emitter`,
`PutFrame`) and the Rust HPACK representation coder (`protocols/hpack`:
`Representations`, `Representation::emitter`, `Put`), as Aeneas translated
them. `readFrame` feeds octets one at a time to the translated frame parser,
`writeFrame` runs the translated emitter into a buffer, and `readBlock` and
`writeBlock` do the same for a field block's representations. The control
proves each of them agrees with the spec on every octet of the run. -/

namespace EndToEnd.Http2.Translated
open Aeneas Aeneas.Std Result fictionet_proto_http2 fictionet_proto_hpack

abbrev Bytes := List UInt8

def u8 (b : UInt8) : U8 := UScalar.ofNatCore b.toNat b.toNat_lt_size
def octet (b : U8) : UInt8 := UInt8.ofNat b.val

def sliceOf (data : Bytes) (fits : data.length ≤ Usize.max) : Slice U8 :=
  Slice.from (data.map u8) (by simpa using fits)

def spanBytes (bs : Bytes) (s : fictionet_codec.parse.Span) : Bytes :=
  (bs.take s.end.val).drop s.start.val

/-! ## Frames -/

/-- What a frame reader reports for one frame's octets, in terms both readers
share: the stream, the flags, and the octets of its content. A frame the
reader refuses is `rejected`. -/
inductive Shape where
  | data (stream flags : Nat) (content : Bytes)
  | headers (stream flags : Nat) (fragment : Bytes)
  | settings (flags : Nat) (entries : Bytes)
  | goaway (last code : Nat) (debug : Bytes)
  | other
  | rejected
  deriving DecidableEq, Repr

/-- The translated parser, fed the octets one at a time from its constructor. -/
def parse (bs : Bytes) :
    Result (Option (core.result.Result (fictionet_codec.parse.Fed http2.Frame) http2.Error)) := do
  let start ← http2.Frame.parser
  let fed ← bs.foldlM (fun p b => http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p (u8 b)) start
  let (out, _) ← http2.FrameParser.Insts.Fictionet_coreSourceResultFedFrameError.next fed
  ok out

def readFrame (bs : Bytes) : Result Shape := do
  let parsed ← parse bs
  match parsed with
  | some (.Ok (.Last f)) =>
    match f.payload with
    | .Data d _ => ok (.data f.stream.val f.flags.val (spanBytes bs d))
    | .Headers frag _ _ => ok (.headers f.stream.val f.flags.val (spanBytes bs frag))
    | .Settings l => ok (.settings f.flags.val (spanBytes bs l.span))
    | .GoAway last code dbg => ok (.goaway last.val code.val (spanBytes bs dbg))
    | _ => ok .other
  | some (.Err _) => ok .rejected
  | _ => ok .other

/-- The translated parser's error on a refused frame. -/
def readError (bs : Bytes) : Result (Option http2.Error) := do
  let parsed ← parse bs
  match parsed with
  | some (.Err e) => ok (some e)
  | _ => ok none

/-- The spec reader (RFC 9113 §4.1, §6): `Http2.splitFrame` and
`Http2.decodeFrame`, on one frame's octets. -/
def specFrame (bs : Bytes) : Shape :=
  match Http2.splitFrame bs with
  | some (h, p, []) =>
    match Http2.decodeFrame h p with
    | some (.data id _ none d) => .data id h.flags d
    | some (.headers id _ _ none none frag) => .headers id h.flags frag
    | some (.settings _ _) => .settings h.flags p
    | some (.goaway last e dbg) => .goaway last e.toNat dbg
    | some _ => .other
    | none => .rejected
  | _ => .other

def usize (n : Nat) : Result Usize := UScalar.tryMk .Usize n

def mkSpan (a b : Nat) : Result fictionet_codec.parse.Span := do
  let s ← usize a
  let e ← usize b
  ok ⟨s, e⟩

def slice (bs : Bytes) : Result (Slice U8) :=
  if fits : bs.length ≤ Usize.max then ok (sliceOf bs fits) else fail .maximumSizeExceeded

/-- The translated frame for a spec frame, with the storage its spans index. -/
def rustFrame (f : Http2.Frame) : Result (Option (http2.Frame × Bytes)) := do
  let flags ← UScalar.tryMk .U8 f.flagBits
  let stream ← UScalar.tryMk .U32 f.streamId
  match f with
  | .data _ _ none d =>
    let s ← mkSpan 0 d.length
    ok (some (⟨stream, flags, .Data s none⟩, d))
  | .headers _ _ _ none none frag =>
    let s ← mkSpan 0 frag.length
    ok (some (⟨stream, flags, .Headers s none none⟩, frag))
  | .settings _ ps =>
    let p := f.payload
    let s ← mkSpan 0 p.length
    let n ← usize ps.length
    ok (some (⟨stream, flags, .Settings ⟨s, n, ()⟩⟩, p))
  | .goaway last e dbg =>
    let s ← mkSpan 0 dbg.length
    let l ← UScalar.tryMk .U32 last
    let c ← UScalar.tryMk .U32 e.toNat
    ok (some (⟨stream, flags, .GoAway l c s⟩, dbg))
  | _ => ok none

/-- The octets the translated emitter writes for a spec frame, into a buffer
of exactly the frame's size; `none` if it refuses or does not finish. -/
def writeFrame (f : Http2.Frame) : Result (Option Bytes) := do
  let made ← rustFrame f
  match made with
  | none => ok none
  | some (rf, storage) =>
    let st ← slice storage
    let emitter ← http2.Frame.emitter rf st
    match emitter with
    | .Err _ => ok none
    | .Ok put =>
      let out ← slice (List.replicate (9 + f.payload.length) 0)
      let ((n, done), _, out) ← http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit put out
      if done then ok (some ((out.val.take n.val).map octet)) else ok none

/-! ## Field blocks -/

/-- A translated representation as the HPACK spec's `Rep`, with its strings
read from the block it was parsed from (raw strings only). -/
def repOf (block : Bytes) : hpack.Representation → Option Hpack.Rep
  | .Indexed i => some (.indexed i.val)
  | .SizeUpdate m => some (.sizeUpdate m.val)
  | .Literal nm value indexing =>
    let kind : Hpack.LitKind := match indexing with
      | .Incremental => .incremental
      | .Without => .withoutIndexing
      | .Never => .neverIndexed
    let src : Option Hpack.NameSrc := match nm with
      | .Index i => some (.index i.val)
      | .Literal l => if l.huffman then none else some (.literal (spanBytes block l.value))
    if value.huffman then none else src.map fun n => .literal kind n (spanBytes block value.value)
  | .End => none

def blockStep (block : Bytes) (acc : Option (hpack.Representations × List Hpack.Rep)) (b : UInt8) :
    Result (Option (hpack.Representations × List Hpack.Rep)) := do
  match acc with
  | none => ok none
  | some (p, reps) =>
    let p ← hpack.Representations.Insts.Fictionet_codecParseBytewise.byte p (u8 b)
    let (out, p) ← hpack.Representations.Insts.Fictionet_coreSourceResultFedRepresentationError.next p
    match out with
    | none => ok (some (p, reps))
    | some (.Ok fed) =>
      let r := match fed with | .More r => r | .Last r => r
      match repOf block r with
      | some rep => ok (some (p, reps ++ [rep]))
      | none => ok none
    | some (.Err _) => ok none

/-- Feed a block to the translated representation parser one octet at a time,
taking each representation as it is given; then end the block. -/
def readBlock (block : Bytes) : Result (Option (List Hpack.Rep)) := do
  let start ← hpack.Representations.new
  let fed ← block.foldlM (blockStep block) (some (start, []))
  match fed with
  | none => ok none
  | some (p, reps) =>
    let (ended, p) ← hpack.Representations.Insts.Fictionet_codecParseParseRepresentationError.end p
    let (out, _) ← hpack.Representations.Insts.Fictionet_coreSourceResultFedRepresentationError.next p
    match ended, out with
    | .Ok _, some (.Ok (.Last .End)) => ok (some reps)
    | _, _ => ok none

/-- The translated representation for a spec one, with its strings in a
storage buffer. -/
def rustRep : Hpack.Rep → Result (Option (hpack.Representation × Bytes))
  | .indexed i => do
    let n ← UScalar.tryMk .U64 i
    ok (some (.Indexed n, []))
  | .sizeUpdate m => do
    let n ← UScalar.tryMk .U64 m
    ok (some (.SizeUpdate n, []))
  | .literal k src v => do
    let indexing : hpack.Indexing := match k with
      | .incremental => .Incremental | .withoutIndexing => .Without | .neverIndexed => .Never
    match src with
    | .index i =>
      let s ← mkSpan 0 v.length
      let n ← UScalar.tryMk .U64 i
      ok (some (.Literal (.Index n) ⟨s, false⟩ indexing, v))
    | .literal nm =>
      let n ← mkSpan 0 nm.length
      let s ← mkSpan nm.length (nm.length + v.length)
      ok (some (.Literal (.Literal ⟨n, false⟩) ⟨s, false⟩ indexing, nm ++ v))

/-- The octets the translated emitter writes for each representation in
turn, each into a buffer of the size the spec writer uses. -/
def writeBlock : List (Hpack.Rep × Nat) → Result (Option Bytes)
  | [] => ok (some [])
  | (r, size) :: rest => do
    let made ← rustRep r
    match made with
    | none => ok none
    | some (rr, storage) =>
      let st ← slice storage
      let emitter ← hpack.Representation.emitter rr st
      match emitter with
      | .Err _ => ok none
      | .Ok put =>
        let out ← slice (List.replicate size 0)
        let ((n, done), _, out) ← hpack.Put.Insts.Fictionet_codecEmitEmit.emit put out
        if done then
          let more ← writeBlock rest
          match more with
          | some tail => ok (some ((out.val.take n.val).map octet ++ tail))
          | none => ok none
        else ok none

end EndToEnd.Http2.Translated
