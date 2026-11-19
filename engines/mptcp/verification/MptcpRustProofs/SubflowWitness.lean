-- The refinement imports the legacy engine specification.
import MptcpRustProofs.SubflowRefinement
import FictionetProtoTcp.Groups.tcp_HeaderParser_finish_byte
import FictionetProtoTcp.Groups.tcp_HeaderParser_Insts_Fictionet_coreSourceResultFedHeaderError_next

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp fictionet_proto_tcp MptcpEngine.Interface

namespace MptcpRustProofs.Subflow

private def tuple : MptcpEngine.Tuple :=
  ⟨⟨.v4 [192, 0, 2, 2], 443⟩, ⟨.v4 [192, 0, 2, 1], 1234⟩⟩

private def sub : Subflow TcpSpec.Tcb :=
  ⟨0, tuple, { iss := 4294967280, sndNext := 4294967320, rcvNext := 4294967305,
                sendScale := 7 }, 4294967288⟩

private def frame : subflow.Frame :=
  ⟨8589934584#u64, 4294967280#u64, 8589934601#u64, 4294967320#u64, 7#u8⟩

private theorem same_frame : FrameMatches frame sub :=
  ⟨⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩, rfl⟩

private def wire : List U8 :=
  [0x04#u8, 0xd2#u8, 0x01#u8, 0xbb#u8, 0#u8, 0#u8, 0#u8, 9#u8,
    0#u8, 0#u8, 0#u8, 20#u8, 0x50#u8, 0x30#u8, 0x20#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 64#u8]

private def decoded : tcp.Header :=
  ⟨1234#u16, 443#u16, 9#u32, 20#u32, 0x30#u8, 8192#u16, 0#u16, 64#u16,
    ⟨20#usize, 20#usize⟩⟩

private def segment : TcpSpec.Segment :=
  { header := { srcPort := 1234, dstPort := 443, seq := 9, ack := 20,
                flags := { ack := true, urg := true }, window := 8192, urgent := 64 } }

private theorem same_header : HeaderMatches decoded segment := by
  exact ⟨by rw [synSet, tcp.flags.SYN]; decide +kernel, rfl, rfl, rfl,
    by rw [urgentOffset, tcp.flags.URG]; decide +kernel⟩

/-- The two translated calls that the TCP parser makes while consuming
its fixed header. The fixture has data offset five and no TCP options. -/
private noncomputable def fixedByte (parser : tcp.HeaderParser) (byte : U8) :
    Result tcp.HeaderParser := do
  let (read, parser) ← tcp.HeaderParser.fixed parser byte
  match read with
  | .Err _ => .fail .panic
  | .Ok _ => do
    let (advance, parser) ← tcp.HeaderParser.finish_byte parser
    match advance with
    | .Err _ => .fail .panic
    | .Ok _ => ok parser

private noncomputable def decodeFixed (bytes : List U8) : Result (Option tcp.Header) := do
  let parser ← tcp.Header.parser
  let parser ← bytes.foldlM fixedByte parser
  let (value, _) ← tcp.HeaderParser.Insts.Fictionet_coreSourceResultFedHeaderError.next parser
  match value with
  | some (.Ok (.Last header)) => ok (some header)
  | _ => ok none

attribute [local cbv_eval] bind_ok Result.match.ok
attribute [local cbv_opaque] Result.ok Aeneas.Std.bind Result.match

-- The parser's small indices fit either machine width. Expose that case
-- to the evaluator without selecting a platform's pointer size.
attribute [local cbv_opaque] Usize.checked_add Usize.checked_mul

@[local cbv_eval]
private theorem checked_add_index (x y : Usize) : Usize.checked_add x y =
    if h : x.val + y.val < 65536 then some (UScalar.ofNatCore (x.val + y.val) (by scalar_tac))
    else Usize.checked_add x y := by
  split
  · rename_i h
    have spec := Usize.checked_add_bv_spec x y
    cases hAdd : Usize.checked_add x y with
    | none => rw [hAdd] at spec; scalar_tac
    | some result =>
      rw [hAdd] at spec
      exact congrArg some (UScalar.eq_of_val_eq spec.2.1)
  · rfl

@[local cbv_eval]
private theorem checked_mul_index (x y : Usize) : Usize.checked_mul x y =
    if h : x.val * y.val < 65536 then some (UScalar.ofNatCore (x.val * y.val) (by scalar_tac))
    else Usize.checked_mul x y := by
  split
  · rename_i h
    have spec := Usize.checked_mul_bv_spec x y
    cases hMul : Usize.checked_mul x y with
    | none => rw [hMul] at spec; scalar_tac
    | some result =>
      rw [hMul] at spec
      exact congrArg some (UScalar.eq_of_val_eq spec.2.1)
  · rfl

@[local cbv_eval]
private theorem byte_index (x : U8) : core.convert.num.FromUsizeU8.from x =
    UScalar.ofNatCore x.val (by scalar_tac) := by
  apply UScalar.eq_of_val_eq
  scalar_tac

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
private theorem decode_wire : decodeFixed wire = ok (some decoded) := by
  cbv

noncomputable def projectWire : Result (Option subflow.Coordinates) := do
  let parsed ← decodeFixed wire
  match parsed with
  | some header => do
    let coordinates ← subflow.project frame header
    ok (some coordinates)
  | none => ok none

/-- Both wire sequence fields wrapped. The translated TCP header parser
and projection give the expected offsets, scaled window and urgent position. -/
theorem wrapped_ack_urgent :
    projectWire ⦃ out => ∃ c, out = some c ∧ c.seq.val = 17 ∧
      c.sub_ack.val = 36 ∧ c.window.val = 1048576 ∧ c.urgent.map (·.val) = some 81 ⦄ := by
  simp only [projectWire, decode_wire, bind_ok]
  step with project_spec frame decoded sub segment [] same_frame same_header
    as ⟨out, hSeq, hAck, hWindow, hUrgent⟩
  refine ⟨out, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hSeq]; decide +kernel
  · rw [hAck]; decide +kernel
  · rw [hWindow]; decide +kernel
  · rw [hUrgent]; decide +kernel

private def counters : subflow.Counters :=
  ⟨4294967280#u64, 4294967316#u64, 8589934665#u64, 1048576#u64⟩

private def after : TcpSpec.Tcb :=
  { sub.tcb with sndUna := 4294967316, rcvNext := 4294967369, sndWindow := 1048576 }

/-- The same receive frame remains valid after the wrap. The report carries
TCP's post-event counters, independent of the wire advertisement. -/
theorem progress_after_wrap :
    subflow.progress frame.irs counters ⦃ out =>
      out.acknowledged.val = 36 ∧ out.receive_next.val = 81 ∧ out.send_window.val = 1048576 ⦄ := by
  have matched : CountersMatch frame.irs counters sub after :=
    ⟨⟨4294967296, rfl, rfl⟩, ⟨0, rfl, rfl⟩, rfl⟩
  step with progress_spec frame.irs counters sub after matched as ⟨out, h⟩
  have actual : progressOf sub after = ⟨36, 81, 1048576⟩ := by decide +kernel
  rw [actual] at h
  exact MptcpEngine.TcpProgress.mk.inj h

#print axioms wrapped_ack_urgent
#print axioms progress_after_wrap

end MptcpRustProofs.Subflow
