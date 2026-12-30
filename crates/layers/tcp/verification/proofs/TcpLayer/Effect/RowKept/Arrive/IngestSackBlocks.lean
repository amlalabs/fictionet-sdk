import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Effect.RowKept.Arrive.EpRoundCheck
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.Output.SkipSacked

/-! # `arrive::Conn::ingest_sack_blocks` keeps its row (`RowKept`)

A run of `arrive.Conn.ingest_sack_blocks` on the row `self` answers a row `r` with
`RowKept r self`, read through `ingest_sack_blocks_effect` (`Walk.lean`) and, for the scoreboard, block by block. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- The blocks of one segment are added to the table in place. -/
private theorem blocks_places {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {sndUna sndMax last una : U64} {sack inspect} {limit i : Usize}
    {before after : assemble.Runs E × Bool × Bool}
    (fold : Loop.LoopFold limit (TcpEffect.IngestSackStep eR eM sndUna sndMax sack inspect last una) i before after) :
    TcpEffect.runsPlaces eM after.1.rows = TcpEffect.runsPlaces eM before.1.rows := by
  induction fold with
  | done => rfl
  | step _ turn _ _ ih =>
    cases turn with
    | skip => exact ih
    | add_plain _ _ _ _ _ _ _ added => exact ih.trans («fictionet_layer_tcp.assemble.Runs.add» added)
    | add_inspect _ _ _ _ _ _ _ _ _ added => exact ih.trans («fictionet_layer_tcp.assemble.Runs.add» added)

theorem «fictionet_layer_tcp.arrive.Conn.ingest_sack_blocks»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : Std.U8}
    {inspect_new : Bool}
    {new_una : Std.U64}
    {x0 : Bool}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.ingest_sack_blocks coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self sack sack_len inspect_new new_una = ok (x0, r)) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  cases (_root_.TcpEffect.ingest_sack_blocks_effect _ _ _ _ _ _ _ _ _ _).mp h with
  | run prune fold skip refresh =>
    have table := blocks_places fold
    kept_facts
    kept_close

end TcpRowKept
