import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Conn.SetEcn
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `conn::Conn::set_ecn` keeps its row (`RowKept`) where it does not offer ECN

Read through `conn.Conn.set_ecn_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.conn.Conn.set_ecn»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.set_ecn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self false = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  kept_read _root_.fictionet_layer_tcp.conn.Conn.set_ecn_effect

/-- It keeps the send buffer's storage and the scoreboard's places. -/
theorem set_ecn_sizes {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self r : conn.Conn B E} {on : Bool} (h : conn.Conn.set_ecn iR iM eR eM self on = ok r) :
    r.send_buffer.storage = self.send_buffer.storage ∧
      TcpEffect.runsPlaces eM r.sacked.rows = TcpEffect.runsPlaces eM self.sacked.rows := by
  constructor <;> kept_read _root_.fictionet_layer_tcp.conn.Conn.set_ecn_effect

end TcpRowKept
