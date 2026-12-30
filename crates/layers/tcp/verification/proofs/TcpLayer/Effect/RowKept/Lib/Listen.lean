import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.RowKept.Lib.ListenWithMtu

/-! # `listen` keeps its row (`RowKept`)

A run of `listen` on the row `self` answers a row `r` with
`RowKept r self`, read through `listen_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.listen»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {key : Array Std.U8 32#usize}
    {mss : Option Std.U16}
    {window_scale : Option Std.U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg}
    {ends : conn.Ends}
    {now : Std.U64}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.listen coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
      coreconvertAsMutESliceRunInst self key mss window_scale sack_permitted seg ends now = ok (x0, r))
    (listening : self.incarnation.state = .Listen) (takes : seat.takes) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  exact «fictionet_layer_tcp.listen_with_mtu» (mtu := 0#u32) h listening takes

end TcpRowKept
