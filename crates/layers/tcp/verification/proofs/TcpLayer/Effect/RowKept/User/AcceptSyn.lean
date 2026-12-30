import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.RowKept.User.AcceptSynWithMtu

/-! # `user::Conn::accept_syn` keeps its row (`RowKept`)

A run of `user.Conn.accept_syn` on the row `self` answers a row `r` with
`RowKept r self`, read through `accept_syn_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.user.Conn.accept_syn»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {mss : Option Std.U16}
    {window_scale : Option Std.U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg}
    {ends : conn.Ends}
    {now : Std.U64}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.accept_syn coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg ends now = ok r)
    (listening : self.incarnation.state = .Listen) (takes : seat.takes) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  exact «fictionet_layer_tcp.user.Conn.accept_syn_with_mtu» (mtu := 0#u32) h listening takes

end TcpRowKept
