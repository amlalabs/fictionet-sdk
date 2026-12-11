import TcpLayer.Effect.SendStore.Walk
import FictionetLayerTcp.Groups.output_shift_for_loop
import TcpLayer.Effect.SendStore.Arrive.Agree
import TcpLayer.Effect.SendStore.Arrive.OfferSynWindow
import TcpLayer.Effect.SendStore.Conn.RefreshColdMask
import TcpLayer.Effect.SendStore.User.StartSending

/-! # `user::Conn::accept_syn_with_mtu` keeps the send buffer's storage

A run of `user.Conn.accept_syn_with_mtu` on the row `self` answers a row whose send buffer has the
storage of `self`'s (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpSendStore

theorem «fictionet_layer_tcp.user.Conn.accept_syn_with_mtu»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E}
    {mss : Option Std.U16}
    {window_scale : Option Std.U8}
    {sack_permitted : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg}
    {ends : conn.Ends}
    {now : Std.U64}
    {mtu : Std.U32}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.accept_syn_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg ends now mtu = ok r) :
    r.send_buffer.storage = self.send_buffer.storage := by
  unfold _root_.fictionet_layer_tcp.user.Conn.accept_syn_with_mtu at h
  store_walk

end TcpSendStore
