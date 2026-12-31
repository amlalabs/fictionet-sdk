import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.RowKept.Arrive.Agree
import TcpLayer.Effect.RowKept.Arrive.OfferSynWindow
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask
import TcpLayer.Effect.RowKept.User.StartSending

/-! # `user::Conn::accept_syn_with_mtu` keeps its row (`RowKept`)

A run of `user.Conn.accept_syn_with_mtu` on the row `self` answers a row `r` with
`RowKept r self`, read through `accept_syn_with_mtu_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- ECN is agreed only where the row uses it. -/
theorem «TcpEffect.synReceivedRow» {B E : Type} {row : conn.Conn B E} {ece cwr : Bool} {window : U64} :
    PlainKept (TcpEffect.synReceivedRow row (TcpEffect.synAgreed row ece cwr) window) row := fun plain =>
  ⟨plain.offers, plain.enabled, by
    simp [TcpEffect.synReceivedRow, TcpEffect.synAgreed, TcpEffect.synEcnEnabled, plain.enabled, plain.agreed],
    plain.lives, plain.listener, plain.reset⟩

theorem «fictionet_layer_tcp.user.Conn.accept_syn_with_mtu»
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
    {mtu : Std.U32}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.user.Conn.accept_syn_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg ends now mtu = ok r)
    (listening : self.incarnation.state = .Listen) (takes : seat.takes) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  refine ⟨by kept_read _root_.TcpEffect.accept_syn_with_mtu_effect, ?_,
    by kept_read _root_.TcpEffect.accept_syn_with_mtu_effect, by kept_read _root_.TcpEffect.accept_syn_with_mtu_effect, ?_⟩
  cases (_root_.TcpEffect.accept_syn_with_mtu_effect _ _ _ _ _ _ _ _ _ _ _ _ _).mp h with
  | accepted _ _ _ _ starts _ _ _ _ agree _ _ refresh offer =>
    exact fun marked => (start_sending_unmarked starts ((«fictionet_layer_tcp.arrive.Conn.agree» (seat := seat) agree).mark
      ((«fictionet_layer_tcp.conn.Conn.refresh_cold_mask» (seat := seat) refresh).mark
        ((«fictionet_layer_tcp.arrive.Conn.offer_syn_window» (seat := seat) offer).mark marked).1).1).1).elim
  obtain ⟨-, state, -, opened, due⟩ := _root_.TcpEffect.accept_syn_with_mtu_named h
  exact .due due (.inl takes) (fun passive active => nomatch active.symm.trans (opened.trans (passive listening))) fun _ now =>
    nomatch state.symm.trans now

end TcpRowKept
