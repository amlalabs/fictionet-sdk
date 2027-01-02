import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Arrive.SynSentWaiter
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Effect.RowKept.Alive.Heard
import TcpLayer.Effect.RowKept.Arrive.Agree
import TcpLayer.Effect.RowKept.Arrive.ArriveText
import TcpLayer.Effect.RowKept.Arrive.OfferSynWindow
import TcpLayer.Effect.RowKept.Arrive.Reset
import TcpLayer.Effect.RowKept.Arrive.SynAcked
import TcpLayer.Effect.RowKept.Conn.RefreshColdMask

/-! # `arrive::Conn::arrive_syn_sent` keeps its row (`RowKept`)

A run of `arrive.Conn.arrive_syn_sent` on the row `self` answers a row `r` with
`RowKept r self`, read through `arrive_syn_sent_effect` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

/-- ECN is agreed only where the row uses it. -/
theorem «TcpEffect.synSentEcnInput» {B E : Type} {row : conn.Conn B E} {flags : U8} {ack : Bool} :
    PlainKept (TcpEffect.synSentEcnInput row flags ack) row := fun plain =>
  ⟨plain.offers, plain.enabled, by simp [TcpEffect.synSentEcnInput, plain.enabled, plain.agreed],
    plain.lives, plain.listener, plain.reset⟩

theorem «fictionet_layer_tcp.arrive.Conn.arrive_syn_sent»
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
    {bytes : Slice Std.U8}
    {shift : Std.U8}
    {x0 : arrive.Reply}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.arrive_syn_sent coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg bytes shift = ok (x0, r))
    (dialling : self.incarnation.state = .SynSent) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  have opens {ack row} (run : _root_.TcpEffect.SynSentHandshake coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
      coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self mss window_scale sack_permitted seg shift ack row) :
      Opening row := .inl ((_root_.TcpEffect.syn_handshake_state run).trans dialling)
  rw [_root_.TcpEffect.arrive_syn_sent_effect] at h
  cases h <;> (try have := opens (by assumption)) <;> kept_rels <;> kept_auto

end TcpRowKept
