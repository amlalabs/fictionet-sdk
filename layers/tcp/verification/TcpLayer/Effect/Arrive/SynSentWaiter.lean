import TcpLayer.Effect.Arrive.AckWaiter
import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Effect.Arrive.SynAcked
import TcpLayer.Effect.Arrive.OfferWindow
import TcpLayer.Effect.Alive.Heard

/-! Handshake segments keep the resolution waiter when they open a row,
cross a SYN, or reject an opening. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem heard_waiter {row next : conn.Conn B E} {now : U64}
    (run : alive.Conn.heard iR iM eR eM row now = ok next) : waiter next = waiter row := by
  cases (TcpLayerHeard.heard_effect iR iM eR eM row now next).mp run with
  | off => rfl
  | on _ arm =>
    have kept := arm_idle_waiter arm
    exact kept

theorem offer_window_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.offer_window iR iM eR eM row = ok next) : waiter next = waiter row := by
  cases (offer_window_effect iR iM eR eM row next).mp run
  rfl

theorem syn_acked_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.syn_acked iR iM eR eM row seg = ok next) : waiter next = waiter row := by
  cases (syn_acked_effect iR iM eR eM row seg next).mp run with
  | drained _ sample refresh _ retransmit idle | armed _ sample refresh _ _ retransmit idle =>
    have sampled := (TcpLayerArrive.sample_from_ack_storage_frame iR iM eR eM true _ _ _ _ sample).waiter
    have refreshed := refresh_cold_mask_waiter refresh
    have armed := (TcpLayerArrive.set_retransmit_storage_frame iR iM eR eM true _ _ _ retransmit).waiter
    have prior := armed.trans (refreshed.trans sampled)
    cases idle with
    | off => exact prior
    | on _ arm => exact (arm_idle_waiter arm).trans prior

private theorem syn_handshake_waiter {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8} {ack : Bool}
    (run : SynSentHandshake iR iM eR eM row mss scaling sack seg shift ack next) :
    waiter next = waiter row := by
  cases run with
  | @intro heardRow irs received agreed heard _ _ agree refresh =>
    have heardMark := heard_waiter heard
    have agreeMark := agree_waiter agree
    have refreshMark := refresh_cold_mask_waiter refresh
    have afterAgree : waiter (synSentAfterAgree heardRow agreed ack) = waiter agreed := by
      unfold synSentAfterAgree
      split <;> split <;> rfl
    exact refreshMark.trans (afterAgree.trans (agreeMark.trans heardMark))

theorem arrive_syn_sent_waiter_of_text
    (textKeeps : ∀ {row next : conn.Conn B E} {seg bytes},
      arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next → waiter next = waiter row)
    {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_syn_sent iR iM eR eM row mss scaling sack seg bytes shift =
      ok (reply, next)) : waiter next = waiter row := by
  cases (arrive_syn_sent_effect iR iM eR eM row mss scaling sack seg bytes shift _).mp run with
  | unacceptable_ack | unsent_echo | rst_ignored | no_syn | zero_mss_keep => rfl
  | rst_reset _ _ reset | zero_mss_reset _ _ _ _ reset _ =>
    have kept := reset_waiter reset
    exact kept
  | established _ _ _ _ _ handshake _ syn offer _ _ _ =>
    have first := syn_handshake_waiter handshake
    have second := syn_acked_waiter syn
    have third := offer_window_waiter offer
    exact third.trans (second.trans first)
  | established_text _ _ _ _ _ handshake _ syn offer _ text =>
    have first := syn_handshake_waiter handshake
    have second := syn_acked_waiter syn
    have third := offer_window_waiter offer
    exact (textKeeps text).trans (third.trans (second.trans first))
  | syn_received _ _ _ _ _ handshake refresh _ =>
    have first := syn_handshake_waiter handshake
    have second := refresh_cold_mask_waiter refresh
    exact second.trans first

#print axioms arrive_syn_sent_waiter_of_text

end TcpEffect
