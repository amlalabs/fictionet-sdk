import TcpLayer.Effect.Arrive.FrameKeeps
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
    (run : alive.Conn.heard iR iM eR eM row now = ok next) : Keeps next row := by
  cases (TcpLayerHeard.heard_effect iR iM eR eM row now next).mp run with
  | off => keeps_row
  | on _ arm =>
    have kept := arm_idle_waiter arm
    exact kept

theorem offer_window_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.offer_window iR iM eR eM row = ok next) : Keeps next row := by
  cases (offer_window_effect iR iM eR eM row next).mp run with
  | offered _ _ _ _ _ wider => exact .of_same rfl rfl rfl id (fun _ => id) (received_widened wider)

theorem syn_acked_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.syn_acked iR iM eR eM row seg = ok next) : Keeps next row := by
  cases (syn_acked_effect iR iM eR eM row seg next).mp run with
  | drained _ sample refresh _ retransmit idle | armed _ sample refresh _ _ retransmit idle =>
    have sampled := Keeps.of_frame (TcpLayerArrive.sample_from_ack_storage_frame iR iM eR eM true _ _ _ _ sample)
    have refreshed := refresh_cold_mask_waiter refresh
    have armed := Keeps.of_frame (TcpLayerArrive.set_retransmit_storage_frame iR iM eR eM true _ _ _ retransmit)
    have prior := armed.trans (refreshed.trans sampled)
    cases idle with
    | off => exact prior
    | on _ arm => exact (arm_idle_waiter arm).trans prior

private theorem syn_handshake_waiter {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8} {ack : Bool}
    (run : SynSentHandshake iR iM eR eM row mss scaling sack seg shift ack next)
    (opening : row.incarnation.state = .SynSent) : Keeps next row := by
  cases run with
  | @intro heardRow irs received agreed heard _ _ agree refresh =>
    have heardMark := heard_waiter heard
    have still := (TcpLayerArrive.heard_frame iR iM eR eM _ _ _ heard).2.1.trans opening
    have inputMark : Keeps (synSentAgreeInput heardRow irs received) heardRow := .of_opening rfl rfl rfl (.inl still)
    have agreeMark := agree_waiter agree still
    have refreshMark := refresh_cold_mask_waiter refresh
    have afterAgree : Keeps (synSentAfterAgree heardRow agreed ack) agreed := by
      unfold synSentAfterAgree
      split <;> split <;> keeps_row
    have ecnMark : Keeps (synSentEcnInput (synSentAfterAgree heardRow agreed ack) seg.flags ack)
        (synSentAfterAgree heardRow agreed ack) :=
      .of_same rfl rfl rfl id (fun _ => id)
        (received_of_recv rfl (by dsimp only [synSentEcnInput]; split <;> split <;> rfl))
    exact refreshMark.trans (ecnMark.trans (afterAgree.trans (agreeMark.trans (inputMark.trans heardMark))))

private theorem syn_handshake_state {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8} {ack : Bool}
    (run : SynSentHandshake iR iM eR eM row mss scaling sack seg shift ack next) :
    next.incarnation.state = row.incarnation.state := by
  have masked {before after : conn.Conn B E}
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM before = ok after) :
      after.incarnation.state = before.incarnation.state := by
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM before
    rw [← Library.ok_inj (shaped.symm.trans refresh)]
  have agreeState {before after : conn.Conn B E} {stamps : Option (U32 × U32)}
      (agree : arrive.Conn.agree iR iM eR eM before mss scaling stamps sack shift = ok after) :
      after.incarnation.state = before.incarnation.state := by
    match agree_to_run iR iM eR eM agree with
    | .agreed (refresh_ok := refresh) .. =>
      have kept := masked refresh
      exact kept
  cases run with
  | @intro heardRow irs received agreed heard _ _ agree refresh =>
    have afterAgree : (synSentAfterAgree heardRow agreed ack).incarnation.state =
        agreed.incarnation.state := by
      unfold synSentAfterAgree
      split <;> split <;> rfl
    exact (masked refresh).trans (afterAgree.trans ((agreeState agree).trans
      (TcpLayerArrive.heard_frame iR iM eR eM _ _ _ heard).2.1))

theorem arrive_syn_sent_waiter_of_text
    (textKeeps : ∀ {row next : conn.Conn B E} {seg bytes},
      arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next → Keeps next row)
    {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_syn_sent iR iM eR eM row mss scaling sack seg bytes shift =
      ok (reply, next)) (opening : row.incarnation.state = .SynSent) : Keeps next row := by
  have moved {shaken input : conn.Conn B E} {ack : Bool}
      (handshake : SynSentHandshake iR iM eR eM row mss scaling sack seg shift ack shaken)
      (waiter : waiter input = waiter shaken) (opened : input.incarnation.state ≠ .Closed)
      (past : input.incarnation.state ≠ .Listen)
      (fin : input.incarnation.send.fin = shaken.incarnation.send.fin)
      (front : input.recv_buffer.start = shaken.recv_buffer.start) : Keeps input row :=
    (Keeps.of_live waiter (by rw [syn_handshake_state handshake, opening]; nofun) opened past fin (fun over =>
      (over.2.2.1 ((syn_handshake_state handshake).trans opening)).elim) (congrArg UScalar.val front).le).trans
      (syn_handshake_waiter handshake opening)
  cases (arrive_syn_sent_effect iR iM eR eM row mss scaling sack seg bytes shift _).mp run with
  | unacceptable_ack | unsent_echo | rst_ignored | no_syn | zero_mss_keep => keeps_row
  | rst_reset _ _ reset | zero_mss_reset _ _ _ _ reset _ =>
    have kept := reset_waiter reset
    exact kept
  | established _ _ _ _ _ handshake _ syn wait offer _ _ _ =>
    have first := fun {input} => moved (input := input) handshake
    have second := syn_acked_waiter syn
    have third := offer_window_waiter offer
    have settled := start_wait_waiter wait
    exact third.trans (HolderKept.trans (by keeps_row) (settled.trans (second.trans (first rfl nofun nofun rfl rfl))))
  | established_text _ _ _ _ _ handshake _ syn wait offer _ text =>
    have first := fun {input} => moved (input := input) handshake
    have second := syn_acked_waiter syn
    have third := offer_window_waiter offer
    have settled := start_wait_waiter wait
    exact (textKeeps text).trans (third.trans (HolderKept.trans (by keeps_row) (settled.trans (second.trans (first rfl nofun nofun rfl rfl)))))
  | syn_received _ _ _ _ _ handshake refresh _ =>
    have first := fun {input} => moved (input := input) handshake
    have second := refresh_cold_mask_waiter refresh
    exact second.trans (first rfl nofun nofun rfl rfl)

#print axioms arrive_syn_sent_waiter_of_text

end TcpEffect
