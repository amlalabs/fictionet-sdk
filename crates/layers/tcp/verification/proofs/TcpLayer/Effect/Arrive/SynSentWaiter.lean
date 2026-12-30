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

private theorem heard_keeps {row next : conn.Conn B E} {now : U64}
    (run : alive.Conn.heard iR iM eR eM row now = ok next) : Keeps next row ∧ waiter next = waiter row := by
  cases (TcpLayerHeard.heard_effect iR iM eR eM row now next).mp run with
  | off => exact ⟨by keeps_row, rfl⟩
  | on _ arm =>
    rw [arm_idle_eq] at arm
    obtain rfl := Library.ok_inj arm
    exact ⟨by keeps_row, rfl⟩

theorem heard_waiter {row next : conn.Conn B E} {now : U64}
    (run : alive.Conn.heard iR iM eR eM row now = ok next) : Keeps next row :=
  (heard_keeps run).1

theorem offer_window_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.offer_window iR iM eR eM row = ok next) : Keeps next row := by
  cases (offer_window_effect iR iM eR eM row next).mp run with
  | offered _ _ _ _ _ wider => exact .of_same rfl rfl rfl id (fun _ => id) (received_widened wider)

theorem syn_acked_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.syn_acked iR iM eR eM row seg = ok next) : Keeps next row := by
  cases (syn_acked_effect iR iM eR eM row seg next).mp run with
  | drained _ sample refresh _ retransmit idle | armed _ sample refresh _ _ retransmit idle =>
    have sampled := Keeps.of_frame (TcpLayerArrive.sample_from_ack_storage_frame iR iM eR eM true _ _ _ _ _ sample)
    have refreshed := refresh_cold_mask_waiter refresh
    have armed := Keeps.of_frame (TcpLayerArrive.set_retransmit_storage_frame iR iM eR eM true _ _ _ retransmit)
    have prior := armed.trans (refreshed.trans sampled)
    cases idle with
    | off => exact prior
    | on _ arm => exact (arm_idle_waiter arm).trans prior

private theorem syn_handshake_waiter {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8} {ack : Bool}
    (run : SynSentHandshake iR iM eR eM row mss scaling sack seg shift ack next)
    (opening : row.incarnation.state = .SynSent) : Keeps next row ∧ waiter next = waiter row := by
  cases run with
  | @intro heardRow irs received agreed heard _ _ agree refresh =>
    obtain ⟨heardHeld, heardMark⟩ := heard_keeps heard
    have still := (TcpLayerArrive.heard_frame iR iM eR eM _ _ _ heard).2.1.trans opening
    have inputMark : Keeps (synSentAgreeInput heardRow irs received) heardRow := .of_opening rfl rfl rfl (.inl still)
    have agreeMark := agree_waiter agree still
    have refreshMark := refresh_cold_mask_waiter refresh
    have afterAgree : Keeps (synSentAfterAgree heardRow agreed ack) agreed ∧
        waiter (synSentAfterAgree heardRow agreed ack) = waiter agreed := by
      unfold synSentAfterAgree
      split <;> split <;> exact ⟨by keeps_row, rfl⟩
    have ecnMark : Keeps (synSentEcnInput (synSentAfterAgree heardRow agreed ack) seg.flags ack)
        (synSentAfterAgree heardRow agreed ack) :=
      .of_same rfl rfl rfl id (fun _ => id)
        (received_of_recv rfl (by dsimp only [synSentEcnInput]; split <;> split <;> rfl))
    have ecnSame : waiter (synSentEcnInput (synSentAfterAgree heardRow agreed ack) seg.flags ack) =
        waiter (synSentAfterAgree heardRow agreed ack) := rfl
    exact ⟨refreshMark.trans (ecnMark.trans (afterAgree.1.trans (agreeMark.trans (inputMark.trans heardHeld)))),
      (refresh_cold_mask_same_waiter refresh).trans (ecnSame.trans
        (afterAgree.2.trans ((agree_same_waiter agree).trans heardMark)))⟩

/-- What the row learns of the peer's SYN does not move it on. -/
theorem syn_handshake_state {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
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

private theorem reset_syn_sent_closed {row next : conn.Conn B E}
    (run : arrive.Conn.reset iR iM eR eM row = ok next) (opening : row.incarnation.state = .SynSent) :
    next.incarnation.state = .Closed := by
  cases (TcpLayerReset.reset_effect iR iM eR eM row next).mp run with
  | listen state _ _ _ => cases opening.symm.trans state
  | close _ _ closed _ _ _ refresh =>
    rw [close_row_eq] at closed
    obtain rfl := Library.ok_inj closed
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    rfl

theorem arrive_syn_sent_keeps_marker
    (textKeeps : ∀ {row next : conn.Conn B E} {seg bytes},
      arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next → Keeps next row)
    {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_syn_sent iR iM eR eM row mss scaling sack seg bytes shift =
      ok (reply, next)) (opening : row.incarnation.state = .SynSent) :
    Keeps next row ∧ (next.incarnation.state ≠ .Closed → next.incarnation.wait_v6 = row.incarnation.wait_v6) := by
  have moved {shaken input : conn.Conn B E} {ack : Bool}
      (handshake : SynSentHandshake iR iM eR eM row mss scaling sack seg shift ack shaken)
      (same : waiter input = waiter shaken) (opened : input.incarnation.state ≠ .Closed)
      (past : input.incarnation.state ≠ .Listen)
      (fin : input.incarnation.send.fin = shaken.incarnation.send.fin)
      (front : input.recv_buffer.start = shaken.recv_buffer.start)
      (numbered : numbering input = numbering shaken) :
      Keeps input row ∧ input.incarnation.wait_v6 = row.incarnation.wait_v6 := by
    obtain ⟨kept, marked⟩ := syn_handshake_waiter handshake opening
    have live : shaken.incarnation.state ≠ .Closed := by rw [syn_handshake_state handshake, opening]; nofun
    have beforeOpen : ¬ Synchronized shaken.incarnation.state := fun over =>
      over.2.2.1 ((syn_handshake_state handshake).trans opening)
    have change := Keeps.of_live same live opened past fin (fun over => (beforeOpen over).elim)
      (congrArg UScalar.val front).le (.of_quiet (congrArg (·.1) numbered) past fun _ => numbered)
    exact ⟨change.trans kept, congrArg (·.2.1) (same.trans marked)⟩
  have afterAck {shaken offered final : conn.Conn B E} {ack : U64}
      (handshake : SynSentHandshake iR iM eR eM row mss scaling sack seg shift true shaken)
      (kept : Keeps offered (synSentSynAckedInput shaken seg ack)) (tail : Keeps final offered) :
      Keeps final row ∧ (final.incarnation.state ≠ .Closed → final.incarnation.wait_v6 = row.incarnation.wait_v6) := by
    obtain ⟨early, mark⟩ := moved (input := synSentSynAckedInput shaken seg ack) handshake rfl nofun nofun rfl rfl rfl
    have late := tail.trans kept
    exact ⟨late.trans early, fun live => (late.active_waits ⟨nofun, nofun, nofun, nofun⟩ live).trans mark⟩
  cases (arrive_syn_sent_effect iR iM eR eM row mss scaling sack seg bytes shift _).mp run with
  | unacceptable_ack | unsent_echo | rst_ignored | no_syn | zero_mss_keep => exact ⟨by keeps_row, fun _ => rfl⟩
  | rst_reset _ _ reset | zero_mss_reset _ _ _ _ reset _ =>
    have kept := reset_waiter reset
    have closed := reset_syn_sent_closed reset opening
    exact ⟨kept, fun live => (live closed).elim⟩
  | established _ _ _ _ _ handshake _ syn offer _ _ _ =>
    have kept := (offer_window_waiter offer).trans (HolderKept.trans (by keeps_row) (syn_acked_waiter syn))
    exact afterAck handshake kept (.refl _)
  | established_text _ _ _ _ _ handshake _ syn offer _ text =>
    have kept := (offer_window_waiter offer).trans (HolderKept.trans (by keeps_row) (syn_acked_waiter syn))
    exact afterAck handshake kept (textKeeps text)
  | @syn_received _ shaken _ edge _ _ _ _ _ _ handshake _ refresh _ =>
    obtain ⟨early, mark⟩ := moved (input := synSentSynReceivedInput shaken seg.window edge) handshake rfl nofun nofun rfl rfl rfl
    have later := refresh_cold_mask_waiter refresh
    have waited := congrArg (·.2.1) (refresh_cold_mask_same_waiter refresh)
    exact ⟨later.trans early, fun _ => waited.trans mark⟩

theorem arrive_syn_sent_waiter_of_text
    (textKeeps : ∀ {row next : conn.Conn B E} {seg bytes},
      arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok next → Keeps next row)
    {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {reply : arrive.Reply}
    (run : arrive.Conn.arrive_syn_sent iR iM eR eM row mss scaling sack seg bytes shift =
      ok (reply, next)) (opening : row.incarnation.state = .SynSent) : Keeps next row :=
  (arrive_syn_sent_keeps_marker textKeeps run opening).1

#print axioms arrive_syn_sent_waiter_of_text

end TcpEffect
