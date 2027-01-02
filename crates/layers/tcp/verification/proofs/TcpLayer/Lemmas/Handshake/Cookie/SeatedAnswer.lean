import TcpLayer.Effect.Arrive.OpenReply
import TcpLayer.Effect.User.SynAckUnsent
import TcpLayer.Lemmas.Handshake.Cookie.Path.RowWith
import TcpLayer.Lemmas.Handshake.Cookie.Path2.Flags
import TcpLayer.Lemmas.Handshake.Cookie.SeatedRow
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.TextSeg

/-! # The ACK that confirms a cookie gets no reply

The number of our SYN is the one before SEG.ACK, and the retransmission timer runs from this call on, so the row takes the ACK
as an acknowledgment past SND.UNA. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieSeated

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {listener accepted seatedRow next : conn.Conn B E} {seg : arrive.Seg} {ends : conn.Ends} {now free sent : U64} {peerMss : U16}
  {peerIsn mtu : U32}

/-- The SYN,ACK is timed from `now` on, so no timer is due. -/
private theorem seated_wakes_later (lawful : PoolProofs.Lawful iR iM) (listens : listener.incarnation.state = .Listen)
    (timed : listener.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (accept : user.Conn.accept_syn_with_mtu iR iM eR eM listener (some peerMss) none .No (TcpEffect.rebuiltSynSeg seg peerIsn)
      ends now mtu = ok accepted)
    (seat : user.Conn.seat_iss iR iM eR eM (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub seg.ack 1#u32) = ok seatedRow) (end_ : seatedRow.incarnation.send.iss + 1#u64 = ok sent) :
    ¬ ((TcpEffect.cookieSynAckSent seatedRow sent now).incarnation.timers.wake ≤ now ∧
      (TcpEffect.cookieSynAckSent seatedRow sent now).incarnation.timers.wake < seq.FAR) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, persist, waits,
      ack, -⟩ :=
    seated_row iR iM eR eM lawful listens accept seat end_
  obtain ⟨-, -, -, slow, -, -, -, -, -, -, -, -, -, -, idle, -⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_listen_spec iR iM eR eM lawful _ _ _ _ _ _ _ _ _ listens accept
  obtain ⟨idle, rto⟩ : seatedRow.incarnation.timers.idle = seq.FAR ∧ 1000 ≤ seatedRow.incarnation.rtt.rto.val := by
    cases (TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp seat <;> exact ⟨idle, slow timed⟩
  have far := seq.FAR_val
  rintro ⟨due, early⟩
  have due : (TcpEffect.wakeOf _).val ≤ now.val := due
  have early : (TcpEffect.wakeOf _).val < seq.FAR.val := early
  simp only [TcpEffect.cookieSynAckSent] at persist waits ack
  simp only [TcpEffect.wakeOf_val, persist, waits, ack, idle, core.num.U64.saturating_add_val_eq, TcpEffect.rtoMs_val] at due early
  scalar_tac

/-- **The row that takes the connection of a cookie gives the ACK of its SYN no reply.** -/
theorem seated_no_reply (lawful : PoolProofs.Lawful iR iM) (listens : listener.incarnation.state = .Listen)
    (timed : listener.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (accept : user.Conn.accept_syn_with_mtu iR iM eR eM listener (some peerMss) none .No (TcpEffect.rebuiltSynSeg seg peerIsn)
      ends now mtu = ok accepted)
    (seat : user.Conn.seat_iss iR iM eR eM (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub seg.ack 1#u32) = ok seatedRow) (end_ : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (bits : TcpEffect.confirmBits seg.flags = arrive.ACK)
    {key micros decoded bytes network src dst ce offers mtu' reply}
    (run : arrive_row_with_mtu iR iM eR eM (TcpEffect.cookieSynAckSent seatedRow sent now) key micros decoded seg bytes network src
      dst ce offers now mtu' = ok (reply, next)) : reply = .None := by
  have later := seated_wakes_later lawful listens timed accept seat end_
  obtain ⟨state, -, -, -, -, clock, -, -, -, -, iss, una, after, max, -⟩ := seated_row iR iM eR eM lawful listens accept seat end_
  rw [TcpLayerCookieSeatedAck.seated_arrive_row_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state clock later] at run
  obtain ⟨_, run, -⟩ := TcpEffect.thenWaits_inv run
  refine TcpEffect.arrive_open_with_no_reply state ?_ ?_ (fun ack lifted => ?_) run
  · have sent : (TcpEffect.cookieSynAckSent seatedRow sent now).incarnation.send.max ≠
        (TcpEffect.cookieSynAckSent seatedRow sent now).incarnation.send.iss := fun same => by
      rw [← max, same] at after
      omega
    simp only [TcpEffect.syn_ack_unsent_eq, TcpEffect.synAckUnsent, state, sent, decide_false, Bool.false_and]
  · rw [TcpLayerHas.has_eq, bne_iff_ne.mpr fun none_ => TcpLayerCookieListenSplit.confirmBits_ne_of_no_ack none_ bits]
  · have cycle := seq.CYCLE_val
    have position := TcpLayerOldSyn.lift_seq_ok (by rw [una, iss, cycle]; omega) lifted
    rw [una, iss, cycle] at position ⊢
    have short := seg.ack.hBounds
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at position
    split at position <;> scalar_tac

end TcpLayerCookieSeated
