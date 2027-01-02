import TcpLayer.Effect.Arrive.AckTimerStep
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Effect.Arrive.OfferSynWindow
import TcpLayer.Effect.Arrive.SynAcked
import TcpLayer.Effect.Arrive.TextTimerStep

/-! # `TimerStep` through the receipt of a segment in SYN-SENT -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerArrive

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The acknowledgment of our SYN stops the timer, or starts it again for the octets that went with the SYN. -/
private theorem syn_acked_timer {row next : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.syn_acked iR iM eR eM row seg = ok next) :
    TimerRuns next row ∧ next.retrans.una_since = row.now ∧ next.timers.persist = row.timers.persist ∧ next.retrans.probe_ms = row.retrans.probe_ms ∧
      next.retrans.probe_owed = row.retrans.probe_owed := by
  have armed {sampled refreshed set out : conn.Conn B E} {t : fictionet_core.rtt.Tcp}
      (sample : arrive.Conn.sample_from_ack iR iM eR eM { row with incarnation.rtt := t } seg.stamps row.send.iss row.send.una =
        ok sampled)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (synAckedPreRefresh sampled) = ok refreshed)
      (idle : SynAckedIdle iR iM eR eM set out)
      (same : set.state = refreshed.state ∧ set.now = refreshed.now ∧ set.send = refreshed.send ∧ set.send_cold = refreshed.send_cold ∧
        set.retrans.first_handoff = refreshed.retrans.first_handoff ∧
        set.retrans.una_since = refreshed.retrans.una_since ∧ set.retrans.probe_ms = refreshed.retrans.probe_ms ∧
        set.retrans.probe_owed = refreshed.retrans.probe_owed ∧ set.timers.persist = refreshed.timers.persist ∧
        set.send_buffer.len = refreshed.send_buffer.len)
      (later : (rtoFromNow set).val ≤ set.timers.retransmit.val) :
      TimerRuns out row ∧ out.retrans.una_since = row.now ∧ out.timers.persist = row.timers.persist ∧
        out.retrans.probe_ms = row.retrans.probe_ms ∧ out.retrans.probe_owed = row.retrans.probe_owed := by
    have frame := sample_from_ack_storage_frame iR iM eR eM true _ _ _ _ _ sample
    have storage := frame.receiveStorage
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM (synAckedPreRefresh sampled)
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    obtain ⟨state, now, send, cold, handoff, since, probe, owed, persist, len⟩ := same
    have clock : set.now = row.now := now.trans (congrArg (·.2.2.2.1.2.2.2.2.1) storage)
    have una : set.send.una = row.send.una := congrArg conn.Sending.una (send.trans frame.send)
    have since : set.retrans.una_since = row.now := since.trans (congrArg (·.2.2.2.1.2.2.2.2.1) storage)
    have persist : set.timers.persist = row.timers.persist := persist.trans frame.persist
    have probes : set.retrans.probe_ms = row.retrans.probe_ms ∧ set.retrans.probe_owed = row.retrans.probe_owed :=
      ⟨probe.trans (congrArg (·.2.2.2.2.2.2.2.2.2.1) storage), owed.trans (congrArg (·.2.2.2.2.2.2.2.2.2.2.1) storage)⟩
    have kept : TimerRuns set row :=
      ⟨clock,
        (congrArg conn.SendCold.ts_bytes_at cold).trans (congrArg (·.2.2.2.1.2.2.2.1) storage),
        (congrArg conn.Sending.max send).trans (congrArg conn.Sending.max frame.send),
        (congrArg conn.Sending.iss send).trans (congrArg conn.Sending.iss frame.send),
        (congrArg UScalar.val una).ge,
        (handoff.trans (congrArg (·.2.2.2.1.1) storage)).symm.trans, fun _ => .inl later, .inr since,
        fun settled => settled_iff.mpr (clock ▸ (settled_iff.mp settled).of_frame persist
          (send.trans frame.send) (len.trans (congrArg (·.len) frame.sendBuffer))),
        fun _ _ opens => ⟨(state.trans frame.state).symm.trans opens, .inl persist⟩⟩
    cases idle with
    | off => exact ⟨kept, since, persist, probes⟩
    | on _ arm =>
      have armed := (arm_idle_timer arm).toRuns
      rw [arm_idle_eq] at arm
      obtain rfl := Library.ok_inj arm
      exact ⟨armed.trans kept, since, persist, probes⟩
  cases (syn_acked_effect iR iM eR eM row seg next).mp run with
  | drained _ sample refresh _ set idle =>
    rw [conn.Conn.set_retransmit_eq] at set
    obtain rfl := Library.ok_inj set
    exact armed sample refresh idle ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (TcpLayerTopInv.le_far _)
  | armed _ sample refresh _ rto set idle =>
    rw [conn.Conn.set_retransmit_eq] at set
    rw [rto_ms_eq] at rto
    obtain rfl := Library.ok_inj set
    obtain rfl := Library.ok_inj rto
    exact armed sample refresh idle ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (Nat.le_refl _)

private theorem syn_handshake_timer {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8} {ack : Bool}
    (run : SynSentHandshake iR iM eR eM row mss scaling sack seg shift ack next) :
    TimerRuns next row ∧ next.send = row.send ∧ next.send_cold.rxt = row.send_cold.rxt ∧
      next.timers.persist = row.timers.persist ∧ next.retrans = row.retrans := by
  cases run with
  | @intro heardRow irs received agreed heard _ _ agree refresh =>
    have send := (heard_frame iR iM eR eM _ _ _ heard).2.2.1
    have quiet : heardRow.send_cold.rxt = row.send_cold.rxt ∧ heardRow.timers.persist = row.timers.persist ∧
        heardRow.retrans = row.retrans := by
      cases (TcpLayerHeard.heard_effect iR iM eR eM _ _ _).mp heard with
      | on _ arm =>
        rw [arm_idle_eq] at arm
        obtain rfl := Library.ok_inj arm
        exact ⟨rfl, rfl, rfl⟩
      | off => exact ⟨rfl, rfl, rfl⟩
    have agreeKept : TimerRuns agreed heardRow ∧ agreed.send = heardRow.send ∧
        agreed.send_cold.rxt = heardRow.send_cold.rxt ∧ agreed.timers.persist = heardRow.timers.persist ∧
        agreed.retrans = heardRow.retrans := by
      match agree_to_run iR iM eR eM agree with
      | .agreed (refresh_ok := refresh) .. =>
        obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
        obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
        exact ⟨by timer_runs, rfl, rfl, rfl, rfl⟩
    have afterAgree : TimerRuns (synSentAfterAgree heardRow agreed ack) agreed ∧
        (synSentAfterAgree heardRow agreed ack).send = agreed.send ∧
        (synSentAfterAgree heardRow agreed ack).send_cold.rxt = agreed.send_cold.rxt ∧
        (synSentAfterAgree heardRow agreed ack).timers.persist = agreed.timers.persist ∧
        (synSentAfterAgree heardRow agreed ack).retrans = agreed.retrans := by
      unfold synSentAfterAgree
      (repeat' split) <;> exact ⟨by timer_runs, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    exact ⟨.trans (by timer_runs) (afterAgree.1.trans (agreeKept.1.trans ((heard_timer heard).toRuns.trans
        (by timer_runs)))),
      afterAgree.2.1.trans (agreeKept.2.1.trans send), afterAgree.2.2.1.trans (agreeKept.2.2.1.trans quiet.1),
      afterAgree.2.2.2.1.trans (agreeKept.2.2.2.1.trans quiet.2.1), afterAgree.2.2.2.2.trans (agreeKept.2.2.2.2.trans quiet.2.2)⟩

/-- In SYN-SENT our SYN is not acknowledged (`unacked`): a SYN that crosses it takes SND.NXT back to it. -/
theorem arrive_syn_sent_timer {row next : conn.Conn B E} {mss : Option U16} {scaling : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8} {shift : U8}
    {reply : arrive.Reply}
    (run : arrive.Conn.arrive_syn_sent iR iM eR eM row mss scaling sack seg bytes shift = ok (reply, next))
    (opens : row.state = .SynSent)
    (unacked : row.send.una = row.send.iss) (sent : row.send.una.val ≤ row.send.next.val)
    (most : row.send.next.val ≤ row.send.max.val) : TimerStep next row := by
  have idle : row.send.max = row.send.una → row.send.next = row.send.una := fun none_ =>
    UScalar.eq_of_val_eq (Nat.le_antisymm (none_ ▸ most) sent)
  have opened {shaken acked offered : conn.Conn B E} {ack : U64}
      (status : SynSentAckStatus row seg.flags seg.ack seg.stamps true)
      (handshake : SynSentHandshake iR iM eR eM row mss scaling sack seg shift true shaken)
      (lift : seq.lift_seq shaken.incarnation.send.una seg.ack = ok ack)
      (syn : arrive.Conn.syn_acked iR iM eR eM (synSentSynAckedInput shaken seg ack) seg = ok acked)
      (offer : arrive.Conn.offer_syn_window iR iM eR eM
        { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true } = ok offered) :
      TimerStep offered row := by
    obtain ⟨kept, send, -, persist, retrans⟩ := syn_handshake_timer handshake
    have una := congrArg conn.Sending.una send
    obtain ⟨_, no⟩ | ⟨_, _, lifted, _, inside, _, new⟩ := synSentAckStatus_cases status
    · cases no
    rw [una] at lift
    obtain rfl := Library.ok_inj (lift.symm.trans lifted)
    have above : row.send.una.val < ack.val := of_decide_eq_true new.symm
    have moved : TimerRuns (synSentSynAckedInput shaken seg ack) shaken := by
      refine ⟨rfl, rfl, rfl, rfl, (congrArg UScalar.val una).le.trans above.le, id, fun _ => .inr ⟨rfl, rfl⟩, .inl rfl,
        fun settled finite => .inr ((settled finite).resolve_left fun rest => above.not_ge ?_), fun _ _ => nofun⟩
      have rest : row.send.max = row.send.una := kept.max.symm.trans (rest.1.trans una)
      rw [← rest]
      exact inside
    cases (offer_syn_window_effect iR iM eR eM _ _).mp offer
    obtain ⟨rest, since, still, probe, owed⟩ := syn_acked_timer syn
    have past : ack.val ≤ acked.send.una.val := rest.una
    have now := moved.now.trans kept.now
    exact .of_moved ((show TimerRuns _ acked by timer_runs).trans (rest.trans (moved.trans kept))) (above.trans_le past)
      (since.trans now) fun _ _ _ _ off => ⟨since.trans now, probe.trans (congrArg (·.probe_ms) retrans),
        owed.trans (congrArg (·.probe_owed) retrans), .inl (still.trans (persist.trans (off unacked opens)))⟩
  cases (arrive_syn_sent_effect iR iM eR eM row mss scaling sack seg bytes shift _).mp run with
  | unacceptable_ack | unsent_echo | rst_ignored | no_syn | zero_mss_keep =>
    exact TimerView.Kept.toStep (show TimerKept _ row by timer_row)
  | rst_reset _ _ reset | zero_mss_reset _ _ _ _ reset _ =>
    exact ((reset_timer reset).trans (owes_timer row true)).toStep
  | established status _ _ _ _ handshake lift syn offer _ _ _ =>
    exact opened status handshake lift syn offer
  | established_text status _ _ _ _ handshake lift syn offer _ text =>
    exact (arrive_text_timer text).step (opened status handshake lift syn offer)
  | syn_received _ _ _ _ _ handshake _ refresh _ =>
    obtain ⟨kept, send, rxt, -⟩ := syn_handshake_timer handshake
    have una := congrArg conn.Sending.una send
    have iss := congrArg conn.Sending.iss send
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    have back := una.trans (unacked.trans iss.symm)
    refine .of_syn ?_ unacked una fun old => ⟨back.symm, ?_,
      (congrArg UScalar.val rxt).trans_le (old.2.2.1.trans_eq (congrArg UScalar.val una).symm), fun past => absurd back past⟩
    · refine TimerRuns.trans ?_ kept
      refine ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, id, fun _ => .inr ⟨rfl, rfl⟩, .inl rfl, fun settled finite =>
        (settled finite).imp_left fun rest => ⟨rest.1, ?_⟩, fun _ _ => nofun⟩
      have rest_ : row.send.max = row.send.una := kept.max.symm.trans (rest.1.trans una)
      have cursor := (congrArg conn.Sending.next send).trans ((idle rest_).trans (unacked.trans iss.symm))
      have waits := rest.2
      dsimp only [timerView, waitsWith, finUnsent, unsentOf, synSentSynReceivedOutput, synSentSynReceivedInput] at waits ⊢
      rw [show _ = _ from cursor] at waits
      exact waits
    exact (congrArg UScalar.val una).trans_lt (old.2.1.trans_eq (congrArg UScalar.val kept.max).symm)

end TcpEffect
