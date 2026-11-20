import TcpEngineRefines.Timers.Poll
import TcpEngineRefines.Timers.SetDeadline
import TcpEngineRefines.Timers.Later

/-! # Keep-alives and an idle poll (RFC 9293 section 3.8.4)

The KEEP arm follows the persist and override timers. A probe uses
SND.NXT minus one modulo the wire sequence space, even at SND.NXT zero.
The engine's choice sends no keep-alive octet.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- Subtracting one in the engine's word and then taking the wire number
is subtraction in the wire sequence space, including at zero. -/
theorem wire_previous (x : U64) (p : Int) (h : spos x p) :
    ∃ w, control.wire (core.num.U64.wrapping_sub x 1#u64) = ok w ∧
      seq w = TcpSpec.wireSeq (p - 1) := by
  obtain ⟨w, hw, hv⟩ := wire_spec (core.num.U64.wrapping_sub x 1#u64)
  refine ⟨w, hw, seq_wireSeq w (p - 1) ?_⟩
  rw [core.num.U64.wrapping_sub_val_eq] at hv
  have bounds := x.hBounds
  unfold spos at h
  have size : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
  rw [size] at hv
  simp only [show (1#u64 : U64).val = 1 from rfl, UScalarTy.numBits] at hv bounds
  omega

/-- Build the text-free keep-alive probe. -/
theorem keep_probe_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (scale : t.receiveScale ≤ 14) :
    ∃ seg, (do
        let i ← control.wire (core.num.U64.wrapping_sub s.tcb.snd_next 1#u64)
        let ack ← control.wire s.tcb.rcv_next
        let window ← control.Tcb.advertised s.tcb
        let o ← types.Options.absent
        let p ← types.Payload.empty W.asRef
        rules.message W.asRef i (some ack) 0#u8 none window o p) = ok seg ∧
      effect W.view (.Segment seg) = .segment (TcpSpec.message
        (seq := TcpSpec.wireSeq (t.sndNext - 1))
        (ack := some (TcpSpec.wireSeq t.rcvNext)) (window := TcpSpec.advertised t)) := by
  obtain ⟨i, hi, hiv⟩ := wire_previous _ _ r.sndNext
  obtain ⟨ack, ha, hav⟩ := wire_rpos _ _ r.rcvNext
  obtain ⟨window, hw, hwv⟩ := advertised_spec r scale
  have le : window.val ≤ 65535 := by
    rw [hwv]; unfold TcpSpec.advertised; omega
  have mask : (window &&& 65535#u64).val = window.val := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) (by omega)
  let seg : types.Segment B :=
    { seq := i, ack := ack, flags := 0#u8 ||| fictionet_proto_tcp.tcp.flags.ACK,
      window := UScalar.cast .U16 (window &&& 65535#u64), urgent := 0#u16,
      options := absentOptions, payload := emptyPayload }
  refine ⟨seg, ?_, ?_⟩
  · simp only [hi, ha, hw, absent_eq, empty_eq, bind_ok]
    unfold rules.message
    simp only [lift, bind_ok]
    rfl
  · have wn : half (UScalar.cast .U16 (window &&& 65535#u64)) =
        UInt16.ofNat (TcpSpec.advertised t) := by
      rw [cast16 _ (by rw [mask]; exact le), mask, hwv]
    simp only [effect, segment, seg, wn, flags_ack, hiv, hav, payload_empty_view,
      absent_options, TcpSpec.message]
    simp [half]

theorem keep_probe_built (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (seg : types.Segment B)
    (h : (do
      let i ← control.wire (core.num.U64.wrapping_sub s.tcb.snd_next 1#u64)
      let ack ← control.wire s.tcb.rcv_next
      let window ← control.Tcb.advertised s.tcb
      let o ← types.Options.absent
      let p ← types.Payload.empty W.asRef
      rules.message W.asRef i (some ack) 0#u8 none window o p) = ok seg) :
    Built W.view seg := by
  obtain ⟨i, _, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨a, _, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨w, _, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  simp only [absent_eq, empty_eq, bind_ok, rules.message, lift] at h
  have hs := Result.ok_injective h
  cases hs
  simp [Built, Raw, PayloadExact, absentOptions, emptyPayload, emptyShort,
    payloadOctets, payload, OctetsProofs.length, octets]

/-- RFC 9293 section 3.8.4: repeated failures terminate the connection;
otherwise increment the count, restart KEEP and send one probe. -/
theorem send_keep_alive_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (scale : t.receiveScale ≤ 14) (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (hc : choice s.choice = c) :
    ∃ s', rules.TcpConnection.send_keep_alive W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.sendKeepAlive t c).1 [] (TcpSpec.sendKeepAlive t c).2 := by
  have r := mid.body.tcb
  have limit : (s.tcb.keep_limit ≤ s.tcb.keep_probes) ↔ t.keepLimit ≤ t.keepProbes := by
    change s.tcb.keep_limit.val ≤ s.tcb.keep_probes.val ↔ _
    rw [r.keepLimit, r.keepProbes]
  by_cases full : t.keepLimit ≤ t.keepProbes
  · obtain ⟨s', h, m⟩ := flush_then_mid W mid rcvBound (.Error .Timeout) .Reset
    refine ⟨s', ?_, ?_⟩
    · simpa only [rules.TcpConnection.send_keep_alive, limit, full, ↓reduceIte, rules.TcpConnection.fail] using h
    · simpa only [TcpSpec.sendKeepAlive, full, ↓reduceIte, notice, error] using m
  · have less : s.tcb.keep_probes.val < s.tcb.keep_limit.val := by
      rw [r.keepProbes, r.keepLimit]; omega
    obtain ⟨count, hcount, hcv⟩ := TableProofs.ok_of_spec
      (U64.add_spec (x := s.tcb.keep_probes) (y := 1#u64) (by scalar_tac))
    obtain ⟨at', hat, hatv⟩ := later_spec s.tcb.now s.tcb.keep_interval
    obtain ⟨tt, htt, inv, rows⟩ := set_deadline_spec { s.tcb with keep_probes := count }
      r.table control.KEEP (by rw [keep_val]; omega) (some at')
    let tc := { s.tcb with keep_probes := count, timers := tt }
    let t' := { t with keepProbes := t.keepProbes + 1, keepAt := some (t.now + t.keepInterval) }
    have other (n : Nat) (hn : n ≠ 7) : row tc n = row s.tcb n := by
      simp only [row, tc, rows, keep_val, hn, ↓reduceIte]
    have r' : TcbRel tc t' :=
      { r with
        table := inv
        keepProbes := by simp only [tc, t', hcv, r.keepProbes]; rfl
        pending := by rw [show row tc control.PENDING.val = row s.tcb control.PENDING.val from
            other _ (by rw [pending_val]; omega)]; exact r.pending
        application := by rw [show row tc control.APPLICATION.val = row s.tcb control.APPLICATION.val from
            other _ (by rw [application_val]; omega)]; exact r.application
        timeWait := by rw [show row tc control.TIME_WAIT.val = row s.tcb control.TIME_WAIT.val from
            other _ (by rw [time_wait_val]; omega)]; exact r.timeWait
        retransmit := by rw [show row tc control.RETRANSMIT.val = row s.tcb control.RETRANSMIT.val from
            other _ (by rw [retransmit_val]; omega)]; exact r.retransmit
        ackDue := by rw [show row tc control.ACK_DUE.val = row s.tcb control.ACK_DUE.val from
            other _ (by rw [ack_due_val]; omega)]; exact r.ackDue
        probe := by rw [show row tc control.PROBE.val = row s.tcb control.PROBE.val from
            other _ (by rw [probe_val]; omega)]; exact r.probe
        override := by rw [show row tc control.OVERRIDE.val = row s.tcb control.OVERRIDE.val from
            other _ (by rw [override_val]; omega)]; exact r.override
        keep := by
          unfold storedRow row
          simp only [tc, rows, keep_val, ↓reduceIte, Option.map_some]
          simp only [t', hatv, r.now, r.keepInterval, Option.map_some] }
    have k : Keeps t t' := by constructor <;> rfl
    have m := mid_tcb mid r' k (SendShape.keep k rfl)
    obtain ⟨seg, hseg, hv⟩ := keep_probe_spec W { s with tcb := tc } r' scale
    obtain ⟨s', hemit, -, m'⟩ := emit_mid W m seg (by simp)
      (keep_probe_built W { s with tcb := tc } seg hseg)
    refine ⟨s', ?_, ?_⟩
    · unfold rules.TcpConnection.send_keep_alive
      simp only [limit, full, ↓reduceIte, hcount, hat, htt, bind_ok, lift]
      have emitted := congrArg (fun result => Aeneas.Std.bind result
        (fun probe => rules.TcpConnection.emit W.asRef W.asMut W.clone W.services
          { s with tcb := tc } probe)) hseg
      simpa only [Aeneas.Std.bind_assoc, bind_ok, hemit] using emitted
    · have byte : c.keepAliveByte = none := by rw [← hc]; rfl
      rw [show TcpSpec.sendKeepAlive t c = (t', [.segment (TcpSpec.message
          (seq := TcpSpec.wireSeq (t.sndNext - 1))
          (ack := some (TcpSpec.wireSeq t.rcvNext)) (window := TcpSpec.advertised t))]) by
        simp [TcpSpec.sendKeepAlive, full, byte, t']]
      simpa only [List.nil_append, effect] using (hv ▸ m')

/-- The KEEP arm, after every earlier test of `poll` fails. -/
theorem poll_keep_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (scale : t.receiveScale ≤ 14) (rcvBound : t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (hc : choice s.choice = c)
    (pending : ¬ (t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true))
    (application : TcpSpec.due t.now t.applicationDeadline = false)
    (user : ¬ (TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true))
    (timeWait : ¬ (t.state = .timeWait ∧ TcpSpec.due t.now t.timeWaitUntil = true))
    (retransmit : ¬ (TcpSpec.due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext))
    (ack : TcpSpec.due t.now t.ackDue = false)
    (probe : ¬ (TcpSpec.persisting t = true ∧ TcpSpec.due t.now t.probeAt = true))
    (override : TcpSpec.due t.now t.overrideAt = false)
    (fires : TcpSpec.keepAliveEligible t = true ∧ TcpSpec.due t.now t.keepAt = true) :
    ∃ s', rules.TcpConnection.poll W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.poll t c).1 [] (TcpSpec.poll t c).2 := by
  have r := mid.body.tcb
  have clock := mid.body.clock
  obtain ⟨s', h, m⟩ := send_keep_alive_mid W c mid scale rcvBound hc
  refine ⟨s', ?_, ?_⟩
  · poll_head
    all_goals
      simp only [state_is r.state, due_spec W s r clock _ r.pending,
        due_spec W s r clock _ r.application, due_spec W s r clock _ r.timeWait,
        due_spec W s r clock _ r.retransmit, due_spec W s r clock _ r.ackDue,
        due_spec W s r clock _ r.probe, due_spec W s r clock _ r.override,
        due_spec W s r clock _ r.keep, persisting_spec W s t mid.body,
        keep_alive_eligible_spec W s t mid.body, failure_ready_body W s t mid.body,
        flight_spec r, bind_ok, fires, application, user, ack, probe, override,
        state, Bool.and_eq_true, decide_eq_true_eq, retransmit,
        Bool.false_eq_true, Bool.and_false, ↓reduceIte, h]
      split
      · rename_i hc; exact (pending ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      split
      · rename_i hc; exact (timeWait ⟨of_decide_eq_true hc.1, hc.2⟩).elim
      rfl
  · simpa only [TcpSpec.poll, pending, application, user, timeWait, retransmit,
      ack, probe, override, fires, and_self, Bool.false_eq_true, ↓reduceIte] using m

/-- With no due arm, both engines keep the TCB and emit nothing. -/
theorem poll_idle_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (pending : ¬ (t.state = .pending ∧ TcpSpec.due t.now t.pendingUntil = true))
    (application : TcpSpec.due t.now t.applicationDeadline = false)
    (user : ¬ (TcpSpec.failureReady t = true ∧ TcpSpec.due t.now t.userDeadline = true))
    (timeWait : ¬ (t.state = .timeWait ∧ TcpSpec.due t.now t.timeWaitUntil = true))
    (retransmit : ¬ (TcpSpec.due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext))
    (ack : TcpSpec.due t.now t.ackDue = false)
    (probe : ¬ (TcpSpec.persisting t = true ∧ TcpSpec.due t.now t.probeAt = true))
    (override : TcpSpec.due t.now t.overrideAt = false)
    (keep : ¬ (TcpSpec.keepAliveEligible t = true ∧ TcpSpec.due t.now t.keepAt = true)) :
    rules.TcpConnection.poll W.asRef W.asMut W.clone W.services s = ok s ∧
      TcpSpec.poll t c = (t, []) ∧
      Mid W s a (TcpSpec.poll t c).1 [] (TcpSpec.poll t c).2 := by
  have r := mid.body.tcb
  have clock := mid.body.clock
  have spec : TcpSpec.poll t c = (t, []) := by
    simp only [TcpSpec.poll, pending, application, user, timeWait, retransmit,
      ack, probe, override, keep, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, spec, by simpa only [spec] using mid⟩
  poll_head
  all_goals
    simp only [state_is r.state, due_spec W s r clock _ r.pending,
      due_spec W s r clock _ r.application, due_spec W s r clock _ r.timeWait,
      due_spec W s r clock _ r.retransmit, due_spec W s r clock _ r.ackDue,
      due_spec W s r clock _ r.probe, due_spec W s r clock _ r.override,
      due_spec W s r clock _ r.keep, persisting_spec W s t mid.body,
      keep_alive_eligible_spec W s t mid.body, failure_ready_body W s t mid.body,
      flight_spec r, bind_ok, application, user, ack, probe, override, keep,
      state, Bool.and_eq_true, decide_eq_true_eq, retransmit,
      Bool.false_eq_true, Bool.and_false, ↓reduceIte]
    split
    · rename_i hc; exact (pending ⟨of_decide_eq_true hc.1, hc.2⟩).elim
    split
    · rename_i hc; exact (timeWait ⟨of_decide_eq_true hc.1, hc.2⟩).elim
    rfl

#print axioms send_keep_alive_mid
#print axioms poll_keep_mid
#print axioms poll_idle_mid

end TcpEngineRefines
