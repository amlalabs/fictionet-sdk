import TcpLayer.Effect.Arrive.AckTimerStep
import TcpLayer.Lemmas.Arrive.ArriveRfc.Setup
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Arrive.RetKeep
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps

/-! # What an acknowledgment does to the probes of a closed window

`zwp_acked` alone writes the probe fields on the way of an acknowledgment. With the window closed after it, a probe that
went is answered and the count of timeouts starts again; a closed window that opens ends the probes (RFC 9293 section
3.8.6.1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (ackProbe)

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {before mid after : conn.Conn B E}

/-- The probe fields of a row that does not probe. -/
abbrev noProbe : Bool × U64 × conn.Probe × conn.Answered := (false, 0#u64, .No, .No)

/-- The probes go on as they were; one that went may have its answer. -/
structure ProbesKept (before after : conn.Conn B E) : Prop where
  seen : after.retrans.probe_seen = before.retrans.probe_seen
  ms : after.retrans.probe_ms = before.retrans.probe_ms
  owed : after.retrans.probe_owed = before.retrans.probe_owed
  answered : after.probe_answered = before.probe_answered ∨
    (before.retrans.probe_seen = true ∧ after.probe_answered = .Yes)

/-- The count of timeouts starts again, and a probe that went is answered. -/
structure ProbesRestarted (before after : conn.Conn B E) : Prop where
  count : after.retrans.retransmissions = 0#u8
  since : after.retrans.probe_since = seq.FAR
  advised : after.retrans.r1_advised = false
  answered : before.retrans.probe_seen = true → after.probe_answered = .Yes

/-- What an acknowledgment does to the probes. -/
structure AckProbes (before after : conn.Conn B E) : Prop where
  step : ProbesKept before after ∨ (after.send.window ≠ 0#u64 ∧ ackProbe after = noProbe)
  shut : after.send.iss.val < after.send.una.val → after.send.window = 0#u64 → ProbesRestarted before after
  opened : before.send.iss.val < before.send.una.val → before.send.window = 0#u64 →
    after.send.window ≠ 0#u64 → ackProbe after = noProbe

theorem ProbesKept.of_eq (same : ackProbe after = ackProbe before) : ProbesKept before after := by
  simp only [ackProbe, Prod.mk.injEq] at same
  exact ⟨same.1, same.2.1, same.2.2.1, .inl same.2.2.2⟩

theorem ProbesKept.trans (first : ProbesKept before mid) (second : ProbesKept mid after) : ProbesKept before after where
  seen := second.seen.trans first.seen
  ms := second.ms.trans first.ms
  owed := second.owed.trans first.owed
  answered := second.answered.elim (fun same => first.answered.imp same.trans (.imp_right same.trans))
    fun yes => .inr ⟨first.seen.symm.trans yes.1, yes.2⟩

theorem ProbesRestarted.of_seen (rest : ProbesRestarted mid after)
    (seen : mid.retrans.probe_seen = before.retrans.probe_seen) : ProbesRestarted before after :=
  ⟨rest.count, rest.since, rest.advised, fun went => rest.answered (seen.trans went)⟩

/-- The answer of a window probe. -/
private theorem zwp_acked_probes (run : alive.Conn.zwp_acked iR iM eR eM before = ok after) :
    after.send = before.send ∧
      (before.send.window = 0#u64 ∨ ¬ before.send.iss.val < before.send.una.val → ProbesKept before after) ∧
      (before.send.iss.val < before.send.una.val →
        if before.send.window = 0#u64 then ProbesRestarted before after else ackProbe after = noProbe) := by
  cases (zwp_acked_effect iR iM eR eM _ _).mp run with
  | beforeSyn unacked refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
    exact ⟨rfl, fun _ => .of_eq rfl, fun acked => absurd acked (Nat.not_lt.mpr unacked)⟩
  | afterSyn acked refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
    refine ⟨rfl, fun shut => ?_, fun _ => ?_⟩
    · have shut : ¬ before.incarnation.send.window > 0#u64 := by
        rw [show before.incarnation.send.window = 0#u64 from shut.resolve_right (absurd acked)]
        exact Nat.lt_irrefl _
      refine ⟨ite_eq_right shut, ite_eq_right shut, ite_eq_right shut, ?_⟩
      by_cases seen : before.incarnation.retrans.probe_seen = true
      · exact .inr ⟨seen, (ite_eq_right shut).trans (ite_eq_left seen)⟩
      · exact .inl ((ite_eq_right shut).trans (ite_eq_right seen))
    · split
      · next zero =>
        have shut : ¬ before.incarnation.send.window > 0#u64 := by
          rw [show before.incarnation.send.window = 0#u64 from zero]
          exact Nat.lt_irrefl _
        exact ⟨rfl, rfl, rfl, fun seen => (ite_eq_right shut).trans (ite_eq_left seen)⟩
      · next zero =>
        have opened : before.incarnation.send.window > 0#u64 := Nat.pos_of_ne_zero fun h => zero (UScalar.eq_of_val_eq h)
        simp only [ackProbe, zwpAckedAfterSyn, opened, ↓reduceIte]

/-- The window an acknowledgment brings answers a probe at most. -/
private theorem window_probes {sender entered windowed : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    (window : AcceptAckWindow iR iM eR eM sender entered seg ack offered windowed) : ProbesKept entered windowed := by
  cases window with
  | keep => exact .of_eq rfl
  | take _ _ _ take =>
    have recorded {next : conn.Conn B E} {position : U64}
        (run : arrive.Conn.record_window iR iM eR eM (acceptAckRxWindow entered seg.window) position ack offered =
          ok next) : ProbesKept entered next := by
      rw [record_window_eq] at run
      obtain rfl := Library.ok_inj run
      rw [recordWindow_frame]
      exact .of_eq rfl
    obtain @⟨taken, window, rfl⟩ := (take_window_effect iR iM eR eM _ _ _ _ _ _).mp take
    have first : ProbesKept entered taken := by
      cases window with
      | matched record | shrunk_nonzero record => exact (recorded record).trans (.of_eq rfl)
      | shrunk_zero record _ _ _ zwp =>
        refine (recorded record).trans (.trans ?_ ((zwp_acked_probes zwp).2.1 (.inl rfl)))
        exact .of_eq rfl
    exact first.trans (.of_eq rfl)

/-- The steps between the entry into recovery and `after_ack`. -/
private theorem tail_probes {sender entered windowed probed last : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    (window : AcceptAckWindow iR iM eR eM sender entered seg ack offered windowed)
    (probe : AcceptAckZwp iR iM eR eM entered (resendIntoClosed windowed) probed)
    (idle : AcceptAckIdle iR iM eR eM probed last) : AckProbes entered last := by
  have first := window_probes window
  have una : windowed.send.una = entered.send.una := congrArg (·.send.una) (TailStep.of_window window).1
  have iss : windowed.send.iss = entered.send.iss := congrArg (·.send.iss) (TailStep.of_window window).1
  have second : AckProbes entered probed := by
    cases probe with
    | keep open_ =>
      exact ⟨.inl (first.trans (.of_eq rfl)), fun _ shut => absurd shut open_.2, fun _ shut => absurd shut open_.1⟩
    | acked _ zwp =>
      obtain ⟨send, kept, answers⟩ := zwp_acked_probes zwp
      change probed.send = windowed.send at send
      change windowed.send.window = 0#u64 ∨ ¬ windowed.send.iss.val < windowed.send.una.val → _ at kept
      change windowed.send.iss.val < windowed.send.una.val → if windowed.send.window = 0#u64 then _ else _ at answers
      have onward (kept : ProbesKept (resendIntoClosed windowed) probed) : ProbesKept entered probed := by
        refine first.trans (.trans ?_ kept)
        exact .of_eq rfl
      refine ⟨?_, ?_, ?_⟩ <;> rw [send]
      · by_cases zero : windowed.send.window = 0#u64
        · exact .inl (onward (kept (.inl zero)))
        by_cases acked : windowed.send.iss.val < windowed.send.una.val
        · have answers := answers acked
          rw [ite_eq_right zero] at answers
          exact .inr ⟨zero, answers⟩
        · exact .inl (onward (kept (.inr acked)))
      · intro acked zero
        have answers := answers acked
        rw [ite_eq_left zero] at answers
        exact answers.of_seen first.seen
      · intro acked _ zero
        have answers := answers (by rwa [una, iss])
        rwa [ite_eq_right zero] at answers
  cases idle with
  | off => exact second
  | on _ arm =>
    rw [arm_idle_eq] at arm
    obtain rfl := Library.ok_inj arm
    exact ⟨second.step.imp (·.trans (.of_eq rfl)) id, fun acked shut =>
      let old := second.shut acked shut
      ⟨old.count, old.since, old.advised, old.answered⟩, second.opened⟩

/-- What the steps up to the entry into recovery keep. -/
private structure Entered (before after : conn.Conn B E) : Prop where
  probes : ackProbe after = ackProbe before
  window : after.send.window = before.send.window
  iss : after.send.iss = before.send.iss
  una : before.send.una.val ≤ after.send.una.val

private theorem Entered.refl (row : conn.Conn B E) : Entered row row := ⟨rfl, rfl, rfl, Nat.le_refl _⟩

private theorem Entered.trans (first : Entered before mid) (second : Entered mid after) : Entered before after :=
  ⟨second.probes.trans first.probes, second.window.trans first.window, second.iss.trans first.iss,
    first.una.trans second.una⟩

private theorem Entered.of_send (probes : ackProbe after = ackProbe before) (send : after.send = before.send) :
    Entered before after := ⟨probes, by rw [send], by rw [send], by rw [send]⟩

private theorem Entered.ack_probes (entered : Entered before mid) (rest : AckProbes mid after) : AckProbes before after where
  step := rest.step.imp_left (.trans (.of_eq entered.probes))
  shut acked shut := (rest.shut acked shut).of_seen (congrArg (·.1) entered.probes)
  opened acked shut := rest.opened (entered.iss ▸ acked.trans_le entered.una) (entered.window.trans shut)

private theorem ingest_sack_entered {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8}
    {inspect learned : Bool} {newUna : U64}
    (run : arrive.Conn.ingest_sack_blocks iR iM eR eM before sack len inspect newUna = ok (learned, after)) :
    Entered before after := by
  cases (ingest_sack_blocks_effect iR iM eR eM before sack len inspect newUna _).mp run with
  | run _ _ skip refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
    obtain ⟨_⟩ := (skip_sacked_effect iR iM eR eM _ _).mp skip
    unfold ingestSackRound epRoundCheck
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩

/-- The fields the probes read, unchanged after the acknowledgment. -/
theorem AckProbes.congr (probes : AckProbes before mid) (send : after.send = mid.send) (retrans : after.retrans = mid.retrans)
    (answered : after.probe_answered = mid.probe_answered) : AckProbes before after := by
  have same : ackProbe after = ackProbe mid :=
    congrArg₂ (fun (t : conn.RetransLimits) a => (t.probe_seen, t.probe_ms, t.probe_owed, a)) retrans answered
  refine ⟨?_, ?_, ?_⟩ <;> rw [send]
  · exact probes.step.imp (·.trans (.of_eq same)) (.imp_right same.trans)
  · intro acked shut
    obtain ⟨count, since, advised, yes⟩ := probes.shut acked shut
    exact ⟨(congrArg (·.retransmissions) retrans).trans count, (congrArg (·.probe_since) retrans).trans since,
      (congrArg (·.r1_advised) retrans).trans advised, fun went => answered.trans (yes went)⟩
  · exact fun acked shut opened => same.trans (probes.opened acked shut opened)

/-- `after_ack` keeps the probes. -/
private theorem after_ack_probes {row : conn.Conn B E} (probes : AckProbes before row)
    (run : arrive.Conn.after_ack iR iM eR eM row = ok (.Go, after)) : AckProbes before after := by
  have kept := probes.congr (after := after)
  cases (after_ack_effect iR iM eR eM row _).mp run with
  | unchanged => exact probes
  | fin_wait_1_idle_on _ _ arm _ idle =>
    rw [arm_fin_wait_2_eq] at arm
    obtain rfl := Library.ok_inj arm
    rw [arm_idle_eq] at idle
    obtain rfl := Library.ok_inj idle
    obtain ⟨_, _, shape⟩ := armedFinWait2_row_shape (afterAckFinWait2 row)
    rw [shape] at kept ⊢
    exact kept rfl rfl rfl
  | fin_wait_1_idle_off _ _ arm _ =>
    rw [arm_fin_wait_2_eq] at arm
    obtain rfl := Library.ok_inj arm
    obtain ⟨_, _, shape⟩ := armedFinWait2_row_shape (afterAckFinWait2 row)
    rw [shape] at kept ⊢
    exact kept rfl rfl rfl
  | closing _ _ enter =>
    rw [conn.Conn.enter_time_wait_eq] at enter
    obtain ⟨_, _, enter⟩ := Library.bind_ok_inv enter
    obtain ⟨_, _, enter⟩ := Library.bind_ok_inv enter
    obtain ⟨_, _, enter⟩ := Library.bind_ok_inv enter
    obtain ⟨_, _, enter⟩ := Library.bind_ok_inv enter
    obtain rfl := Library.ok_inj enter
    exact kept rfl rfl rfl

private theorem accept_ack_probes {seg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {len : U8} {ack : U64} (run : arrive.Conn.accept_ack iR iM eR eM before seg sack len ack = ok (.Go, after))
    (live : before.state ≠ .TimeWait) : AckProbes before after := by
  cases (accept_ack_effect iR iM eR eM before seg sack len ack _).mp run with
  | time_wait _ waits => exact absurd waits live
  | @active _ _ eceBlock sackRow eceRow ackRow recoveryRow windowRow zwpRow idleRow _ _ _
      sackStep eceStep ackStep recoveryStep windowStep zwpStep idleStep after =>
    have sacked : Entered before sackRow := by
      cases sackStep with
      | ingest _ _ ingest =>
        exact .trans (mid := acceptAckStart before _) ⟨rfl, rfl, rfl, Nat.le_refl _⟩
          (ingest_sack_entered ingest)
      | skip => exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
    have echoed : Entered sackRow eceRow := by
      cases eceStep with
      | ece _ _ mark =>
        exact .of_send (congrArg (·.2.2.2.2.2.2.2.2) (TcpLayerArrive.handle_ece_ack_storage iR iM eR eM true _ _ mark))
          (TcpLayerArrive.handle_ece_frame iR iM eR eM _ _ mark).2.2
      | plain => exact .refl _
    have acked : Entered eceRow ackRow := by
      cases ackStep with
      | @advance advanced new _ advance =>
        have post := TcpLayerArrive.advance_una_inner_flight_post iR iM eR eM _ _ _ _ _ advance
        have first : Entered eceRow advanced := ⟨congrArg (·.2.2.2.2.2.2.2.2)
            (TcpLayerArrive.advance_una_inner_ack_storage iR iM eR eM true _ _ _ _ _ advance nofun),
          (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps iR iM eR eM _ _ _ _ _ advance).1, post.iss,
          post.una ▸ new.le⟩
        exact first.trans ⟨rfl, rfl, rfl, Nat.le_refl _⟩
      | duplicate _ _ _ _ duplicate =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := duplicate_writes iR iM eR eM duplicate
        exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
      | keep => exact .refl _
    have entered : Entered ackRow recoveryRow := by
      cases recoveryStep with
      | enter _ _ _ _ enter =>
        obtain ⟨-, -, -, una, -, window, -, iss⟩ := TcpLayerTopDataArriveQuietResidual.enter_sack_recovery_rk enter
        exact ⟨congrArg (·.2.2.2.2.2.2.2.2) (TcpLayerArrive.enter_sack_ack_storage iR iM eR eM true _ _ _ _ _ enter),
          window, iss, (congrArg UScalar.val una).ge⟩
      | keep => exact .refl _
    have whole := ((sacked.trans echoed).trans acked).trans entered
    exact after_ack_probes (whole.ack_probes (tail_probes windowStep zwpStep idleStep)) after

/-- What an acknowledgment that the row takes does to the probes. -/
theorem arrive_ack_with_probes {seg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {len : U8} (run : arrive.Conn.arrive_ack_with iR iM eR eM before seg sack len = ok (.Go, after))
    (live : before.state ≠ .TimeWait)
    (received : before.state = .SynReceived → before.send.una = before.send.iss) : AckProbes before after := by
  cases (arrive_ack_with_effect iR iM eR eM before seg sack len _).mp run with
  | @accept _ opened _ _ _ _ opening accept =>
    cases opening with
    | kept => exact accept_ack_probes accept live
    | ackOfSyn due _ syn =>
      have probes : ackProbe opened = ackProbe before :=
        congrArg (·.2.2.2.2.2.2.2.2) (TcpLayerArrive.ack_of_syn_ack_storage iR iM eR eM true _ _ _ _ _ syn)
      obtain ⟨-, answered, other⟩ := TcpLayerArrive.ack_of_syn_frame iR iM eR eM _ _ _ _ _ syn
      have rest := accept_ack_probes accept fun waits => by
        by_cases state : before.state = .SynReceived
        · exact (answered state).elim (nomatch waits.symm.trans ·) (nomatch waits.symm.trans ·)
        · exact live ((other state).symm.trans waits)
      exact ⟨rest.step.imp_left (.trans (.of_eq probes)), fun acked shut =>
        (rest.shut acked shut).of_seen (congrArg (·.1) probes),
        fun acked => absurd (congrArg UScalar.val (due.1.elim received id)) acked.ne'⟩

/-- A probe is answered only if one was before, or one went. -/
theorem AckProbes.answered (probes : AckProbes before after) (yes : after.probe_answered = .Yes) :
    before.probe_answered = .Yes ∨ before.retrans.probe_seen = true := by
  rcases probes.step with kept | ⟨-, none_⟩
  · exact kept.answered.imp (·.symm.trans yes) (·.1)
  · exact nomatch (congrArg (·.2.2.2) none_).symm.trans yes

/-- Without a probe there is no answer. -/
theorem AckProbes.unanswered (probes : AckProbes before after) (unseen : before.retrans.probe_seen = false)
    (no : before.probe_answered = .No) : after.probe_answered = .No := by
  cases answer : after.probe_answered with
  | No => rfl
  | Yes => exact (probes.answered answer).elim (nomatch no.symm.trans ·) (nomatch unseen.symm.trans ·)

/-- `arrive_ack_with_probes` in the states that follow our acknowledged SYN. -/
theorem open_ack_probes {seg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8}
    (state : before.state = .Established ∨ before.state = .FinWait1 ∨ before.state = .FinWait2 ∨
      before.state = .CloseWait ∨ before.state = .Closing ∨ before.state = .LastAck)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM before seg sack len = ok (.Go, after)) : AckProbes before after := by
  refine arrive_ack_with_probes run ?_ ?_ <;> intro is_ <;>
    rcases state with e | e | e | e | e | e <;> exact nomatch e.symm.trans is_

end TcpEffect
