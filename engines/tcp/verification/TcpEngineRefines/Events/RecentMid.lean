import TcpEngineRefines.Events.Recent

/-! # Updating TS.Recent (RFC 7323 sections 4.3 and 5.3)

`update_recent_mid`: the translated `update_recent` is the spec's
`updateRecent` in the middle of an event. A non-RST segment with a
timestamp, on a connection that negotiated timestamps, records the peer's
timestamp; it becomes TS.Recent when the segment starts at or before
Last.ACK.sent and the timestamp is not older than TS.Recent (or TS.Recent
is no longer valid, section 5.5).

The inner tuple (whether SEG.TSval is newer) is computed on its own goal
(`recent_newer`), so the case split on TS.Recent never touches the engine
record the continuation builds. Its statement writes the generated
`match` again; that is a different matcher constant, so it enters the
goal through `congrArg` and `Eq.trans` (definitional unfolding), never
through `rw`.

Premise: the receive bound (RCV.NXT where `lift_seq` lifts a wire number
exactly), as in `rcv_lift_rpos_spec`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 7323 section 4.3: whether SEG.TSval is not older than TS.Recent,
or TS.Recent is no longer valid (section 5.5). -/
def newerSpec (t : TcpSpec.Tcb) (v : UInt32) : Bool :=
  !TcpSpec.recentValid t || t.tsRecent.any (fun r => v == r.1 || TcpSpec.olderTimestamp r.1 v)

theorem older_timestamp_eq :
    control.older_timestamp = fun a b => ok (TcpSpec.olderTimestamp (seq a) (seq b)) := by
  funext a b
  obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec (older_timestamp_spec a b)
  rw [hc, hcv]

theorem decide_eq_seq (a b : U32) : decide (a = b) = (seq a == seq b) := by
  by_cases e : a = b
  · simp [e]
  · have : ¬ seq a = seq b := fun h => e ((seq_eq _ _).mp h)
    simp [e, this]

/-- The inner tuple of `update_recent`: the timestamp, TS.Recent as it is,
and whether SEG.TSval is newer (`newerSpec`). -/
theorem recent_newer (tc : control.Tcb) {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (ts : types.Timestamps) :
    (if TcpSpec.recentValid t = true then
      match tc.ts_recent with
      | none => ok (ts, none, false)
      | some p1 => do
        let (recent, _) := p1
        let b2 ← control.older_timestamp recent ts.value
        ok (ts, tc.ts_recent, decide (ts.value = recent) || b2)
    else ok (ts, tc.ts_recent, true)) = ok (ts, tc.ts_recent, newerSpec t (seq ts.value)) := by
  have hrec := r.tsRecent
  cases hv : TcpSpec.recentValid t
  · simp [newerSpec, hv]
  · have some_recent : ∃ y, tc.ts_recent = some y := by
      unfold TcpSpec.recentValid at hv
      cases h : t.tsRecent with
      | none => rw [h] at hv; simp at hv
      | some z =>
        cases hy : tc.ts_recent with
        | none => rw [hy, h] at hrec; simp at hrec
        | some y => exact ⟨y, rfl⟩
    obtain ⟨⟨rv, rat⟩, hrc⟩ := some_recent
    have ht : t.tsRecent = some (seq rv, rat.val) := by
      rw [hrc] at hrec; simpa using hrec.symm
    have hn : newerSpec t (seq ts.value) =
        (decide (ts.value = rv) || TcpSpec.olderTimestamp (seq rv) (seq ts.value)) := by
      simp [newerSpec, hv, ht, decide_eq_seq]
    rw [hn, hrc, older_timestamp_eq]
    simp only [↓reduceIte]
    show (do
        let b2 ← ok (TcpSpec.olderTimestamp (seq rv) (seq ts.value))
        ok (ts, some (rv, rat), decide (ts.value = rv) || b2)) = _
    simp only [bind_tc_ok]

/-- RFC 7323 sections 4.3 and 5.3: the translated TS.Recent update. -/
theorem update_recent_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (rcvBound : 0 ≤ t.rcvNext ∧ t.rcvNext + 2 ^ 32 < 2 ^ 63) (p : types.Segment B) :
    ∃ s', rules.TcpConnection.update_recent W.asRef W.asMut W.clone W.services s p = ok s' ∧
      Mid W s' a (TcpSpec.updateRecent t (segment W.view p)) rel fx := by
  have r := mid.body.tcb
  have hA := r.timestampsActive
  unfold rules.TcpConnection.update_recent TcpSpec.updateRecent
  rw [segment_timestamps_eq]
  cases hts : p.options.timestamps with
  | none => exact ⟨s, rfl, mid⟩
  | some ts =>
    obtain ⟨x, hx, hxv⟩ := rcv_lift_rpos_spec W s r rcvBound p.seq
    have hls := r.lastAckSent
    have hpos : decide (x ≤ s.tcb.last_ack_sent) =
        decide (TcpSpec.liftSeq t.rcvNext (seq p.seq) ≤ t.lastAckSent) := by
      unfold rpos at hxv hls
      apply decide_eq_decide.mpr
      show x.val ≤ s.tcb.last_ack_sent.val ↔ _
      omega
    have hseq : (segment W.view p).seq = seq p.seq := rfl
    simp only [hx, bind_ok, has_rst, Option.map_some, segment_rst, hseq]
    by_cases live : (t.timestampsActive && !p.flags.val.testBit 2) = true
    · have live_s :
          (s.tcb.timestamps_active && decide ¬(p.flags.val.testBit 2 = true)) = true := by
        rw [hA]; cases h : p.flags.val.testBit 2 <;> simp_all
      simp only [live_s, ↓reduceIte, recent_valid_spec r, bind_ok, live, Bool.true_and]
      let upd : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
        { s with
          tcb :=
            { s.tcb with
              ts_recent := some (ts.value, s.tcb.now)
              last_peer_timestamp := some ts.value } }
      let kept : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
        { s with
          tcb :=
            { s.tcb with
              ts_recent := s.tcb.ts_recent
              last_peer_timestamp := some ts.value } }
      by_cases hc : (decide (TcpSpec.liftSeq t.rcvNext (seq p.seq) ≤ t.lastAckSent) &&
          newerSpec t (seq ts.value)) = true
      · refine ⟨upd, ?_, ?_⟩
        · refine (congrArg (fun z => z >>= _) (recent_newer s.tcb r ts)).trans ?_
          simp only [bind_tc_ok]
          show (if (decide (x ≤ s.tcb.last_ack_sent) && newerSpec t (seq ts.value)) = true then
              ok upd else ok kept) = ok upd
          rw [hpos]; simp only [hc, ↓reduceIte]
        · have hc' := hc
          simp only [newerSpec] at hc'
          simp only [hc', ↓reduceIte]
          exact mid_tcb mid { r with tsRecent := by simp [r.now], lastPeerTimestamp := rfl }
            (by constructor <;> rfl) (SendShape.keep (by constructor <;> rfl) rfl)
      · refine ⟨kept, ?_, ?_⟩
        · refine (congrArg (fun z => z >>= _) (recent_newer s.tcb r ts)).trans ?_
          simp only [bind_tc_ok]
          show (if (decide (x ≤ s.tcb.last_ack_sent) && newerSpec t (seq ts.value)) = true then
              ok upd else ok kept) = ok kept
          rw [hpos]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
        · have hc' : (decide (TcpSpec.liftSeq t.rcvNext (seq p.seq) ≤ t.lastAckSent) &&
              (!TcpSpec.recentValid t || t.tsRecent.any
                (fun r => seq ts.value == r.1 || TcpSpec.olderTimestamp r.1 (seq ts.value)))) =
              false := by
            simpa [newerSpec] using hc
          simp only [hc', Bool.false_eq_true, ↓reduceIte]
          exact mid_tcb mid { r with lastPeerTimestamp := rfl } (by constructor <;> rfl)
            (SendShape.keep (by constructor <;> rfl) rfl)
    · have live_s :
          (s.tcb.timestamps_active && decide ¬(p.flags.val.testBit 2 = true)) = false := by
        rw [hA]; cases h : p.flags.val.testBit 2 <;> simp_all
      have live' : (t.timestampsActive && !p.flags.val.testBit 2) = false := by simpa using live
      simp only [live_s, Bool.false_eq_true, ↓reduceIte, live', Bool.false_and]
      exact ⟨s, rfl, mid⟩

#print axioms recent_newer
#print axioms update_recent_mid

end TcpEngineRefines
