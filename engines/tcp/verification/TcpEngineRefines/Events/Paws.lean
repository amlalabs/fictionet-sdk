import TcpEngineRefines.Events.Keeps
import TcpEngineRefines.Decorate
import TcpEngineRefines.Serial

/-! # PAWS (RFC 7323 sections 3.2, 5.2 and 5.3)

The tests an arriving segment meets before the sequence checks, as the
spec states them, on the segment's view:

- `segment_timestamps_eq`: the spec's timestamp option of a segment's view
  is the engine's `timestamps` field.
- `recent_valid_spec`: `recent_valid` is `TcpSpec.recentValid` (TS.Recent
  is valid for 24 days, section 5.5).
- `missing_timestamp_spec`: `missing_timestamp` is
  `TcpSpec.missingTimestamp` (section 3.2: a non-RST segment without a
  timestamp on a connection that negotiated them).
- `paws_reject_spec`: `paws_reject` is `TcpSpec.pawsReject` (section 5.3).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The timestamp option of a segment's view. -/
theorem segment_timestamps_eq (view : B → Slice U8) (p : types.Segment B) :
    (segment view p).timestamps = p.options.timestamps.map (fun x => (seq x.value, seq x.echo)) := by
  rcases p with ⟨sq, ak, fl, wn, ur, ⟨mss, ws, ts, sp, sack, len⟩, pl⟩
  unfold TcpSpec.Segment.timestamps segment options
  cases mss <;> cases ws <;> cases ts <;> cases sp <;>
    by_cases h : len.val = 0 <;> simp [h]

/-- RFC 7323 section 5.5: TS.Recent is valid for 24 days. -/
theorem recent_valid_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    tc.recent_valid = ok (TcpSpec.recentValid t) := by
  have hr := r.tsRecent
  have hn := r.now
  unfold control.Tcb.recent_valid TcpSpec.recentValid
  cases h : tc.ts_recent with
  | none =>
    rw [h] at hr
    simp only [Option.map_none] at hr
    rw [← hr]; rfl
  | some x =>
    rw [h] at hr
    simp only [Option.map_some] at hr
    rw [← hr]
    obtain ⟨v, at'⟩ := x
    obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (sub0_spec tc.now at')
    show (do
        let i ← control.sub0 tc.now at'
        let i1 ← 24#u64 * 24#u64
        let i2 ← i1 * 60#u64
        let i3 ← i2 * 60#u64
        let i4 ← i3 * 1000#u64
        ok (decide (i ≤ i4))) = _
    obtain ⟨m1, hm1, hm1v⟩ := TableProofs.ok_of_spec (U64.mul_spec (x := 24#u64) (y := 24#u64) (by scalar_tac))
    obtain ⟨m2, hm2, hm2v⟩ := TableProofs.ok_of_spec (U64.mul_spec (x := m1) (y := 60#u64) (by scalar_tac))
    obtain ⟨m3, hm3, hm3v⟩ := TableProofs.ok_of_spec (U64.mul_spec (x := m2) (y := 60#u64) (by scalar_tac))
    obtain ⟨m4, hm4, hm4v⟩ := TableProofs.ok_of_spec (U64.mul_spec (x := m3) (y := 1000#u64) (by scalar_tac))
    simp only [hd, hm1, hm2, hm3, hm4, bind_tc_ok, Option.any_some, TcpSpec.seconds]
    congr 1
    apply decide_eq_decide.mpr
    show d.val ≤ m4.val ↔ _
    rw [hdv, hn, hm4v, hm3v, hm2v, hm1v]; simp

/-- RFC 7323 section 3.2: a missing expected timestamp. -/
theorem missing_timestamp_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (p : types.Segment B) :
    rules.TcpConnection.missing_timestamp W.asRef W.asMut W.clone W.services s p =
      ok (TcpSpec.missingTimestamp t (segment W.view p)) := by
  unfold rules.TcpConnection.missing_timestamp TcpSpec.missingTimestamp
  rw [has_rst, bind_ok, segment_rst, segment_timestamps_eq, r.timestampsActive]
  cases p.options.timestamps <;> simp [core.option.Option.is_none]

/-- RFC 7323 section 5.3: PAWS. -/
theorem paws_reject_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (p : types.Segment B) :
    rules.TcpConnection.paws_reject W.asRef W.asMut W.clone W.services s p =
      ok (TcpSpec.pawsReject t (segment W.view p)) := by
  have hr := r.tsRecent
  unfold rules.TcpConnection.paws_reject TcpSpec.pawsReject
  rw [has_rst, bind_ok, recent_valid_spec r, bind_ok, segment_rst, segment_timestamps_eq,
    r.timestampsActive]
  have hc : (t.timestampsActive && decide ¬(p.flags.val.testBit 2 = true) && TcpSpec.recentValid t) =
      (t.timestampsActive && !p.flags.val.testBit 2 && TcpSpec.recentValid t) := by
    cases p.flags.val.testBit 2 <;> rfl
  rw [hc]
  by_cases g : (t.timestampsActive && !p.flags.val.testBit 2 && TcpSpec.recentValid t) = true
  · simp only [g, ↓reduceIte]
    cases hts : p.options.timestamps with
    | none => simp
    | some x =>
      cases hrc : s.tcb.ts_recent with
      | none =>
        rw [hrc] at hr
        simp only [Option.map_none] at hr
        simp [← hr]
      | some y =>
        rw [hrc] at hr
        simp only [Option.map_some] at hr
        obtain ⟨rv, rat⟩ := y
        obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec (older_timestamp_spec x.value rv)
        show control.older_timestamp x.value rv = _
        rw [hb, hbv, ← hr]; simp
  · simp only [g, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

#print axioms segment_timestamps_eq
#print axioms recent_valid_spec
#print axioms missing_timestamp_spec
#print axioms paws_reject_spec

end TcpEngineRefines
