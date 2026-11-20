import TcpEngineRefines.Events.Keeps
import TcpEngineRefines.RetryBelow
import TcpEngineSpec.RetryClip

/-! # The retransmission thresholds (RFC 9293 section 3.8.3)

The cores of `.setThresholds` (R1 and R2) and `.setSynTimeout` (R2 for a
SYN) against `TcpSpec.stepCore`, in `passive_open_core`'s shape. Both check
the new threshold against `retryDuration`, the time the retransmissions
take under the current RTO and its backoffs (SHLD-10, SHLD-11, MUST-23).

`retries_below_spec`: the engine's check is the spec's for every estimator
state. The engine compares with the RTO its estimator holds, stopped at
`2^64` (`RttRel.rto`), and `TcpSpec.retryDuration_clip` shows that stopping
there never changes a comparison with a 64-bit bound.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.8.3: `retries_below` is the spec's comparison of
the retry duration under the current estimator with the bound. -/
theorem retries_below_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (count bound : U64) :
    rules.TcpConnection.retries_below W.asRef W.asMut W.clone W.services s count bound =
      ok (decide (TcpSpec.retryDuration t.rtt count.val < bound.val)) := by
  have hget : fictionet_core.rtt.Tcp.impl.rto s.tcb.rtt = ok s.tcb.rtt.rto := rfl
  have hr : ({ t.rtt with rto := min (2 ^ 64) t.rtt.rto } : TcpSpec.Rtt).rto =
      s.tcb.rtt.rto.val := by
    rw [r.rtt.rto]; rfl
  have hc : ({ t.rtt with rto := min (2 ^ 64) t.rtt.rto } : TcpSpec.Rtt).ceiling =
      s.tcb.ceiling.map (·.val) := r.rtt.ceiling.symm
  unfold rules.TcpConnection.retries_below
  rw [hget, bind_ok, retry_below_spec _ _ _ _ _ hr hc]
  congr 1
  exact decide_eq_decide.mpr
    (TcpSpec.retryDuration_clip t.rtt count.val bound.val (by scalar_tac))

/-- RFC 9293 section 3.8.3: R1 at least 3 retransmissions (SHLD-10), R2 at
least 100 seconds (SHLD-11) and beyond the time R1 retransmissions take;
the R2 timer refreshes on success. -/
theorem set_thresholds_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (r1 : U64)
    (r2 : Option U64) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetThresholds r1 r2) =
        ok ((TcpSpec.stepCore t c (.setThresholds r1.val (r2.map (·.val)))).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setThresholds r1.val (r2.map (·.val)))).1
        (TcpSpec.releasedBy t c (.setThresholds r1.val (r2.map (·.val))))
        (TcpSpec.stepCore t c (.setThresholds r1.val (r2.map (·.val)))).2.1 := by
  have r := mid.body.tcb
  have hrb := retries_below_spec W r
  by_cases accept : 3 ≤ r1.val ∧ (r2.map (·.val)).all
      (fun x => decide (100000 ≤ x ∧ TcpSpec.retryDuration t.rtt r1.val < x)) = true
  · have hstep : TcpSpec.stepCore t c (.setThresholds r1.val (r2.map (·.val))) =
        ({ t with r1 := r1.val, r2 := r2.map (·.val) }, [.ok], true) :=
      ite_eq_left_of_eq_true _ _ (eq_true accept)
    have r' : TcbRel { s.tcb with r1 := r1, r2 := r2 }
        { t with r1 := r1.val, r2 := r2.map (·.val) } :=
      { r with r1 := rfl, r2 := rfl }
    have k : Keeps t { t with r1 := r1.val, r2 := r2.map (·.val) } := by
      constructor <;> rfl
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W
      (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · rw [hstep]
      obtain ⟨a3, a2⟩ := accept
      have b3 : decide (3#u64 ≤ r1) = true := by
        simp only [decide_eq_true_eq]; scalar_tac
      cases r2 with
      | none =>
        simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_thresholds, bind_ok, b3,
          Bool.and_self, ↓reduceIte, rules.TcpConnection.tell, hp]
      | some x =>
        simp only [Option.map_some, Option.all_some, decide_eq_true_eq] at a2
        have bx : decide (100000#u64 ≤ x) = true := by
          simp only [decide_eq_true_eq]; scalar_tac
        have bd : decide (TcpSpec.retryDuration t.rtt r1.val < x.val) = true :=
          decide_eq_true a2.2
        simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_thresholds, bind_ok, hrb, b3, bx, bd,
          Bool.and_self, ↓reduceIte, rules.TcpConnection.tell, hp]
    · rw [hstep]
      simpa only [TcpSpec.releasedBy, List.nil_append, effect, notice] using m
  · have hstep : TcpSpec.stepCore t c (.setThresholds r1.val (r2.map (·.val))) =
        (t, [.error .invalid], false) :=
      ite_eq_right_of_eq_false _ _ (eq_false accept)
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Error .Invalid)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · rw [hstep]
      cases r2 with
      | none =>
        have b3 : decide (3#u64 ≤ r1) = false := by
          simp only [decide_eq_false_iff_not]
          intro h; apply accept
          simp only [Option.map_none, Option.all_none, and_true]; scalar_tac
        simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_thresholds, bind_ok, b3,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, rules.TcpConnection.fail, rules.TcpConnection.tell, hp]
      | some x =>
        have bf : (decide (3#u64 ≤ r1) && (decide (100000#u64 ≤ x) &&
            decide (TcpSpec.retryDuration t.rtt r1.val < x.val))) = false := by
          apply Bool.eq_false_iff.mpr
          simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
          intro h
          apply accept
          simp only [Option.map_some, Option.all_some, decide_eq_true_eq]
          exact ⟨by scalar_tac, by scalar_tac, h.2.2⟩
        simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_thresholds, bind_ok, hrb]
        rw [bf]
        simp only [Bool.false_eq_true, ↓reduceIte, rules.TcpConnection.fail, rules.TcpConnection.tell, hp, bind_ok]
    · rw [hstep]
      simpa only [TcpSpec.releasedBy, List.nil_append, effect, notice, error] using m

/-- RFC 9293 section 3.8.3 (MUST-23): R2 for a SYN at least 3 minutes and
beyond the time R1 retransmissions take; the R2 timer refreshes on success. -/
theorem set_syn_timeout_core (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] []) (duration : U64) :
    ∃ s', rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.SetSynTimeout duration) =
        ok ((TcpSpec.stepCore t c (.setSynTimeout duration.val)).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t c (.setSynTimeout duration.val)).1
        (TcpSpec.releasedBy t c (.setSynTimeout duration.val))
        (TcpSpec.stepCore t c (.setSynTimeout duration.val)).2.1 := by
  have r := mid.body.tcb
  have hrb := retries_below_spec W r s.tcb.r1 duration
  rw [r.r1] at hrb
  by_cases accept : 180000 ≤ duration.val ∧ TcpSpec.retryDuration t.rtt t.r1 < duration.val
  · have hstep : TcpSpec.stepCore t c (.setSynTimeout duration.val) =
        ({ t with r2Syn := duration.val }, [.ok], true) :=
      ite_eq_left_of_eq_true _ _ (eq_true accept)
    have r' : TcbRel { s.tcb with r2_syn := duration } { t with r2Syn := duration.val } :=
      { r with r2Syn := rfl }
    have k : Keeps t { t with r2Syn := duration.val } := by constructor <;> rfl
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W
      (mid_tcb mid r' k (SendShape.keep k rfl)) (.Notice .Ok) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · rw [hstep]
      have b18 : decide (180000#u64 ≤ duration) = true := by
        simp only [decide_eq_true_eq]; scalar_tac
      have bd : decide (TcpSpec.retryDuration t.rtt t.r1 < duration.val) = true :=
        decide_eq_true accept.2
      simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_syn_timeout, hrb, bind_ok, b18, bd,
        Bool.and_self, ↓reduceIte, rules.TcpConnection.tell, hp]
    · rw [hstep]
      simpa only [TcpSpec.releasedBy, List.nil_append, effect, notice] using m
  · have hstep : TcpSpec.stepCore t c (.setSynTimeout duration.val) =
        (t, [.error .invalid], false) :=
      ite_eq_right_of_eq_false _ _ (eq_false accept)
    obtain ⟨s', hp, -, m⟩ := push_fx_mid W mid (.Notice (.Error .Invalid)) (by simp) (by intro p h; cases h)
    refine ⟨s', ?_, ?_⟩
    · rw [hstep]
      have bf : (decide (180000#u64 ≤ duration) &&
          decide (TcpSpec.retryDuration t.rtt t.r1 < duration.val)) = false := by
        apply Bool.eq_false_iff.mpr
        simp only [ne_eq, Bool.and_eq_true, decide_eq_true_eq]
        intro h
        exact accept ⟨by scalar_tac, h.2⟩
      simp only [rules.TcpConnection.command_core, rules.TcpConnection.set_syn_timeout, hrb, bind_ok]
      rw [bf]
      simp only [Bool.false_eq_true, ↓reduceIte, rules.TcpConnection.fail, rules.TcpConnection.tell, hp, bind_ok]
    · rw [hstep]
      simpa only [TcpSpec.releasedBy, List.nil_append, effect, notice, error] using m

#print axioms retries_below_spec
#print axioms set_thresholds_core
#print axioms set_syn_timeout_core

end TcpEngineRefines
