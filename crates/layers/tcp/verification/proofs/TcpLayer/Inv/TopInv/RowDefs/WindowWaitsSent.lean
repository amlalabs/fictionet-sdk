import TcpLayer.Effect.Output.PlanAsk
import TcpLayer.Effect.Output.SentProbe
import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet

/-! # The wait for a probe after a segment that uses no sequence space

A probe is the last one of the log from then on, and the wait for the next starts with it (`ProbesTimed.probed`). Any
other such segment leaves the probes of the log as they were (`ProbesTimed.rearmed`). -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {M : Type} {before after : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)}

/-- The probes of the log after a segment, when what waited before it still waits. -/
theorem probes_sent {x : Tx} {m : SendMore} (stays : windowWaits a log = true → windowWaits a (log ++ [.sent x m]) = true) :
    probesSince a (log ++ [.sent x m]) = (if isWindowProbe a log x.seg then [x.t] else []) ++ probesSince a log ∧
      probesOf a (log ++ [.sent x m]) = (if isWindowProbe a log x.seg then [x.t] else []) ++ probesOf a log := by
  rw [probesSince_snoc, probesOf_snoc]
  cases waits : windowWaits a log with
  | true => rw [ite_eq_left (stays waits)]; dsimp only; split <;> exact ⟨rfl, rfl⟩
  | false =>
    have other : isWindowProbe a log x.seg = false := by simp [isWindowProbe, waits]
    simp [other, probesSince_eq_nil waits]

theorem EarlierProbes.sent {x : Tx} {m : SendMore} (kept : EarlierProbes before a log)
    (rested : RestedWith true a (log ++ [.sent x m]) → RestedWith true a log)
    (stays : windowWaits a log = true → windowWaits a (log ++ [.sent x m]) = true)
    (una_since : after.retrans.una_since = before.retrans.una_since) : EarlierProbes after a (log ++ [.sent x m]) := by
  intro grown
  obtain ⟨older, all, past⟩ := kept (rested grown)
  refine ⟨older, ?_, una_since ▸ past⟩
  rw [(probes_sent stays).1, (probes_sent stays).2, all, List.append_assoc]

/-- The wait after a probe: the RTO for the first, else twice the last, at most a minute. -/
theorem sentProbeMs_val (config : before.incarnation.rtt_config.maximum = some 60000#u64) :
    (TcpEffect.sentProbeMs before).val = if before.retrans.probe_ms = 0#u64 then (TcpEffect.rtoMs before).val
      else min (2 * before.retrans.probe_ms.val) 60000 := by
  unfold TcpEffect.sentProbeMs
  rw [config]
  split
  · rfl
  · have := seq.FAR_val
    rw [TcpEffect.lesser_val, core.num.U64.saturating_add_val_eq]
    simp only [conn.Conn.retrans]
    scalar_tac

/-- The row sent the probe that was due: the next one goes when `probe_ms` is over after it. -/
theorem ProbesTimed.probed {grown : List (Entry M)} {now : U64} (timed : ProbesTimed before a log)
    (went : probesSince a grown = now.val :: probesSince a log) (past : ∀ t ∈ probesSince a log, t ≤ now.val)
    (probing : TcpEffect.probing before = true) (asked : TcpEffect.askDue before = true) (clock : before.now = now)
    (config : before.incarnation.rtt_config.maximum = some 60000#u64)
    (rto_min : 0 < (TcpEffect.rtoMs before).val) (rto_max : (TcpEffect.rtoMs before).val ≤ 60000)
    (retrans : after.incarnation.retrans = (TcpEffect.sentProbeRow before now).incarnation.retrans)
    (persist : after.incarnation.timers.persist = core.num.U64.saturating_add now (TcpEffect.sentProbeMs before))
    (rto : TcpEffect.rtoMs after = TcpEffect.rtoMs before) (now_ : after.now = now)
    (handoff : after.retrans.probe_ms ≠ 0#u64 → after.retrans.first_handoff = .None) : ProbesTimed after a grown := by
  have far := seq.FAR_val
  have value := sentProbeMs_val config
  have ms : after.retrans.probe_ms = TcpEffect.sentProbeMs before := congrArg (·.probe_ms) retrans
  have owed : after.retrans.probe_owed = .No := congrArg (·.probe_owed) retrans
  have since : after.retrans.una_since = before.retrans.una_since := congrArg (·.una_since) retrans
  have next : after.timers.persist.val = min (now.val + (TcpEffect.sentProbeMs before).val) seq.FAR.val := by
    simp only [conn.Conn.timers]
    rw [persist, core.num.U64.saturating_add_val_eq]
    scalar_tac
  have due : before.retrans.probe_owed = .Owed ∨
      (TcpEffect.probeAt before).val ≤ now.val ∧ (TcpEffect.probeAt before).val < seq.FAR.val := by
    unfold TcpEffect.askDue at asked
    rw [ite_eq_left probing, clock] at asked
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at asked
    refine asked.1.imp_left fun owes => ?_
    simp only [conn.Conn.retrans]
    split at owes
    · cases owes
    · assumption
  have capped : (TcpEffect.sentProbeMs before).val ≤ 60000 := by rw [value]; split <;> omega
  have least : (TcpEffect.rtoMs before).val ≤ 2 * (TcpEffect.sentProbeMs before).val := by
    rw [value]
    split
    · omega
    · next probed =>
      obtain ⟨_, _, -, kept⟩ := timed.next probed
      have := kept.least
      omega
  have waits {earlier : List Nat} (later : before.retrans.una_since.val < now.val) (spaced : now.val + 60000 < seq.FAR.val →
      match earlier with
      | [] => (TcpEffect.sentProbeMs before).val ≤ (TcpEffect.rtoMs before).val ∧
          (TcpEffect.sentProbeMs before).val ≤ 2 * (now.val - before.retrans.una_since.val)
      | last :: _ => (TcpEffect.sentProbeMs before).val ≤ 2 * (now.val - last)) : ProbeWaits after now.val earlier := by
    refine ⟨.inr (.inr (.inl ?_)), fun ends => .inr ⟨owed, ?_, ?_⟩, ?_, ?_, ?_, fun _ => .inr (le_max_of_le_right ?_), ?_⟩
    · rw [ms, next]; exact min_le_left _ _
    · rw [ms] at ends ⊢; omega
    · rw [ms] at ends; omega
    · rw [ms]; exact capped
    · rw [ms, rto]; exact least
    · rw [ms, rto, since]; exact spaced
    · rw [ms, next]; exact min_le_left _ _
    · rw [since, now_]; exact later
  have probed : after.retrans.probe_ms ≠ 0#u64 := by
    intro none_
    have := congrArg UScalar.val (ms.symm.trans none_)
    rw [value] at this
    split at this
    · exact absurd this rto_min.ne'
    · next some_ =>
      have : before.retrans.probe_ms.val ≠ 0 := fun zero => some_ (UScalar.eq_of_val_eq zero)
      simp at *
      omega
  refine ⟨(absurd · probed), fun _ => ?_, fun _ owes => (nomatch owed.symm.trans owes),
    fun counts => nomatch (handoff probed).symm.trans counts.1⟩
  · refine ⟨now.val, probesSince a log, went, ?_⟩
    by_cases first : before.retrans.probe_ms = 0#u64
    · rw [ite_eq_left first] at value
      have first := timed.first first
      rcases went : probesSince a log with _ | ⟨last, earlier⟩ <;> rw [went] at first
      · have half : (TcpEffect.rtoMs before).val ≤ 2 * (now.val - before.retrans.una_since.val) := by
          rcases first.over with over | unowed | ⟨some_, -⟩
          · exact clock ▸ over
          · have over := due.resolve_left fun owed => nomatch unowed.symm.trans owed
            rw [TcpEffect.probeAt_of_unprobed ‹_›, core.num.U64.saturating_add_val_eq] at over
            simp only [conn.Conn.retrans]
            scalar_tac
          · exact absurd rfl some_
        exact waits (by omega) fun _ => ⟨value.le, value ▸ half⟩
      · obtain ⟨owed, -, later⟩ := first.restarted last rfl
        refine waits (clock ▸ later) fun early => ?_
        rcases first.over with over | unowed | ⟨-, ends⟩
        · dsimp only
          rw [value, ← clock]
          exact over
        · cases unowed.symm.trans owed
        · rw [clock] at ends; omega
    · rw [ite_eq_right first] at value
      obtain ⟨last, earlier, all, kept⟩ := timed.next first
      rw [all] at past ⊢
      have due : before.retrans.probe_owed = .Owed ∨
          before.timers.persist.val ≤ now.val ∧ before.timers.persist.val < seq.FAR.val :=
        TcpEffect.probeAt_of_probed ‹_› ▸ due
      refine waits (clock ▸ kept.later) fun ends => ?_
      have := past last List.mem_cons_self
      have := kept.capped
      rcases kept.over (by omega) with over | ⟨unowed, over, -⟩
      · rw [clock] at over
        dsimp only
        omega
      · exact due.elim (fun owed => nomatch unowed.symm.trans owed) (by dsimp only; omega)

/-- No probe went. A persist timer that stood still may start: one RTO after `una_since` or later. -/
theorem ProbesTimed.rearmed {grown : List (Entry M)} (timed : ProbesTimed before a log)
    (went : probesSince a grown = probesSince a log) (ready : RowReadyOrDeferred after)
    (retrans : after.incarnation.retrans = before.incarnation.retrans)
    (persist : after.timers.persist = before.timers.persist ∨
      before.timers.persist = seq.FAR ∧ after.timers.persist.val ≤ after.now.val + (TcpEffect.rtoMs after).val)
    (now : after.now = before.now) (rto : TcpEffect.rtoMs after = TcpEffect.rtoMs before)
    (hold : after.ecn.timer_hold = before.ecn.timer_hold)
    (retransmit : after.timers.retransmit = before.timers.retransmit)
    (again : ∀ {at_}, AgainBy a log at_ → AgainBy a grown at_) : ProbesTimed after a grown := by
  have counts : PutOffKept before after := .of_same retrans hold (congrArg UScalar.val retransmit).le
  have same (persist : after.timers.persist = before.timers.persist ∨ (before.retrans.probe_ms = 0#u64 ∧
      (after.timers.persist = seq.FAR ∨ after.timers.persist.val ≤ after.now.val + (TcpEffect.rtoMs after).val) ∧ _)) :
      ProbeClockKept before after :=
    ⟨fun _ => ready, (congrArg UScalar.val now).ge, congrArg (·.una_since) retrans, rto,
      .inl ⟨fun on => ⟨hold.trans on, (congrArg UScalar.val retransmit).ge⟩, .inl (congrArg UScalar.val retransmit).ge⟩,
      persist, congrArg (·.probe_ms) retrans, congrArg (·.probe_owed) retrans, fun _ => .inr ready, counts⟩
  rcases persist with still | ⟨off, starts⟩
  · exact timed.frame went (same (.inl still)) again
  by_cases unprobed : before.retrans.probe_ms = 0#u64
  · exact timed.frame went (same (.inr ⟨unprobed, .inr starts, .inl (off ▸ le_far _)⟩)) again
  have ms : after.retrans.probe_ms = before.retrans.probe_ms := congrArg (·.probe_ms) retrans
  have sooner : after.timers.persist.val ≤ before.timers.persist.val := off ▸ le_far _
  refine ⟨fun none_ => absurd (ms.symm.trans none_) unprobed, fun _ => ?_, fun _ owed =>
    (again (timed.again unprobed ((congrArg (·.probe_owed) retrans).symm.trans owed))).sooner sooner,
    fun on => have ⟨was, kept⟩ := counts on
      have ⟨off, soon⟩ := timed.put_off was
      ⟨(kept off).1, again (soon.sooner (kept off).2)⟩⟩
  obtain ⟨last, earlier, all, kept⟩ := timed.next unprobed
  refine ⟨last, earlier, went.trans all, .inl ready, fun ends => .inl ?_, ms ▸ kept.capped,
    by rw [ms, rto]; exact kept.least, ?_, fun unowed => ?_, ?_⟩
  · rw [ms] at ends ⊢
    rw [now]
    exact (kept.over ends).resolve_right fun runs => absurd runs.2.2 (by rw [off]; exact Nat.lt_irrefl _)
  · rw [ms, rto, show after.retrans.una_since = before.retrans.una_since from congrArg (·.una_since) retrans]
    exact kept.spaced
  · rw [ms, now]
    exact (kept.timer ((congrArg (·.probe_owed) retrans).symm.trans unowed)).imp
      (·.of_frame (fun on => ⟨hold.trans on, (congrArg UScalar.val retransmit).ge⟩) sooner) sooner.trans
  · rw [now, show after.retrans.una_since = before.retrans.una_since from congrArg (·.una_since) retrans]
    exact kept.later

end TcpLayerTopInv
