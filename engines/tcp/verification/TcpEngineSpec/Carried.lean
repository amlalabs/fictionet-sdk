import TcpEngineSpec.SegmentCount
import TcpEngineSpec.IssRange
import TcpEngineSpec.SackFrame
import TcpEngineSpec.CarriedMore
import TcpEngineSpec.ScaleWord
import TcpEngineSpec.SynText
import TcpEngineSpec.PendingSyn

/-!
The machine carries its protocol invariants in `Mid` beside its
well-formedness. Each is kept by every step whose ISS lies in the engine's
cycle, so a core reads them through `Ready` with no premise of its own.
-/

namespace TcpSpec

/-- The invariants `Mid` carries for the cores: the peer's FIN only in a
state past it, the octets counted for the delayed ACK at most RCV.NXT,
the local MSS a 16-bit value, at most two unacknowledged full segments,
the sending ISS below SND.UNA, safe SACK history, and deferred output that
carries an ACK and is neither a reset nor a bare ACK, a bounded send scale,
text-free handshake queues, a bare retained SYN in PENDING, and word-sized MTUs. -/
def Tcb.Carried (t : Tcb) : Prop :=
  t.Opened ∧ t.Unacked ∧ t.localMss ≤ 65535 ∧ t.unackedSegments ≤ 2 ∧
    t.IssBelow ∧ t.SackSafe ∧ t.DeferredMore ∧ t.ScaleWord ∧ t.SynText ∧ t.PendingSyn ∧
    t.pathMtu < 2 ^ 32 ∧ ∀ s ∈ t.outstanding, ∀ m, s.probeMtu = some m → m < 2 ^ 32

theorem Tcb.Carried.scaleWord {t : Tcb} (h : t.Carried) : t.ScaleWord :=
  h.2.2.2.2.2.2.2.1

theorem Tcb.Carried.synText {t : Tcb} (h : t.Carried) : t.SynText :=
  h.2.2.2.2.2.2.2.2.1

theorem Tcb.Carried.pendingSyn {t : Tcb} (h : t.Carried) : t.PendingSyn :=
  h.2.2.2.2.2.2.2.2.2.1

theorem Tcb.Carried.more {t : Tcb} (h : t.Carried) : t.More :=
  ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

/-- Every step keeps them. -/
theorem step_carried (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (wf : t.Wf)
    (h : t.Carried) (cycle : ev.IssInCycle) : (step t c time ev).1.Carried :=
  ⟨step_opened t c time ev h.1, step_unacked t c time ev wf h.2.1,
    by rw [step_localMss]; exact h.2.2.1,
    step_segments t c time ev h.2.2.2.1,
    step_issBelow t c time ev h.2.2.2.2.1 cycle,
    step_sack t c time ev wf h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.2,
    step_deferredMore t c time ev h.more.1,
    step_scaleWord t c time ev h.scaleWord, step_synText t c time ev h.synText,
    step_pendingSyn t c time ev h.pendingSyn, step_pathMtu t c time ev h.more,
    step_probeMtu t c time ev h.more⟩

/-- Moving the clock keeps them. -/
theorem advance_carried (t : Tcb) (time : Tick) (h : t.Carried) : (advance t time).Carried := h

/-- The start has them. -/
theorem initial_carried (cfg : Tcb) (recovery : Bool) (valid : ValidConfig (initial cfg recovery)) :
    (initial cfg recovery).Carried := by
  have bound : (initial cfg recovery).pathMtu < 2 ^ 32 := by
    unfold ValidConfig at valid
    omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, mss, -⟩ := valid
  exact ⟨fun h => by simp [initial] at h, ⟨by simp [initial], fun _ => rfl⟩, mss,
    initial_segments cfg recovery, initial_issBelow cfg recovery, initial_sack cfg recovery,
    initial_deferredMore cfg recovery, initial_scaleWord cfg recovery,
    initial_synText cfg recovery, initial_pendingSyn cfg recovery, bound,
    initial_probeMtu cfg recovery⟩

#print axioms step_carried
#print axioms initial_carried

private def urgentReset : Tcb :=
  { state := .synReceived, passive := true, iss := 2 ^ 32, sndUna := 2 ^ 32,
    sndNext := 2 ^ 32 + 1, sndUp := some (2 ^ 32),
    outstanding := [{ start := 2 ^ 32, syn := true }] }

/-- A passive reset exposes a queued pointer unconstrained in SYN-RECEIVED. -/
theorem reset_upQueued_counterexample :
    urgentReset.Wf ∧ urgentReset.Carried ∧ urgentReset.UpQueued ∧ urgentReset.MtuWord ∧
      (Event.segment { segment := message (rst := true) } (2 ^ 32)).IssInCycle ∧
      ¬(step urgentReset {} 0
        (.segment { segment := message (rst := true) } (2 ^ 32))).1.UpQueued := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [urgentReset, Tcb.Wf, Tcb.SentFits, Tcb.SequenceWf, Sent.length,
      Tcb.WindowWf, Tcb.WindowFits, Tcb.HeldWf, Tcb.PhaseWf, beforeEstablished,
      honoredWindow, largestWindow]
  · norm_num [urgentReset, Tcb.Carried, Tcb.Opened, Tcb.Unacked, Tcb.IssBelow,
      holdsSequence, Tcb.SackSafe, Tcb.HistOk, Tcb.DeferredNoSack, Tcb.DeferredMore,
      Tcb.ScaleWord, Tcb.SynText, Tcb.PendingSyn]
  · simp [urgentReset, Tcb.UpQueued, holdsSequence]
  · norm_num [urgentReset, Tcb.MtuWord]
  · norm_num [Event.IssInCycle]
  · intro h
    have bad := h (by decide) (2 ^ 32) (by decide)
    have next : (step urgentReset {} 0
        (.segment { segment := message (rst := true) } (2 ^ 32))).1.sndNext =
        2 ^ 32 + 1 := by decide
    rw [next] at bad
    omega

#print axioms reset_upQueued_counterexample

end TcpSpec
