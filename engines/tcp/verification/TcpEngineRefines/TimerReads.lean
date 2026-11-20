import TcpEngineRefines.SettleReads
import TcpEngineRefines.Events

/-! # Reads the timers and the dispatch make

The TCB reads `finalize`'s timers (`timers`, `probe_and_keep`,
`override_timer`), the settle and the poll take, each against the spec
function it implements, from the relation (`Body`, or `TcbRel` where that
is all it reads):

- `holds_sequence_spec` (RFC 9293 section 3.3.1), `sending_spec` (section
  3.10.2: the states that may send text), `live_spec` (RFC 6298 section 5:
  sequence space outstanding);
- `usable_right_spec` (RFC 9293 section 3.8.6.2.1 with RFC 5681 and RFC
  3042: SND.UNA plus the smaller of SND.WND and cwnd plus the limited
  transmit allowance), with the `Positions` bound on SND.UNA + SND.WND;
- `persisting_spec` (section 3.8.6.1: a zero window with text or a FIN
  waiting) and `keep_alive_eligible_spec` (section 3.8.4);
- `r2_for_spec` (section 3.8.3, MUST-23: R2, or the SYN's R2 while the head
  entry is a SYN).

`fin_ready_read` closes `FinReadyRead` (Events.lean) from `Rel` alone: the
bound `fin_ready_spec` needs is `Rel.positions`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `fin_ready` is the spec's `finReady` between steps (RFC 9293 section
3.10.4): `FinReadyRead`, with its bound from `Rel.positions`. -/
theorem fin_ready_read (W : World B S) :
    FinReadyRead W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a _ _ rel _
  exact fin_ready_spec W s a.engine.tcb rel.body rel.positions.sendWindow

/-- `is_none` of the engine's FIN position is the spec's. -/
theorem fin_none_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    core.option.Option.is_none tc.fin_seq = t.finSeq.isNone := by
  have hfin := r.finSeq
  cases h : t.finSeq with
  | none =>
    cases h' : tc.fin_seq with
    | none => rfl
    | some x => exact absurd ((hfin _).mpr ⟨x, h', rfl⟩) (by rw [h]; simp)
  | some p =>
    obtain ⟨x, hx, -⟩ := (hfin p).mp h
    rw [hx]; rfl

/-- RFC 9293 section 3.3.1: the states that hold sequence space. -/
theorem holds_sequence_spec (x : types.State) :
    control.holds_sequence x = ok (TcpSpec.holdsSequence (state x)) := by
  cases x <;> rfl

/-- RFC 9293 section 3.10.2: the states that send text (`TcpSpec.sending`). -/
theorem sending_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    control.Tcb.sending tc = ok (TcpSpec.sending t) := by
  have hst := r.state
  have hfin := fin_none_spec r
  unfold control.Tcb.sending TcpSpec.sending
  rw [← hst, ← hfin]
  cases tc.state <;> simp [state]

/-- RFC 6298 section 5: sequence space is outstanding (`TcpSpec.live`). -/
theorem live_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) :
    control.Tcb.live tc = ok (TcpSpec.live t) := by
  have una : (tc.snd_una.val : Int) = t.sndUna := r.sndUna
  have nxt : (tc.snd_next.val : Int) = t.sndNext := r.sndNext
  unfold control.Tcb.live TcpSpec.live
  rw [holds_sequence_spec, bind_ok, r.state]
  congr 2
  apply decide_eq_decide.mpr
  show tc.snd_una.val < tc.snd_next.val ↔ _
  rw [← una, ← nxt]
  exact Int.ofNat_lt.symm

/-- RFC 9293 section 3.8.6.2.1: the usable right edge, SND.UNA plus the
smaller of SND.WND and cwnd plus the limited transmit allowance. The sum
fits a word by `Positions.sendWindow`; the allowance saturates, which the
minimum with SND.WND hides, so cwnd needs no bound. -/
theorem usable_right_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (fits : t.sndUna + (t.sndWindow : Int) < 2 ^ 64) :
    ∃ x, control.Tcb.usable_right tc = ok x ∧
      (x.val : Int) = t.sndUna +
        (min t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion) : Nat) := by
  have una : (tc.snd_una.val : Int) = t.sndUna := r.sndUna
  have wnd : tc.snd_window.val = t.sndWindow := r.sndWindow
  have hc : cong tc.congestion = t.congestion := r.congestion
  obtain ⟨l, hl, hlv⟩ := TableProofs.ok_of_spec (limited_transmit_spec tc.congestion)
  have hcw : tc.congestion.cwnd.val = t.congestion.cwnd := by rw [← hc]; rfl
  rw [hc] at hlv
  have hal := core.num.U64.saturating_add_val_eq tc.congestion.cwnd l
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec
    (min64_spec tc.snd_window (core.num.U64.saturating_add tc.congestion.cwnd l))
  have wmax : tc.snd_window.val ≤ UScalar.max .U64 := by
    have := tc.snd_window.hBounds; simp only [UScalar.max, UScalarTy.numBits] at *; omega
  have hmv' : m.val = min t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion) := by
    rw [hmv, hal, hcw, hlv, ← wnd]
    omega
  have le := Nat.min_le_left t.sndWindow (t.congestion.cwnd + TcpSpec.limitedTransmit t.congestion)
  have wide : (tc.snd_una.val : Int) + (m.val : Int) < 2 ^ 64 := by rw [una, hmv']; omega
  have sum2 : tc.snd_una.val + m.val ≤ U64.max := by rw [U64.max_eq]; omega
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (U64.add_spec sum2)
  refine ⟨x, ?_, ?_⟩
  · unfold control.Tcb.usable_right
    simp only [hl, bind_ok, lift, hm, hx]
  · rw [hxv, Nat.cast_add, una, hmv']

/-- RFC 9293 section 3.8.6.1: a zero send window with text or a FIN waiting,
nothing in flight (`TcpSpec.persisting`). -/
theorem persisting_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t) :
    rules.TcpConnection.persisting W.asRef W.asMut W.clone W.services s = ok (TcpSpec.persisting t) := by
  have r := body.tcb
  obtain ⟨-, -, -, -, hlen, -⟩ := body.send
  have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have wnd : s.tcb.snd_window.val = t.sndWindow := r.sndWindow
  unfold rules.TcpConnection.persisting TcpSpec.persisting
  rw [sending_spec r, bind_ok, fin_none_spec r, r.closeQueued]
  have hu : decide (s.tcb.snd_una = s.tcb.snd_next) = decide (t.sndUna = t.sndNext) := by
    apply decide_eq_decide.mpr; rw [← una, ← nxt]
    constructor
    · intro h; rw [h]
    · intro h; exact UScalar.eq_of_val_eq (by exact_mod_cast h)
  have hn : decide (s.unsent > 0#u64) = !t.unsent.isEmpty := by
    cases h : t.unsent with
    | nil =>
      have : s.unsent.val = 0 := by rw [hlen, h]; rfl
      simp only [List.isEmpty_nil, Bool.not_true, decide_eq_false_iff_not, gt_iff_lt]
      intro lt; have : (0 : Nat) < s.unsent.val := lt; omega
    | cons _ _ =>
      have : s.unsent.val = t.unsent.length := hlen
      simp only [List.isEmpty_cons, Bool.not_false, decide_eq_true_eq, gt_iff_lt]
      show (0 : Nat) < s.unsent.val
      rw [this, h]; simp
  simp only [hu, hn]
  by_cases h0 : s.tcb.snd_window = 0#u64
  · have z : t.sndWindow = 0 := by rw [← wnd]; simp [h0]
    simp [h0, z]
  · have z : t.sndWindow ≠ 0 := by
      intro h; apply h0; apply UScalar.eq_of_val_eq; simp [wnd, h]
    simp [h0, z]

/-- RFC 9293 section 3.8.4: keep-alives only when nothing is queued or in
flight in ESTABLISHED, CLOSE-WAIT or FIN-WAIT-2 (`TcpSpec.keepAliveEligible`). -/
theorem keep_alive_eligible_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t) :
    rules.TcpConnection.keep_alive_eligible W.asRef W.asMut W.clone W.services s =
      ok (TcpSpec.keepAliveEligible t) := by
  have r := body.tcb
  obtain ⟨-, -, -, -, hlen, -⟩ := body.send
  have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have hu : decide (s.tcb.snd_una = s.tcb.snd_next) = decide (t.sndUna = t.sndNext) := by
    apply decide_eq_decide.mpr; rw [← una, ← nxt]
    constructor
    · intro h; rw [h]
    · intro h; exact UScalar.eq_of_val_eq (by exact_mod_cast h)
  have hn : decide (s.unsent = 0#u64) = t.unsent.isEmpty := by
    cases h : t.unsent with
    | nil =>
      have : s.unsent.val = 0 := by rw [hlen, h]; rfl
      simp only [List.isEmpty_nil, decide_eq_true_eq]
      exact UScalar.eq_of_val_eq this
    | cons _ _ =>
      have : s.unsent.val = t.unsent.length := hlen
      simp only [List.isEmpty_cons, decide_eq_false_iff_not]
      intro h0
      have : s.unsent.val = 0 := by rw [h0]; rfl
      rw [hlen, h] at this; simp at this
  unfold rules.TcpConnection.keep_alive_eligible TcpSpec.keepAliveEligible
  rw [← r.state, ← r.keepAlive]
  cases s.tcb.state <;> cases s.tcb.keep_alive <;> simp [state, hu, hn]

/-- RFC 9293 section 3.8.3 (MUST-23): R2 for the head entry, the SYN's R2
while the head is a SYN (`TcpSpec.r2For`). -/
theorem r2_for_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t) :
    ∃ o, rules.TcpConnection.r2_for W.asRef W.asMut W.clone W.services s = ok o ∧
      o.map (·.val) = TcpSpec.r2For t := by
  have r := body.tcb
  obtain ⟨base, text, -, view, -⟩ := body.send
  unfold rules.TcpConnection.r2_for TcpSpec.r2For
  rw [front_spec s.sent view.head, bind_ok]
  have entries := view.entries
  generalize t.outstanding = out at entries ⊢
  cases he : ringEntries s.sent with
  | nil =>
    rw [he] at entries
    cases entries
    exact ⟨s.tcb.r2, rfl, by simp [r.r2]⟩
  | cons e es =>
    rw [he] at entries
    cases entries with
    | @cons _ x _ _ hrel _ =>
      simp only [List.head?_cons, Option.any_some, hrel.syn]
      by_cases hs : x.syn = true
      · exact ⟨some s.tcb.r2_syn, by simp [hs], by simp [hs, r.r2Syn]⟩
      · exact ⟨s.tcb.r2, by simp [hs], by simp [hs, r.r2]⟩

#print axioms fin_ready_read
#print axioms sending_spec
#print axioms live_spec
#print axioms usable_right_spec
#print axioms persisting_spec
#print axioms keep_alive_eligible_spec
#print axioms r2_for_spec

end TcpEngineRefines
