import TcpEngineRefines.Events.TimeWait
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Timers.Later
import TcpEngineRefines.Timers.SetDeadline
import TcpEngineRefines.Decorate
import TcpEngineRefines.Batch
import TcpEngineSpec.Guarded
import TcpEngineRefines.Clip

/-! # A connection request (RFC 9293 section 3.9.1.1; the PENDING state)

`request_core`: the `.request` command, Mid -> Mid against the guarded
core (`TcpSpec.guardedCore`, RFC 9293 section 3.4.3's quiet time).
Blocked by quiet time it changes nothing. Otherwise a valid SYN (no RST,
no ACK, a valid envelope) offered in CLOSED moves to PENDING, keeps the
SYN, sets the PENDING deadline at now + wait and tells the application
"request"; anything else answers "invalid".

- `quiet_spec`: the engine's `quiet` is the spec's quiet-time test.
- `valid_envelope_spec`: the envelope test (RFC 1122 4.2.3.10, RFC 9293
  3.10.7.2) on the arrival's view.
- `retain_mid`: the relation in the middle of an event moves to a new
  retained SYN.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 9293 section 3.4.3: the engine's quiet test is the spec's, below the
horizon (a stored deadline stops at `far`, beyond every clock value). -/
theorem quiet_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (clock : t.now < TcpSpec.horizon) :
    rules.Tcp.quiet W.asRef W.asMut W.clone W.services s =
      ok (t.quietUntil.any (fun d => decide (t.now < d))) := by
  have hq := r.quietUntil
  have now : s.tcb.now.val = t.now := r.now
  have big : TcpSpec.horizon < far := by unfold TcpSpec.horizon far; decide
  unfold stored at hq
  unfold rules.Tcp.quiet
  cases hs : s.tcb.quiet_until <;> cases ht : t.quietUntil <;> rw [hs, ht] at hq <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hq
  · rfl
  · rename_i x d
    simp only [Option.any_some]
    congr 1
    apply decide_eq_decide.mpr
    show s.tcb.now.val < x.val ↔ t.now < d
    have inside : t.now < far := Nat.lt_trans clock big
    rw [now, hq]
    rcases Nat.le_total d far with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h]
      exact ⟨fun _ => Nat.lt_of_lt_of_le inside h, fun _ => inside⟩

/-- RFC 9293 section 3.10.7.2 and RFC 1122 section 4.2.3.10: a SYN to a
broadcast address or from an invalid source is not a valid envelope. -/
theorem valid_envelope_spec (W : World B S) (a : types.Arrival B) :
    rules.valid_envelope a = ok (TcpSpec.validEnvelope (arrival W.view a)) := by
  unfold rules.valid_envelope TcpSpec.validEnvelope
  rw [has_syn, bind_ok]
  rfl

/-- The relation in the middle of an event moves to a new retained SYN. -/
theorem retain_mid {W : World B S}
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (x : Option (types.Segment B)) (exact : ∀ y, x = some y → PayloadExact W.view y.payload)
    (formed : ∀ y, x = some y → Formed W.view y.payload.first ∧ Formed W.view y.payload.second) :
    Mid W { s with retained_syn := x } a { t with retainedSyn := x.map (segment W.view) } rel fx :=
  have o := mid.outlets
  have f := mid.frame
  have w := mid.body.window
  have bd := mid.body.board
  { mid with
    body :=
      { mid.body with
        tcb := { mid.body.tcb with }
        window := ⟨w.shape, w.runs, w.next, w.ready, w.held⟩
        board := ⟨bd.words, bd.span, bd.una, bd.marked, bd.clear, bd.count⟩
        send := by
          obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := mid.body.send
          exact ⟨base, text, rv, sv, hu, hu2, htext, ⟨c.cursor, c.packed, c.fin, c.quiet⟩⟩
        retained := rfl
        retainedExact := exact
        retainedFormed := formed }
    outlets := ⟨o.ip, o.user⟩
    frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
      f.deferFits⟩ }

/-- The PENDING state with the request's deadline. -/
def pendingTcb (t : TcpSpec.Tcb) (syn : TcpSpec.Segment) (wait : Nat) : TcpSpec.Tcb :=
  { t with state := .pending, retainedSyn := some syn, pendingUntil := some (t.now + max 0 wait) }

/-- A request taken in CLOSED: PENDING, the deadline at now + wait, the SYN
kept, "request" told. -/
theorem request_taken_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] []) (closed : t.state = .closed)
    (syn : types.Arrival B) (wait : U64)
    (exact : PayloadExact W.view syn.segment.payload)
    (formed : Formed W.view syn.segment.payload.first ∧ Formed W.view syn.segment.payload.second) :
    ∃ s', (do
        let «at» ← control.later s.tcb.now wait
        let tc ← control.Tcb.set_deadline { s.tcb with state := types.State.Pending }
          control.PENDING (some «at»)
        let self1 ← rules.Tcp.tell W.asRef W.asMut W.clone W.services
          { s with tcb := tc, retained_syn := some syn.segment } types.Notice.Request
        ok (false, self1)) = ok (false, s') ∧
      Mid W s' a (pendingTcb t (segment W.view syn.segment) wait.val) [] [.request] := by
  have r := mid.body.tcb
  obtain ⟨u, hu, huv⟩ := later_spec s.tcb.now wait
  obtain ⟨tt, h1, i1, r1⟩ := set_deadline_spec { s.tcb with state := .Pending } r.table
    control.PENDING (by rw [pending_val]; omega) (some u)
  have rows : ∀ n, TimersProofs.specDeadline tt n =
      if n = 0 then some u.val else row s.tcb n := by
    intro n
    simp only [r1, pending_val, Option.map_some, row]
  have now : s.tcb.now.val = t.now := r.now
  let t1 : TcpSpec.Tcb := { t with state := .pending, pendingUntil := some (t.now + max 0 wait.val) }
  have r' : TcbRel { s.tcb with state := .Pending, timers := tt } t1 :=
    { r with
      state := rfl
      table := i1
      pending := by
        unfold storedRow row
        rw [pending_val, rows]
        simp [huv, now, t1]
      application := by
        have h := r.application
        unfold storedRow row at h ⊢
        rw [application_val] at h ⊢
        rw [rows]; exact h
      timeWait := by
        have h := r.timeWait
        unfold storedRow row at h ⊢
        rw [time_wait_val] at h ⊢
        rw [rows]; exact h
      retransmit := by
        have h := r.retransmit
        unfold storedRow row at h ⊢
        rw [retransmit_val] at h ⊢
        rw [rows]; exact h
      ackDue := by
        have h := r.ackDue
        unfold storedRow row at h ⊢
        rw [ack_due_val] at h ⊢
        rw [rows]; exact h
      probe := by
        have h := r.probe
        unfold storedRow row at h ⊢
        rw [probe_val] at h ⊢
        rw [rows]; exact h
      override := by
        have h := r.override
        unfold storedRow row at h ⊢
        rw [override_val] at h ⊢
        rw [rows]; exact h
      keep := by
        have h := r.keep
        unfold storedRow row at h ⊢
        rw [keep_val] at h ⊢
        rw [rows]; exact h
      rtt := r.rtt.leave (by simp [t1]) }
  have k : Keeps t t1 := by constructor <;> rfl
  have m1 := mid_tcb mid r' k (SendShape.keep k (by simp [t1, closed, TcpSpec.holdsSequence]))
  have m2 := retain_mid m1 (some syn.segment) (fun y h => by cases h; exact exact)
    (fun y h => by cases h; exact formed)
  obtain ⟨s', ht, -, m3⟩ := tell_mid W m2 .Request (by simp)
  refine ⟨s', ?_, ?_⟩
  · simp only [hu, h1, bind_ok, ht]
  · simpa [pendingTcb, t1, notice] using m3

/-- RFC 9293 section 3.9.1.1 with the PENDING state, and section 3.4.3's
quiet time: `request` on the SYN as the engine holds it after the clip,
Mid -> Mid against the guarded core. -/
theorem request_arm (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (syn : types.Arrival B) (wait : U64)
    (exact : PayloadExact W.view syn.segment.payload)
    (formed : Formed W.view syn.segment.payload.first ∧ Formed W.view syn.segment.payload.second) :
    let e := TcpSpec.Event.request (arrival W.view syn) wait.val
    ∃ s', rules.Tcp.request W.asRef W.asMut W.clone W.services s syn wait =
        ok ((TcpSpec.guardedCore t c e).2.2, s') ∧
      Mid W s' a (TcpSpec.guardedCore t c e).1 (TcpSpec.guardedRelease t c e)
        (TcpSpec.guardedCore t c e).2.1 := by
  intro e
  have r := mid.body.tcb
  have clock := mid.body.clock
  unfold rules.Tcp.request
  rw [quiet_spec W s r clock, bind_ok]
  simp only [e, TcpSpec.guardedCore, TcpSpec.guardedRelease, TcpSpec.quietBlocked]
  by_cases blocked : t.quietUntil.any (fun d => decide (t.now < d)) = true
  · simp only [blocked, ↓reduceIte]
    exact ⟨s, rfl, mid⟩
  · simp only [blocked, Bool.false_eq_true, ↓reduceIte, TcpSpec.stepCore, TcpSpec.releasedBy]
    have hst : types.State.Insts.CoreCmpPartialEqState.eq s.tcb.state .Closed =
        ok (decide (t.state = .closed)) := state_is r.state
    rw [hst, valid_envelope_spec W syn, has_syn, has_rst, has_ack]
    simp only [bind_ok]
    have hsyn : (arrival W.view syn).segment.syn = syn.segment.flags.val.testBit 1 := rfl
    have hrst : (arrival W.view syn).segment.rst = syn.segment.flags.val.testBit 2 := rfl
    have hack : (arrival W.view syn).segment.ack = none ↔
        syn.segment.flags.val.testBit 4 = false := by
      simp [TcpSpec.Segment.ack, arrival, segment, flags]
    by_cases ok : t.state = .closed ∧ TcpSpec.validEnvelope (arrival W.view syn) = true ∧
        (arrival W.view syn).segment.syn = true ∧ ¬ (arrival W.view syn).segment.rst = true ∧
        (arrival W.view syn).segment.ack = none
    · obtain ⟨s', h, m⟩ := request_taken_mid W mid ok.1 syn wait exact formed
      simp only [iff_true_intro ok, ↓reduceIte]
      refine ⟨s', ?_, by simpa [pendingTcb, arrival] using m⟩
      split
      · exact h
      · rename_i hc
        exfalso
        obtain ⟨closed, env, sy, rs, ac⟩ := ok
        rw [hsyn] at sy
        rw [hrst] at rs
        simp [env, sy, rs, hack.mp ac, closed] at hc
    · obtain ⟨s', h, -, m⟩ := fail_mid W mid .Invalid (by simp)
      simp only [iff_false_intro ok, ↓reduceIte]
      refine ⟨s', ?_, by simpa [error] using m⟩
      split
      · rename_i hc
        exfalso
        apply ok
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
        exact ⟨of_decide_eq_true h1, h2, by rw [hsyn]; exact h3, by rw [hrst]; simpa using h4,
          hack.mpr (by simpa using h5)⟩
      · simp only [h, bind_ok]

/-- RFC 9293 section 3.9.1.1 with the PENDING state, and section 3.4.3's
quiet time: the `.request` command, Mid -> Mid against the guarded core.
`command_core` clips the SYN's payload first (`payload_normalize_exact`),
which keeps its octets, so the arrival means the same. -/
theorem request_core (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (c : TcpSpec.Choice) (mid : Mid W s a t [] [])
    (syn : types.Arrival B) (wait : U64)
    (exact : PayloadExact W.view syn.segment.payload) :
    let e := TcpSpec.Event.request (arrival W.view syn) wait.val
    ∃ s', rules.Tcp.command_core W.asRef W.asMut W.clone W.services s (.Request syn wait) =
        ok ((TcpSpec.guardedCore t c e).2.2, s') ∧
      Mid W s' a (TcpSpec.guardedCore t c e).1 (TcpSpec.guardedRelease t c e)
        (TcpSpec.guardedCore t c e).2.1 := by
  intro e
  obtain ⟨p, hp, he, hf1, hf2, h1, h2⟩ := payload_normalize_spec W syn.segment.payload
  have hx : PayloadExact W.view p := ⟨h1, h2, he ▸ exact.2.2⟩
  have ha : arrival W.view { syn with segment := { syn.segment with payload := p } } =
      arrival W.view syn := by
    simp only [arrival, segment, he]
  have h0 := request_arm W c mid { syn with segment := { syn.segment with payload := p } } wait hx
    ⟨hf1, hf2⟩
  simp only [ha] at h0
  simp only [e, rules.Tcp.command_core, hp, bind_ok]
  exact h0

#print axioms quiet_spec
#print axioms valid_envelope_spec
#print axioms retain_mid
#print axioms request_taken_mid
#print axioms request_arm
#print axioms request_core

end TcpEngineRefines
