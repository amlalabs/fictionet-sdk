import Http3EngineRefines.Top
import Http3EngineRefines.Opened
import Http3EngineRefines.Retire

/-! # Every event

`handle_refines`: for every related state and every event, the translated
`Http3.handle` either refuses and leaves the engine as it was, or takes a
step of the spec's `Step` relation to a state related to the result. The
spec's `Step` asks for a live connection that is ready for the event
(`InputReady`); `ready_spec` shows the engine's own check gives that, with
room for the two commands and two notifications any transition queues. -/

open Aeneas Aeneas.Std Result
open TableProofs (Distinct ok_of_spec)
open fictionet_engine_http3 (Http3)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

theorem usize_sub (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hv⟩

/-- The event a peer stream delivers waits for early data to resolve. -/
def peerInput : fictionet_engine_http3.Event → Bool
  | .PeerOpen _ | .Prefix .. | .Finish _ | .Reset .. | .Stop .. => true
  | _ => false

/-- Under a restart only the restart, closure and abort are taken. -/
def restartInput : fictionet_engine_http3.Event → Bool
  | .EarlyRestarted .. | .TransportClosed _ | .AbortConnection => true
  | _ => false

theorem input_ready_iff (h : Rel c s a) (ev : fictionet_engine_http3.Event) (e : Http3Engine.Event)
    (he : EventRel ev e) :
    Http3Engine.InputReady c a e ↔
      match s.restart_pending with
      | some _ => restartInput ev = true
      | none => peerInput ev = false ∨ c.role = .server ∨ s.early_pending = false := by
  unfold Http3Engine.InputReady
  rw [h.restart, ← h.early]
  cases hp : s.restart_pending <;>
    cases ev <;> simp only [EventRel] at he <;>
    first
      | (obtain ⟨_, _, he⟩ := he; subst he; simp [restartInput, peerInput])
      | (subst he; simp [restartInput, peerInput])

/-- The engine's readiness check: it takes the event exactly when the
connection is live, there is room for two commands and two notifications,
and the spec's `InputReady` holds. -/
theorem ready_spec (h : Rel c s a) (ev : fictionet_engine_http3.Event) (e : Http3Engine.Event)
    (he : EventRel ev e) :
    ∃ r, Http3.ready s ev = ok r ∧ (r = true ↔ a.closed = false ∧
      a.lower.length + 2 ≤ LOWER.val ∧ a.upper.length + 2 ≤ UPPER.val ∧
      Http3Engine.InputReady c a e) := by
  obtain ⟨xs, hxs, hxa, hxl⟩ := lower_length h
  obtain ⟨ys, hys, hya, hyl⟩ := upper_length h
  obtain ⟨nl, hnl, hnlv⟩ := Http3DequeProofs.len_spec s.lower xs hxs
  obtain ⟨nu, hnu, hnuv⟩ := QueueProofs.len_spec s.upper ys hys
  have hready := input_ready_iff h ev e he
  unfold Http3.ready
  split
  · rename_i hcl
    refine ⟨false, rfl, ⟨(fun e => by cases e), fun ⟨hc, _⟩ => ?_⟩⟩
    rw [h.closed, hcl] at hc; cases hc
  · rename_i hcl
    have closed : a.closed = false := by rw [h.closed]; simpa using hcl
    simp only [hnl, bind_ok]
    split
    · rename_i hgl
      have := (UScalar.lt_equiv LOWER nl).mp hgl
      exact ⟨false, rfl, ⟨(fun e => by cases e), fun ⟨_, hr, _⟩ => by omega⟩⟩
    · rename_i hgl
      simp only [hnu, bind_ok]
      split
      · rename_i hgu
        have := (UScalar.lt_equiv UPPER nu).mp hgu
        exact ⟨false, rfl, ⟨(fun e => by cases e), fun ⟨_, _, hr, _⟩ => by omega⟩⟩
      · rename_i hgu
        have hgl' : nl.val ≤ LOWER.val := by
          have := (UScalar.lt_equiv LOWER nl).not.mp hgl; omega
        have hgu' : nu.val ≤ UPPER.val := by
          have := (UScalar.lt_equiv UPPER nu).not.mp hgu; omega
        obtain ⟨dl, hdl, hdlv⟩ := usize_sub LOWER nl hgl'
        obtain ⟨du, hdu, hduv⟩ := usize_sub UPPER nu hgu'
        simp only [hdl, hdu, bind_ok]
        split
        · rename_i hroom
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hroom
          have rl : 2 ≤ dl.val := (UScalar.le_equiv _ _).mp hroom.1
          have ru : 2 ≤ du.val := (UScalar.le_equiv _ _).mp hroom.2
          have roomL : a.lower.length + 2 ≤ LOWER.val := by omega
          have roomU : a.upper.length + 2 ≤ UPPER.val := by omega
          cases hp : s.restart_pending with
          | some p =>
            rw [hp] at hready
            refine ⟨restartInput ev, (by cases ev <;> rfl),
              ⟨fun hr => ⟨closed, roomL, roomU, hready.mpr hr⟩, fun ⟨_, _, _, r⟩ => hready.mp r⟩⟩
          | none =>
            rw [hp, h.config.role] at hready
            cases ev <;> simp only [client_spec, bind_ok] <;> refine ⟨_, rfl, ?_⟩ <;>
              constructor <;>
              first
                | (intro hr
                   exact ⟨closed, roomL, roomU, hready.mpr (by
                     cases hcr : s.config.role <;> simp_all [peerInput, role])⟩)
                | (intro ⟨_, _, _, r⟩
                   have := hready.mp r
                   cases hcr : s.config.role <;> simp_all [peerInput, role])
        · rename_i hroom
          refine ⟨false, rfl, ⟨(fun e => by cases e), fun ⟨_, hr1, hr2, _⟩ => absurd ?_ hroom⟩⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          have two : (2#usize : Usize).val = 2 := rfl
          exact ⟨(UScalar.le_equiv _ _).mpr (by omega), (UScalar.le_equiv _ _).mpr (by omega)⟩


/-- A transition the engine took is a step of `Step`; a refusal leaves
the engine unchanged. -/
theorem took_step_of (closed : a.closed = false) {e : Http3Engine.Event} (ready : Http3Engine.InputReady c a e)
    {b : Bool} {s' : Engine ROWS LOWER UPPER} (t : Took c s a e b s') :
    (b = true → ∃ a', Http3Engine.Step c a e a' ∧ Rel c s' a') ∧ (b = false → s' = s) := by
  refine ⟨fun hb => ?_, t.2⟩
  obtain ⟨a', core, rel⟩ := t.1 hb
  exact ⟨a', step_of_core closed ready core rel, rel⟩

theorem no_restart (ready : Http3Engine.InputReady c a e) (hn : ∀ p, a.restartPending = some p →
    Http3Engine.InputReady c a e → False) : a.restartPending = none := by
  cases hp : a.restartPending with
  | none => rfl
  | some p => exact absurd ready (hn p hp)

/-- Each event the engine is ready for, dispatched. -/
theorem dispatch_took (h : Rel c s a) (closed : a.closed = false)
    (roomL : a.lower.length + 2 ≤ LOWER.val) (roomU : a.upper.length + 2 ≤ UPPER.val)
    (ev : fictionet_engine_http3.Event) (e : Http3Engine.Event) (he : EventRel ev e)
    (ready : Http3Engine.InputReady c a e) :
    ∃ b s', Http3.dispatch s ev = ok (b, s') ∧ Took c s a e b s' := by
  have hcl : s.closed = false := by rw [← h.closed]; exact closed
  have hn : (∀ p, a.restartPending = some p → Http3Engine.InputReady c a e → False) →
      a.restartPending = none := no_restart ready
  have rl : a.lower.length < LOWER.val := by omega
  have ru : a.upper.length < UPPER.val := by omega
  cases ev with
  | SendOpportunity =>
    subst he
    obtain ⟨s', hs', t⟩ := send_took h rl
      (hn fun p hp r => by simp [Http3Engine.InputReady, hp] at r)
    exact ⟨true, s', by simp only [Http3.dispatch, hs', bind_ok], t⟩
  | OpenQpack k =>
    subst he
    obtain ⟨b, s', hs', t⟩ := open_qpack_took h rl
      (hn fun p hp r => by simp [Http3Engine.InputReady, hp] at r) k
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Allocate d =>
    subst he
    obtain ⟨b, s', hs', t⟩ := allocate_took h rl d
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | AbandonAllocation d w =>
    subst he
    obtain ⟨b, s', hs', t⟩ := abandon_took h rl d w
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | RetireStream w =>
    subst he
    obtain ⟨b, s', hs', t⟩ := retire_took h w
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Opened r w =>
    subst he
    have hnr : a.restartPending = none :=
      hn fun p hp r => by simp [Http3Engine.InputReady, hp] at r
    simp only [Http3.dispatch, Http3.opened, critical_of_ticket_spec, bind_ok]
    split
    · obtain ⟨b, s', hs', t⟩ := application_opened_took h ru r w
      exact ⟨b, s', hs', t⟩
    · rename_i k hk
      obtain ⟨b, s', hs', t⟩ := critical_opened_took h roomL hnr k r (critical_of_ticket_some hk) w
      exact ⟨b, s', hs', t⟩
  | OpenFailed r k =>
    subst he
    obtain ⟨b, s', hs', t⟩ := open_failed_took h rl ru r k
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | PeerOpen w =>
    subst he
    obtain ⟨b, s', hs', t⟩ := peer_open_took h rl ru w
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Prefix w k stop =>
    subst he
    obtain ⟨b, s', hs', t⟩ := prefix_took h rl ru w k stop
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | UnknownData w n =>
    obtain ⟨bytes, hlen, he⟩ := he
    subst he
    obtain ⟨b, s', hs', t⟩ := unknown_data_took h rl ru w n bytes hlen
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Finish w =>
    subst he
    obtain ⟨b, s', hs', t⟩ := finish_took h rl ru w
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Reset w err =>
    subst he
    obtain ⟨b, s', hs', t⟩ := reset_took h rl ru w err
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Stop w err =>
    subst he
    obtain ⟨b, s', hs', t⟩ := stop_took h rl ru w err
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Tick now =>
    subst he
    obtain ⟨b, s', hs', t⟩ := tick_took h now
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | TransportActivity =>
    subst he
    exact ⟨true, _, by simp only [Http3.dispatch], activity_took h⟩
  | EarlyOutcome epoch accepted =>
    subst he
    obtain ⟨b, s', hs', t⟩ := early_outcome_took h ru (by omega) epoch accepted
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | EarlyRestarted old new =>
    subst he
    obtain ⟨b, s', hs', t⟩ := early_restarted_took h hcl old new
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Excessive =>
    subst he
    obtain ⟨b, s', hs', t⟩ := excessive_took h rl ru
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | Keepalive =>
    subst he
    obtain ⟨b, s', hs', t⟩ := keepalive_took h rl
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | IdleClose =>
    subst he
    obtain ⟨b, s', hs', t⟩ := idle_close_took h roomU
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | GracefulClose =>
    subst he
    exact ⟨false, s, by simp only [Http3.dispatch], took_refused⟩
  | AbortConnection =>
    subst he
    obtain ⟨s', hs', t⟩ := abort_took h rl ru
    exact ⟨true, s', by simp only [Http3.dispatch, hs', bind_ok], t⟩
  | TransportClosed k =>
    subst he
    obtain ⟨b, s', hs', t⟩ := transport_closed_took h roomU k
    exact ⟨b, s', by simp only [Http3.dispatch]; exact hs', t⟩
  | OriginInvalid =>
    subst he
    obtain ⟨s', hs', t⟩ := origin_took h ru
    exact ⟨true, s', by simp only [Http3.dispatch, hs', bind_ok], t⟩
  | ServiceUnavailable =>
    subst he
    obtain ⟨s', hs', t⟩ := fallback_took h ru
    exact ⟨true, s', by simp only [Http3.dispatch, hs', bind_ok], t⟩

/-- **Refinement.** For every state related to a spec connection and every
event related to a spec event, `Http3.handle` either refuses and leaves the
engine as it was, or takes a step of the spec's `Step` relation to a state
related to the result. -/
theorem handle_refines (h : Rel c s a) (ev : fictionet_engine_http3.Event) (e : Http3Engine.Event)
    (he : EventRel ev e) :
    ∃ b s', Http3.handle s ev = ok (b, s') ∧
      (b = true → ∃ a', Http3Engine.Step c a e a' ∧ Rel c s' a') ∧ (b = false → s' = s) := by
  obtain ⟨r, hr, hready⟩ := ready_spec h ev e he
  unfold Http3.handle
  rw [hr]
  simp only [bind_ok]
  cases r with
  | false => exact ⟨false, s, rfl, (fun e => by cases e), fun _ => rfl⟩
  | true =>
    obtain ⟨closed, roomL, roomU, ready⟩ := hready.mp rfl
    obtain ⟨b, s', hd, t⟩ := dispatch_took h closed roomL roomU ev e he ready
    exact ⟨b, s', by simpa using hd, took_step_of closed ready t⟩

end Http3EngineRefines
