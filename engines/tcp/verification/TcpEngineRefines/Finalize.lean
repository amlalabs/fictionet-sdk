import TcpEngineRefines.FinishPlain
import TcpEngineRefines.Events
import TcpEngineRefines.Reads

/-! # `finalize`, stage 1: no segment among the effects, nothing released

Fable audit D4. The translated `finalize` is `advise`, `finish_effects`,
then `timers` (`finalize_split`). `finalize_plain_spec` proves it against
`TcpSpec.step` for an event whose guarded core releases no deferred
segment and stages no segment: from the relation in the middle of the
event it gives `Rel` with the machine state that `enqueue` makes of the
spec's step.

`timers` is fork D's (`timers_spec`); it enters as the hypothesis
`TimersSpec`, the statement fork D proves (posted on the board), and
leaves when that theorem lands.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `timers` is `finalizeRest`'s TCB, every deadline as stored, and changes
nothing of the engine but its TCB (RFC 6298 section 5, RFC 9293 sections
3.8.3, 3.8.4 and 3.8.6). Fork D's `timers_spec`. -/
def TimersSpec (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t t0 : TcpSpec.Tcb)
    (base : Int) (text : List UInt8) (b : rules.Before) (c : TcpSpec.Choice),
    choice s.choice = c → Body W s t → BeforeRel base text b t0 →
    ∀ (refresh : Bool) (effects : List TcpSpec.Effect),
    ∃ tc, rules.Tcp.timers W.asRef W.asMut W.clone W.services s b refresh (TcpSpec.resent t0 t)
        (effects.any (TcpSpec.carriesAck t.rcvNext)) = ok { s with tcb := tc } ∧
      Body W { s with tcb := tc } (finalizeRest t0 c refresh (t, effects)).1

/-- Nothing released: the engine's `releasing` is 0. -/
theorem Mid.quiet {W : World B S}
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx) : s.releasing.val = 0 := by
  rcases mid.releasing with h | h
  · exact h
  · have r := mid.released
    unfold releasedFx at r
    have len := congrArg List.length r
    have hu : s.releasing = s.deferred_len := UScalar.eq_of_val_eq h
    rw [List.length_map, hu, taken_length _ _ mid.body.deferredLen mid.body.deferredFull] at len
    simp at len
    omega

/-- The advice adds no segment. -/
theorem adviceFx_plain (t0 t : TcpSpec.Tcb) : TcpSpec.Plain (adviceFx t0 t) := by
  intro e he p hp
  subst hp
  unfold adviceFx adviceIp adviceUser at he
  split at he <;> split at he <;> simp_all

/-- No effect without a segment carries an acknowledgment. -/
theorem carriesAck_plain (n : Int) : ∀ (es : List TcpSpec.Effect), TcpSpec.Plain es →
    es.any (TcpSpec.carriesAck n) = false
  | [], _ => rfl
  | e :: es, h => by
    have rest := carriesAck_plain n es (fun x hx => h x (List.mem_cons_of_mem e hx))
    cases e with
    | segment p => exact absurd rfl (h _ List.mem_cons_self p)
    | _ => simpa [TcpSpec.carriesAck] using rest

/-- The spec's step of an event with no segment and nothing released is the
rest of `finalize` over the advised TCB and the event's effects with the
advice. -/
theorem step_plain (t0 : TcpSpec.Tcb) (c : TcpSpec.Choice) (ev : TcpSpec.Event)
    {fx : List TcpSpec.Effect} (split : (TcpSpec.guardedCore t0 c ev).2.1 = [] ++ fx)
    (plain : TcpSpec.Plain fx) :
    TcpSpec.step t0 c t0.now ev =
      finalizeRest t0 c (TcpSpec.guardedCore t0 c ev).2.2
        (advised t0 (TcpSpec.guardedCore t0 c ev).1,
          fx ++ adviceFx t0 (TcpSpec.guardedCore t0 c ev).1) := by
  rw [TcpSpec.step_guarded]
  simp only [TcpSpec.advance_self]
  rw [finalize_split, split, List.nil_append, TcpSpec.finishEffects_plain]
  intro e he p hp
  rcases List.mem_append.mp he with h | h
  · exact plain e h p hp
  · exact adviceFx_plain _ _ e h p hp

/-- RFC 6298 section 5 and RFC 9293 sections 3.8.3, 3.8.4 and 3.8.6,
stage 1: the translated `finalize` after a core that released nothing and
staged no segment is the spec's step queued by `enqueue`. `after` and
`stamped` are the machine's invariants of the state after the step
(`TcpSpec.Mid`, `TcpSpec.EStamp`), which each input's `take.mid` and
`take.stamp` give. -/
theorem finalize_plain_spec (W : World B S)
    (timers : TimersSpec W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s0 s1 : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {P : TcpSpec.SocketPair} {L : UInt64} (ev : TcpSpec.Event) {fx : List TcpSpec.Effect}
    {b : rules.Before} {base : Int} {text : List UInt8}
    (rel : Rel W s0 a) (inv : TcpSpec.Mid P L a.choice a.engine)
    (near : a.engine.tcb.Within 1) (iss : ev.IssInCycle)
    (after : TcpSpec.Mid P L a.choice
      (TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ev)))
    (stamped : TcpSpec.EStamp
      (TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ev)))
    (before : BeforeRel base text b a.engine.tcb)
    (none : TcpSpec.guardedRelease a.engine.tcb a.choice ev = [])
    (split : (TcpSpec.guardedCore a.engine.tcb a.choice ev).2.1 =
      TcpSpec.guardedRelease a.engine.tcb a.choice ev ++ fx)
    (mid : Mid W s1 a (TcpSpec.guardedCore a.engine.tcb a.choice ev).1
      (TcpSpec.guardedRelease a.engine.tcb a.choice ev) fx)
    (plain : TcpSpec.Plain fx) :
    ∃ s', rules.Tcp.finalize W.asRef W.asMut W.clone W.services s1 b
        (TcpSpec.guardedCore a.engine.tcb a.choice ev).2.2 = ok s' ∧
      Rel W s'
        { a with
          engine :=
            TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ev) } := by
  set t0 := a.engine.tcb with ht0
  set r := TcpSpec.guardedCore t0 a.choice ev with hr
  rw [none] at split mid
  have room := TcpSpec.guarded_room_of (by rw [none]; exact split)
  -- `advise`
  obtain ⟨s2, hadv, m2⟩ := advise_spec W mid before (by omega)
  have quiet2 : s2.releasing.val = 0 := m2.quiet
  obtain ⟨le2, full2, hfx2⟩ := m2.staged
  have items : (taken s2.fx s2.fx_len).map (effect W.view) = fx ++ adviceFx t0 r.1 := hfx2.symm
  have plainAll : TcpSpec.Plain (fx ++ adviceFx t0 r.1) := by
    intro e he p hp
    rcases List.mem_append.mp he with h | h
    · exact plain e h p hp
    · exact adviceFx_plain _ _ e h p hp
  have itemsPlain := plain_of_effects W.view _ (by rw [items]; exact plainAll)
  -- The spec's step and its queues.
  have hstep := step_plain t0 a.choice ev split plain
  set e' := TcpSpec.enqueue a.engine (TcpSpec.step t0 a.choice t0.now ev) with he'
  have tcbEq : e'.tcb = (TcpSpec.step t0 a.choice t0.now ev).1 :=
    TcpSpec.enqueue_tcb_clear _ _ inv.clear
  have effEq : (TcpSpec.step t0 a.choice t0.now ev).2 = fx ++ adviceFx t0 r.1 := by
    rw [hstep]; rfl
  obtain ⟨qIp, qUser⟩ := TcpSpec.enqueue_plain a.engine (TcpSpec.step t0 a.choice t0.now ev)
    (by rw [effEq]; exact plainAll)
  rw [effEq] at qIp qUser
  obtain ⟨xs, hxs, qxs⟩ := m2.outlets.ip
  obtain ⟨ys, hys, qys⟩ := m2.outlets.user
  have pair : a.engine.pair = W.pair := m2.frame.pair
  have ipView : (xs ++ (taken s2.fx s2.fx_len).flatMap fxIp).map (ipOutput W.view W.pair) =
      e'.ipQueue := by
    rw [List.map_append, flatMap_ip_view, items, ← qxs, ← pair]
    exact qIp.symm
  have userView : (ys ++ (taken s2.fx s2.fx_len).flatMap fxUser).map (notice W.view) =
      e'.userQueue := by
    rw [List.map_append, flatMap_user_view W.view _ itemsPlain, items, ← qys]
    exact qUser.symm
  have caps := TcpSpec.enqueue_capacity a.engine (TcpSpec.step t0 a.choice t0.now ev)
  have fits := after.fits
  have ipRoom : xs.length + ((taken s2.fx s2.fx_len).flatMap fxIp).length ≤ IPQ.val := by
    have h := congrArg List.length ipView
    rw [List.length_map, List.length_append] at h
    have c1 : e'.ipCapacity = IPQ.val := by rw [caps.1]; exact m2.frame.ipCapacity
    have f1 := fits.1
    omega
  have userRoom : ys.length + ((taken s2.fx s2.fx_len).flatMap fxUser).length ≤ USERQ.val := by
    have h := congrArg List.length userView
    rw [List.length_map, List.length_append] at h
    have c2 : e'.userCapacity = USERQ.val := by rw [caps.2.1]; exact m2.frame.userCapacity
    have f2 := fits.2
    omega
  -- `finish_effects`
  obtain ⟨ip', user', fx', hfin, hip', huser'⟩ := finish_effects_plain W s2 b xs ys quiet2 le2
    full2 itemsPlain hxs hys ipRoom userRoom
  -- `timers`
  let s3 := { s2 with ip := ip', user := user', fx := fx', fx_len := 0#usize }
  have b2 := m2.body
  have b3 : Body W s3 (advised t0 r.1) :=
    ⟨b2.tcb, b2.window, b2.send, b2.gather, b2.board, b2.deferredLen, b2.deferredFull, b2.deferred,
      b2.retained, b2.retainedExact, b2.options, b2.sentCapacity, b2.clock, b2.recvFits, b2.sackFits⟩
  obtain ⟨tc, htim, b4⟩ := timers s3 (advised t0 r.1) t0 base text b a.choice m2.frame.choice b3
    before r.2.2 (fx ++ adviceFx t0 r.1)
  have resentEq : TcpSpec.resent t0 (advised t0 r.1) = TcpSpec.resent t0 r.1 := rfl
  rw [resentEq, carriesAck_plain _ _ plainAll] at htim
  refine ⟨{ s3 with tcb := tc }, ?_, ?_⟩
  · unfold rules.Tcp.finalize
    simp only [hadv, bind_ok, uncurry, hfin]
    exact htim
  · have body : Body W { s3 with tcb := tc } e'.tcb := by
      rw [tcbEq, hstep]; exact b4
    have f := m2.frame
    exact
      { body := body
        outlets := ⟨⟨_, hip', ipView.symm⟩, ⟨_, huser', userView.symm⟩⟩
        frame := ⟨(TcpSpec.enqueue_queues _ _).1.trans f.pair, by rw [caps.1]; exact f.ipCapacity,
          by rw [caps.2.1]; exact f.userCapacity, by rw [caps.2.2]; exact f.batchReserve, f.choice,
          f.serves, f.recv, f.deferFits⟩
        idle := ⟨rfl, quiet2⟩
        owed := m2.owed
        stale := TcpSpec.Stamps.Stamped.stale stamped.1.1
        positions := by
          have m := TcpSpec.step_moves a.choice t0.now inv.wf.1 rel.positions iss
          rw [← tcbEq] at m
          exact (TcpSpec.positions_step near (by omega) rel.positions after.wf.1 m).1 }

#print axioms finalize_plain_spec

end TcpEngineRefines
