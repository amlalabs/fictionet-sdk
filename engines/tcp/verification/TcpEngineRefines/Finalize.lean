import TcpEngineRefines.FinishPlain
import TcpEngineRefines.Events
import TcpEngineRefines.Reads
import TcpEngineRefines.Timers.Finalize
import TcpEngineRefines.Trunk.FinishEffects
import TcpEngineRefines.Contracts

/-! # `finalize`, stage 1: no segment among the effects, nothing released

Fable audit D4. The translated `finalize` is `advise`, `finish_effects`,
then `timers` (`finalize_split`). `finalize_plain_spec` proves it against
`TcpSpec.step` for an event whose guarded core releases no deferred
segment and stages no segment: from the relation in the middle of the
event it gives `Rel` with the machine state that `enqueue` makes of the
spec's step.

`timers` is fork D's `timers_spec`. Its premises come from the frame
(`Frame.serves`) and from the TCB after the step: `finalizeRest` keeps
the held text, RCV.NXT, SND.UNA and SND.WND, so `Tcb.HeldWf` and
`Positions.sendWindow` of the step's TCB are those of the TCB `timers`
reads.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- Nothing released: the engine's `releasing` is 0. -/
theorem Mid.quiet {W : World B S}
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx) : s.releasing.val = 0 := by
  rcases mid.releasing with h | h
  · exact h
  · obtain ⟨h, full⟩ := h
    have r := mid.released
    unfold releasedFx at r
    have len := congrArg List.length r
    have hu : s.releasing = s.deferred_len := UScalar.eq_of_val_eq h
    rw [List.length_map, hu, taken_length _ _ mid.body.deferredLen full] at len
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
  obtain ⟨le2, full2, hfx2, -⟩ := m2.staged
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
    ⟨b2.tcb, b2.window, b2.send, b2.gather, b2.board, b2.deferredLen, b2.deferredFull, b2.deferred, b2.deferredExact,
      b2.retained, b2.retainedExact, b2.retainedFormed, b2.options, b2.sentCapacity, b2.clock, b2.recvFits, b2.sackFits⟩
  -- The step's TCB: `finalizeRest` over the advised one, which it keeps
  -- the held text, RCV.NXT, SND.UNA and SND.WND of.
  have rest : e'.tcb =
      (finalizeRest t0 a.choice r.2.2 (advised t0 r.1, fx ++ adviceFx t0 r.1)).1 := by
    rw [tcbEq, hstep]
  have moves := TcpSpec.step_moves a.choice t0.now inv.wf.1 rel.positions iss
  rw [← tcbEq] at moves
  have pos' := TcpSpec.positions_step near (by omega) rel.positions after.wf.1 moves
  have above : ∀ e ∈ (advised t0 r.1).held, (advised t0 r.1).rcvNext < e.1 := by
    have h := after.wf.1.2.2.1.2.2.2.2.1
    rw [rest] at h
    exact fun e he => (h e he).1
  have fitsW : (advised t0 r.1).sndUna + ((advised t0 r.1).sndWindow : Int) < 2 ^ 64 := by
    have h := pos'.1.sendWindow
    rw [rest] at h
    exact h
  obtain ⟨tc, htim, b4⟩ := timers_spec W (s := s3) (t := advised t0 r.1) a.choice m2.frame.choice b3
    m2.frame.serves before r.2.2 (fx ++ adviceFx t0 r.1) above fitsW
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
        positions := pos'.1 }

#print axioms finalize_plain_spec


/-! # `finalize`, stage 2: any event

`finalize_facts_spec` is `FinalizeContract` (Contracts.lean) over the spec
facts of the fold (`FinalizeFacts`): the translated
`finalize` after any event's guarded core is the spec's step queued by
`enqueue`. The advice (`advise_spec`), then `finish_effects`
(`finish_effects_spec`: the release loop, the staged loop, and the
piggyback filter), then `timers` (`timers_spec`), and the queues `enqueue`
builds (`enqueue_split`).
-/

/-- With no TIME-WAIT TCB saved, `enqueue` appends `enqueue`'s items for each
effect to the queues it starts from. -/
theorem enqueue_split (E : TcpSpec.Engine) (q : TcpSpec.Tcb) (es : List TcpSpec.Effect)
    (clear : E.previousTimeWait = none) :
    (TcpSpec.enqueue E (q, es)).ipQueue = E.ipQueue ++ es.flatMap (ipOf E.pair E.tcb q) ∧
      (TcpSpec.enqueue E (q, es)).userQueue = E.userQueue ++ es.flatMap TcpSpec.plainUser := by
  unfold TcpSpec.enqueue
  dsimp only
  rw [clear]
  have h1 : ∀ init : TcpSpec.Engine, init.ipQueue = E.ipQueue → init.userQueue = E.userQueue →
      (es.foldl (fun out effect => match effect with
        | .segment p =>
          let p := { p with header := { p.header with
            srcPort := E.pair.localSocket.port, dstPort := E.pair.remoteSocket.port } }
          let packet : TcpSpec.Outgoing := {
            pair := E.pair, segment := p,
            diffserv := q.diffserv, ttl := q.ttl, sourceRoute := q.sourceRoute,
            dontFragment := true,
            pathMtuLimit := ((q.outstanding.find? (fun s => TcpSpec.wireSeq s.start == p.seq)).bind
              (fun s => s.probeMtu)).getD q.pathMtu,
            ecn := if q.ecnActive && TcpSpec.newData E.tcb q p then 2 else 0 }
          { out with ipQueue := out.ipQueue ++ [.send packet] }
        | .negativeAdvice => { out with ipQueue := out.ipQueue ++ [.negativeAdvice E.pair] }
        | .pathDiscovery => { out with ipQueue := out.ipQueue ++ [.discoverPath E.pair] }
        | .pathAck ack => { out with ipQueue := out.ipQueue ++ [.pathAck E.pair ack] }
        | other => { out with userQueue := out.userQueue ++ [other] }) init).ipQueue =
          E.ipQueue ++ es.flatMap (ipOf E.pair E.tcb q) ∧
      (es.foldl (fun out effect => match effect with
        | .segment p =>
          let p := { p with header := { p.header with
            srcPort := E.pair.localSocket.port, dstPort := E.pair.remoteSocket.port } }
          let packet : TcpSpec.Outgoing := {
            pair := E.pair, segment := p,
            diffserv := q.diffserv, ttl := q.ttl, sourceRoute := q.sourceRoute,
            dontFragment := true,
            pathMtuLimit := ((q.outstanding.find? (fun s => TcpSpec.wireSeq s.start == p.seq)).bind
              (fun s => s.probeMtu)).getD q.pathMtu,
            ecn := if q.ecnActive && TcpSpec.newData E.tcb q p then 2 else 0 }
          { out with ipQueue := out.ipQueue ++ [.send packet] }
        | .negativeAdvice => { out with ipQueue := out.ipQueue ++ [.negativeAdvice E.pair] }
        | .pathDiscovery => { out with ipQueue := out.ipQueue ++ [.discoverPath E.pair] }
        | .pathAck ack => { out with ipQueue := out.ipQueue ++ [.pathAck E.pair ack] }
        | other => { out with userQueue := out.userQueue ++ [other] }) init).userQueue =
          E.userQueue ++ es.flatMap TcpSpec.plainUser := by
    intro init hi hu
    refine ⟨?_, ?_⟩
    · rw [TcpSpec.foldl_appends (fun out : TcpSpec.Engine => out.ipQueue) (ipOf E.pair E.tcb q)
        (fun _ => True) _ (fun b e _ => by cases e <;> simp [ipOf, TcpSpec.plainIp, packetOf])
        _ _ (fun _ _ => trivial), hi]
    · rw [TcpSpec.foldl_appends (fun out : TcpSpec.Engine => out.userQueue) TcpSpec.plainUser
        (fun _ => True) _ (fun b e _ => by cases e <;> simp [TcpSpec.plainUser])
        _ _ (fun _ _ => trivial), hu]
  by_cases h2 : E.tcb.state = .synReceived ∧ q.state = .listen
  · have h1' : ¬ (E.tcb.state = .timeWait ∧ q.state = .synReceived) := by
      rintro ⟨a, -⟩
      rw [h2.1] at a
      cases a
    rw [ite_eq_left h2, ite_eq_right h1']
    exact h1 _ rfl rfl
  · rw [ite_eq_right h2]
    exact h1 _ rfl rfl

theorem ipOf_length (p1 p2 : TcpSpec.SocketPair) (b1 b2 t1 t2 : TcpSpec.Tcb) (e : TcpSpec.Effect) :
    (ipOf p1 b1 t1 e).length = (ipOf p2 b2 t2 e).length := by
  cases e <;> rfl

theorem flatMap_ipOf_length (p1 p2 : TcpSpec.SocketPair) (b1 b2 t1 t2 : TcpSpec.Tcb) :
    ∀ es : List TcpSpec.Effect,
      (es.flatMap (ipOf p1 b1 t1)).length = (es.flatMap (ipOf p2 b2 t2)).length
  | [] => rfl
  | e :: es => by
    simp only [List.flatMap_cons, List.length_append, ipOf_length p1 p2 b1 b2 t1 t2 e,
      flatMap_ipOf_length p1 p2 b1 b2 t1 t2 es]

/-- `finalizeRest` keeps the fields the loops read. -/
theorem FoldKeeps.rest {st u : TcpSpec.Tcb} (k : FoldKeeps st u) (before : TcpSpec.Tcb)
    (c : TcpSpec.Choice) (refresh : Bool) (es : List TcpSpec.Effect) :
    FoldKeeps st (finalizeRest before c refresh (u, es)).1 :=
  ⟨k.held, k.rcvNext, k.rcvWindow, k.receiveScale, k.outstanding, k.sndUna, k.sndNext,
    k.sndWindow, k.sendCapacity, k.diffserv, k.ttl, k.sourceRoute, k.ecnActive, k.pathMtu⟩

/-- The spec facts of the fold that `FinalizeContract`'s premises give
through the spec service's lemmas (T0's 02:47 item 4 and 03:00): SND.NXT
below `2^63`, the path MTU and probe sizes in 32 bits, every segment of
the core's effects short and sent from SND.NXT at least `2^32`, and every
released segment one that carries an ACK with text, SYN or FIN. -/
structure FinalizeFacts (t : TcpSpec.Tcb) (rel fx : List TcpSpec.Effect) : Prop where
  high : t.sndNext < 2 ^ 63
  mtu : t.pathMtu < 2 ^ 32
  probes : ∀ e ∈ t.outstanding, ∀ m, e.probeMtu = some m → m < 2 ^ 32
  short : ∀ p, TcpSpec.Effect.segment p ∈ rel ++ fx → p.data.length < 2 ^ 33
  sent : ∀ p, TcpSpec.Effect.segment p ∈ rel ++ fx → p.rst = false →
    0 < TcpSpec.segmentLength p → 2 ^ 32 ≤ t.sndNext
  more : ∀ e ∈ rel, carriesMore e = true

/-- No advice is a segment. -/
theorem adviceFx_no_segment (t0 t : TcpSpec.Tcb) (p : TcpSpec.Segment) :
    TcpSpec.Effect.segment p ∉ adviceFx t0 t := fun h => adviceFx_plain t0 t _ h p rfl

/-- RFC 6298 section 5 and RFC 9293 sections 3.8.3, 3.8.4, 3.8.6 and
3.10.7.4, both sides, for any event: the translated `finalize` after the
event's guarded core is the spec's step queued by `enqueue`. The spec
facts of the fold are `FinalizeFacts`. -/
theorem finalize_facts_spec (W : World B S)
    {s1 : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {P : TcpSpec.SocketPair} {L : UInt64} {time : Nat} {ev : TcpSpec.Event}
    {fx : List TcpSpec.Effect} {b : rules.Before} {base : Int} {text : List UInt8}
    (inv : TcpSpec.Mid P L a.choice a.engine)
    (after : TcpSpec.Mid P L a.choice
      (TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice time ev)))
    (stamped : TcpSpec.EStamp
      (TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice time ev)))
    (before : BeforeRel base text b (TcpSpec.advance a.engine.tcb time))
    (split : (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).2.1 =
      TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb time) a.choice ev ++ fx)
    (mid : Mid W s1 a (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).1
      (TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb time) a.choice ev) fx)
    (settled : Settled (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).1)
    (facts : FinalizeFacts (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).1
      (TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb time) a.choice ev) fx) :
    ∃ s', rules.Tcp.finalize W.asRef W.asMut W.clone W.services s1 b
        (TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev).2.2 = ok s' ∧
      Rel W s' { a with
        engine := TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice time ev) } := by
  set t0 := TcpSpec.advance a.engine.tcb time with ht0
  set r := TcpSpec.guardedCore t0 a.choice ev with hr
  set rel := TcpSpec.guardedRelease t0 a.choice ev with hrel
  have room := TcpSpec.guarded_room_of split
  -- `advise`
  obtain ⟨s2, hadv, m2⟩ := advise_spec W mid before (by omega)
  set st := advised t0 r.1 with hst
  obtain ⟨le2, full2, hfx2, built2⟩ := m2.staged
  have es : finishFx W s2 = rel ++ (fx ++ adviceFx t0 r.1) := by
    unfold finishFx
    rw [← m2.released, ← hfx2]
  have hstep : TcpSpec.step a.engine.tcb a.choice time ev =
      finalizeRest t0 a.choice r.2.2 (TcpSpec.finishEffects t0 st (finishFx W s2)) := by
    rw [TcpSpec.step_guarded]
    show TcpSpec.finalize t0 a.choice r.2.2 r.1 r.2.1 = _
    rw [finalize_split, split, es, List.append_assoc]
  -- The fold's start.
  obtain ⟨wf, pos, -, -, -, -, sack, -, S0, Y0, D0, side⟩ := settled
  have posSt : Positions st := ⟨pos.base, pos.rcvHigh, pos.window, pos.scale, pos.sendCapacity,
    pos.sendEnd, pos.sendWindow, pos.peerWindow⟩
  have chain : ∃ lo hi, TcpSpec.SendReach.Chain lo hi st.outstanding ∧ st.sndUna ≤ lo ∧
      hi < 2 ^ 64 := by
    cases hh : TcpSpec.holdsSequence r.1.state
    · refine ⟨st.sndUna, st.sndUna, ?_, le_rfl, ?_⟩
      · show TcpSpec.SendReach.Chain _ _ r.1.outstanding
        rw [side.idle hh]
        rfl
      · have := pos.sendWindow; show r.1.sndUna < 2 ^ 64; omega
    · refine ⟨st.sndUna, st.sndNext, side.chain hh, le_rfl, ?_⟩
      have := pos.sendEnd; show r.1.sndNext < 2 ^ 64; omega
  have start : Start st := by
    obtain ⟨lo, hi, ch, hlo, hhi⟩ := chain
    exact ⟨posSt, fun e he => wf.2.2.1.heldNear e he, ⟨lo, hi, ch, hlo, hhi⟩, facts.high,
      (chain_rise lo hi _ ch).1, facts.mtu, facts.probes⟩
  have g : Going W st s2 st :=
    ⟨m2.body, m2.frame.serves, FoldKeeps.refl st, le_rfl, fun h hh => sack.1 h hh⟩
  -- The segments the loops take.
  have segs : ∀ p, rules.Fx.Segment p ∈ taken s2.fx s2.fx_len → SegOk W st p := by
    intro p hp
    have hm : TcpSpec.Effect.segment (segment W.view p) ∈ rel ++ fx := by
      have h1 : TcpSpec.Effect.segment (segment W.view p) ∈ fx ++ adviceFx t0 r.1 := by
        rw [hfx2]; exact List.mem_map_of_mem hp
      rcases List.mem_append.mp h1 with h | h
      · exact List.mem_append_right _ h
      · exact absurd h (adviceFx_no_segment _ _ _)
    exact ⟨(built2 p hp).2, (built2 p hp).1, facts.short _ hm, facts.sent _ hm⟩
  have rsegs : ∀ p ∈ taken s2.deferred s2.releasing, SegOk W st p := by
    intro p hp
    have hm : TcpSpec.Effect.segment (segment W.view p) ∈ rel ++ fx := by
      apply List.mem_append_left
      rw [m2.released]
      exact List.mem_map_of_mem hp
    have hb : Built W.view p := by
      apply m2.body.deferredExact
      rcases m2.releasing with h | ⟨h, -⟩
      · rw [taken_zero_len _ h] at hp; cases hp
      · rw [show s2.deferred_len = s2.releasing from (UScalar.eq_of_val_eq h).symm]; exact hp
    exact ⟨hb.2, hb.1, facts.short _ hm, facts.sent _ hm⟩
  have more : ∀ e ∈ releasedFx W s2, carriesMore e = true := by
    rw [← m2.released]; exact facts.more
  -- The spec's queues and their room.
  set e' := TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice time ev) with he'
  set fe := TcpSpec.finishEffects t0 st (finishFx W s2) with hfe
  have tcbEq : e'.tcb = (finalizeRest t0 a.choice r.2.2 fe).1 := by
    rw [he', TcpSpec.enqueue_tcb_clear _ _ inv.clear, hstep]
  have effEq : (TcpSpec.step a.engine.tcb a.choice time ev).2 = fe.2 := by rw [hstep]; rfl
  have split' : TcpSpec.step a.engine.tcb a.choice time ev =
      ((TcpSpec.step a.engine.tcb a.choice time ev).1, fe.2) := Prod.ext rfl effEq
  obtain ⟨qIp, qUser⟩ := enqueue_split a.engine (TcpSpec.step a.engine.tcb a.choice time ev).1 fe.2
    inv.clear
  rw [← split'] at qIp qUser
  obtain ⟨xs, hxs, qxs⟩ := m2.outlets.ip
  obtain ⟨ys, hys, qys⟩ := m2.outlets.user
  have pair : a.engine.pair = W.pair := m2.frame.pair
  have caps := TcpSpec.enqueue_capacity a.engine (TcpSpec.step a.engine.tcb a.choice time ev)
  have fits := after.fits
  have counts := fold_counts W.pair t0 st (TcpSpec.finishInput (finishFx W s2)) st []
  rw [← TcpSpec.finishEffects_step] at counts
  simp only [List.flatMap_nil, List.length_nil, Nat.zero_add] at counts
  have rip : xs.length + ((TcpSpec.finishInput (finishFx W s2)).flatMap (ipOf W.pair t0 st)).length ≤
      IPQ.val := by
    have h := congrArg List.length qIp
    rw [List.length_append, qxs, List.length_map,
      flatMap_ipOf_length a.engine.pair W.pair a.engine.tcb t0
        (TcpSpec.step a.engine.tcb a.choice time ev).1 st, counts.1] at h
    rw [← he'] at h
    have c1 : e'.ipCapacity = IPQ.val := by rw [caps.1]; exact m2.frame.ipCapacity
    have f1 := fits.1
    omega
  have ruser : ys.length +
      ((TcpSpec.finishInput (finishFx W s2)).flatMap TcpSpec.plainUser).length ≤ USERQ.val := by
    have h := congrArg List.length qUser
    rw [List.length_append, qys, List.length_map, counts.2] at h
    rw [← he'] at h
    have c2 : e'.userCapacity = USERQ.val := by rw [caps.2.1]; exact m2.frame.userCapacity
    have f2 := fits.2
    omega
  -- `finish_effects`
  obtain ⟨tc, sr, ip', user', fx', dfr, dlen, xs', ys', hfin, g', hip', huser', out'⟩ :=
    finish_effects_spec W start before s2 g m2.releasing m2.body.deferredLen le2 full2 segs rsegs
      more xs ys hxs hys rip ruser
  rw [← hfe] at hfin g' out'
  -- `timers`
  have k' := g'.keeps
  have above : ∀ e ∈ fe.1.held, fe.1.rcvNext < e.1 := by
    intro e he; rw [k'.held] at he; rw [k'.rcvNext]; exact (start.near e he).1
  have fitsW : fe.1.sndUna + (fe.1.sndWindow : Int) < 2 ^ 64 := by
    rw [k'.sndUna, k'.sndWindow]; exact posSt.sendWindow
  obtain ⟨tc2, htim, b4⟩ := timers_spec W a.choice (by exact m2.frame.choice) g'.body g'.serves before r.2.2
    fe.2 above fitsW
  have resentEq : TcpSpec.resent t0 fe.1 = TcpSpec.resent t0 r.1 := by
    unfold TcpSpec.resent
    rw [k'.outstanding]
    rfl
  have ackedEq : fe.2.any (TcpSpec.carriesAck fe.1.rcvNext) =
      fe.2.any (TcpSpec.carriesAck st.rcvNext) := by rw [k'.rcvNext]
  rw [resentEq, ackedEq] at htim
  refine ⟨{ { s2 with
      tcb := tc, sent := sr, ip := ip', user := user', fx := fx', fx_len := 0#usize,
      deferred := dfr, deferred_len := dlen, releasing := 0#usize } with tcb := tc2 }, ?_, ?_⟩
  · unfold rules.Tcp.finalize
    simp only [hadv, bind_ok, uncurry, hfin]
    exact htim
  · have kS : FoldKeeps st (TcpSpec.step a.engine.tcb a.choice time ev).1 := by
      rw [hstep]; exact k'.rest t0 a.choice r.2.2 fe.2
    have ipEq : ∀ e, ipOf W.pair t0 st e =
        ipOf a.engine.pair a.engine.tcb (TcpSpec.step a.engine.tcb a.choice time ev).1 e := by
      intro e
      cases e with
      | segment p =>
        simp only [ipOf, pair]
        rw [packetOf_keeps kS]
        rfl
      | _ => simp only [ipOf, pair]
    have f := m2.frame
    have hpos := g'.positions posSt
    exact
      { body := by rw [tcbEq]; exact b4
        outlets := ⟨⟨xs', hip', by
            rw [qIp, qxs, out'.ip]
            congr 2
            funext e
            exact (ipEq e).symm⟩,
          ⟨ys', huser', by rw [qUser, qys, out'.user]⟩⟩
        frame := ⟨(TcpSpec.enqueue_queues _ _).1.trans f.pair, by rw [caps.1]; exact f.ipCapacity,
          by rw [caps.2.1]; exact f.userCapacity, by rw [caps.2.2]; exact f.batchReserve, f.choice,
          f.serves, f.recv, f.deferFits⟩
        idle := ⟨rfl, rfl⟩
        owed := m2.owed
        stale := TcpSpec.Stamps.Stamped.stale stamped.1.1
        positions := by
          rw [tcbEq]
          exact ⟨hpos.base, hpos.rcvHigh, hpos.window, hpos.scale, hpos.sendCapacity,
            hpos.sendEnd, hpos.sendWindow, hpos.peerWindow⟩ }
#print axioms finalize_facts_spec

/-! # `finalize`, the contract

`finalize_of` proves `FinalizeContract` from `finalize_facts_spec`. Of
`FinalizeFacts`, SND.NXT below `2^63` comes from `Settled` (the margin,
`Within innerSlack`), and the released segments carry an ACK with text,
SYN or FIN by `Tcb.DeferredMore` in `Tcb.Carried`. Two facts are not yet in
the spec's invariants on this tip, and `finalize_of` takes each as a named
premise: the path sizes in 32 bits (`MtuCarried`, which `Tcb.Carried`
gives once it holds `Tcb.MtuWord`) and every segment of the core's effects
short and sent from at least `2^32` (`ShortSent`, the spec service's
`guardedCore_short_sent`).
-/

/-- RFC 9293 section 3.10.7.4: a released deferred segment has the flags
and text it had when it was deferred; only its ACK number and window are
current. -/
theorem released_carriesMore {t : TcpSpec.Tcb} (h : t.DeferredMore) :
    ∀ e ∈ TcpSpec.released t, carriesMore e = true := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
  obtain ⟨hack, hrst, hbare⟩ := h s hs
  simp only [TcpSpec.bareAck, TcpSpec.Segment.ack, TcpSpec.Segment.rst, TcpSpec.Segment.syn,
    TcpSpec.Segment.fin] at hack hrst hbare
  cases hf : s.header.flags.ack
  · rw [hf] at hack
    cases hack
  · rw [hf, hrst] at hbare
    simp only [carriesMore, TcpSpec.bareAck, TcpSpec.Segment.ack, TcpSpec.Segment.rst,
      TcpSpec.Segment.syn, TcpSpec.Segment.fin, hf, hrst]
    cases hs1 : s.header.flags.syn <;> cases hf1 : s.header.flags.fin <;>
      simp_all

/-- An arrival keeps deferred output that carries an ACK and is neither a
reset nor a bare ACK. -/
theorem arrivalHold_deferredMore (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (a : TcpSpec.Arrival)
    (iss : Int) (h : t.DeferredMore) : (TcpSpec.arrivalHold t c a iss).1.DeferredMore := by
  unfold TcpSpec.arrivalHold
  split
  · apply TcpSpec.Tcb.DeferredMore.congr (t := (TcpSpec.receiveSegment _ c a.segment iss a.ce).1)
      ?_ rfl
    apply TcpSpec.receiveSegment_deferredMore
    apply TcpSpec.updatePath_deferredMore
    split <;> exact h
  · exact h

/-- Every segment the guarded core releases carries an ACK with text, SYN
or FIN. -/
theorem guardedRelease_carriesMore (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (ev : TcpSpec.Event)
    (h : t.DeferredMore) : ∀ e ∈ TcpSpec.guardedRelease t c ev, carriesMore e = true := by
  unfold TcpSpec.guardedRelease
  split
  · intro e he; cases he
  · cases ev with
    | finishBatch => exact released_carriesMore h
    | segment a iss =>
      simp only [TcpSpec.releasedBy]
      split
      · intro e he; cases he
      · exact released_carriesMore (arrivalHold_deferredMore t c a iss h)
    | _ => intro e he; cases he

/-- The guarded core keeps the path sizes in 32 bits and the deferred
output's shape (`Tcb.More`). -/
theorem guardedCore_more (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (ev : TcpSpec.Event)
    (h : t.More) : (TcpSpec.guardedCore t c ev).1.More := by
  unfold TcpSpec.guardedCore
  split
  · exact h
  · exact TcpSpec.stepCore_more t c ev h

/-- Named premise, not yet a fact on this tip: the machine's TCB has its
path sizes in 32 bits. `Tcb.Carried` gives it once it holds `Tcb.MtuWord`
(the spec service's Carried fold; ValidConfig bounds the configured path
MTU and `step_mtuWord` keeps it). -/
def MtuCarried : Prop :=
  ∀ (P : TcpSpec.SocketPair) (L : UInt64) (c : TcpSpec.Choice) (E : TcpSpec.Engine),
    TcpSpec.Mid P L c E → E.tcb.MtuWord

/-- Named premise, not yet a fact on this tip: every segment among the
guarded core's effects (the released ones included) carries fewer than
`2^33` octets of text, and one that is not a reset and occupies sequence
space leaves the core's SND.NXT at least `2^32`, read from what
`FinalizeContract` assumes: the machine's invariants before and after the
step and `Settled` of the core's TCB. -/
def ShortSent : Prop :=
  ∀ (P : TcpSpec.SocketPair) (L : UInt64) (c : TcpSpec.Choice) (E : TcpSpec.Engine) (time : Nat)
    (ev : TcpSpec.Event),
    TcpSpec.Mid P L c E → TcpSpec.Mid P L c (TcpSpec.enqueue E (TcpSpec.step E.tcb c time ev)) →
    Settled (TcpSpec.guardedCore (TcpSpec.advance E.tcb time) c ev).1 →
    ∀ p, TcpSpec.Effect.segment p ∈ (TcpSpec.guardedCore (TcpSpec.advance E.tcb time) c ev).2.1 →
      p.data.length < 2 ^ 33 ∧
        (p.rst = false → 0 < TcpSpec.segmentLength p →
          2 ^ 32 ≤ (TcpSpec.guardedCore (TcpSpec.advance E.tcb time) c ev).1.sndNext)

/-- RFC 6298 section 5 and RFC 9293 sections 3.8.3, 3.8.4, 3.8.6 and
3.10.7.4: `FinalizeContract`, over the two named premises `MtuCarried` and
`ShortSent`. -/
theorem finalize_of (W : World B S) (mtuCarried : MtuCarried) (shortSent : ShortSent) :
    FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s1 a P L time ev fx b base text inv after stamped _ before split mid settled
  have more0 : (TcpSpec.advance a.engine.tcb time).More :=
    TcpSpec.advance_more _ time ⟨inv.carried.2.2.2.2.2.2, mtuCarried P L a.choice a.engine inv⟩
  have moreCore := guardedCore_more _ a.choice ev more0
  have within := settled.2.2.2.2.2.2.2.1
  have ss := shortSent P L a.choice a.engine time ev inv after settled
  rw [split] at ss
  refine finalize_facts_spec W inv after stamped before split mid settled
    ⟨?_, moreCore.2.1, moreCore.2.2, fun p hp => (ss p hp).1, fun p hp => (ss p hp).2,
      guardedRelease_carriesMore _ a.choice ev more0.1⟩
  have h1 := within.1
  have h2 := TcpSpec.horizon_margin
  simp only [TcpSpec.innerSlack] at h1
  omega

#print axioms finalize_of

end TcpEngineRefines
